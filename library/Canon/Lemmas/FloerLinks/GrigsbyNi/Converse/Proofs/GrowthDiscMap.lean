/-
Lemmas only: the height mod one, straightened in thin tubes about closed strands.
-/
import Canon.Lemmas.FloerLinks.GrigsbyNi.Converse.Proofs.GrowthWindow
import Canon.Lemmas.FloerLinks.GrigsbyNi.Pair.Proofs.TwistedTubes
import Canon.Lemmas.Knot.CoreGeneralPosition

/-!
# The height straightened in the tubes

Off the axis there is a smooth map to the circle that is the angle of the height outside the tubes
of radius three about the closed strands and is linear in the parameter of the tubes inside radius
two; in between it is the mean of the two, with a weight that depends on the radius alone.

## Main definitions

* `FloerLinks.GrigsbyNi.fade`
* `FloerLinks.GrigsbyNi.discTurn`

## Main results

* `FloerLinks.GrigsbyNi.exists_discMap`
-/

noncomputable section

open Set Metric Function Filter Topology Canon Knot Braid.ClosedBraid
open scoped Manifold ContDiff Real

namespace FloerLinks.GrigsbyNi

/-- One inside radius two and zero outside radius three. -/
def fade (w : ℂ) : ℝ := Real.smoothTransition ((9 - Complex.normSq w) / 5)

/-- The weight is between zero and one. -/
theorem fade_mem_Icc (w : ℂ) : fade w ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

/-- The weight is one inside radius two. -/
theorem fade_of_le {w : ℂ} (hw : ‖w‖ ≤ 2) : fade w = 1 :=
  Real.smoothTransition.one_of_one_le (by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w])

/-- The weight is zero outside radius three. -/
theorem fade_of_ge {w : ℂ} (hw : 3 ≤ ‖w‖) : fade w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by
    rw [Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg w])

/-- The weight is smooth. -/
theorem contDiff_fade : ContDiff ℝ ∞ fade := by
  have h : ContDiff ℝ ∞ fun w : ℂ => Complex.normSq w := by
    simp only [Complex.normSq_apply]
    exact (Complex.reCLM.contDiff.mul Complex.reCLM.contDiff).add
      (Complex.imCLM.contDiff.mul Complex.imCLM.contDiff)
  exact Real.smoothTransition.contDiff.comp ((contDiff_const.sub h).div_const _)

/-- A map is smooth where it is smooth after a local diffeomorphism. -/
theorem contMDiffAt_of_comp_localDiffeomorph {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {g : V → SphereThree} {p : V} (hg : IsLocalDiffeomorphAt 𝓘(ℝ, V) (𝓡 3) ∞ g p)
    {f : SphereThree → ℂ} (hf : ContDiff ℝ ∞ (f ∘ g)) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ f (g p) := by
  refine ((hf.contMDiff).contMDiffAt.comp _ hg.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
  filter_upwards [hg.localInverse.open_source.mem_nhds hg.localInverse_mem_source] with y hy
  exact (congrArg f (hg.localInverse_right_inv hy)).symm

variable {n : ℕ} {E : StrandFamily n} {ρ : ℝ} {τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ}

/-- The turn of the straightened height at a point of a lifted tube. -/
def discTurn (τ : Fin (numCycles E.next) → ℝ × ℂ → ℂ × ℝ) (j : Fin (numCycles E.next))
    (p : ℝ × ℂ) : ℝ :=
  (1 - fade p.2) * (τ j p).2 +
    fade p.2 * (Function.minimalPeriod E.next (cycleMin E.next j) / (2 * π) * p.1)

/-- **The straightened height exists.** -/
theorem exists_discMap (hτ : IsLiftedTube E ρ τ) {tube : Fin n → ℝ × ℂ → ℂ × ℝ}
    (htube : IsStrandTube E τ 0 tube)
    {L₀ : Link (𝓡 3) SphereThree (numCycles E.next + 1)} (T₀ : Tube L₀)
    (hT₀s : ∀ j p, T₀ j.succ p = torusProj 0 (τ j p)) :
    ∃ ψ : SphereThree → ℂ,
      (∀ x ∈ offAxis, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ψ x) ∧ (∀ x, ‖ψ x‖ = 1) ∧
      (∀ (j : Fin (numCycles E.next)) p,
        ψ (T₀ j.succ p) = (Circle.exp (2 * π * discTurn τ j p) : ℂ)) ∧
      (∀ i s w, ψ (torusProj 0 (tube i (s, w))) =
        (Circle.exp (2 * π * lineSlide tube i (fade w) w s) : ℂ)) ∧
      ∀ p : ℂ × ℝ,
        (∀ (j : Fin (numCycles E.next)) θ, ∀ w : ℂ, ‖w‖ < 3 →
          T₀ j.succ (θ, w) ≠ torusProj 0 p) →
        ψ (torusProj 0 p) = (Circle.exp (2 * π * p.2) : ℂ) := by
  classical
  set P : Fin (numCycles E.next) → ℝ := fun j =>
    (Function.minimalPeriod E.next (cycleMin E.next j) : ℝ)
  set ι : Fin (numCycles E.next) × ℝ × ℂ → SphereThree := fun q => T₀ q.1.succ q.2
  set g : Fin (numCycles E.next) × ℝ × ℂ → ℂ := fun q =>
    (Circle.exp (2 * π * discTurn τ q.1 q.2) : ℂ)
  set base : SphereThree → ℂ := fun x =>
    (Circle.exp (2 * π * (invFun (torusProj 0) x).2) : ℂ)
  set ψ := extend ι g base
  have hbase : ∀ p, base (torusProj 0 p) = (Circle.exp (2 * π * p.2) : ℂ) := fun p => by
    have hinv : torusProj 0 (invFun (torusProj 0) (torusProj 0 p)) = torusProj 0 p :=
      invFun_eq ⟨p, rfl⟩
    obtain ⟨k, hk⟩ := (torusProj_eq_iff 0).1 hinv
    simp only [base]
    refine congrArg _ (Circle.exp_eq_exp.2 ⟨-k, ?_⟩)
    have := congrArg Prod.snd hk
    simp only at this
    rw [this]
    push_cast
    ring
  have hfac : FactorsThrough g ι := by
    rintro ⟨j, θ, w⟩ ⟨j', θ', w'⟩ h
    obtain ⟨hj, hw, k, hk⟩ := T₀.injective h
    obtain rfl := Fin.succ_injective _ hj
    subst hw
    obtain rfl : θ = θ' + k * (2 * π) := by linarith
    simp only [g]
    refine congrArg _ (Circle.exp_eq_exp.2
      ⟨k * (Function.minimalPeriod E.next (cycleMin E.next j) : ℤ), ?_⟩)
    simp only [discTurn, hτ.add_int_mul]
    push_cast
    field_simp
    ring
  have hι : ∀ (j : Fin (numCycles E.next)) p,
      ψ (T₀ j.succ p) = (Circle.exp (2 * π * discTurn τ j p) : ℂ) := fun j p =>
    hfac.extend_apply base (j, p)
  have hout : ∀ p : ℂ × ℝ,
      (∀ (j : Fin (numCycles E.next)) θ, ∀ w : ℂ, ‖w‖ < 3 → T₀ j.succ (θ, w) ≠ torusProj 0 p) →
      ψ (torusProj 0 p) = (Circle.exp (2 * π * p.2) : ℂ) := fun p hp => by
    by_cases hx : torusProj 0 p ∈ range ι
    · obtain ⟨⟨j, θ, w⟩, h⟩ := hx
      have hw : 3 ≤ ‖w‖ := not_lt.1 fun hw => hp j θ w hw h
      rw [← h]
      refine (hι j _).trans ?_
      obtain ⟨k, hk⟩ := (torusProj_eq_iff 0).1 ((hT₀s j (θ, w)).symm.trans h)
      refine congrArg _ (Circle.exp_eq_exp.2 ⟨-k, ?_⟩)
      rw [congrArg Prod.snd hk]
      simp only [discTurn, fade_of_ge hw]
      push_cast
      ring
    · exact (extend_apply' _ _ _ hx).trans (hbase p)
  refine ⟨ψ, fun x hx => ?_, fun x => ?_, hι, fun i s w => ?_, hout⟩
  · obtain ⟨p, rfl⟩ := (range_torusProj 0).ge hx
    by_cases h : ∃ (j : Fin (numCycles E.next)) (θ : ℝ) (w : ℂ), T₀ j.succ (θ, w) = torusProj 0 p
    · obtain ⟨j, θ, w, h⟩ := h
      rw [← h]
      refine contMDiffAt_of_comp_localDiffeomorph (T₀.isLocalDiffeomorphAt_self j.succ (θ, w)) ?_
      rw [show ψ ∘ T₀ j.succ = fun q => (Circle.exp (2 * π * discTurn τ j q) : ℂ) from
        funext fun q => hι j q]
      simp only [Circle.coe_exp]
      have hd : ContDiff ℝ ∞ (discTurn τ j) :=
        ((contDiff_const.sub (contDiff_fade.comp contDiff_snd)).mul (hτ.contDiff j).snd).add
          ((contDiff_fade.comp contDiff_snd).mul (contDiff_const.mul contDiff_fst))
      exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul hd)).mul contDiff_const).cexp
    · -- away from the closed tubes of radius three the map is the angle of the height
      push Not at h
      set K : Set SphereThree :=
        ⋃ j : Fin (numCycles E.next), T₀.circleTube j.succ '' (univ ×ˢ closedBall 0 3)
      have hK : IsClosed K := isClosed_iUnion_of_finite fun j => ((isCompact_univ.prod
        (isCompact_closedBall (0 : ℂ) 3)).image
          (T₀.isOpenEmbedding_circleTube j.succ).continuous).isClosed
      have hxK : torusProj 0 p ∉ K := fun hx' => by
        obtain ⟨j, ⟨z, w⟩, -, he⟩ := mem_iUnion.1 hx'
        exact h j _ w he
      refine ContMDiffAt.congr_of_eventuallyEq (f := base) ?_ ?_
      · refine contMDiffAt_of_comp_localDiffeomorph (isLocalDiffeomorph_torusProj 0 p) ?_
        rw [show base ∘ torusProj 0 = fun q => (Circle.exp (2 * π * q.2) : ℂ) from funext hbase]
        simp only [Circle.coe_exp]
        exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_snd)).mul
          contDiff_const).cexp
      · filter_upwards [hK.isOpen_compl.mem_nhds hxK, isOpen_offAxis.mem_nhds hx] with y hy hy'
        obtain ⟨q, rfl⟩ := (range_torusProj 0).ge hy'
        rw [hout q fun j θ w hw he => hy (mem_iUnion.2 ⟨j, (Circle.exp θ, w),
          ⟨trivial, mem_closedBall_zero_iff.2 hw.le⟩, by rw [T₀.circleTube_exp, he]⟩), hbase]
  · by_cases hx : x ∈ range ι
    · obtain ⟨q, rfl⟩ := hx
      rw [show ψ (ι q) = g q from hfac.extend_apply base q]
      exact Circle.norm_coe _
    · rw [show ψ x = base x from extend_apply' _ _ _ hx]
      exact Circle.norm_coe _
  · obtain ⟨j, e, ht⟩ := htube.exists_eq_zero i
    have hx : torusProj 0 (tube i (s, w)) = T₀ j.succ (2 * π / P j * (s + e), w) := by
      rw [hT₀s, ht, sub_eq_add_neg, ← Int.cast_neg, torusProj_add_int]
    rw [hx, hι]
    refine congrArg _ (Circle.exp_eq_exp.2 ⟨e, ?_⟩)
    have hP : P j ≠ 0 := Nat.cast_ne_zero.2 (minimalPeriod_pos E.next _).ne'
    simp only [discTurn, lineSlide, ht]
    field_simp
    ring

end FloerLinks.GrigsbyNi

end
