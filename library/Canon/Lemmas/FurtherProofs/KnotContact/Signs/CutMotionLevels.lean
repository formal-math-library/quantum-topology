/-
The velocities of discs near the levels of a building along motions cut off about their punctures.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.CutUnknowns
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.EndMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LevelMotions
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.LocalSections

/-!
# Cut motions near the levels of a building

In the coordinates of a level of a building the unknowns added to the linearised equation of its
disc are motions of the domain that are cut off about the punctures.  The velocities of a disc near
the building along these motions are, up to admitted sections, combinations of the variations at its
punctures, and their right-hand sides are near those of the level.

## Main definition

* `KnotContact.FramedTarget.cutMotion`: the velocity along such a motion.

## Main results

* `KnotContact.IsDisc.dbarOperator_cutMotion`, `KnotContact.IsDisc.cutMotion_sub_mem`
* `KnotContact.FramedTarget.TendstoLevel.eventually_isNearImage_cutMotion`

Role: lemma.
-/

open Set Filter Topology Metric
open scoped ContDiff
open Bornology (cobounded)

noncomputable section

namespace KnotContact

open Compactness

/-- The velocity of the map `u` along a motion of its domain that is cut off about the point `b` in
the coordinate `(z - β) / α`: the dilation about `y`, divided by `κ`, or the translation. -/
def FramedTarget.cutMotion (F : FramedTarget) {K : ℕ} (x : Fin K → ℝ) (u : ℂ → Phase)
    (α β b ρ κ y : ℝ) (ε : Fin 2) : ℂ → Vec :=
  F.motionField x u fun z =>
    Gluing.bump b ρ ((z - β) / α) • if ε = 0 then κ⁻¹ • (z - y) else 1

section Cutoff

variable {K : ℕ} {x : Fin K → ℝ} {α β b ρ : ℝ}

/-- Off the half annulus where it changes the cutoff is constant. -/
theorem Gluing.eventuallyEq_bump_div (hρ : 0 < ρ) {z : ℂ}
    (hz : ‖(z - β) / α - b‖ < ρ ∨ 2 * ρ < ‖(z - β) / α - b‖) :
    (fun w : ℂ => bump b ρ ((w - β) / α)) =ᶠ[𝓝 z]
      fun _ => if ‖(z - β) / α - b‖ < ρ then 1 else 0 := by
  have hn : Tendsto (fun w : ℂ => ‖(w - β) / α - b‖) (𝓝 z) (𝓝 ‖(z - β) / α - b‖) :=
    Continuous.tendsto (by fun_prop) _
  split_ifs with h
  · exact (hn.eventually (eventually_lt_nhds h)).mono fun w hw => bump_eq_one hρ hw.le
  · exact (hn.eventually (eventually_gt_nhds (hz.resolve_left h))).mono fun w hw =>
      bump_eq_zero hρ hw.le

/-- Near the punctures the cutoff is constant. -/
theorem Gluing.eventually_bump_div
    (h1 : ∀ l, |(x l - β) / α - b| < ρ ∨ 2 * ρ < |(x l - β) / α - b|) (l : Fin K) :
    ∀ᶠ z : ℂ in 𝓝 (x l), ‖(z - β) / α - b‖ < ρ ∨ 2 * ρ < ‖(z - β) / α - b‖ := by
  have hn : Tendsto (fun w : ℂ => ‖(w - β) / α - b‖) (𝓝 (x l : ℂ)) (𝓝 |(x l - β) / α - b|) := by
    rw [← Real.norm_eq_abs, ← Complex.norm_real]
    push_cast
    exact Continuous.tendsto (by fun_prop) _
  exact hn.eventually ((isOpen_Iio.union isOpen_Ioi).mem_nhds (h1 l))

/-- Far out the cutoff vanishes. -/
theorem Gluing.eventually_bump_div_top (hα : 0 < α) :
    ∀ᶠ z : ℂ in cobounded ℂ, 2 * ρ < ‖(z - β) / α - b‖ := by
  refine hasBasis_cobounded_norm.eventually_iff.2 ⟨|β| + α * (|b| + 2 * ρ + 1), trivial,
    fun z hz => ?_⟩
  have hz : |β| + α * (|b| + 2 * ρ + 1) ≤ ‖z‖ := hz
  have h2 := norm_sub_norm_le z (β : ℂ)
  have h3 := norm_sub_norm_le ((z - β) / α) (b : ℂ)
  rw [norm_div, Complex.norm_real α, Complex.norm_real b, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hα] at h3
  rw [Complex.norm_real, Real.norm_eq_abs] at h2
  have h4 : |b| + 2 * ρ + 1 ≤ ‖z - β‖ / α := (le_div_iff₀' hα).2 (by linarith)
  linarith

end Cutoff

section Disc

variable {F : FramedTarget} {L : Set Phase} {K : ℕ} {x : Fin K → ℝ} {u top : ℂ → Phase}
  {ends : Fin K → ℂ → Phase} {r : Vec} {α β b ρ y : ℝ} {ε : Fin 2}

/-- The right-hand sides of these motions vanish near the punctures and far out. -/
theorem IsDisc.dbarOperator_cutMotion (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex)
    (hα : 0 < α) (hρ : 0 < ρ)
    (h1 : ∀ l, |(x l - β) / α - b| < ρ ∨ 2 * ρ < |(x l - β) / α - b|) (κ : ℝ) :
    dbarOperator x (F.potential u) (F.cutMotion x u α β b ρ κ y ε) ∈ discTargets x ∧
      ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ z : ℂ, (1 ≤ δ * ‖z‖ ∨ ∃ l, ‖z - x l‖ ≤ δ) →
        dbarOperator x (F.potential u) (F.cutMotion x u α β b ρ κ y ε) z = 0 := by
  have hχ : ContDiff ℝ ∞ fun z : ℂ => Gluing.bump b ρ ((z - β) / α) :=
    (Gluing.contDiff_bump hρ).comp (by fun_prop)
  have hc : Differentiable ℂ fun z : ℂ => if ε = 0 then κ⁻¹ • (z - y) else 1 := by
    split_ifs <;> fun_prop
  have h0 : ∀ z : ℂ, ‖(z - β) / α - b‖ < ρ ∨ 2 * ρ < ‖(z - β) / α - b‖ →
      dbarOperator x (F.potential u) (F.cutMotion x u α β b ρ κ y ε) z = 0 := fun z hz => by
    by_cases hzx : z ∈ puncturedHalf x
    · refine (hu.dbarOperator_cut hF hzx (hχ.differentiable (by simp) z) (hc z)).trans ?_
      rw [(Gluing.eventuallyEq_bump_div hρ hz).fderiv_eq]
      simp
    · exact if_neg hzx
  have h2 := fun l => (Gluing.eventually_bump_div h1 l).mono h0
  have h3 := (Gluing.eventually_bump_div_top (β := β) (b := b) (ρ := ρ) hα).mono
    fun z hz => h0 z (.inr hz)
  exact ⟨mem_discTargets_of_eq_zero (fun z hz => if_neg hz) (contDiffOn_dbarOperator
    (hF.contDiffOn_potential hu.contDiffOn hu.fibre_ne_zero) (hu.contDiffOn_field_fderivWithin hF
      (hχ.smul ((hc.contDiff (n := ∞)).restrict_scalars ℝ)))) (fun l => (h2 l).mono fun _ h _ => h)
        (h3.mono fun _ h _ => h), eventually_of_mem_localMaps ⟨h2, h3⟩⟩

/-- Up to admitted sections these motions are combinations of the variations at the punctures, and
the variation at one puncture if there is no other one near. -/
theorem IsDisc.cutMotion_sub_mem (hu : IsDisc L F.acs x u top ends) (hF : F.IsComplex)
    {κ : Fin K → ℝ} (hκ : ∀ i, κ i ≠ 0 ∧ IsExpDecaying (-1) fun w =>
      F.field x u (fun z => fderivWithin ℝ u upperHalf z (z - x i)) (x i + Complex.exp w) -
        κ i • F.radialField x u (x i + Complex.exp w))
    (hd : ∀ s : ℝ, (∀ i, s ≠ x i) → fderivWithin ℝ u upperHalf s 1 ∈ range (F.boundary (u s)))
    (hr : ∀ s : ℝ, (∀ i, s ≠ x i) → ((0 : Space), (u s).2) ∈ range (F.boundary (u s)))
    (hα : 0 < α) (hρ : 0 < ρ)
    (h1 : ∀ l, |(x l - β) / α - b| < ρ ∨ 2 * ρ < |(x l - β) / α - b|) :
    (∀ κ' : ℝ, ∃ c : Fin (K * 2) → ℝ, F.cutMotion x u α β b ρ κ' y ε -
      ∑ a, c a • F.endVariation x u a ∈ (F.problem x u r).sections) ∧
    ∀ l, |(x l - β) / α - b| < ρ → (∀ l', l' ≠ l → 2 * ρ < |(x l' - β) / α - b|) →
      F.cutMotion x u α β b ρ (κ l) (x l) ε - F.endVariation x u (finProdFinEquiv (l, ε)) ∈
        (F.problem x u r).sections := by
  have hχ : ContDiff ℝ ∞ fun z : ℂ => Gluing.bump b ρ ((z - β) / α) :=
    (Gluing.contDiff_bump hρ).comp (by fun_prop)
  have h2 : ∀ l, ∀ᶠ z in 𝓝 (x l : ℂ), Gluing.bump b ρ ((z - β) / α) =
      if |(x l - β) / α - b| < ρ then 1 else 0 := fun l => by
    have h3 : ‖((x l : ℂ) - β) / α - b‖ = |(x l - β) / α - b| := by
      rw [← Real.norm_eq_abs, ← Complex.norm_real]
      push_cast
      rfl
    exact h3 ▸ Gluing.eventuallyEq_bump_div hρ (z := x l) (h3 ▸ h1 l)
  have h3 : (fun z : ℂ => Gluing.bump b ρ ((z - β) / α)) =ᶠ[cobounded ℂ] 0 :=
    (Gluing.eventually_bump_div_top hα).mono fun z hz => Gluing.bump_eq_zero hρ hz.le
  have key : ∀ κ' y' : ℝ, F.cutMotion x u α β b ρ κ' y' ε -
      ∑ i, (if |(x i - β) / α - b| < ρ then (1 : ℝ) else 0) •
        (((if ε = 0 then κ'⁻¹ else 0) * κ i) • F.endVariation x u (finProdFinEquiv (i, 0)) +
        ((if ε = 0 then κ'⁻¹ else 0) * x i + if ε = 0 then -(κ'⁻¹ * y') else 1) •
          F.endVariation x u (finProdFinEquiv (i, 1))) ∈ (F.problem x u r).sections :=
    fun κ' y' => by
      have h4 := hu.motionField_sub_sum_mem (r := r) hF (fun i => (hκ i).2) hd hr hχ h2 h3
        (if ε = 0 then κ'⁻¹ else 0) (if ε = 0 then -(κ'⁻¹ * y') else 1)
      have h5 : F.cutMotion x u α β b ρ κ' y' ε = F.motionField x u fun z =>
          Gluing.bump b ρ ((z - β) / α) • (((if ε = 0 then κ'⁻¹ else 0 : ℝ) : ℂ) * z +
            ((if ε = 0 then -(κ'⁻¹ * y') else 1 : ℝ) : ℂ)) := by
        refine congrArg (F.motionField x u) (funext fun z => congrArg _ ?_)
        split_ifs
        · simp
          ring
        · simp
      rwa [h5]
  refine ⟨fun κ' => ?_, fun l hl hl' => ?_⟩
  · refine ⟨fun a => (if |(x (finProdFinEquiv.symm a).1 - β) / α - b| < ρ then (1 : ℝ) else 0) *
      if (finProdFinEquiv.symm a).2 = 0 then
        (if ε = 0 then κ'⁻¹ else 0) * κ (finProdFinEquiv.symm a).1
      else (if ε = 0 then κ'⁻¹ else 0) * x (finProdFinEquiv.symm a).1 +
        if ε = 0 then -(κ'⁻¹ * y) else 1, ?_⟩
    convert key κ' y using 2
    rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Fin.sum_univ_two, mul_smul]
  · convert key (κ l) (x l) using 2
    rw [Finset.sum_eq_single l (fun l' _ h => ?_) (by simp), if_pos hl, one_smul]
    · fin_cases ε
      · simp [(hκ l).1]
      · simp
    · rw [if_neg (by linarith [hl' l' h]), zero_smul]

end Disc

/-- **Near a level** the right-hand sides of these motions are near those of the disc of the
level. -/
theorem FramedTarget.TendstoLevel.eventually_isNearImage_cutMotion {F G : FramedTarget}
    {L : Set Phase} {R C : ℝ} {K k : ℕ} {x : ℕ → Fin K → ℝ} {u top' : ℕ → ℂ → Phase}
    {ends' : ℕ → Fin K → ℂ → Phase} {α β σ : ℕ → ℝ} {O : ℕ → Set ℂ} {a : ℕ → Fin k → ℝ}
    {b : Fin k → ℝ} {w top : ℂ → Phase} {ends : Fin k → ℂ → Phase} {𝒯 : Set Target} {S T : Target}
    {v : Vec} {X : Finset ℂ} (h : F.TendstoLevel G L x u α β σ O a b w) (hF : F.IsComplex)
    (hG : G.IsTame L) (h𝒯 : IsFamily 𝒯) (hL : IsLagrangianCone L) (hS : EqOn S.acs F.acs punctured)
    (hu : ∀ n, IsBoundedCurve S L R upperHalf {z | ∀ j, z ≠ x n j} (u n)) (hT : T ∈ 𝒯)
    (hTG : EqOn T.acs G.acs punctured) (hb : Function.Injective b)
    (hw : IsBoundedCurve T L R upperHalf {z | ∀ i, z ≠ b i} w)
    (hX : (G.problem b w v).IsMarkedBy X) (hwX : IsBoundedMap L X C w)
    (hud : ∀ n, IsDisc L F.acs (x n) (u n) (top' n) (ends' n)) (hwd : IsDisc L G.acs b w top ends)
    (hw0 : G.translationField b w ≠ 0) {i : Fin k} {ρ : ℝ} (hρ : 0 < ρ)
    (hρb : ∀ i', i' ≠ i → 2 * ρ < |b i' - b i|)
    (hO : ∀ᶠ n in atTop, {z : ℂ | ρ ≤ ‖z - b i‖ ∧ ‖z - b i‖ ≤ 2 * ρ} ⊆ O n) {y : ℕ → ℝ}
    (hy : Tendsto (fun n => (y n - β n) / α n) atTop (𝓝 (b i))) {κ : Option (Fin k) → ℝ}
    (hκ : κ (some i) ≠ 0) (ε : Fin 2) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, IsNearImage η
      ((G.cutProblem κ b ρ b w v).image (finProdFinEquiv (i, ε)))
      fun z => dbarOperator (x n) (F.potential (u n))
        (F.cutMotion (x n) (u n) (α n) (β n) (b i) ρ (κ (some i)) (y n) ε) (β n + α n * z) := by
  set A : Set ℂ := {z | ρ ≤ ‖z - b i‖ ∧ ‖z - b i‖ ≤ 2 * ρ}
  have hA : IsCompact A := (isCompact_closedBall (b i : ℂ) (2 * ρ)).of_isClosed_subset
    (isClosed_Icc.preimage (f := fun z : ℂ => ‖z - b i‖) (by fun_prop))
      fun z hz => mem_closedBall_iff_norm.2 hz.2
  have hAb : ∀ i', (b i' : ℂ) ∉ A := fun i' h1 => by
    obtain ⟨h2, h3⟩ := h1
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at h2 h3
    rcases eq_or_ne i' i with rfl | hi
    · rw [sub_self, abs_zero] at h2
      exact h2.not_gt hρ
    · exact h3.not_gt (hρb i' hi)
  have hχA : ∀ z ∉ A, fderiv ℝ (Gluing.bump (b i) ρ) z = 0 := fun z hz => by
    have h1 := Gluing.eventuallyEq_bump_div (b := b i) (α := 1) (β := 0) hρ (z := z) (by
      by_contra! h2
      exact hz (by simpa [A] using h2))
    simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_one, div_one] at h1
    rw [h1.fderiv_eq]
    simp
  set s : ℕ → ℝ := fun n => (y n - β n) / α n
  have hcc : TendstoUniformlyOn (fun n (z : ℂ) => if ε = 0 then (κ (some i))⁻¹ • (z - s n) else 1)
      (fun z => if ε = 0 then (κ (some i))⁻¹ • (z - b i) else 1) atTop A := by
    split_ifs
    · refine Metric.tendstoUniformlyOn_iff.2 fun e he => ?_
      have h1 : Tendsto (fun n => |(κ (some i))⁻¹| * |s n - b i|) atTop (𝓝 0) := by
        have h2 := ((hy.sub_const (b i)).abs).const_mul |(κ (some i))⁻¹|
        rwa [sub_self, abs_zero, mul_zero] at h2
      filter_upwards [h1.eventually_lt_const he] with n hn z _
      refine lt_of_eq_of_lt ?_ hn
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← Real.norm_eq_abs (s n - b i),
        ← Complex.norm_real]
      congr 2
      push_cast
      ring
    · exact fun V hV => .of_forall fun _ _ _ => refl_mem_uniformity hV
  have h1 := eventually_isNearImage_of_tendstoUniformlyOn hF hG.toIsComplex (fun n => (h.pos n).1)
    hud hwd hw0 hA hAb
    (h.tendstoUniformlyOn_translationField hF hG h𝒯 hL hS hu hT hTG hb hw hX hwX hA hAb hO)
    (h.eventually_ne hA hAb hO) (Gluing.contDiff_bump hρ) hχA
    (c := fun z => if ε = 0 then (κ (some i))⁻¹ • (z - b i) else 1) (by split_ifs <;> fun_prop)
    (fun z hz => by
      split_ifs
      · refine smul_ne_zero (inv_ne_zero hκ) fun h2 => ?_
        have h3 := hz.1
        rw [h2, norm_zero] at h3
        exact h3.not_gt hρ
      · exact one_ne_zero) (fun n => by split_ifs <;> fun_prop) hcc hη
  have h2 : (G.cutProblem κ b ρ b w v).image (finProdFinEquiv (i, ε)) =
      dbarOperator b (G.potential w) (G.motionField b w fun z => Gluing.bump (b i) ρ z •
        if ε = 0 then (κ (some i))⁻¹ • (z - b i) else 1) := by
    have hi : (finProdFinEquiv (i, ε)).divNat = i :=
      congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, ε))
    have hε : (finProdFinEquiv (i, ε)).modNat = ε :=
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (i, ε))
    change dbarOperator b (G.potential w) (G.cutVariation κ b ρ b w _) = _
    simp only [cutVariation, hi, hε, Fin.val_eq_zero_iff]
  rw [h2]
  filter_upwards [h1] with n hn
  have hα := (h.pos n).1
  obtain ⟨c, hc, h3⟩ := hn
  set m : ℂ → Vec := F.motionField (x n) (u n) fun z => Gluing.bump (b i) ρ ((z - β n) / α n) •
    if ε = 0 then (κ (some i))⁻¹ • ((z - β n) / α n - s n) else 1
  obtain ⟨e, he, h4⟩ : ∃ e > (0 : ℝ),
      F.cutMotion (x n) (u n) (α n) (β n) (b i) ρ (κ (some i)) (y n) ε = e • m := by
    refine ⟨if ε = 0 then α n else 1, by split_ifs <;> positivity, ?_⟩
    rw [← motionField_smul]
    refine congrArg (F.motionField _ _) (funext fun z => ?_)
    split_ifs
    · have hα0 : (α n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hα.ne'
      rw [smul_comm (α n), smul_comm (α n)]
      congr 2
      simp [s]
      field_simp
      ring
    · rw [one_smul]
  have h5 : ContDiffOn ℝ ∞ m (puncturedHalf (x n)) := by
    refine (hud n).contDiffOn_field_fderivWithin hF
      (((Gluing.contDiff_bump hρ).comp (by fun_prop)).smul ?_)
    split_ifs <;> fun_prop
  rw [h4, dbarOperator_smul h5]
  refine ⟨c / e, div_pos hc he, fun z => ⟨?_, fun h6 => smul_eq_zero_of_right e ((h3 z).2 h6)⟩⟩
  beta_reduce
  rw [Pi.smul_apply, smul_smul, div_mul_cancel₀ _ he.ne']
  exact (h3 z).1

end KnotContact

end
