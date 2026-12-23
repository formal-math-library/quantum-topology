/-
Integrable pluriharmonic functions on the moduli space of genus two are constant.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.AbelianClasses
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Homogeneous
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Lines
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.ReducibleClass

/-!
# Integrable pluriharmonic functions on the moduli space of genus two

Near the reducible classes that are not central a pluriharmonic function on the irreducible locus
for `(2, 2, 0)` whose negative part is integrable is a multiple of a logarithm up to a bounded
function.  These classes form a connected set, so the function is bounded above near all of them or
bounded below near all of them.  As the moduli space is a projective space and only finitely many
classes are central, the function is constant.

## Main results

* `FurtherNotions.HitchinFormula.forall_isBoundedNear_or`
* `FurtherNotions.HitchinFormula.exists_forall_eq_of_levi_eq_zero`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Filter Set Topology
open scoped ContDiff Manifold MatrixGroups

noncomputable section

namespace FurtherNotions.HitchinFormula

/-- A function is bounded above on the irreducible classes near a class. -/
def IsBoundedNear (H : SpecialUnitaryModuli 2 2 0 → ℝ) (m : SpecialUnitaryModuli 2 2 0) : Prop :=
  ∃ M, ∀ᶠ m' in 𝓝 m, m' ∈ irreducibleModuli 2 2 0 → H m' ≤ M

/-- The negative of a pluriharmonic function is pluriharmonic. -/
theorem IsPluriharmonicAt.neg {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {f : V → ℝ}
    {z : V} (hf : IsPluriharmonicAt f z) : IsPluriharmonicAt (fun z => -f z) z := by
  have h1 : fderiv ℝ (fun z => -f z) = fun z => -fderiv ℝ f z := funext fun _ => fderiv_fun_neg
  refine ⟨hf.1.neg, fun v => ?_⟩
  have h2 := hf.2 v
  rw [h1, fderiv_fun_neg]
  simp only [neg_apply]
  linarith

section Log

variable {κ : (Fin 4 → ℂ) → SpecialUnitaryModuli 2 2 0} {H : SpecialUnitaryModuli 2 2 0 → ℝ}
  {z₀ : Fin 4 → ℂ} {a C : ℝ} {d : (Fin 4 → ℂ) → ℝ}

/-- A nonnegative multiple of the logarithm is bounded above. -/
theorem isBoundedNear_of_log (hκ : map κ (𝓝 z₀) = 𝓝 (κ z₀)) (ha : 0 ≤ a)
    (hd : ContinuousAt d z₀) (hd0 : d z₀ = 0) (hd1 : ∀ z, 0 ≤ d z)
    (h : ∀ᶠ z in 𝓝 z₀, κ z ∈ irreducibleModuli 2 2 0 → |H (κ z) - a * Real.log (d z)| ≤ C) :
    IsBoundedNear H (κ z₀) := by
  refine ⟨C, ?_⟩
  rw [← hκ, eventually_map]
  filter_upwards [h, hd.eventually (gt_mem_nhds (hd0.trans_lt one_pos))] with z hz hz1 hi
  have h1 := (abs_le.1 (hz hi)).2
  have h2 := mul_nonpos_of_nonneg_of_nonpos ha (Real.log_nonpos (hd1 z) hz1.le)
  linarith

/-- A negative multiple of the logarithm is not bounded above. -/
theorem not_isBoundedNear_of_log (hκ : map κ (𝓝 z₀) = 𝓝 (κ z₀)) (ha : a < 0)
    (hd : ContinuousAt d z₀) (hd0 : d z₀ = 0) (hd1 : ∀ z, 0 ≤ d z)
    (h : ∀ᶠ z in 𝓝 z₀, (d z = 0 ↔ κ z ∉ irreducibleModuli 2 2 0) ∧
      (κ z ∈ irreducibleModuli 2 2 0 → |H (κ z) - a * Real.log (d z)| ≤ C)) :
    ¬ IsBoundedNear H (κ z₀) := by
  rintro ⟨M, hM⟩
  have h1 := mem_closure_iff_frequently.1 (Tip.dense_irreducibleModuli (κ z₀))
  rw [← hκ, eventually_map] at hM
  rw [← hκ, frequently_map] at h1
  obtain ⟨w, hw, hwM, hwC, hwd⟩ := (h1.and_eventually (hM.and (h.and (hd.eventually
    (gt_mem_nhds (hd0.trans_lt (Real.exp_pos ((M + C) / a)))))))).exists
  have h2 : 0 < d w := (hd1 w).lt_of_ne' fun h0 => hwC.1.1 h0 hw
  have h3 := (Real.log_lt_iff_lt_exp h2).2 hwd
  rw [lt_div_iff_of_neg ha] at h3
  have h4 := (abs_le.1 (hwC.2 hw)).1
  have h5 := hwM hw
  linarith

/-- A function of logarithmic form near a connected set of reducible classes is bounded above near
all of them, or bounded below near all of them. -/
theorem forall_isBoundedNear_or {R : Set (SpecialUnitaryModuli 2 2 0)} (hR : IsPreconnected R)
    (hRi : ∀ m ∈ R, m ∉ irreducibleModuli 2 2 0)
    (hlog : ∀ m ∈ R, ∃ z₀, κ z₀ = m ∧ (∀ᶠ z in 𝓝 z₀, map κ (𝓝 z) = 𝓝 (κ z)) ∧
      ∃ (a C : ℝ) (d : (Fin 4 → ℂ) → ℝ), (∀ᶠ z in 𝓝 z₀, ContinuousAt d z) ∧ (∀ z, 0 ≤ d z) ∧
        ∀ᶠ z in 𝓝 z₀, (d z = 0 ↔ κ z ∉ irreducibleModuli 2 2 0) ∧
          (κ z ∈ irreducibleModuli 2 2 0 → |H (κ z) - a * Real.log (d z)| ≤ C)) :
    (∀ m ∈ R, IsBoundedNear H m) ∨ ∀ m ∈ R, IsBoundedNear (fun m => -H m) m := by
  have key : ∀ m ∈ R, IsBoundedNear H m ∨ IsBoundedNear (fun m => -H m) m ∧
      ∀ᶠ m' in 𝓝 m, m' ∈ R → ¬ IsBoundedNear H m' := by
    intro m hm
    obtain ⟨z₀, rfl, hκ, a, C, d, hd, hd1, h⟩ := hlog m hm
    have hd0 : d z₀ = 0 := h.self_of_nhds.1.2 (hRi _ hm)
    rcases le_or_gt 0 a with ha | ha
    · exact Or.inl (isBoundedNear_of_log hκ.self_of_nhds ha hd.self_of_nhds hd0 hd1
        (h.mono fun z hz => hz.2))
    · refine Or.inr ⟨isBoundedNear_of_log (a := -a) (C := C) hκ.self_of_nhds (by linarith)
        hd.self_of_nhds hd0 hd1 (h.mono fun z hz hi => ?_), ?_⟩
      · rw [← abs_neg]
        refine (hz.2 hi).trans_eq' ?_
        congr 1
        ring
      · rw [← hκ.self_of_nhds, eventually_map]
        filter_upwards [hκ, hd, h, h.eventually_nhds] with z h1 h2 h3 h4 hz
        exact not_isBoundedNear_of_log h1 ha h2 (h3.1.2 (hRi _ hz)) hd1 h4
  have hu : IsOpen {m | IsBoundedNear H m} := isOpen_iff_mem_nhds.2 fun m ⟨M, hM⟩ =>
    hM.eventually_nhds.mono fun m' hm' => ⟨M, hm'⟩
  have hv : IsOpen {m | ∀ᶠ m' in 𝓝 m, m' ∈ R → ¬ IsBoundedNear H m'} :=
    isOpen_iff_mem_nhds.2 fun m hm => hm.eventually_nhds
  rcases isPreconnected_iff_subset_of_disjoint.1 hR _ _ hu hv
    (fun m hm => (key m hm).imp id And.right) (eq_empty_of_forall_notMem fun m hm =>
      hm.2.2.self_of_nhds hm.1 hm.2.1) with h | h
  · exact Or.inl h
  · exact Or.inr fun m hm => ((key m hm).resolve_left ((h hm).self_of_nhds hm)).1

end Log

/-- A pluriharmonic function that is bounded above near the reducible classes that are not central
is constant. -/
theorem exists_forall_eq_of_isBoundedNear {Q : QuantumModuli 2 2 0}
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} {hh : IsTeichmullerPoint h}
    (F : ProjectiveFrame Q h hh 4) {κ : (Fin 4 → ℂ) → SpecialUnitaryModuli 2 2 0}
    {H : SpecialUnitaryModuli 2 2 0 → ℝ} (hc : ContinuousOn κ {0}ᶜ)
    (hκ : ∀ (a : ℂ) p, a ≠ 0 → κ (a • F.toFun p) = Q.proj p)
    (hH : ∀ z, z ≠ 0 → κ z ∈ irreducibleModuli 2 2 0 → IsPluriharmonicAt (fun z => H (κ z)) z)
    (hbd : ∀ m ∈ {m : SpecialUnitaryModuli 2 2 0 | ∃ ρ : Tip.Rep, Quotient.mk'' ρ = m ∧
      Tip.IsCommuting (Tip.quad ρ) ∧ Tip.imaginaryParts (Tip.quad ρ) ≠ 0}, IsBoundedNear H m) :
    ∃ a, ∀ m ∈ irreducibleModuli 2 2 0, H m = a := by
  have := nonempty_irrTotal Q
  choose p hp using Q.isQuotientMap_proj.surjective
  have hp' : ∀ m, κ (F.toFun (p m)) = m := fun m => by
    rw [← one_smul ℂ (F.toFun (p m)), hκ _ _ one_ne_zero, hp]
  obtain ⟨l, P, hP, -, hP0⟩ := F.exists_equation
  have hPi : ∀ z, MvPolynomial.eval z P ≠ 0 → z ≠ 0 ∧ κ z ∈ irreducibleModuli 2 2 0 := by
    intro z hz
    obtain ⟨b, q, rfl⟩ := F.exists_eq_smul rfl z
    obtain ⟨hb, hi, -⟩ := hP0 b q hz
    exact ⟨smul_ne_zero hb (F.ne_zero q), by rwa [hκ _ _ hb]⟩
  have hsmul : ∀ (a : ℂ) z, a ≠ 0 → H (κ (a • z)) = H (κ z) := fun a z ha => by
    obtain ⟨b, q, rfl⟩ := F.exists_eq_smul rfl z
    rcases eq_or_ne b 0 with rfl | hb
    · simp
    · rw [smul_smul, hκ _ _ (mul_ne_zero ha hb), hκ _ _ hb]
  obtain ⟨z₁, hz₁⟩ := (dense_eval_ne_zero hP).nonempty
  have key : ∀ z, MvPolynomial.eval z P ≠ 0 → H (κ z) = H (κ z₁) := fun z hz => by
    refine eq_of_isPluriharmonicAt (n := 4) (by norm_num) hsmul
      (fun z hz => hH z (hPi z hz).1 (hPi z hz).2)
      (finite_centralClasses.image fun m => F.toFun (p m)) (fun z hz0 _ hzS => ?_) hz hz₁
    by_cases hi : κ z ∈ irreducibleModuli 2 2 0
    · exact ⟨H (κ z) + 1, ((hH z hz0 hi).1.continuousAt.eventually
        (gt_mem_nhds (lt_add_one _))).mono fun w hw _ => hw.le⟩
    obtain ⟨ρ, hρ⟩ := Quotient.mk''_surjective (κ z)
    have hρc : Tip.IsCommuting (Tip.quad ρ) := by
      rwa [← hρ, Tip.mk_mem_irreducibleModuli, not_not] at hi
    by_cases him : Tip.imaginaryParts (Tip.quad ρ) = 0
    · obtain ⟨a, ha⟩ := exists_smul_of_classMap_eq F hκ (F.ne_zero (p (κ z))) hz0 (hp' (κ z))
      exact absurd ha (hzS a _ ⟨κ z, ⟨ρ, hρ, him⟩, rfl⟩)
    · obtain ⟨M, hM⟩ := hbd (κ z) ⟨ρ, hρ, hρc, him⟩
      exact ⟨M, ((hc.continuousAt (isOpen_compl_singleton.mem_nhds hz0)).eventually hM).mono
        fun w hw hwP => hw (hPi w hwP).2⟩
  refine ⟨H (κ z₁), fun m hm => by_contra fun hne => ?_⟩
  rw [← hp' m] at hm hne
  obtain ⟨w, hw, hwP⟩ := mem_closure_iff_nhds.1 (dense_eval_ne_zero hP (F.toFun (p m))) _
    ((hH _ (F.ne_zero (p m)) hm).1.continuousAt.eventually_ne hne)
  exact hw (key w hwP)

/-- **An integrable pluriharmonic function on the irreducible locus** for `(2, 2, 0)` is
constant. -/
theorem exists_forall_eq_of_levi_eq_zero (Q : QuantumModuli 2 2 0)
    {h : SurfaceGroupExtension 2 →* SL(2, ℝ)} (hh : IsTeichmullerPoint h) :
    letI := Q.charted
    letI := Q.isManifold
    ∀ {H : irreducibleModuli 2 2 0 → ℝ}, ContMDiff (𝓡 (moduliDim 2 2)) 𝓘(ℝ) ∞ H →
      (∀ m : irreducibleModuli 2 2 0, ∃ (r : ℕ)
        (c : OpenPartialHomeomorph (irreducibleModuli 2 2 0) (Fin r → ℂ)), m ∈ c.source ∧
        IsHolomorphicChart (𝓡 (moduliDim 2 2)) (Q.complexStructure h hh) c ∧
          levi (fun y => H (c.symm y)) (c m) = 0) →
      IsAbelianIntegrable (fun m => min (Function.extend Subtype.val H 0 m) 0) →
      ∃ a, ∀ m, H m = a := by
  intro H hH hlevi hint
  have := nonempty_irrTotal Q
  obtain ⟨F, hF⟩ := exists_projectiveFrame_log Q hh
  obtain ⟨κ, hc, hκ⟩ := exists_classMap F
  set G := Function.extend Subtype.val H 0
  have hGH : ∀ m : irreducibleModuli 2 2 0, G m = H m := Subtype.val_injective.extend_apply H 0
  have hG : ∀ z, z ≠ 0 → κ z ∈ irreducibleModuli 2 2 0 →
      IsPluriharmonicAt (fun z => G (κ z)) z :=
    fun z hz hi => isPluriharmonicAt_classMap F hκ hH hlevi hz hi
  have h1 := forall_isBoundedNear_or (κ := κ) (H := G) isPreconnected_abelianClasses ?_ ?_
  · rcases h1 with h1 | h1
    · obtain ⟨a, ha⟩ := exists_forall_eq_of_isBoundedNear F hc hκ hG h1
      exact ⟨a, fun m => (hGH m).symm.trans (ha m m.2)⟩
    · obtain ⟨a, ha⟩ := exists_forall_eq_of_isBoundedNear F hc hκ
        (fun z hz hi => (hG z hz hi).neg) h1
      exact ⟨-a, fun m => by rw [← ha m m.2, hGH, neg_neg]⟩
  · rintro m ⟨ρ, rfl, hρ, -⟩
    rwa [Tip.mk_mem_irreducibleModuli, not_not]
  · rintro m ⟨ρ, rfl, hρ, him⟩
    obtain ⟨p, hp⟩ := Q.isQuotientMap_proj.surjective (Quotient.mk'' ρ)
    have hz : κ (F.toFun p) = Quotient.mk'' ρ := by
      rw [← one_smul ℂ (F.toFun p), hκ _ _ one_ne_zero, hp]
    refine ⟨F.toFun p, hz, ?_, hF hκ hc hG hint (F.ne_zero p) hz hρ him⟩
    filter_upwards [isOpen_compl_singleton.mem_nhds (F.ne_zero p)] with z hz0
    exact map_nhds_classMap F hκ hc hz0

end FurtherNotions.HitchinFormula
