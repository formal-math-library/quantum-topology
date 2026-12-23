/-
Pairings of holomorphic forms with equivariant maps of the half-plane, in families.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Charts.HodgeFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.AffineFamily
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Integral

/-!
# Pairings of holomorphic forms with equivariant maps

A cocompact group of Moebius transformations acts on a flat bundle.  A holomorphic one-form with
values in the dual bundle is paired with a map that is equivariant for an affine action on the
bundle: the pairing depends on the cocycle alone, and smoothly on parameters.

## Main definition

* `FurtherTheory.Faithful.IsFlatDualForm`: holomorphic one-forms with values in the dual bundle.

## Main results

* `FurtherTheory.Faithful.IsFlatDualForm.integral_eq`: the pairing depends on the cocycle alone.
* `FurtherTheory.Faithful.exists_contDiffOn_dualPairing`: it is smooth in families.
-/

open Complex MeasureTheory Set Filter Topology Function
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge
open scoped ComplexConjugate ContDiff MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]

/-- The one-form `b dz` on the half-plane with values in the dual of `V` is holomorphic and
invariant under the group, which acts on `V` by the unitary representation `R`. -/
structure IsFlatDualForm (ι : Γ →* SL(2, ℝ)) (R : Γ →* (V ≃ₗᵢ[ℂ] V)) (b : ℂ → V →L[ℂ] ℂ) :
    Prop where
  differentiableOn : DifferentiableOn ℂ b upperHalfPlaneSet
  apply_moebius : ∀ γ, ∀ z ∈ upperHalfPlaneSet, ∀ v,
    deriv (moebius (ι γ)) z * b (moebius (ι γ) z) (R γ v) = b z v

/-- The derivative `∂̄` of the value of a holomorphic family of linear forms. -/
theorem dzbar_dual_apply {b : ℂ → V →L[ℂ] ℂ} {p : ℂ → V} {z : ℂ} (hb : DifferentiableAt ℂ b z)
    (hp : DifferentiableAt ℝ p z) : dzbar (fun w => b w (p w)) z = b z (dzbar p z) := by
  have h := ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := ℂ)).hasFDerivAt
    (b z, p z)).restrictScalars ℝ |>.comp z
      ((hb.hasFDerivAt.restrictScalars ℝ).prodMk hp.hasFDerivAt)
  refine (dz_eq_of_hasFDerivAt (a := deriv b z (p z) + b z (dz p z)) h fun v => ?_).2
  simp [fderiv_apply_eq_dz]
  ring

/-- The values of a smooth family of complex linear forms at a smooth function are smooth. -/
theorem contDiffOn_dual_apply {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {s : Set X}
    {k : WithTop ℕ∞} {b : X → V →L[ℂ] ℂ} {p : X → V} (hb : ContDiffOn ℝ k b s)
    (hp : ContDiffOn ℝ k p s) : ContDiffOn ℝ k (fun x => b x (p x)) s :=
  ((isBoundedBilinearMap_apply (𝕜 := ℂ) (E := V) (F := ℂ)).contDiff.restrict_scalars
    ℝ).comp_contDiffOn (hb.prodMk hp)

section Pairing

variable {ι : Γ →* SL(2, ℝ)} {R : Γ →* (V ≃ₗᵢ[ℂ] V)} {b : ℂ → V →L[ℂ] ℂ} {c : Γ → V} {p p' : ℂ → V}
  {χ χ' : ℂ → ℝ}

/-- **The pairing depends on the cocycle alone.** -/
theorem IsFlatDualForm.integral_eq (hb : IsFlatDualForm ι R b) (h : IsProperCocompact ι)
    (hχ : IsCutoff ι χ) (hχ' : IsCutoff ι χ') (hp : IsAffineEquivariant ι R c p)
    (hps : ContDiffOn ℝ ∞ p upperHalfPlaneSet) (hp' : IsAffineEquivariant ι R c p')
    (hps' : ContDiffOn ℝ ∞ p' upperHalfPlaneSet) :
    ∫ z, χ z • b z (dzbar p z) = ∫ z, χ' z • b z (dzbar p' z) := by
  have hU := isOpen_upperHalfPlaneSet
  have hbd : ∀ z ∈ upperHalfPlaneSet, DifferentiableAt ℂ b z := fun z hz =>
    hb.differentiableOn.differentiableAt (hU.mem_nhds hz)
  have hc : ∀ {f : ℂ → V}, ContDiffOn ℝ ∞ f upperHalfPlaneSet →
      ContinuousOn (fun z => b z (dzbar f z)) upperHalfPlaneSet := fun hf =>
    hb.differentiableOn.continuousOn.clm_apply (continuousOn_dz hU (hf.of_le (by norm_num))).2
  have h1 : ∫ z, χ z • b z (dzbar p z) = ∫ z, χ' z • b z (dzbar p z) := by
    refine integral_cutoff_congr h hχ hχ' (hc hps) fun γ z hz => ?_
    rw [← hb.apply_moebius γ z hz, ← (hp.dz_moebius (hps.of_le (by norm_num)) γ hz).2, map_smul,
      Complex.real_smul, ← normSq_eq_norm_sq, normSq_eq_conj_mul_self, smul_eq_mul]
    ring
  refine h1.trans (sub_eq_zero.1 ?_)
  rw [← integral_sub (integrable_cutoff hχ' (hc hps)) (integrable_cutoff hχ' (hc hps'))]
  have hbs : ContDiffOn ℝ 1 b upperHalfPlaneSet :=
    (hb.differentiableOn.contDiffOn hU).restrict_scalars ℝ
  have hs : ContDiffOn ℝ 1 (fun z => p z - p' z) upperHalfPlaneSet :=
    (hps.sub hps').of_le (by norm_num)
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun z => ?_))
    (hχ'.integral_dzbar_eq_zero h (a := fun z => b z (p z - p' z))
      (contDiffOn_dual_apply hbs hs) fun γ z hz => ?_)
  · by_cases hz : z ∈ upperHalfPlaneSet
    · have h2 := (hps.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
      have h3 := (hps'.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hz)
      beta_reduce
      rw [dzbar_dual_apply (hbd z hz) (h2.fun_sub h3), ← smul_sub, ← map_sub]
      simp only [dzbar, fderiv_fun_sub h2 h3, _root_.sub_apply]
      congr 2
      module
    · simp [image_eq_zero_of_notMem_tsupport fun hm => hz (hχ'.tsupport_subset hm)]
  · rw [hp γ z hz, hp' γ z hz, add_sub_add_left_eq_sub, ← map_sub, mul_comm]
    exact hb.apply_moebius γ z hz _

end Pairing

/-- **The pairing is smooth in families.** -/
theorem exists_contDiffOn_dualPairing {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {U : Set P} {ι : P → Γ →* SL(2, ℝ)} {R : P → Γ →* (V ≃ₗᵢ[ℂ] V)}
    {c : P → Γ → V} {b : P → ℂ → V →L[ℂ] ℂ} (hU : IsOpen U) (h : ∀ q ∈ U, IsProperCocompact (ι q))
    (hι : ∀ q ∈ U, ∀ γ i j, ContDiffAt ℝ ∞ (fun q => (ι q γ).1 i j) q)
    (hc : ∀ q ∈ U, ∀ γ, ContDiffAt ℝ ∞ (fun q => c q γ) q)
    (hcc : ∀ q ∈ U, ∀ γ δ, c q (γ * δ) = c q γ + R q γ (c q δ))
    (hb : ContDiffOn ℝ ∞ (uncurry b) (U ×ˢ upperHalfPlaneSet))
    (hb' : ∀ q ∈ U, IsFlatDualForm (ι q) (R q) (b q)) :
    ∃ f : P → ℂ, ContDiffOn ℝ ∞ f U ∧ ∀ q ∈ U, ∀ χ p, IsCutoff (ι q) χ →
      IsAffineEquivariant (ι q) (R q) (c q) p → ContDiffOn ℝ ∞ p upperHalfPlaneSet →
        ∫ z, χ z • b q z (dzbar p z) = f q := by
  have hH := isOpen_upperHalfPlaneSet
  have hex : ∀ q ∈ U, ∃ (U' : Set P) (K : Set ℂ) (χ : P → ℂ → ℝ) (Φ : P → ℂ → V), IsOpen U' ∧
      q ∈ U' ∧ U' ⊆ U ∧ IsCompact K ∧ K ⊆ upperHalfPlaneSet ∧
      ContDiffOn ℝ ∞ (uncurry χ) (U' ×ˢ univ) ∧
      ContDiffOn ℝ ∞ (uncurry Φ) (U' ×ˢ upperHalfPlaneSet) ∧
      ∀ q ∈ U', IsCutoff (ι q) (χ q) ∧ tsupport (χ q) ⊆ K ∧
        IsAffineEquivariant (ι q) (R q) (c q) (Φ q) := fun q hq => by
    obtain ⟨U₁, K, χ, hU₁, hq₁, hU₁U, hK, hKH, hχ, hχ'⟩ := exists_cutoffFamily hU h hι hq
    obtain ⟨U₂, Φ, hU₂, hq₂, hU₂U, hΦ, hΦ'⟩ := exists_affineFamily hU h hι hc hcc hq
    exact ⟨U₁ ∩ U₂, K, χ, Φ, hU₁.inter hU₂, ⟨hq₁, hq₂⟩, inter_subset_left.trans hU₁U, hK, hKH,
      hχ.mono (prod_mono inter_subset_left le_rfl), hΦ.mono (prod_mono inter_subset_right le_rfl),
      fun q hq => ⟨(hχ' q hq.1).1, (hχ' q hq.1).2, hΦ' q hq.2⟩⟩
  choose! U' K χ Φ hU' hqU' hU'U hK hKH hχ hΦ hχΦ using hex
  have hΦs : ∀ q₀ ∈ U, ∀ q ∈ U' q₀, ContDiffOn ℝ ∞ (Φ q₀ q) upperHalfPlaneSet := fun q₀ hq₀ q hq =>
    (hΦ q₀ hq₀).comp (f := fun z => (q, z)) (by fun_prop) fun z hz => ⟨hq, hz⟩
  refine ⟨fun q => ∫ z, χ q q z • b q z (dzbar (Φ q q) z), fun q₀ hq₀ => ?_,
    fun q hq χ' p hχ' hp hps => (hb' q hq).integral_eq (h q hq) hχ' (hχΦ q hq q (hqU' q hq)).1
      hp hps (hχΦ q hq q (hqU' q hq)).2.2 (hΦs q hq q (hqU' q hq))⟩
  have hs : ContDiffOn ℝ ∞ (fun x : P × ℂ => χ q₀ x.1 x.2 • b x.1 x.2 (dzbar (Φ q₀ x.1) x.2))
      (U' q₀ ×ˢ upperHalfPlaneSet) :=
    ContDiffOn.smul (f := fun x : P × ℂ => χ q₀ x.1 x.2)
      ((hχ q₀ hq₀).mono (prod_mono le_rfl (subset_univ _)))
      (contDiffOn_dual_apply (b := fun x : P × ℂ => b x.1 x.2)
        (hb.mono (prod_mono (hU'U q₀ hq₀) le_rfl)) (contDiffOn_dz_param (hU' q₀ hq₀) (hΦ q₀ hq₀)).2)
  have h1 := ParametricSetIntegral.contDiffOn_setIntegral (μ := volume) (hU' q₀ hq₀)
    hH.uniqueDiffOn (hK q₀ hq₀) (hKH q₀ hq₀) (w := fun _ => 1) continuousOn_const hs
  refine ((h1.contDiffAt ((hU' q₀ hq₀).mem_nhds (hqU' q₀ hq₀))).congr_of_eventuallyEq
    ?_).contDiffWithinAt
  filter_upwards [(hU' q₀ hq₀).mem_nhds (hqU' q₀ hq₀)] with q hq
  have hqU := hU'U q₀ hq₀ hq
  rw [(hb' q hqU).integral_eq (h q hqU) (hχΦ q hqU q (hqU' q hqU)).1 (hχΦ q₀ hq₀ q hq).1
    (hχΦ q hqU q (hqU' q hqU)).2.2 (hΦs q hqU q (hqU' q hqU)) (hχΦ q₀ hq₀ q hq).2.2
    (hΦs q₀ hq₀ q hq)]
  simp only [one_smul]
  refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz => ?_).symm
  rw [image_eq_zero_of_notMem_tsupport fun hn => hz ((hχΦ q₀ hq₀ q hq).2.1 hn), zero_smul]

end FurtherTheory.Faithful
