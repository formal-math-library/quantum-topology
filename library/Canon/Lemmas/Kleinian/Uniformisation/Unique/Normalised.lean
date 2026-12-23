/-
The normalised map of the plane of a pair of equivariant maps of the half-planes.
-/
import Canon.Lemmas.Kleinian.Uniformisation.Dilatation
import Canon.Lemmas.Kleinian.Uniformisation.Unique.Gluing
import Canon.Lemmas.Kleinian.Uniformisation.Unique.SphereMaps

/-!
# The normalised map of a simultaneous uniformisation

Two equivariant maps of the half-planes, of given dilatation, that glue to a homeomorphism of the
sphere give, after a Möbius transformation, a homeomorphism of the plane fixing `0` and `1` with
that dilatation off the line, conjugating the real action to the conjugated representation.  Hence
when such a map is unique, two representations so obtained are conjugate.

## Main results

* `Kleinian.Uniformisation.IsDilatationOn.moebius_comp`: composing with a Möbius transformation.
* `Kleinian.Uniformisation.exists_normalised_of_homeomorph`: the normalised map.
* `Kleinian.Uniformisation.exists_conj_of_normalised`: conjugacy from uniqueness.
-/

open OnePoint Set Filter Topology Hyperbolic Complex StableMappingClass.Moduli
open scoped MatrixGroups

noncomputable section

namespace Kleinian.Uniformisation

/-- Composing with a Möbius transformation without pole on the image keeps the dilatation. -/
theorem IsDilatationOn.moebius_comp {μ u : ℂ → ℂ} {U : Set ℂ} (hu : IsDilatationOn μ u U)
    (hU : IsOpen U) (g : SL(2, ℂ)) (hne : ∀ z ∈ U, g 1 0 * u z + g 1 1 ≠ 0) :
    IsDilatationOn μ (fun z => (g 0 0 * u z + g 0 1) / (g 1 0 * u z + g 1 1)) U := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by
    rw [← Matrix.det_fin_two]; exact g.2
  set m : ℂ → ℂ := fun w => (g 0 0 * w + g 0 1) / (g 1 0 * w + g 1 1)
  have hm : ∀ w, g 1 0 * w + g 1 1 ≠ 0 →
      HasDerivAt m (1 / (g 1 0 * w + g 1 1) ^ 2) w := fun w hw => by
    have h := (((hasDerivAt_id w).const_mul (g 0 0)).add_const (g 0 1)).div
      (((hasDerivAt_id w).const_mul (g 1 0)).add_const (g 1 1)) hw
    refine h.congr_deriv ?_
    simp only [id, mul_one]
    congr 1
    linear_combination hdet
  exact hu.comp_left hU (V := {w | g 1 0 * w + g 1 1 ≠ 0}) (isOpen_ne.preimage (by fun_prop))
    (fun w hw => (hm w hw).differentiableAt.differentiableWithinAt)
    (fun w hw => by
      rw [(hm w hw).deriv]; exact div_ne_zero one_ne_zero (pow_ne_zero _ hw)) hne

/-- Three points of the sphere go to `0`, `1`, `∞` by a Möbius transformation. -/
theorem exists_moebiusAtInfinity_normalise {p q r : OnePoint ℂ} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) :
    ∃ N : SL(2, ℂ), moebiusAtInfinity N p = ((0 : ℂ) : OnePoint ℂ) ∧
      moebiusAtInfinity N q = ((1 : ℂ) : OnePoint ℂ) ∧ moebiusAtInfinity N r = ∞ := by
  obtain ⟨g, hgtop, hg0⟩ := exists_moebiusAtInfinity_eq hpr.symm
  have hinj := (moebiusHomeomorph g⁻¹).injective
  have hp : moebiusAtInfinity g⁻¹ p = ((0 : ℂ) : OnePoint ℂ) := by
    rw [← hg0, moebiusAtInfinity_inv_apply]
  have hr : moebiusAtInfinity g⁻¹ r = ∞ := by rw [← hgtop, moebiusAtInfinity_inv_apply]
  obtain ⟨c, hc⟩ : ∃ c : ℂ, moebiusAtInfinity g⁻¹ q = c :=
    Option.ne_none_iff_exists'.1 fun h => hqr (hinj (h.trans hr.symm))
  have hc0 : c ≠ 0 := fun h => hpq (hinj (hp.trans (h ▸ hc).symm))
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self c
  have hs0 : s ≠ 0 := fun h => hc0 (by simp [hs, h])
  let D : SL(2, ℂ) := ⟨!![s⁻¹, 0; 0, s], by simp [Matrix.det_fin_two_of, hs0]⟩
  refine ⟨D * g⁻¹, ?_, ?_, ?_⟩
  · rw [moebiusAtInfinity_mul, hp, moebiusAtInfinity_coe_div (by simpa [D] using hs0)]
    simp [D]
  · rw [moebiusAtInfinity_mul, hc, moebiusAtInfinity_coe_div (by simpa [D] using hs0)]
    simp [D, hs]
    field_simp
  · rw [moebiusAtInfinity_mul, hr, moebiusAtInfinity_infty]
    simp [D]

/-- A homeomorphism of the sphere fixing `∞` comes from one of the plane. -/
theorem exists_homeomorph_onePointCongr_eq (H : OnePoint ℂ ≃ₜ OnePoint ℂ) (hH : H ∞ = ∞) :
    ∃ h : ℂ ≃ₜ ℂ, ∀ z : ℂ, H z = (h z : ℂ) := by
  have hne : ∀ z : ℂ, H z ≠ ∞ := fun z e =>
    OnePoint.coe_ne_infty z (H.injective (e.trans hH.symm))
  have hne' : ∀ z : ℂ, H.symm z ≠ ∞ := fun z e =>
    OnePoint.coe_ne_infty z (by rw [← H.apply_symm_apply z, e, hH])
  choose f hf using fun z => Option.ne_none_iff_exists'.1 (hne z)
  choose f' hf' using fun z => Option.ne_none_iff_exists'.1 (hne' z)
  refine ⟨⟨⟨f, f', fun z => ?_, fun z => ?_⟩, ?_, ?_⟩, hf⟩
  · apply OnePoint.coe_injective
    exact ((hf' (f z)).symm.trans (congrArg H.symm (hf z).symm)).trans (H.symm_apply_apply _)
  · apply OnePoint.coe_injective
    exact ((hf (f' z)).symm.trans (congrArg H (hf' z).symm)).trans (H.apply_symm_apply _)
  · rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (H.continuous.comp OnePoint.continuous_coe).congr hf
  · rw [OnePoint.isOpenEmbedding_coe.isInducing.continuous_iff]
    exact (H.symm.continuous.comp OnePoint.continuous_coe).congr hf'

/-- **The normalised map.**  A homeomorphism of the sphere that has the dilatation `μ` off the
line and intertwines the actions on the two halves becomes, after a Möbius transformation, a
homeomorphism of the plane fixing `0` and `1` with the same dilatation. -/
theorem exists_normalised_of_homeomorph {G : Type*} {α ρ : G → SL(2, ℂ)} {μ u : ℂ → ℂ}
    (F : OnePoint ℂ ≃ₜ OnePoint ℂ) (hu : IsDilatationOn μ u offLine)
    (huF : ∀ z ∈ offLine, F z = (u z : ℂ))
    (hequiv : ∀ γ, ∀ p ∈ upperSphere ∪ lowerSphere,
      F (moebiusAtInfinity (α γ) p) = moebiusAtInfinity (ρ γ) (F p)) :
    ∃ (h : ℂ ≃ₜ ℂ) (N : SL(2, ℂ)), h 0 = 0 ∧ h 1 = 1 ∧ IsDilatationOn μ h offLine ∧
      ∀ γ p, h.onePointCongr (moebiusAtInfinity (α γ) p) =
        moebiusAtInfinity (N * ρ γ * N⁻¹) (h.onePointCongr p) := by
  obtain ⟨N, h0, h1, hinf⟩ := exists_moebiusAtInfinity_normalise
    (F.injective.ne (show ((0 : ℂ) : OnePoint ℂ) ≠ ((1 : ℂ) : OnePoint ℂ) by simp))
    (F.injective.ne (OnePoint.coe_ne_infty (0 : ℂ)))
    (F.injective.ne (OnePoint.coe_ne_infty (1 : ℂ)))
  set H := F.trans (moebiusHomeomorph N)
  obtain ⟨h, hh⟩ := exists_homeomorph_onePointCongr_eq H hinf
  have hH : ∀ p, h.onePointCongr p = moebiusAtInfinity N (F p) := fun p => by
    induction p using OnePoint.rec with
    | infty => exact hinf.symm
    | coe z => exact (hh z).symm
  have hpole : ∀ z ∈ offLine, N 1 0 * u z + N 1 1 ≠ 0 := fun z hz e => by
    refine OnePoint.coe_ne_infty (h z) ((hh z).symm.trans ?_)
    change moebiusAtInfinity N (F z) = ∞
    rw [huF z hz, moebiusAtInfinity_coe_pole e]
  have he : EqOn (fun z => (N 0 0 * u z + N 0 1) / (N 1 0 * u z + N 1 1)) h offLine :=
    fun z hz => OnePoint.coe_injective (X := ℂ) (by
      rw [← moebiusAtInfinity_coe_div (hpole z hz), ← huF z hz]; exact hh z)
  refine ⟨h, N, OnePoint.coe_injective ((hh 0).symm.trans h0),
    OnePoint.coe_injective ((hh 1).symm.trans h1),
    (hu.moebius_comp isOpen_offLine N hpole).congr_fun isOpen_offLine he.symm, fun γ p => ?_⟩
  refine congrFun (Continuous.ext_on dense_upperSphere_union_lowerSphere
    (h.onePointCongr.continuous.comp (continuous_moebiusAtInfinity (α γ)))
    ((continuous_moebiusAtInfinity (N * ρ γ * N⁻¹)).comp h.onePointCongr.continuous)
    fun q hq => ?_) p
  simp only [Function.comp_apply]
  rw [hH, hH, hequiv γ q hq, moebiusAtInfinity_mul, moebiusAtInfinity_mul,
    moebiusAtInfinity_inv_apply]

/-- **Conjugacy from uniqueness**: representations intertwined with the same action by the same
normalised map are conjugate. -/
theorem exists_conj_of_normalised {G : Type*} {α ρ₁ ρ₂ : G → SL(2, ℂ)} {h₁ h₂ : ℂ ≃ₜ ℂ}
    {N₁ N₂ : SL(2, ℂ)} (heq : h₁ = h₂)
    (e₁ : ∀ γ p, h₁.onePointCongr (moebiusAtInfinity (α γ) p) =
      moebiusAtInfinity (N₁ * ρ₁ γ * N₁⁻¹) (h₁.onePointCongr p))
    (e₂ : ∀ γ p, h₂.onePointCongr (moebiusAtInfinity (α γ) p) =
      moebiusAtInfinity (N₂ * ρ₂ γ * N₂⁻¹) (h₂.onePointCongr p)) :
    ∃ M : PSL(2, ℂ), ∀ γ, (ρ₂ γ : PSL(2, ℂ)) = M * (ρ₁ γ : PSL(2, ℂ)) * M⁻¹ := by
  subst heq
  refine ⟨((N₂⁻¹ * N₁ : SL(2, ℂ)) : PSL(2, ℂ)), fun γ => ?_⟩
  have key : ((N₁ * ρ₁ γ * N₁⁻¹ : SL(2, ℂ)) : PSL(2, ℂ)) = (N₂ * ρ₂ γ * N₂⁻¹ : SL(2, ℂ)) :=
    mk_eq_mk_of_moebiusAtInfinity_eq fun p => by
      obtain ⟨q, rfl⟩ := h₁.onePointCongr.surjective p
      rw [← e₁, ← e₂]
  simp only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] at key ⊢
  rw [mul_inv_rev, inv_inv]
  calc (ρ₂ γ : PSL(2, ℂ))
      = (N₂ : PSL(2, ℂ))⁻¹ * ((N₂ : PSL(2, ℂ)) * ρ₂ γ * (N₂ : PSL(2, ℂ))⁻¹) * N₂ := by group
    _ = _ := by rw [← key]; group

end Kleinian.Uniformisation
