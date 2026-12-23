/-
The deformations glued from given ones.
-/
import Canon.Lemmas.Kleinian.Gluing.Translates
import Canon.Lemmas.MeasurableRiemannMapping.Locality.Basic
import Mathlib.Data.Fintype.Order

/-!
# Glued deformations

Deformations `z` are glued from deformations `x` when on each disc the coefficient of `z` is that
of the deformation of the partner seen through the gluing map, so that this map is conformal
from the image of the disc to the exterior of the image of its partner.  Glued deformations
exist: spread these coefficients over the translates.

## Main definitions

* `Kleinian.Gluing.Setup.IsGlued x z`: `z` is glued from `x`.

## Main results

* `Kleinian.Teichmueller.Transported.map_eq`: a deformation has one transport.
* `Kleinian.Gluing.Setup.exists_glued_coefficient`: the coefficient on a disc.
* `Kleinian.Gluing.Setup.exists_isGlued`: glued deformations exist.
-/

noncomputable section

open Complex Filter Function Hyperbolic MeasureTheory Set Topology
open scoped MatrixGroups OnePoint ComplexConjugate
open StableMappingClass.Moduli MeasurableRiemann Kleinian.Deformation Kleinian.Teichmueller
  Kleinian.Skinning

namespace Kleinian.Teichmueller

variable {A B : Frame} {m : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ} {x : Deformation A}
  {y y' : Deformation B}

/-- **A deformation has one transport.** -/
theorem Transported.map_eq (h : Transported m x y) (h' : Transported m x y') : y.map = y'.map := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  have key : ∀ v, y.map.onePointCongr v = v → y'.map.onePointCongr v = v →
      sphereMoebius c⁻¹ v = sphereMoebius c'⁻¹ v := by
    intro v h1 h2
    obtain ⟨u, rfl⟩ := (sphereMoebius m).surjective v
    rw [map_inv, map_inv]
    conv_lhs => rw [← h1, hc, Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
    conv_rhs => rw [← h2, hc', Equiv.Perm.coe_inv, Equiv.symm_apply_apply]
  obtain rfl : c = c' := inv_injective <| eq_of_three
    (key _ (by rw [onePointCongr_coe, y.map_zero]) (by rw [onePointCongr_coe, y'.map_zero]))
    (key _ (by rw [onePointCongr_coe, y.map_one]) (by rw [onePointCongr_coe, y'.map_one]))
    (key _ rfl rfl)
  refine Homeomorph.ext fun z => OnePoint.coe_injective ?_
  obtain ⟨u, hu⟩ := (sphereMoebius m).surjective (z : OnePoint ℂ)
  rw [← onePointCongr_coe, ← onePointCongr_coe, ← hu, hc, hc']

end Kleinian.Teichmueller

namespace Kleinian.Gluing.Setup

variable {I J : Type*} {S : Setup I J}

/-- `z` is glued from `x`: on each disc, seen in its normalisation, the gluing map between the
deformations is holomorphic. -/
def IsGlued (S : Setup I J) (x z : ∀ i, Deformation (S.frame i)) : Prop :=
  ∀ (j : J) (xj : Deformation (S.side (S.τ j))) (zj : Deformation (S.side j)),
    Transported (S.chart (S.τ j)) (x (S.piece (S.τ j))) xj →
    Transported (S.chart j) (z (S.piece j)) zj →
      DifferentiableOn ℂ (fun w => xj.map (S.glue j (zj.map.symm w))) (zj.map '' S.disc j)

variable [Countable J]

/-- **The coefficient on a disc.**  Seen in the normalisation of a disc, a deformation with the
spread coefficient has the given coefficient there. -/
theorem exists_glued_coefficient (hS : S.IsValid) {κ : J → ℂ → ℂ} {k : ℝ} (h₀ : 0 ≤ k) (h₁ : k < 1)
    (hm : ∀ j, AEStronglyMeasurable (κ j) volume) (hb : ∀ j, ∀ᵐ z, ‖κ j z‖ ≤ k)
    (hinv : ∀ j, ∀ a ∈ (S.glued j).group, κ j =ᵐ[volume] beltramiPullback a.out (κ j))
    {j : J} {z : Deformation (S.frame (S.piece j))} {p : ℂ → ℂ}
    (hp : HasWeakWirtinger z.map p fun w => S.spreadCoefficient κ (S.piece j) w * p w)
    {zj : Deformation (S.side j)} (hzj : Transported (S.chart j) z zj) :
    ∃ ν r : ℂ → ℂ, AEStronglyMeasurable ν volume ∧ (∀ᵐ w, ‖ν w‖ ≤ k) ∧
      (∀ᵐ w, w ∈ S.disc j → ν w = κ j w) ∧
      HasWeakWirtinger zj.map r fun w => ν w * r w := by
  have hμ := aestronglyMeasurable_spreadCoefficient hS hm hinv (S.piece j)
  have hμb := ae_norm_spreadCoefficient_le hS h₀ hb (S.piece j)
  obtain ⟨c, hc⟩ := hzj
  set g := (S.chart j).out
  obtain ⟨r, hr⟩ := exists_hasWeakWirtinger_of_moebius (F' := zj.map) (c := c) (g := g) h₀ h₁ hμ hμb
    z.map_zero z.map_one hp zj.map_zero zj.map_one
    fun u => by rw [← sphereMoebius_eq_out]; exact hc u
  refine ⟨_, r, aestronglyMeasurable_beltramiPullback g⁻¹ hμ,
    (ae_comp_moebiusMap g⁻¹ hμb).mono fun w hw => norm_beltramiPullback_le w h₀ hw, ?_, hr⟩
  filter_upwards [ae_comp_moebiusMap g⁻¹
    (spreadCoefficient_ae_eq hS hinv (j := j) rfl (one_mem _)), ae_denom_ne_zero g⁻¹]
    with w hw hden hwd
  have hmem : ((moebiusMap g⁻¹ w : ℂ) : OnePoint ℂ) ∈ S.translate j 1 := by
    rw [← moebiusAtInfinity_coe_of_ne hden, translate, mem_preimage, mul_one, sphereMoebius_eq_out,
      show moebiusAtInfinity g (moebiusAtInfinity g⁻¹ (w : OnePoint ℂ)) = w by
        simpa using moebiusAtInfinity_inv_apply g⁻¹ (w : OnePoint ℂ)]
    exact mem_image_of_mem _ hwd
  have hone : moebiusMap (1 : SL(2, ℂ)) w = w ∧ moebiusDeriv (1 : SL(2, ℂ)) w = 1 := by
    simp [moebiusMap, moebiusDeriv]
  rw [beltramiPullback, hw hmem, ← beltramiPullback, mul_one,
    beltramiPullback_beltramiPullback hden, mul_inv_cancel, beltramiPullback, hone.1, hone.2]
  simp

omit [Countable J] in
/-- Coefficients of deformations of the stabilisers, with one bound. -/
theorem exists_glued_coefficients [Finite J]
    (y : ∀ j, Deformation (S.glued j)) :
    ∃ (k : ℝ) (κ p : J → ℂ → ℂ), 0 ≤ k ∧ k < 1 ∧ (∀ j, AEStronglyMeasurable (κ j) volume) ∧
      (∀ j, ∀ᵐ z, ‖κ j z‖ ≤ k) ∧
      (∀ j, ∀ a ∈ (S.glued j).group, κ j =ᵐ[volume] beltramiPullback a.out (κ j)) ∧
      ∀ j, HasWeakWirtinger (y j).map (p j) fun z => κ j z * p j z := by
  choose d hd hy using fun j => (y j).exists_bound
  obtain ⟨M, hM⟩ := Finite.exists_le d
  have h₀ : 0 ≤ Real.tanh (max M 0) := tanh_nonneg (le_max_right _ _)
  have hle : ∀ j, d j ≤ max M 0 := fun j => (hM j).trans (le_max_left _ _)
  choose κ p hκ hb hp using fun j => ((hy j).mono (tanh_mono (hle j))).exists_coefficient
  refine ⟨_, κ, p, h₀, Real.tanh_lt_one _, hκ, hb, fun j a ha => ?_, hp⟩
  obtain ⟨b, hc⟩ := (y j).exists_conjugates a ha
  refine Conjugates.coefficient_invariant (b := b) h₀ (Real.tanh_lt_one _) (hκ j) (hb j)
    (y j).map_zero (y j).map_one (hp j) ?_
  rwa [show ((Quotient.out a : SL(2, ℂ)) : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℂ) = a from
    QuotientGroup.out_eq' a]

/-- **Glued deformations exist.** -/
theorem exists_isGlued [Finite J] (hS : S.IsValid) (x : ∀ i, Deformation (S.frame i)) :
    ∃ z, S.IsGlued x z := by
  choose X hX using fun j => exists_transported (hS.carries j) (x (S.piece j))
  obtain ⟨k, κ, p, h₀, h₁, hκ, hb, hinv, hp⟩ :=
    exists_glued_coefficients fun j => (X (S.τ j)).precomp (hS.pulls j)
  choose z q hq using exists_spread hS h₀ h₁ hκ hb hinv
  refine ⟨z, fun j xj zj hxj hzj => ?_⟩
  obtain ⟨ν, r, hνm, hνb, heq, hr⟩ := exists_glued_coefficient hS h₀ h₁ hκ hb hinv (hq _) hzj
  rw [(hxj.map_eq (hX (S.τ j)) : xj.map = _)]
  exact differentiableOn_symm_trans h₀ h₁ hνm hνb (hκ j) (hb j) zj.map_zero zj.map_one hr
    ((X (S.τ j)).precomp (hS.pulls j)).map_zero ((X (S.τ j)).precomp (hS.pulls j)).map_one (hp j)
    (hS.isOpen j) heq

end Kleinian.Gluing.Setup
