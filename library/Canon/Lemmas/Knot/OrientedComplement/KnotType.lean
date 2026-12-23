/-
Smooth knots of ℝ³ with ambient isotopic images in the 3-sphere are isotopic up to direction.
-/
import Canon.Knot.Basic
import Canon.Knot.Sphere
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.Reparam
import Canon.Lemmas.Knot.OrientedComplement.Isotopy
import Canon.Lemmas.Port.Knot.Genus.Isotopic
import Canon.Lemmas.Port.Knot.LinkIsotopy

/-!
# Knot types from images in the sphere

A knot of period `2π` becomes one of period one by the change of parameter `t ↦ 2πt`; an ambient
isotopy of the new curves gives an isotopy of the old ones, and the inverse stereographic
projections of the two settings agree.  So smooth knots whose images in the sphere are
topologically ambient isotopic are smoothly isotopic up to the direction.

## Main results

* `Knot.Link.isotopicB_or_reverse_of_carrier_toSphere`
-/

noncomputable section

open scoped Manifold ContDiff
open Real Set Function

namespace Knot.Link

/-- A knot of period `2π` as a knot of period one, by the change of parameter `t ↦ 2πt`. -/
def unitPeriodKnot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) : Port.Knot :=
  ⟨{ numComponents := 1
     curve := fun _ t => K 0 (2 * π * t)
     smooth := fun _ => (K.contDiff 0).comp (contDiff_const.mul contDiff_id)
     periodic := fun _ t => by
       simp only [mul_add, mul_one]
       exact K.periodic 0 _
     deriv_ne_zero := fun _ t => by
       rw [deriv_comp_mul_left]
       exact smul_ne_zero (by positivity) (K.deriv_ne_zero 0 _)
     eq_imp := fun i j s t h => by
       obtain ⟨-, k, hk⟩ := K.injective h
       refine ⟨Subsingleton.elim _ _, -k, ?_⟩
       have hp : (2 * π) ≠ 0 := by positivity
       apply mul_left_cancel₀ hp
       push_cast
       linear_combination -hk }, rfl⟩

/-- An ambient isotopy between two knots of period one gives an isotopy of the knots of period
`2π`. -/
theorem isotopicB_of_unitPeriodKnot {K K' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : K.unitPeriodKnot.1.IsIsotopic K'.unitPeriodKnot.1) : K.IsotopicB K' := by
  obtain ⟨e, ψ, r, H⟩ := h
  have hinj : ∀ u x, Function.Injective (mfderiv (𝓡 3) (𝓡 3) (ψ.toFun u) x) := fun u x => by
    have h₁ : HasFDerivAt (ψ.toFun u) (fderiv ℝ (ψ.toFun u) x) x :=
      ((ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp) x).hasFDerivAt
    have h₂ : HasFDerivAt (ψ.invFun u) (fderiv ℝ (ψ.invFun u) (ψ.toFun u x)) (ψ.toFun u x) :=
      ((ψ.smooth_inv.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
        _).hasFDerivAt
    have h₃ := h₂.comp x h₁
    rw [show ψ.invFun u ∘ ψ.toFun u = id from funext (ψ.left_inv u)] at h₃
    have h₄ := h₃.unique (hasFDerivAt_id x)
    rw [mfderiv_eq_fderiv]
    exact Function.LeftInverse.injective (g := fderiv ℝ (ψ.invFun u) (ψ.toFun u x))
      fun v => DFunLike.congr_fun h₄ v
  let F : ℝ → Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 := fun u => K.map (ψ.toFun u)
    (ψ.smooth.comp (contDiff_const.prodMk contDiff_id)).contMDiff
    (Function.LeftInverse.injective (ψ.left_inv u)) (hinj u)
  have hF : K.IsotopicB (F 1) := by
    refine ⟨F, fun i => ?_, ?_, rfl⟩
    · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
      exact (ψ.smooth.comp (contDiff_fst.prodMk ((K.contDiff i).comp contDiff_snd))).contMDiff
    · exact Link.ext fun i t => ψ.map_zero (K i t)
  let φ : Fin 1 → ℝ → ℝ := fun i t => 2 * π * (r i).toFun ((2 * π)⁻¹ * t)
  have hφ : ∀ i, ContDiff ℝ ∞ (φ i) := fun i =>
    contDiff_const.mul ((r i).smooth.comp (contDiff_const.mul contDiff_id))
  have hpos : ∀ i t, 0 < deriv (φ i) t := fun i t => by
    have hd := (((r i).differentiable _).hasDerivAt.comp t
      ((hasDerivAt_id t).const_mul ((2 * π)⁻¹))).const_mul (2 * π)
    have he : deriv (φ i) t = _ := hd.deriv
    rw [he]
    exact mul_pos (by positivity) (mul_pos ((r i).deriv_pos _) (by positivity))
  have hper : ∀ i t, φ i (t + 2 * π) = φ i t + 2 * π := fun i t => by
    simp only [φ]
    rw [mul_add, inv_mul_cancel₀ (by positivity : (2 * π) ≠ 0), (r i).map_add_one, mul_add,
      mul_one]
  have hrep : F 1 = K'.reparam φ hφ hpos hper := by
    refine Link.ext fun i t => ?_
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [reparam_apply]
    refine Eq.trans ?_ (H (0 : Fin 1) ((2 * π)⁻¹ * t))
    change ψ.toFun 1 (K 0 t) = ψ.toFun 1 (K 0 (2 * π * ((2 * π)⁻¹ * t)))
    rw [mul_inv_cancel_left₀ (by positivity)]
  exact hF.trans (hrep ▸ (isotopic_reparam K' φ hφ hpos hper).symm)

/-- The reverse of a knot of period one is the reversed knot of period `2π` in the new
parameter. -/
theorem unitPeriodKnot_reverse (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.reverse.unitPeriodKnot.1 = K.unitPeriodKnot.1.reverse :=
  Port.Link.mk_congr (fun i t => by
    change K 0 (-(2 * π * t)) = K 0 (2 * π * -t)
    rw [mul_neg]) ..

/-- The sphere image of a knot of period one is the image of the knot in the 3-sphere. -/
theorem sphereImage_unitPeriodKnot (K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    K.unitPeriodKnot.1.sphereImage = K.toSphere.carrier := by
  have hσ : Port.toSphereThree = stereoInv := by
    funext x
    refine Subtype.ext ?_
    rw [stereoInv_apply, norm_sq_eq_sum_three]
    rfl
  have hsurj : Function.Surjective fun t : ℝ => 2 * π * t :=
    fun y => ⟨y / (2 * π), mul_div_cancel₀ y (by positivity)⟩
  have hi : K.unitPeriodKnot.1.image = K.carrier := by
    change (⋃ _i : Fin 1, range fun t : ℝ => K 0 (2 * π * t)) = ⋃ i : Fin 1, range (K i)
    refine iUnion_congr fun i => ?_
    rw [Subsingleton.elim i 0]
    exact hsurj.range_comp (K 0)
  rw [Port.Link.sphereImage, hσ, hi]
  exact (carrier_map K _ _ _ _).symm

/-- Knots of `ℝ³` whose images in the 3-sphere are ambient isotopic are isotopic up to the
direction. -/
theorem isotopicB_or_reverse_of_carrier_toSphere
    {k k' : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : AmbientIsotopic k.toSphere.carrier k'.toSphere.carrier) :
    k.IsotopicB k' ∨ k.reverse.IsotopicB k' := by
  rw [← sphereImage_unitPeriodKnot, ← sphereImage_unitPeriodKnot] at h
  rcases k.unitPeriodKnot.isIsotopic_or_reverse_of_areAmbientIsotopic
      (ambientIsotopic_iff_levelPreserving.1 h) with h₁ | h₁
  · exact Or.inl (isotopicB_of_unitPeriodKnot h₁)
  · exact Or.inr (isotopicB_of_unitPeriodKnot (unitPeriodKnot_reverse k ▸ h₁))

end Knot.Link
