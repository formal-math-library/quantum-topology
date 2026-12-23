import Canon.Lemmas.Manifold.Orientation.Descent
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold3.OrientedSurgery
import Canon.Lemmas.Manifold3.UnknotSurgery
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Kirby.FennRourkeWitness
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.Orientation.OpensSummand
import Canon.Manifold3.OrientedSurgery
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Have

/-!
# The mirror image of a surgery on the great circle

The conjugation `(z, w) ↦ (z, conj w)` of the second complex coordinate of `ℝ⁴ = ℂ²` is a
reflection of the 3-sphere which fixes the great circle `w = 0` and reverses the orientation.  It
carries the `k` times twisted tube `(t, ω) ↦ (e^{it}, e^{ikt} ω) / √(1 + |ω|²)` of the great circle
to the `-k` times twisted one, with the disc coordinate conjugated.

So, if the oriented manifold `(M, o)` is obtained from the sphere by the oriented Dehn surgery on
the great circle with coefficient `p / q` along the `k` times twisted tube, then the manifold `M`
with the opposite orientation is obtained by the surgery with coefficient `-p / q` along the
`-k` times twisted tube: the complement of the great circle is embedded through the reflection,
and the new solid torus is run backwards.

## Main results

* `FurtherProofs.DInvariant.Manifold3.UnknotSurgery.conjDiffeomorph_preserves_neg`: the reflection
  reverses the orientation of the sphere.
* `FurtherProofs.DInvariant.Manifold3.UnknotSurgery.conjDiffeomorph_tube`: the reflection of a
  twisted tube.
* `FurtherProofs.DInvariant.Manifold3.UnknotSurgery.isOrientedDehnSurgery_tube_neg`: the mirror
  image of an oriented Dehn surgery on the great circle. -/

open scoped Manifold ContDiff

open Metric

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3.UnknotSurgery

open _root_.Manifold3 _root_.Manifold3.UnknotSurgery

open Knot.SphereTube Kirby

/-! ### The reflection of the sphere -/

/-- The conjugation of the second complex coordinate of `ℝ⁴ = ℂ²` has negative determinant. -/
theorem det_conjSecond_neg :
    LinearMap.det (conjSecond.toLinearEquiv :
      EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) < 0 := by
  have h : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis (conjSecond.toLinearEquiv :
        EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] EuclideanSpace ℝ (Fin 4)) =
      Matrix.diagonal ![1, 1, 1, -1] := by
    ext i j
    rw [LinearMap.toMatrix_apply]
    fin_cases i <;> fin_cases j <;> simp [conjSecond_apply]
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis, h, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The conjugation of the second complex coordinate reverses the orientation of the 3-sphere. -/
theorem conjDiffeomorph_preserves_neg :
    (Manifold.sphereOrientation 3).Preserves (-Manifold.sphereOrientation 3) conjDiffeomorph :=
  (Manifold.reverses_sphereEquiv_iff 3 conjSecond).2 det_conjSecond_neg

/-- The conjugation of the second complex coordinate of the sphere is an involution. -/
theorem conjDiffeomorph_conjDiffeomorph (x : S3) : conjDiffeomorph (conjDiffeomorph x) = x := by
  apply Subtype.ext
  rw [coe_conjDiffeomorph, coe_conjDiffeomorph]
  ext i
  fin_cases i <;> simp

/-- The second complex coordinate of the reflected point. -/
theorem wCoord_conjDiffeomorph (x : S3) :
    wCoord (conjDiffeomorph x : EuclideanSpace ℝ (Fin 4)) =
      (starRingEnd ℂ) (wCoord (x : EuclideanSpace ℝ (Fin 4))) := by
  rw [coe_conjDiffeomorph]
  apply Complex.ext <;> simp [wCoord]

/-- The twisted disc coordinate of the conjugate point, for the opposite twist. -/
theorem twist_neg_conj (k : ℤ) (t : ℝ) (w : ℂ) :
    twist (-k) (t, (starRingEnd ℂ) w) = (starRingEnd ℂ) (twist k (t, w)) := by
  unfold twist
  rw [map_mul, ← Complex.exp_conj]
  congr 2
  simp

/-- The reflection carries the `k` times twisted tube of the great circle to the `-k` times
twisted one, with the disc coordinate conjugated. -/
theorem conjDiffeomorph_tube (k : ℤ) (t : ℝ) (w : ℂ) :
    conjDiffeomorph (tube k 0 (t, w)) = tube (-k) 0 (t, (starRingEnd ℂ) w) := by
  have hρ : rho (t, (starRingEnd ℂ) w) = rho (t, w) := by
    unfold rho
    simp
  apply Subtype.ext
  rw [coe_conjDiffeomorph]
  change !₂[tubeFun k (t, w) 0, tubeFun k (t, w) 1, tubeFun k (t, w) 2, -tubeFun k (t, w) 3] =
    tubeFun (-k) (t, (starRingEnd ℂ) w)
  ext i
  fin_cases i
  · simp [tubeFun_apply_zero, hρ]
  · simp [tubeFun_apply_one, hρ]
  · simp [tubeFun_apply_two, hρ, twist_neg_conj]
  · simp [tubeFun_apply_three, hρ, twist_neg_conj]

/-! ### The reflection of the complement of the great circle -/

/-- The reflection maps the complement of the great circle into itself. -/
theorem conjDiffeomorph_mem_complement (x : greatCircle.complement) :
    conjDiffeomorph (x : S3) ∈ greatCircle.complement := by
  rw [mem_complement_greatCircle, wCoord_conjDiffeomorph]
  exact (map_ne_zero _).2 (wCoord_ne_zero x)

/-- The reflection `(z, w) ↦ (z, conj w)`, as a self-map of the complement of the great
circle. -/
def conjCompl (x : greatCircle.complement) : greatCircle.complement :=
  ⟨conjDiffeomorph (x : S3), conjDiffeomorph_mem_complement x⟩

/-- The point of the sphere under `conjCompl x` is the reflection of the point under `x`. -/
theorem coe_conjCompl (x : greatCircle.complement) :
    ((conjCompl x : greatCircle.complement) : S3) = conjDiffeomorph (x : S3) := rfl

/-- The reflection of the complement of the great circle is an involution. -/
theorem conjCompl_conjCompl (x : greatCircle.complement) : conjCompl (conjCompl x) = x :=
  Subtype.ext (conjDiffeomorph_conjDiffeomorph _)

/-- The reflection of the complement of the great circle is smooth. -/
theorem contMDiff_conjCompl : ContMDiff (𝓡 3) (𝓡 3) ∞ conjCompl := by
  rw [← ContMDiff.subtypeVal_comp_iff]
  exact conjDiffeomorph.contMDiff.comp contMDiff_subtype_val

/-- The reflection of the complement of the great circle, as a homeomorphism. -/
def conjComplHomeomorph : greatCircle.complement ≃ₜ greatCircle.complement where
  toFun := conjCompl
  invFun := conjCompl
  left_inv := conjCompl_conjCompl
  right_inv := conjCompl_conjCompl
  continuous_toFun := contMDiff_conjCompl.continuous
  continuous_invFun := contMDiff_conjCompl.continuous

/-- The reflection of the complement of the great circle reverses the orientation that the
complement has as an open subset of the sphere. -/
theorem conjCompl_preserves_neg {oU : Manifold.Orientation (𝓡 3) greatCircle.complement}
    (hoU : oU.Preserves (Manifold.sphereOrientation 3) Subtype.val) :
    oU.Preserves (-oU) conjCompl := by
  have h1 : oU.Preserves (-Manifold.sphereOrientation 3) (Subtype.val ∘ conjCompl) := fun x =>
    Manifold.Orientation.PreservesAt.comp (g := conjDiffeomorph) (f := Subtype.val)
      (conjDiffeomorph_preserves_neg _) (hoU x)
      (conjDiffeomorph.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
  have h2 := Manifold.Orientation.Preserves.of_subtype_val_comp
    (contMDiff_conjCompl.mdifferentiable (by simp)) h1
  have h3 : (-Manifold.sphereOrientation 3).restrictOpens greatCircle.complement = -oU :=
    Manifold.Orientation.Preserves.eq_left (Manifold.Orientation.restrictOpens_preserves _ _)
      fun x => (hoU x).neg_neg
  rwa [h3] at h2

/-! ### The mirror image of a surgery -/

/-- The reversal `(t, x) ↦ (-t, x)` of the circle coordinate of `ℝ × ℂ`. -/
theorem angleChange_neg_one_one (t : ℝ) (x : ℂ) : angleChange (-1) 0 0 1 (t, x) = (-t, x) := by
  rw [angleChange_apply]
  refine Prod.ext ?_ ?_
  · simp
  · simp only [one_mul, zero_mul, add_zero]
    exact Complex.re_add_im x

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  [IsManifold I' ∞ M]

/-- **The mirror image of an oriented Dehn surgery on the great circle.**  Let the oriented
manifold `(M, o)` be obtained from the 3-sphere by the oriented Dehn surgery on the great circle
with coefficient `p / q` along its `k` times twisted tube.  Then `M` with the opposite
orientation is obtained by the oriented Dehn surgery on the great circle with coefficient
`-p / q` along the `-k` times twisted tube. -/
theorem isOrientedDehnSurgery_tube_neg {oM : Manifold.Orientation I' M} {k : ℤ}
    {p q : Fin 1 → ℤ}
    (hs : IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube k) p q oM) :
    IsOrientedDehnSurgery (Manifold.sphereOrientation 3) (tube (-k)) (fun i => -p i) q (-oM) := by
  obtain ⟨hM, -, e, h, r, s, he, hes, ⟨oU, hoU, hoe⟩, hhs, hho, hcov, hdet, hglue⟩ := hs
  refine ⟨hM, fun i => Knot.SphereTube.preserves_sphereOrientation (-k) i, e ∘ conjCompl,
    fun i x => h i (angleChange (-1) 0 0 1 x), r, fun i => -s i, ?_, ?_, ⟨oU, hoU, ?_⟩, ?_, ?_,
    ?_, ?_, ?_⟩
  · exact he.comp conjComplHomeomorph.isOpenEmbedding
  · exact hes.comp contMDiff_conjCompl
  · intro x
    exact Manifold.Orientation.PreservesAt.comp (g := e) (f := conjCompl) (hoe _).neg_neg
      (conjCompl_preserves_neg hoU x) (hes.mdifferentiableAt (by simp))
      (contMDiff_conjCompl.mdifferentiableAt (by simp))
  · intro i
    exact (hhs i).comp (angleChange (-1) 0 0 1).contDiff.contMDiff
  · intro i x
    exact Manifold.Orientation.PreservesAt.comp (g := h i) (f := angleChange (-1) 0 0 1)
      (hho i _).neg_neg (preservesAt_neg_angleChange (a := -1) (b := 0) (c := 0) (d := 1)
        (by norm_num) x)
      ((hhs i).mdifferentiableAt (by simp))
      (angleChange (-1) 0 0 1).differentiableAt.mdifferentiableAt
  · have h1 : Set.range (e ∘ conjCompl) = Set.range e :=
      conjComplHomeomorph.surjective.range_comp e
    have h2 : ∀ i, Set.range (fun x => h i (angleChange (-1) 0 0 1 x)) = Set.range (h i) :=
      fun i => Function.Surjective.range_comp (fun x => ⟨(-x.1, x.2), by
        rw [angleChange_neg_one_one, neg_neg]⟩) (h i)
    rw [h1, Set.iUnion_congr h2]
    exact hcov
  · intro i
    change -s i * -p i - q i * r i = 1
    rw [neg_mul_neg]
    exact hdet i
  · intro i y t u θ hy
    obtain rfl : i = 0 := Subsingleton.elim i 0
    change e (conjCompl y) =
      h 0 (angleChange (-1) 0 0 1 (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))
    rw [angleChange_neg_one_one]
    refine hglue 0 (conjCompl y) (-t) u θ ?_
    rw [coe_conjCompl, hy, conjDiffeomorph_tube, neg_neg, ← Complex.exp_conj]
    congr 3
    · push_cast
      ring
    · simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring

end FurtherProofs.DInvariant.Manifold3.UnknotSurgery
