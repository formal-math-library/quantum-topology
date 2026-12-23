/-
Orientations of manifolds in the sense of positive frames, against the official orientations.
-/
import Canon.Lemmas.Manifold.Orientation.Pullback
import Canon.Lemmas.Port.Compare.SmoothOrientation
import Canon.Manifold3.MappingTorusQuotient

/-!
# Orientations in the sense of positive frames

`Port.ManifoldOrientation` orients every tangent space of a manifold and asks the changes of
charts to take positive frames to positive frames.  The official `Manifold.Orientation` asks them
to carry one ray of top forms to the other.  The two types of orientations of a manifold are in
bijection, by a map that keeps the orientation of every tangent space, and the constructions on one
side are the constructions on the other.

## Main results

* `Published2.Links.PortOrientation.equiv`: the bijection, with `equiv_neg` for reversed
  orientations and `isOrientationPreserving_equiv_iff` for maps that preserve orientation.
* `Published2.Links.PortOrientation.equiv_ofModel`: the constant orientation of a vector space.
* `Published2.Links.PortOrientation.equiv_realLineOrientation`: the standard orientation of the
  line.
* `Published2.Links.PortOrientation.equiv_comap`: pull-back along a map whose differentials are
  bijective.
* `Published2.Links.PortOrientation.equiv_prod`: products.
-/

open Module
open scoped Manifold Topology ContDiff

noncomputable section

namespace Published2.Links.PortOrientation

/-- The two product orientations of a product of oriented vector spaces agree: a positive frame of
the first space followed by a positive frame of the second is positive. -/
theorem prodOrientation_eq_prod {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    [AddCommGroup F] [Module ℝ F] [FiniteDimensional ℝ F]
    (o : Orientation ℝ E (Fin (finrank ℝ E))) (o' : Orientation ℝ F (Fin (finrank ℝ F))) :
    Port.prodOrientation o o' = Orientation.prod o o' := by
  have key : Port.prodOrientation (finBasis ℝ E).orientation (finBasis ℝ F).orientation =
      Orientation.prod (finBasis ℝ E).orientation (finBasis ℝ F).orientation := by
    rw [Orientation.prod_of_iff (oE := (finBasis ℝ E).orientation)
      (oF := (finBasis ℝ F).orientation) ⟨fun _ => rfl, fun _ => rfl⟩]
    refine (Port.prodOrientation_rayOfNeZero _ _).trans ((ray_eq_iff _ _).2 ?_)
    simp only [Port.prodForm, Basis.det_self, one_mul, one_smul]
    exact SameRay.refl _
  rcases (finBasis ℝ E).orientation_eq_or_eq_neg o with rfl | rfl <;>
    rcases (finBasis ℝ F).orientation_eq_or_eq_neg o' with rfl | rfl <;>
    simp only [Port.prodOrientation_neg_left, Port.prodOrientation_neg_right,
      Orientation.prod_neg_left, Orientation.prod_neg_right, key]

section Equiv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

variable (I M) in
/-- The official orientations of a manifold, which may have boundary and corners, are in bijection
with its orientations in the sense of positive frames: both are orientations of the tangent spaces,
and the bijection keeps them (`equiv_orient`). -/
def equiv : Manifold.Orientation I M ≃ Port.ManifoldOrientation I M where
  toFun := Manifold.Orientation.toPort
  invFun o :=
    { toFun := o.orient
      locally_const := fun x => by
        filter_upwards [o.eventually_preserves x] with y hy
        exact (Port.preservesOrientation_self_iff_exists_linearEquiv (E := E) _ _ _).1 hy }
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection keeps the orientation of every tangent space. -/
@[simp] theorem equiv_orient (o : Manifold.Orientation I M) (x : M) :
    (equiv I M o).orient x = o.toFun x := rfl

/-- The inverse bijection keeps the orientation of every tangent space. -/
@[simp] theorem equiv_symm_toFun (o : Port.ManifoldOrientation I M) (x : M) :
    ((equiv I M).symm o).toFun x = o.orient x := rfl

/-- The bijection takes the reversed orientation to the reversed orientation. -/
theorem equiv_neg (o : Manifold.Orientation I M) : equiv I M (-o) = -equiv I M o := rfl

/-- A map between oriented manifolds preserves orientation in the sense of positive frames exactly
when it does so officially. -/
theorem isOrientationPreserving_equiv_iff (o : Manifold.Orientation I M)
    (o' : Manifold.Orientation I' M') (f : M → M') :
    Port.IsOrientationPreserving (equiv I M o) (equiv I' M' o') f ↔ o.Preserves o' f :=
  o.preserves_toPort_iff o' f

/-- The official constant orientation `Manifold.Orientation.ofModel` of a vector space with its
trivial model becomes `Port.ManifoldOrientation.ofVectorSpace`. -/
theorem equiv_ofModel (o : Orientation ℝ E (Fin (finrank ℝ E))) :
    equiv 𝓘(ℝ, E) E (Manifold.Orientation.ofModel 𝓘(ℝ, E) o) =
      Port.ManifoldOrientation.ofVectorSpace o := rfl

/-- The official standard orientation of the real line becomes `Port.ManifoldOrientation.real`. -/
theorem equiv_realLineOrientation :
    equiv 𝓘(ℝ) ℝ Manifold3.realLineOrientation = Port.ManifoldOrientation.real := rfl

/-- The official product `Manifold.Orientation.prod` of two orientations becomes the product
`Port.ManifoldOrientation.prod`, for all manifolds with corners. -/
theorem equiv_prod (o : Manifold.Orientation I M) (o' : Manifold.Orientation I' M') :
    equiv (I.prod I') (M × M') (o.prod o') =
      (equiv I M o).prod (equiv I' M' o') :=
  Port.ManifoldOrientation.ext (funext fun _ =>
    (prodOrientation_eq_prod (E := E) (F := E') _ _).symm)

end Equiv

section Comap

universe u v u' v'

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' H' : Type u'} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type v'} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' 1 M']

/-- The official pull-back `Manifold.Orientation.comap` of an orientation along a map of class `C¹`
with bijective differentials becomes the pull-back `Port.ManifoldOrientation.comap`. -/
theorem equiv_comap (o : Manifold.Orientation I' M') (f : M → M') (hf : ContMDiff I I' 1 f)
    (hbij : ∀ x, Function.Bijective (mfderiv I I' f x)) :
    equiv I M (o.comap f hf hbij) = (equiv I' M' o).comap f hf hbij := by
  refine (Equiv.eq_symm_apply _).1 (Manifold.Orientation.eq_comap_of_preserves hf hbij ?_).symm
  exact (isOrientationPreserving_equiv_iff _ o f).1
    ((equiv I' M' o).isOrientationPreserving_comap f hf hbij)

end Comap

end Published2.Links.PortOrientation
