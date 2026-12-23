import Canon.CharacterStack.Points
import Mathlib.RingTheory.Coalgebra.GroupLike
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Translation of functions on an affine group scheme

Let `O` be a commutative Hopf algebra over `k` and `G = Spec O`. The functions on `G` over a
`k`-algebra `R` form the algebra `R ⊗ O`. A function is its value at the universal point, the
inclusion of `O`, so it is translated by moving this point.

* `Published2.GroupFunctor.translate a b`: the translation of functions by two points.
* `Published2.GroupFunctor.translate_mul`, `Published2.GroupFunctor.translate_one`: products of
  points.
* `Published2.GroupFunctor.translate_map`: change of the algebra.
* `Published2.GroupFunctor.translate_of_isGroupLikeElem`: group-like functions.
* `Published2.GroupFunctor.trivialHom`: the trivial homomorphism between two group functors.
-/

universe u v w w'

noncomputable section

namespace Published2.GroupFunctor

open CategoryTheory TensorProduct AffineGroup Algebra.TensorProduct

/-- The trivial homomorphism between two group functors. -/
def trivialHom {k : Type u} [CommRing k] (H G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : H ⟶ G where
  app _ := GrpCat.ofHom 1
  naturality _ _ φ := GrpCat.hom_ext (MonoidHom.ext fun _ => (map_one (G.map φ).hom).symm)

variable {k : Type u} [CommRing k] {O : Type v} [CommRing O] [HopfAlgebra k O] {R : Type w} [CommRing R]
  [Algebra k R] {S : Type w'} [CommRing S] [Algebra k S]

/-- The universal point of `Spec O` moved to `a⁻¹ x b`: a point with values in the functions over
`R`. -/
def movedPoint (a b : Points k O R) : Points k O (R ⊗[k] O) :=
  (Points.map includeLeft a)⁻¹ * Points.of includeRight * Points.map includeLeft b

/-- The **translation of functions** on `Spec O` by two points `a` and `b` with values in `R`: the
map of `R`-algebras that takes a function `f` to the function `x ↦ f (a⁻¹ x b)`. -/
def translate (a b : Points k O R) : R ⊗[k] O →ₐ[R] R ⊗[k] O :=
  lift includeLeft (movedPoint a b).hom fun _ _ => Commute.all _ _

theorem translate_one_tmul (a b : Points k O R) (f : O) : translate a b (1 ⊗ₜ f) = (movedPoint a b).hom f := by
  rw [translate, lift_tmul, map_one, one_mul]

theorem translate_tmul_one (a b : Points k O R) (r : R) : translate a b (r ⊗ₜ 1) = r ⊗ₜ 1 := by
  rw [translate, lift_tmul, map_one, mul_one]
  rfl

/-- A translation moves the universal point. -/
theorem map_translate_includeRight (a b : Points k O R) :
    Points.map ((translate a b).restrictScalars k) (Points.of includeRight) = movedPoint a b :=
  Points.ext fun f => translate_one_tmul a b f

/-- A translation fixes the points with values in `R`. -/
theorem map_translate_includeLeft (a b c : Points k O R) :
    Points.map ((translate a b).restrictScalars k) (Points.map includeLeft c) = Points.map includeLeft c :=
  Points.ext fun f => translate_tmul_one a b (c.hom f)

theorem translate_one : translate (1 : Points k O R) 1 = AlgHom.id R (R ⊗[k] O) := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun r => translate_tmul_one 1 1 r) (AlgHom.ext fun f => ?_)
  refine (translate_one_tmul 1 1 f).trans ?_
  rw [movedPoint, map_one, inv_one, one_mul, mul_one]
  rfl

theorem translate_mul (a b a' b' : Points k O R) :
    translate (a * a') (b * b') = (translate a b).comp (translate a' b') := by
  refine Algebra.TensorProduct.ext (AlgHom.ext fun r => ?_) (AlgHom.ext fun f => ?_)
  · refine (translate_tmul_one _ _ r).trans ?_
    exact ((congrArg (translate a b) (translate_tmul_one a' b' r)).trans (translate_tmul_one a b r)).symm
  · have h : movedPoint (a * a') (b * b') =
        Points.map ((translate a b).restrictScalars k) (movedPoint a' b') := by
      conv_rhs => rw [movedPoint, map_mul, map_mul, map_inv, map_translate_includeLeft, map_translate_includeLeft,
        map_translate_includeRight, movedPoint]
      rw [movedPoint, map_mul, map_mul, mul_inv_rev]
      simp only [mul_assoc]
    refine (translate_one_tmul _ _ f).trans ?_
    rw [h]
    exact congrArg (translate a b) (translate_one_tmul a' b' f).symm

/-- Translation is natural in the algebra. -/
theorem translate_map (φ : R →ₐ[k] S) (a b : Points k O R) (f : O) :
    translate (Points.map φ a) (Points.map φ b) (1 ⊗ₜ f) =
      Algebra.TensorProduct.map φ (AlgHom.id k O) (translate a b (1 ⊗ₜ f)) := by
  have h : movedPoint (Points.map φ a) (Points.map φ b) =
      Points.map (Algebra.TensorProduct.map φ (AlgHom.id k O)) (movedPoint a b) := by
    have h0 : ∀ c : Points k O R, Points.map (Algebra.TensorProduct.map φ (AlgHom.id k O)) (Points.map includeLeft c) =
        Points.map includeLeft (Points.map φ c) := fun c => Points.ext fun f => by
      change Algebra.TensorProduct.map φ (AlgHom.id k O) (c.hom f ⊗ₜ 1) = φ (c.hom f) ⊗ₜ 1
      rw [Algebra.TensorProduct.map_tmul, map_one]
    have h1 : Points.map (Algebra.TensorProduct.map φ (AlgHom.id k O)) (Points.of includeRight) =
        Points.of (k := k) (H := O) includeRight := Points.ext fun f => by
      change Algebra.TensorProduct.map φ (AlgHom.id k O) (1 ⊗ₜ f) = 1 ⊗ₜ f
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    rw [movedPoint, movedPoint, map_mul, map_mul, map_inv, h0, h0, h1]
  rw [translate_one_tmul, translate_one_tmul, h]
  rfl

/-- The value of a group-like function at a product of points is the product of the values. -/
theorem mul_hom_of_isGroupLikeElem {f : O} (hf : IsGroupLikeElem k f) (a b : Points k O R) :
    (a * b).hom f = a.hom f * b.hom f := by
  rw [Points.mul_hom, AlgHom.comp_apply, AlgHom.comp_apply, Bialgebra.comulAlgHom_apply, hf.comul_eq_tmul_self,
    Algebra.TensorProduct.map_tmul, lmul'_apply_tmul]

/-- A translation multiplies a group-like function by its value at `a⁻¹ b`. -/
theorem translate_of_isGroupLikeElem {f : O} (hf : IsGroupLikeElem k f) (a b : Points k O R) :
    translate a b (1 ⊗ₜ f) = (a⁻¹ * b).hom f ⊗ₜ f := by
  rw [translate_one_tmul, movedPoint, ← map_inv, mul_hom_of_isGroupLikeElem hf, mul_hom_of_isGroupLikeElem hf,
    mul_hom_of_isGroupLikeElem hf]
  simp

/-- The value of a translated function at a point `x` is the value of the function at `a⁻¹ x b`. -/
theorem lift_translate (a b x : Points k O R) (f : O) :
    lift (AlgHom.id R R) x.hom (fun _ _ => Commute.all _ _) (translate a b (1 ⊗ₜ f)) = (a⁻¹ * x * b).hom f := by
  let ev : R ⊗[k] O →ₐ[R] R := lift (AlgHom.id R R) x.hom fun _ _ => Commute.all _ _
  have h : Points.map (ev.restrictScalars k) (movedPoint a b) = a⁻¹ * x * b := by
    have h0 : ∀ c : Points k O R, Points.map (ev.restrictScalars k) (Points.map includeLeft c) = c :=
      fun c => Points.ext fun f => by
        change ev (c.hom f ⊗ₜ 1) = c.hom f
        rw [lift_tmul, map_one, mul_one, AlgHom.id_apply]
    have h1 : Points.map (ev.restrictScalars k) (Points.of includeRight) = x := Points.ext fun f => by
      change ev (1 ⊗ₜ f) = x.hom f
      rw [lift_tmul, map_one, one_mul]
    rw [movedPoint, map_mul, map_mul, map_inv, h0, h0, h1]
  rw [translate_one_tmul, ← h]
  rfl

end Published2.GroupFunctor
