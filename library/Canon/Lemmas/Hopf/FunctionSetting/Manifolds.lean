/-
Smooth manifolds with smooth maps as a setting for function algebras: the category of smooth
manifolds with its finite products, a Lie group as a group object, and the functor of smooth
functions with real or complex values.
-/
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Analysis.RCLike.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Smooth functions on smooth manifolds

The real smooth manifolds, with boundary and corners allowed and of any dimension, form a
category with the smooth maps as morphisms. It has finite products, the one-point manifold and
the product manifolds, and a real Lie group is a group object of it. For `𝕜` the real or the
complex numbers, the smooth functions with values in `𝕜` on a manifold form a commutative
`𝕜`-algebra with the pointwise operations, a smooth map pulls smooth functions back, and the
smooth functions on the one-point manifold are the constants.

* `Hopf.SmoothSpace`: the smooth manifolds, each with its model, and their category with the
  chosen finite products `Hopf.SmoothSpace.point` and `Hopf.SmoothSpace.prod`.
* `Hopf.SmoothSpace.of I M`: a smooth manifold `M` with model `I` as an object.
* `Hopf.SmoothSpace.grpObjOf I G`: a real Lie group as a group object.
* `Hopf.SmoothFun 𝕜 X`: the algebra of smooth functions on `X` with values in `𝕜`.
* `Hopf.smoothFunctor 𝕜`: the functor `X ↦ C^∞ (X, 𝕜)` to commutative `𝕜`-algebras.
* `Hopf.bijective_algebraMap_smoothFunctor 𝕜`: the functions on the one-point manifold are `𝕜`.
* `Hopf.circleCoordinate`: the inclusion of the circle in the complex numbers, a smooth function
  on the Lie group of the complex numbers of modulus one.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj Opposite Limits
open scoped Manifold ContDiff

namespace Hopf

/-- The real smooth manifolds in `Type`, each with its model: a model vector space `E`, a model
space `H`, a model with corners `I` of `H` in `E`, and a space `M` with an atlas of charts in `H`
that makes it a smooth manifold, possibly with boundary and corners and of any dimension. -/
def SmoothSpace : Type 1 :=
  Σ (E : Type) (_ : NormedAddCommGroup E) (_ : NormedSpace ℝ E) (H : Type)
    (_ : TopologicalSpace H) (I : ModelWithCorners ℝ E H) (M : Type) (_ : TopologicalSpace M),
    Σ' (_ : ChartedSpace H M), IsManifold I ∞ M

namespace SmoothSpace

/-- The model vector space of a smooth manifold. -/
def E (X : SmoothSpace) : Type := X.1

instance (X : SmoothSpace) : NormedAddCommGroup X.E := X.2.1

instance (X : SmoothSpace) : NormedSpace ℝ X.E := X.2.2.1

/-- The model space of a smooth manifold. -/
def H (X : SmoothSpace) : Type := X.2.2.2.1

instance (X : SmoothSpace) : TopologicalSpace X.H := X.2.2.2.2.1

/-- The model with corners of a smooth manifold. -/
def I (X : SmoothSpace) : ModelWithCorners ℝ X.E X.H := X.2.2.2.2.2.1

/-- The underlying space of a smooth manifold. -/
def M (X : SmoothSpace) : Type := X.2.2.2.2.2.2.1

instance (X : SmoothSpace) : TopologicalSpace X.M := X.2.2.2.2.2.2.2.1

instance (X : SmoothSpace) : ChartedSpace X.H X.M := X.2.2.2.2.2.2.2.2.1

instance (X : SmoothSpace) : IsManifold X.I ∞ X.M := X.2.2.2.2.2.2.2.2.2

/-- A smooth manifold `M` with model `I`, as an object of the category of smooth manifolds. -/
def of {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (M : Type) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] : SmoothSpace :=
  ⟨E, inferInstance, inferInstance, H, inferInstance, I, M, inferInstance, inferInstance,
    inferInstance⟩

/-- The category of smooth manifolds and smooth maps. -/
noncomputable instance : Category SmoothSpace where
  Hom X Y := C^∞⟮X.I, X.M; Y.I, Y.M⟯
  id X := ContMDiffMap.id
  comp f g := g.comp f

/-- The one-point manifold. -/
noncomputable def point : SmoothSpace := of 𝓘(ℝ, PUnit.{1}) PUnit.{1}

/-- The product of two smooth manifolds. -/
noncomputable def prod (X Y : SmoothSpace) : SmoothSpace := of (X.I.prod Y.I) (X.M × Y.M)

/-- The first projection of a product of smooth manifolds. -/
noncomputable def fst (X Y : SmoothSpace) : prod X Y ⟶ X :=
  (ContMDiffMap.fst : C^∞⟮X.I.prod Y.I, X.M × Y.M; X.I, X.M⟯)

/-- The second projection of a product of smooth manifolds. -/
noncomputable def snd (X Y : SmoothSpace) : prod X Y ⟶ Y :=
  (ContMDiffMap.snd : C^∞⟮X.I.prod Y.I, X.M × Y.M; Y.I, Y.M⟯)

/-- The smooth map into a product of smooth manifolds with two given components. -/
noncomputable def pair {T X Y : SmoothSpace} (f : T ⟶ X) (g : T ⟶ Y) : T ⟶ prod X Y :=
  (ContMDiffMap.prodMk (f : C^∞⟮T.I, T.M; X.I, X.M⟯) (g : C^∞⟮T.I, T.M; Y.I, Y.M⟯) :
    C^∞⟮T.I, T.M; X.I.prod Y.I, X.M × Y.M⟯)

/-- The underlying map of a smooth map of smooth manifolds. -/
noncomputable def map {X Y : SmoothSpace} (f : X ⟶ Y) : X.M → Y.M :=
  fun x => (show C^∞⟮X.I, X.M; Y.I, Y.M⟯ from f) x

/-- Two smooth maps with the same values are equal. -/
theorem ext_map {X Y : SmoothSpace} {f g : X ⟶ Y} (h : ∀ x : X.M, map f x = map g x) : f = g :=
  ContMDiffMap.ext h

/-- The category of smooth manifolds has finite products: the one-point manifold and the
product manifolds. -/
noncomputable instance : CartesianMonoidalCategory SmoothSpace :=
  .ofChosenFiniteProducts
    ⟨asEmptyCone point, IsTerminal.ofUniqueHom
      (fun X => (ContMDiffMap.const PUnit.unit : C^∞⟮X.I, X.M; 𝓘(ℝ, PUnit.{1}), PUnit.{1}⟯))
      fun _ _ => SmoothSpace.ext_map fun _ => rfl⟩
    fun X Y => ⟨BinaryFan.mk (fst X Y) (snd X Y), BinaryFan.IsLimit.mk _ pair
      (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ _ h1 h2 => SmoothSpace.ext_map fun x =>
        Prod.ext (congrArg (fun k => map k x) h1) (congrArg (fun k => map k x) h2)⟩

/-- A real Lie group `G` is a group object of the category of smooth manifolds: its
multiplication, unit and inversion are smooth maps. -/
noncomputable instance grpObjOf {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace H G] [LieGroup I ∞ G] : GrpObj (of I G) where
  one := (ContMDiffMap.const (1 : G) : C^∞⟮𝓘(ℝ, PUnit.{1}), PUnit.{1}; I, G⟯)
  mul := (⟨fun p : G × G => p.1 * p.2, contMDiff_mul I ∞⟩ : C^∞⟮I.prod I, G × G; I, G⟯)
  inv := (⟨fun g : G => g⁻¹, contMDiff_inv I ∞⟩ : C^∞⟮I, G; I, G⟯)
  one_mul := SmoothSpace.ext_map fun x => @_root_.one_mul G _ (x : PUnit.{1} × G).2
  mul_one := SmoothSpace.ext_map fun x => @_root_.mul_one G _ (x : G × PUnit.{1}).1
  mul_assoc := SmoothSpace.ext_map fun x =>
    @_root_.mul_assoc G _ (x : (G × G) × G).1.1 (x : (G × G) × G).1.2 (x : (G × G) × G).2
  left_inv := SmoothSpace.ext_map fun x => @inv_mul_cancel G _ x
  right_inv := SmoothSpace.ext_map fun x => @mul_inv_cancel G _ x

end SmoothSpace

/-- A normed algebra over a normed field is a smooth ring: its multiplication is a bounded
bilinear map. -/
theorem contMDiffRing_of_normedAlgebra (𝕜 A : Type*) [NontriviallyNormedField 𝕜] [NormedRing A]
    [NormedAlgebra 𝕜 A] : ContMDiffRing 𝓘(𝕜, A) ∞ A :=
  { instNormedSpaceLieAddGroup with
    contMDiff_mul := by
      rw [contMDiff_iff]
      refine ⟨continuous_mul, fun x y => ?_⟩
      simp only [mfld_simps, chartAt_self_eq]
      rw [contDiffOn_univ]
      exact contDiff_mul }

/-- The smooth functions on a smooth manifold `X` with values in `𝕜`, the real or the complex
numbers. -/
def SmoothFun (𝕜 : Type) [RCLike 𝕜] (X : SmoothSpace) : Type :=
  C^∞⟮X.I, X.M; 𝓘(ℝ, 𝕜), 𝕜⟯

namespace SmoothFun

variable (𝕜 : Type) [RCLike 𝕜] (X : SmoothSpace)

instance : FunLike (SmoothFun 𝕜 X) X.M 𝕜 :=
  inferInstanceAs (FunLike C^∞⟮X.I, X.M; 𝓘(ℝ, 𝕜), 𝕜⟯ X.M 𝕜)

/-- The smooth functions form a commutative ring with the pointwise operations. -/
noncomputable instance : CommRing (SmoothFun 𝕜 X) :=
  haveI := contMDiffRing_of_normedAlgebra ℝ 𝕜
  inferInstanceAs (CommRing C^∞⟮X.I, X.M; 𝓘(ℝ, 𝕜), 𝕜⟯)

/-- The smooth functions with values in `𝕜` form an algebra over `𝕜`: a scalar is the constant
function. -/
noncomputable instance : Algebra 𝕜 (SmoothFun 𝕜 X) :=
  RingHom.toAlgebra
    { toFun := fun c => (ContMDiffMap.const c : C^∞⟮X.I, X.M; 𝓘(ℝ, 𝕜), 𝕜⟯)
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }

variable {𝕜 X} in
/-- Two smooth functions with the same values are equal. -/
theorem ext_apply {f g : SmoothFun 𝕜 X} (h : ∀ x : X.M, f x = g x) : f = g :=
  ContMDiffMap.ext h

variable {X} in
/-- The pullback of smooth functions along a smooth map, as a map of algebras. -/
noncomputable def pullback {Y : SmoothSpace} (f : X ⟶ Y) : SmoothFun 𝕜 Y →ₐ[𝕜] SmoothFun 𝕜 X where
  toFun := fun ψ => (ContMDiffMap.comp (show C^∞⟮Y.I, Y.M; 𝓘(ℝ, 𝕜), 𝕜⟯ from ψ)
    (show C^∞⟮X.I, X.M; Y.I, Y.M⟯ from f) : C^∞⟮X.I, X.M; 𝓘(ℝ, 𝕜), 𝕜⟯)
  map_one' := rfl
  map_mul' := fun _ _ => rfl
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  commutes' := fun _ => rfl

end SmoothFun

/-- The functor of smooth functions: a smooth manifold `X` goes to the algebra of smooth
functions on `X` with values in `𝕜`, the real or the complex numbers, and a smooth map `f` to the
pullback `ψ ↦ ψ ∘ f`. -/
@[reducible] noncomputable def smoothFunctor (𝕜 : Type) [RCLike 𝕜] :
    SmoothSpaceᵒᵖ ⥤ CommAlgCat.{0} 𝕜 where
  obj X := CommAlgCat.of 𝕜 (SmoothFun 𝕜 X.unop)
  map f := CommAlgCat.ofHom (SmoothFun.pullback 𝕜 f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The smooth functions on the one-point manifold are the constants: the structure map from
`𝕜` to the functions on the terminal manifold is bijective. -/
theorem bijective_algebraMap_smoothFunctor (𝕜 : Type) [RCLike 𝕜] :
    Function.Bijective (algebraMap 𝕜 ((smoothFunctor 𝕜).obj (op (𝟙_ SmoothSpace)))) :=
  ⟨fun _ _ hab => congrArg (fun f : SmoothFun 𝕜 (𝟙_ SmoothSpace) => f PUnit.unit) hab,
    fun f => ⟨(show SmoothFun 𝕜 (𝟙_ SmoothSpace) from f) PUnit.unit,
      SmoothFun.ext_apply fun _ => rfl⟩⟩

/-- The coordinate function of the circle: the inclusion of the unit circle in the complex
numbers, a smooth complex function on the Lie group of the complex numbers of modulus one. -/
noncomputable def circleCoordinate : C^∞⟮𝓡 1, Circle; 𝓘(ℝ, ℂ), ℂ⟯ :=
  ⟨fun z => (z : ℂ), haveI := finrank_real_complex_fact'; contMDiff_coe_sphere⟩

/-- The value of the coordinate function of the circle at `z` is the complex number `z`. -/
theorem circleCoordinate_apply (z : Circle) : circleCoordinate z = z :=
  rfl

end Hopf
