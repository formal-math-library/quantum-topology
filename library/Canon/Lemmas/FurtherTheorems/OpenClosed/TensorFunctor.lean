/-
The values of a pointwise tensor product of monoidal functors as monoids and comonoids.
-/
import Canon.CategoryTheory.Monoidal.Functor.Strong
import Canon.Lemmas.FurtherTheorems.OpenClosed.TensorFrobenius

/-!
# Tensor products of functors at monoids and comonoids

Let `F` and `G` be monoidal functors into a symmetric monoidal category and let `M` be a monoid or a
comonoid of the source.  The value of the pointwise tensor product `F ⊗ G` at `M` is `F M ⊗ G M`.  It
has the structure that `F ⊗ G` carries over from `M`, and the structure of a tensor product of two
monoids or comonoids.  The two agree, and so do the two structures on the value of the unit functor.

## Main results

In the namespace `FurtherTheorems.OpenClosed`:

* `isMonHom_tensorObj`, `isComonHom_tensorObj`: the identity of `F M ⊗ G M` is a homomorphism
  between the two structures.
* `isMonHom_tensorUnit`, `isComonHom_tensorUnit`: the same for the unit functor.
-/

open CategoryTheory MonoidalCategory MonObj ComonObj
open scoped CategoryTheory.Obj

attribute [local instance] Functor.obj.instComonObj

universe v u v' u'

namespace FurtherTheorems.OpenClosed

variable {X : Type u'} [Category.{v'} X] [MonoidalCategory X]
  {V : Type u} [Category.{v} V] [MonoidalCategory V]

section

variable [SymmetricCategory V] (F G : X ⥤ V) [F.Monoidal] [G.Monoidal] (M : X)

/-- The counit constraint of a pointwise tensor product of monoidal functors. -/
theorem tensorObj_η : Functor.OplaxMonoidal.η (F ⊗ G) =
    (Functor.OplaxMonoidal.η F ⊗ₘ Functor.OplaxMonoidal.η G) ≫ (λ_ (𝟙_ V)).hom := by
  change Functor.OplaxMonoidal.η (F.prod' G ⋙ tensor V) = _
  simp

/-- The comultiplication constraints of a pointwise tensor product of monoidal functors. -/
theorem tensorObj_δ (x y : X) : Functor.OplaxMonoidal.δ (F ⊗ G) x y =
    (Functor.OplaxMonoidal.δ F x y ⊗ₘ Functor.OplaxMonoidal.δ G x y) ≫ tensorδ _ _ _ _ := by
  change Functor.OplaxMonoidal.δ (F.prod' G ⋙ tensor V) _ _ = _
  simp

/-- The monoid `F M ⊗ G M` is the value of `F ⊗ G` at `M`. -/
theorem isMonHom_tensorObj [MonObj M] :
    IsMonHom (M := F.obj M ⊗ G.obj M) (N := (F ⊗ G).obj M) (𝟙 (F.obj M ⊗ G.obj M)) where
  one_hom := by
    refine (Category.comp_id _).trans ?_
    rw [Functor.obj.η_def, Functor.Monoidal.tensorObj_ε]
    simp [tensorObj.one_def]
  mul_hom := by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((congrArg (fun t => t ≫ μ[(F ⊗ G).obj M])
      (id_tensorHom_id (F.obj M ⊗ G.obj M) (F.obj M ⊗ G.obj M))).trans (Category.id_comp _)).symm
    rw [Functor.obj.μ_def, Functor.Monoidal.tensorObj_μ]
    simp [tensorObj.mul_def]

/-- The comonoid `F M ⊗ G M` is the value of `F ⊗ G` at `M`. -/
theorem isComonHom_tensorObj [ComonObj M] :
    IsComonHom (M := F.obj M ⊗ G.obj M) (N := (F ⊗ G).obj M) (𝟙 (F.obj M ⊗ G.obj M)) where
  hom_counit := by
    refine (Category.id_comp _).trans ?_
    rw [Functor.obj.ε_def, tensorObj_η]
    simp
  hom_comul := by
    refine (Category.id_comp _).trans ?_
    rw [Functor.obj.Δ_def, tensorObj_δ]
    simp [tensorδ_eq_tensorμ]

end

variable (M : X)

/-- The trivial monoid is the value of the unit functor at `M`. -/
theorem isMonHom_tensorUnit [MonObj M] :
    IsMonHom (M := 𝟙_ V) (N := (𝟙_ (X ⥤ V)).obj M) (𝟙 (𝟙_ V)) where
  one_hom := by
    refine (Category.comp_id _).trans ?_
    rw [Functor.obj.η_def, Functor.Monoidal.tensorUnit_ε]
    simp
  mul_hom := by
    refine (Category.comp_id _).trans ?_
    refine Eq.trans ?_ ((congrArg (fun t => t ≫ μ[(𝟙_ (X ⥤ V)).obj M])
      (id_tensorHom_id (𝟙_ V) (𝟙_ V))).trans (Category.id_comp _)).symm
    rw [Functor.obj.μ_def, Functor.Monoidal.tensorUnit_μ]
    simp

attribute [local instance] FrobeniusObj.instTensorUnit in
/-- The trivial comonoid is the value of the unit functor at `M`. -/
theorem isComonHom_tensorUnit [ComonObj M] :
    IsComonHom (M := 𝟙_ V) (N := (𝟙_ (X ⥤ V)).obj M) (𝟙 (𝟙_ V)) where
  hom_counit := by
    refine (Category.id_comp _).trans ?_
    rw [Functor.obj.ε_def, show Functor.OplaxMonoidal.η (𝟙_ (X ⥤ V)) = 𝟙 (𝟙_ V) from rfl]
    simp
  hom_comul := by
    refine (Category.id_comp _).trans ?_
    rw [Functor.obj.Δ_def,
      show Functor.OplaxMonoidal.δ (𝟙_ (X ⥤ V)) M M = (λ_ (𝟙_ V)).inv from rfl]
    simp

end FurtherTheorems.OpenClosed
