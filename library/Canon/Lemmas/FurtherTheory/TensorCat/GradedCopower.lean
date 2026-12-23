/-
Universal families of maps out of an object of a graded linear category.
-/
import Canon.CategoryTheory.Preadditive.Graded
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.DirectSum.Decomposition
import Mathlib.CategoryTheory.Linear.Basic

/-!
# Universal families of maps in a graded category

Let `V` be a graded vector space and let `ι v : X ⟶ P` be maps of a graded linear category, linear
in `v : V`, such that vectors of degree `a` give maps of degree `a`. If the maps `f` out of `P` are
determined by the composites `ι v ≫ f`, then `f` has degree `b` exactly when passing from `v` to
`ι v ≫ f` raises degrees by `b`. So an object that represents all linear maps from `V` to the maps
out of `X` also represents those of each degree.
-/

open CategoryTheory CategoryTheory.GradedPreadditive

universe w v u

namespace FurtherTheory

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C]

/-- Each map `f` has a part of degree `b`. It agrees with `f` after every homogeneous map whose
composite with `f` has the degree that this gives. -/
theorem exists_part [GradedPreadditive C] {P Y : C} (f : P ⟶ Y) (b : ℤ) :
    ∃ f' ∈ homDeg P Y b, ∀ {X : C} {a : ℤ} (g : X ⟶ P), g ∈ homDeg X P a →
      g ≫ f ∈ homDeg X Y (a + b) → g ≫ f' = g ≫ f := by
  let := (isInternal P Y).chooseDecomposition
  refine ⟨DirectSum.decompose (homDeg P Y) f b, SetLike.coe_mem _, fun {X a} g hg h => ?_⟩
  let := (isInternal X Y).chooseDecomposition
  have key : (DirectSum.decompose (homDeg X Y) (g ≫ f) (a + b) : X ⟶ Y) =
      g ≫ (DirectSum.decompose (homDeg P Y) f b : P ⟶ Y) := by
    clear h
    induction f using DirectSum.Decomposition.inductionOn (homDeg P Y) with
    | zero => simp
    | @homogeneous j f =>
      have hf := comp_mem hg f.2
      by_cases hj : j = b
      · subst hj
        rw [DirectSum.decompose_of_mem_same _ hf, DirectSum.decompose_of_mem_same _ f.2]
      · rw [DirectSum.decompose_of_mem_ne _ hf fun h => hj (add_left_cancel h),
          DirectSum.decompose_of_mem_ne _ f.2 hj, Limits.comp_zero]
    | add f f' hf hf' =>
      simp only [Preadditive.comp_add, DirectSum.decompose_add, DirectSum.add_apply,
        AddMemClass.coe_add, hf, hf']
  rw [← key, DirectSum.decompose_of_mem_same _ h]

variable [Linear k C]

/-- Let the vectors `v` of degree `a` give maps `ι v : X ⟶ P` of degree `a`, and let a map out of `P`
be zero as soon as all its composites with these are. Then a map `f` out of `P` has degree `b`
exactly when `ι v ≫ f` has degree `a + b` for every vector `v` of every degree `a`. -/
theorem mem_homDeg_iff_forall_comp [GradedPreadditive C] {V : Type*} [AddCommGroup V] [Module k V]
    {deg : ℤ → Submodule k V} (hdeg : ⨆ a, deg a = ⊤) {X P : C} (ι : V →ₗ[k] (X ⟶ P))
    (hι : ∀ a, ∀ v ∈ deg a, ι v ∈ homDeg X P a) {Y : C}
    (hinj : ∀ f : P ⟶ Y, (∀ v, ι v ≫ f = 0) → f = 0) (b : ℤ) (f : P ⟶ Y) :
    f ∈ homDeg P Y b ↔ ∀ a, ∀ v ∈ deg a, ι v ≫ f ∈ homDeg X Y (a + b) := by
  refine ⟨fun hf a v hv => comp_mem (hι a v hv) hf, fun h => ?_⟩
  obtain ⟨f', hf', hcomp⟩ := exists_part f b
  suffices f' = f from this ▸ hf'
  refine sub_eq_zero.1 (hinj _ fun v => ?_)
  have hv : v ∈ ⨆ a, deg a := hdeg ▸ Submodule.mem_top
  induction hv using Submodule.iSup_induction' with
  | mem a v hv => rw [Preadditive.comp_sub, hcomp _ (hι a v hv) (h a v hv), sub_self]
  | zero => simp
  | add v v' _ _ hv hv' => rw [map_add, Preadditive.add_comp, hv, hv', add_zero]

/-- A natural isomorphism between the maps out of `V · X` and the linear maps from `V` to the maps out
of `X` respects degrees in every grading in which the vectors of `V` have the degrees of the maps
from `X` to `V · X` that they give. -/
theorem mem_homDeg_iff_of_homEquiv {act : FGModuleCat.{w} k ⥤ C ⥤ C}
    (e : ∀ (V : FGModuleCat.{w} k) (X Y : C),
      ((act.obj V).obj X ⟶ Y) ≃ₗ[k] (V →ₗ[k] (X ⟶ Y)))
    (hY : ∀ V X {Y Y'} (f : (act.obj V).obj X ⟶ Y) (g : Y ⟶ Y') v,
      e V X Y' (f ≫ g) v = e V X Y f v ≫ g)
    [GradedPreadditive C] (V : FGModuleCat.{w} k) (deg : ℤ → Submodule k V) (X : C)
    (hdeg : DirectSum.IsInternal deg) (h1 : ∀ a, ∀ v ∈ deg a, e V X _ (𝟙 _) v ∈ homDeg X _ a)
    (Y : C) (b : ℤ) (f : (act.obj V).obj X ⟶ Y) :
    f ∈ homDeg _ Y b ↔ ∀ a, ∀ v ∈ deg a, e V X Y f v ∈ homDeg X Y (a + b) := by
  have he : ∀ {Y : C} (f : (act.obj V).obj X ⟶ Y) v, e V X Y f v = e V X _ (𝟙 _) v ≫ f :=
    fun f v => by rw [← hY, Category.id_comp]
  simp only [he f]
  refine mem_homDeg_iff_forall_comp hdeg.submodule_iSup_eq_top (e V X _ (𝟙 _)) h1 (fun f hf => ?_)
    b f
  refine (e V X Y).injective (LinearMap.ext fun v => ?_)
  rw [he, hf, map_zero, LinearMap.zero_apply]

end FurtherTheory
