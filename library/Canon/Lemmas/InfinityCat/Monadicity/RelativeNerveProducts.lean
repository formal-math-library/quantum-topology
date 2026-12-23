import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveLift
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Relative nerves of products

The relative nerve of a product of diagrams of simplicial sets is the product of their relative
nerves over the nerve of the index category.

## Main result

* `InfinityCat.Monadicity.nonempty_isLimit_nerveOver`.
-/

universe v u

open CategoryTheory Limits Simplicial Opposite
open Export (relativeNerve)

noncomputable section

namespace InfinityCat.Monadicity

variable {J : Type u} [SmallCategory J] {F : J ⥤ SSet.{u}} {I : Type v} {G : I → J ⥤ SSet.{u}}
  (α : ∀ i, F ⟶ G i)
  (hα : ∀ (X : J) (n : SimplexCategoryᵒᵖ),
    Function.Bijective fun (x : (F.obj X).obj n) i => ((α i).app X).app n x)

include hα in
/-- Maps to the relative nerve of a product are equal if their parts are. -/
theorem hom_ext_of_parts {A : SSet.{u}} {b : A ⟶ nerve J} {f g : A ⟶ relativeNerve F}
    (hf : f ≫ Export.relativeNerve.proj F = b) (hg : g ≫ Export.relativeNerve.proj F = b)
    (h : ∀ i, f ≫ nerveMapNat (α i) = g ≫ nerveMapNat (α i)) : f = g := by
  refine hom_ext hf hg fun k a => (hα _ _).1 (funext fun i => ?_)
  refine (Family.ofHom_nerveMapNat (α i) f hf k a).symm.trans
    (Eq.trans ?_ (Family.ofHom_nerveMapNat (α i) g hg k a))
  have key : ∀ {f' g' : A ⟶ relativeNerve (G i)} (_ : f' = g')
      (hf' : f' ≫ Export.relativeNerve.proj (G i) = b)
      (hg' : g' ≫ Export.relativeNerve.proj (G i) = b),
      (Family.ofHom f' hf').val k a = (Family.ofHom g' hg').val k a := by
    rintro _ _ rfl _ _
    rfl
  exact key (h i) _ _

include hα in
/-- Maps to relative nerves over one map are a map to the relative nerve of the product. -/
theorem exists_hom_of_parts {A : SSet.{u}} {b : A ⟶ nerve J} (f : ∀ i, A ⟶ relativeNerve (G i))
    (hf : ∀ i, f i ≫ Export.relativeNerve.proj (G i) = b) :
    ∃ g : A ⟶ relativeNerve F, g ≫ Export.relativeNerve.proj F = b ∧
      ∀ i, g ≫ nerveMapNat (α i) = f i := by
  choose v hv using fun (k : SimplexCategory) (a : A.obj (op k)) =>
    (hα (lastObj b a) (op k)).2 fun i => (Family.ofHom (f i) (hf i)).val k a
  have hv' : ∀ k a i, ((α i).app _).app (op k) (v k a) = (Family.ofHom (f i) (hf i)).val k a :=
    fun k a i => congrFun (hv k a) i
  let φ : Family b F :=
    { val := v
      compat := fun {k l} ψ a => (hα _ _).1 (funext fun i => by
        refine (ConcreteCategory.congr_hom (NatTrans.congr_app
          ((α i).naturality (lastTransition b ψ a)) (op l)) (v l (A.map ψ.op a))).trans ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply ((α i).app _) ψ.op (v k a)).symm
        refine (congrArg (((G i).map (lastTransition b ψ a)).app (op l)) (hv' l _ i)).trans ?_
        refine ((Family.ofHom (f i) (hf i)).compat ψ a).trans ?_
        exact congrArg (((G i).obj _).map ψ.op) (hv' k a i).symm) }
  refine ⟨φ.toHom, φ.toHom_proj, fun i => hom_ext (Category.assoc _ _ _) (hf i) fun k a => ?_⟩
  refine (Family.ofHom_nerveMapNat (α i) φ.toHom φ.toHom_proj k a).trans (Eq.trans ?_ (hv' k a i))
  exact congrArg (fun ψ : Family b F => ((α i).app _).app (op k) (ψ.val k a)) φ.ofHom_toHom

variable {B : SSet.{u}} (e : nerve J ≅ B)

/-- The relative nerve of a diagram, over the nerve of the index category read as `B`. -/
abbrev nerveOver (H : J ⥤ SSet.{u}) : Over B :=
  Over.mk (Export.relativeNerve.proj H ≫ e.hom)

/-- The map of relative nerves over `B` of a natural transformation. -/
abbrev nerveOverMap {H H' : J ⥤ SSet.{u}} (β : H ⟶ H') : nerveOver e H ⟶ nerveOver e H' :=
  Over.homMk (nerveMapNat β)

include hα in
/-- **The relative nerve of a product is the product of the relative nerves.** -/
theorem nonempty_isLimit_nerveOver :
    Nonempty (IsLimit (Fan.mk (nerveOver e F) fun i => nerveOverMap e (α i))) := by
  choose g hg hg' using fun s : Fan fun i => nerveOver e (G i) =>
    exists_hom_of_parts α hα (b := s.pt.hom ≫ e.inv) (fun i => (s.proj i).left) fun i => by
      rw [← Over.w (s.proj i)]
      simp
  have hinv : ∀ {s : Fan fun i => nerveOver e (G i)} (m : s.pt ⟶ nerveOver e F),
      m.left ≫ Export.relativeNerve.proj F = s.pt.hom ≫ e.inv := fun m => by
    rw [← Over.w m]
    simp
  refine ⟨Fan.IsLimit.mk _ (fun s => Over.homMk (g s) ?_)
    (fun s i => Over.OverMorphism.ext (hg' s i))
    fun s m hm => Over.OverMorphism.ext (hom_ext_of_parts α hα (hinv m) (hg s) fun i => ?_)⟩
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ e.hom) (hg s)).trans (by simp))
  · exact (congrArg Over.Hom.left (hm i)).trans (hg' s i).symm

end InfinityCat.Monadicity

end
