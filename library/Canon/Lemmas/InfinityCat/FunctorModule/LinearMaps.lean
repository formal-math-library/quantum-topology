import Canon.AlgebraicTopology.Quasicategory.LeftFibration
import Canon.Lemmas.InfinityCat.FunctorModule.Map
import Canon.Lemmas.InfinityCat.LeftModuleConservative

/-!
# Simplices of symmetric monoidal functors act on modules

Let `B` and `C` be symmetric monoidal infinity-categories under `V`.  The simplices of the
infinity-category of maps from `B` to `C`, over pointed finite sets and under `V`, whose vertices
are symmetric monoidal functors give simplices of maps from `B` to `C` as modules over `V`.

See more: Lurie, *Higher algebra*, Sections 4.5.1 and 4.8.4.

## Main definitions and results

* `InfinityCat.functorModule.linearMaps`: the simplices of symmetric monoidal functors under `V`.
* `InfinityCat.functorModule.overMaps`: they act on modules, over the marked sets and over `V`.
* `InfinityCat.functorModule.overMaps_id`, `InfinityCat.functorModule.overMaps_comp`: the action
  is strictly functorial.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open SimplicialCategory (sHom sHomComp homEquiv')

namespace InfinityCat

/-- Composition with a vertex of the maps is the application of the functor. -/
theorem sHomComp_homEquiv' {B C K : SSet.{u}} (v : ((ihom K).obj B) _⦋0⦌) (F : B ⟶ C) :
    (sHomComp K B C).app (op ⦋0⦌)
      (show (sHom K B ⊗ sHom B C : SSet.{u}).obj (op ⦋0⦌) from (v, homEquiv' B C F)) =
        ((ihom K).map F).app _ v := rfl

/-- A simplex of a pullback is determined by its components. -/
theorem pullback_ext {X Y Z : SSet.{u}} {f : X ⟶ Z} {g : Y ⟶ Z} {n : SimplexCategoryᵒᵖ}
    {x y : (pullback f g).obj n} (h₁ : (pullback.fst f g).app n x = (pullback.fst f g).app n y)
    (h₂ : (pullback.snd f g).app n x = (pullback.snd f g).app n y) : x = y := by
  refine yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · exact yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using h₁)
  · exact yonedaEquiv.injective (by simpa [yonedaEquiv_comp] using h₂)

namespace functorModule

variable {V W B C D : SSet.{u}} (qB : B ⟶ NFin.{u}) (qC : C ⟶ NFin.{u}) (qD : D ⟶ NFin.{u})
  (fB : V ⟶ B) (fC : V ⟶ C) (fD : V ⟶ D)

/-- The simplices of maps, over pointed finite sets and under `V`, all of whose vertices are
symmetric monoidal functors. -/
def linearMaps : (sHom B C).Subcomplex where
  obj d := {σ | (∀ m g, σ.app m g ≫ qC.app m = qB.app m) ∧
    (∀ m g, fB.app m ≫ σ.app m g = fC.app m) ∧
    ∀ v : ⦋0⦌ ⟶ d.unop, IsSymMonFunctor qB qC ((homEquiv' B C).symm ((sHom B C).map v.op σ))}
  map {d d'} f σ hσ := ⟨fun m g => hσ.1 _ _, fun m g => hσ.2.1 _ _, fun v => by
    have := hσ.2.2 (v ≫ f.unop)
    rwa [op_comp, Functor.map_comp_apply] at this⟩

/-- The action on edges. -/
noncomputable def arrowAction :
    functorModule qB fB ⊗ (linearMaps qB qC fB fC : SSet.{u}) ⟶ (ihom (Δ[1] : SSet.{u})).obj C :=
  ((pullback.fst _ _ ≫ selfModule.arrow qB) ⊗ₘ (linearMaps qB qC fB fC).ι) ≫ sHomComp Δ[1] B C

theorem range_arrowAction_le :
    Subcomplex.range (arrowAction qB qC fB fC) ≤ coCartesianArrows qC := by
  refine range_le_fullSubcomplex _ ?_
  rintro ⟨x, ⟨σ, hσ⟩⟩
  have h : IsSymMonFunctor qB qC ((homEquiv' B C).symm σ) := by simpa using hσ.2.2 (𝟙 _)
  change IsCoCartesianEdge qC (ihomEdge ((sHomComp Δ[1] B C).app _
    (show (sHom Δ[1] B ⊗ sHom B C : SSet.{u}).obj (op ⦋0⦌) from
      ((pullback.fst _ _ ≫ selfModule.arrow qB).app _ x, σ))))
  rw [← (homEquiv' B C).apply_symm_apply σ, sHomComp_homEquiv', ihomEdge_ihomMap]
  refine h.2 _ ?_
  exact (vertex_mem_fullSubcomplex_iff _).1
    ((pullback.fst _ _ ≫ pullback.fst _ _ : functorModule qB fB ⟶ _).app _ x).2

theorem arrowAction_comp :
    arrowAction qB qC fB fC ≫ (ihom (Δ[1] : SSet.{u})).map qC =
      fst _ _ ≫ pullback.fst _ _ ≫ selfModule.arrow qB ≫ (ihom (Δ[1] : SSet.{u})).map qB := by
  ext d ⟨x, σ⟩
  apply Functor.functorHom_ext
  intro m g
  exact congrArg (((selfModule.arrow qB).app _ ((pullback.fst _ _ :
    functorModule qB fB ⟶ _).app _ x)).app m g ≫ ·) (σ.2.1 m g)

theorem arrowAction_end :
    arrowAction qB qC fB fC ≫ arrowEnd C 1 = fst _ _ ≫ toAlgebra qB fB ≫ fC := by
  ext d ⟨x, σ⟩
  have h₁ := ConcreteCategory.congr_hom (congr_app
    (pullback.condition : pullback.fst (selfModule.toAlgebra qB) fB ≫ _ = _) d) x
  have h₂ := ConcreteCategory.congr_hom (σ.2.2.1 d (𝟙 d)) ((toAlgebra qB fB).app d x)
  exact (congrArg (σ.1.app d (𝟙 d)) h₁).trans h₂

/-- The action on the module over itself. -/
noncomputable def selfAction :
    functorModule qB fB ⊗ (linearMaps qB qC fB fC : SSet.{u}) ⟶ selfModule qC :=
  pullback.lift (Subcomplex.lift _ (range_arrowAction_le qB qC fB fC)) (fst _ _ ≫ toBase qB fB) (by
    rw [Subcomplex.lift_ι_assoc, arrowAction_comp, toBase]
    simp only [Category.assoc]
    refine congrArg (fst _ _ ≫ pullback.fst _ _ ≫ ·) ?_
    rw [selfModule.arrow, Category.assoc]
    exact pullback.condition)

/-- Simplices of symmetric monoidal functors act on modules. -/
noncomputable def action :
    functorModule qB fB ⊗ (linearMaps qB qC fB fC : SSet.{u}) ⟶ functorModule qC fC :=
  pullback.lift (selfAction qB qC fB fC) (fst _ _ ≫ toAlgebra qB fB) (by
    rw [selfModule.toAlgebra, selfModule.arrow, selfAction, Category.assoc,
      pullback.lift_fst_assoc, Subcomplex.lift_ι_assoc, arrowAction_end, Category.assoc])

variable {qB qC qD fB fC fD}

section

variable {m : SimplexCategoryᵒᵖ} (x : (functorModule qB fB).obj m)
  (σ : (linearMaps qB qC fB fC : SSet.{u}).obj m)

/-- The action keeps the marked sets. -/
theorem toBase_action :
    (toBase qC fC).app m ((action qB qC fB fC).app m (x, σ)) = (toBase qB fB).app m x := by
  have h : action qB qC fB fC ≫ toBase qC fC = fst _ _ ≫ toBase qB fB := by
    rw [action, toBase, pullback.lift_fst_assoc, selfAction, selfModule.toBase, pullback.lift_snd]
  exact ConcreteCategory.congr_hom (congr_app h m)
    (show (functorModule qB fB ⊗ (linearMaps qB qC fB fC : SSet.{u})).obj m from (x, σ))

/-- The action keeps the families that act. -/
theorem toAlgebra_action :
    (toAlgebra qC fC).app m ((action qB qC fB fC).app m (x, σ)) = (toAlgebra qB fB).app m x := by
  have h : action qB qC fB fC ≫ toAlgebra qC fC = fst _ _ ≫ toAlgebra qB fB :=
    pullback.lift_snd _ _ _
  exact ConcreteCategory.congr_hom (congr_app h m)
    (show (functorModule qB fB ⊗ (linearMaps qB qC fB fC : SSet.{u})).obj m from (x, σ))

/-- The action applies the functors to the edges of tuples. -/
theorem arrow_action :
    (pullback.fst _ _ ≫ selfModule.arrow qC : functorModule qC fC ⟶ _).app m
        ((action qB qC fB fC).app m (x, σ)) =
      (sHomComp Δ[1] B C).app m ((pullback.fst _ _ ≫ selfModule.arrow qB :
        functorModule qB fB ⟶ _).app m x, σ.1) := by
  have h : action qB qC fB fC ≫ pullback.fst _ _ ≫ selfModule.arrow qC =
      arrowAction qB qC fB fC := by
    rw [action, pullback.lift_fst_assoc, selfAction, selfModule.arrow, pullback.lift_fst_assoc,
      Subcomplex.lift_ι]
  exact ConcreteCategory.congr_hom (congr_app h m)
    (show (functorModule qB fB ⊗ (linearMaps qB qC fB fC : SSet.{u})).obj m from (x, σ))

/-- A simplex of a module is determined by its edge of tuples, its marked set and its family that
acts. -/
theorem ext {x y : (functorModule qB fB).obj m}
    (h₁ : (pullback.fst _ _ ≫ selfModule.arrow qB : functorModule qB fB ⟶ _).app m x =
      (pullback.fst _ _ ≫ selfModule.arrow qB : functorModule qB fB ⟶ _).app m y)
    (h₂ : (toBase qB fB).app m x = (toBase qB fB).app m y)
    (h₃ : (toAlgebra qB fB).app m x = (toAlgebra qB fB).app m y) : x = y :=
  pullback_ext (pullback_ext (Subtype.ext h₁) h₂) h₃

end

/-- The action as a map to the maps over the marked sets and over any `W` that `V` maps to. -/
noncomputable def overMaps (e : V ⟶ W) : (linearMaps qB qC fB fC : SSet.{u}) ⟶
    sHom (Over.mk (lift (toBase qB fB) (toAlgebra qB fB ≫ e)))
      (Over.mk (lift (toBase qC fC) (toAlgebra qC fC ≫ e))) :=
  Subfunctor.lift (F := sHom (functorModule qB fB) (functorModule qC fC))
    (MonoidalClosed.curry (action qB qC fB fC)) (by
      rintro n _ ⟨σ, rfl⟩ m f
      ext x
      exact Prod.ext (toBase_action x _) (congrArg (e.app m) (toAlgebra_action x _)))

/-- A symmetric monoidal functor under `V` is a member. -/
theorem homEquiv'_mem_linearMaps {h : B ⟶ C} (hh : IsSymMonFunctor qB qC h) (w : fB ≫ h = fC) :
    homEquiv' B C h ∈ (linearMaps qB qC fB fC).obj (op ⦋0⦌) := by
  refine ⟨fun m _ => congr_app hh.1 m, fun m _ => congr_app w m, fun v => ?_⟩
  have hv : v = 𝟙 _ := Subsingleton.elim _ _
  subst hv
  rwa [op_id, Functor.map_id_apply, Equiv.symm_apply_apply]

/-- A symmetric monoidal functor under `V` acts as the map of modules that it gives. -/
theorem overMaps_homEquiv' (e : V ⟶ W) {h : B ⟶ C} (hh : IsSymMonFunctor qB qC h)
    (w : fB ≫ h = fC) :
    (overMaps e).app (op ⦋0⦌) ⟨homEquiv' B C h, homEquiv'_mem_linearMaps hh w⟩ =
      homEquiv' (Over.mk (lift (toBase qB fB) (toAlgebra qB fB ≫ e)))
        (Over.mk (lift (toBase qC fC) (toAlgebra qC fC ≫ e)))
        (Over.homMk (map hh w) (by
          simp [comp_lift, map_toBase, map_toAlgebra_assoc])) := by
  have hm : map hh w ≫ pullback.fst _ _ ≫ selfModule.arrow qC =
      (pullback.fst _ _ ≫ selfModule.arrow qB) ≫ (ihom (Δ[1] : SSet.{u})).map h := by
    rw [map, pullback.lift_fst_assoc, Category.assoc, selfModule.map_arrow, Category.assoc]
  refine Subtype.ext (Functor.HomObj.ext ?_)
  funext m f
  ext x
  exact ext
    ((arrow_action x _).trans (ConcreteCategory.congr_hom (congr_app hm m) x).symm)
    ((toBase_action x _).trans (ConcreteCategory.congr_hom (congr_app (map_toBase hh w) m) x).symm)
    ((toAlgebra_action x _).trans
      (ConcreteCategory.congr_hom (congr_app (map_toAlgebra hh w) m) x).symm)

/-- The identity is a member. -/
theorem id_mem_linearMaps : homEquiv' B B (𝟙 B) ∈ (linearMaps qB qB fB fB).obj (op ⦋0⦌) := by
  refine ⟨fun _ _ => Category.id_comp _, fun _ _ => Category.comp_id _, fun v => ?_⟩
  have hv : v = 𝟙 _ := Subsingleton.elim _ _
  subst hv
  rw [op_id, Functor.map_id_apply, Equiv.symm_apply_apply]
  exact ⟨Category.id_comp _, fun _ h => h⟩

/-- Composites of members are members. -/
theorem comp_mem_linearMaps {d : SimplexCategoryᵒᵖ} {a : (sHom B C).obj d} {b : (sHom C D).obj d}
    (ha : a ∈ (linearMaps qB qC fB fC).obj d) (hb : b ∈ (linearMaps qC qD fC fD).obj d) :
    (sHomComp B C D).app d (a, b) ∈ (linearMaps qB qD fB fD).obj d := by
  refine ⟨fun m g => ?_, fun m g => ?_, fun v => ?_⟩
  · exact (congrArg (a.app m g ≫ ·) (hb.1 m g)).trans (ha.1 m g)
  · exact (congrArg (· ≫ b.app m g) (ha.2.1 m g)).trans (hb.2.1 m g)
  · have h := NatTrans.naturality_apply (sHomComp B C D) v.op
      (show (sHom B C ⊗ sHom C D : SSet.{u}).obj d from (a, b))
    have hF : IsSymMonFunctor qB qD ((homEquiv' B C).symm ((sHom B C).map v.op a) ≫
        (homEquiv' C D).symm ((sHom C D).map v.op b)) :=
      ⟨by rw [Category.assoc, (hb.2.2 v).1, (ha.2.2 v).1],
        fun e he => (hb.2.2 v).2 _ ((ha.2.2 v).2 e he)⟩
    rw [← (homEquiv' B D).symm_apply_apply (_ ≫ _), CoherentNerve.homEquiv'_comp,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hF
    exact h ▸ hF

/-- The identity acts as the identity. -/
theorem overMaps_id (e : V ⟶ W) :
    (overMaps (qB := qB) (qC := qB) (fB := fB) (fC := fB) e).app (op ⦋0⦌)
        ⟨homEquiv' B B (𝟙 B), id_mem_linearMaps⟩ =
      homEquiv' (Over.mk (lift (toBase qB fB) (toAlgebra qB fB ≫ e))) _ (𝟙 _) := by
  refine Subtype.ext (Functor.HomObj.ext ?_)
  funext m f
  ext x
  exact ext (arrow_action x _) (toBase_action x _) (toAlgebra_action x _)

/-- Composites act as composites. -/
theorem overMaps_comp (e : V ⟶ W) {d : SimplexCategoryᵒᵖ}
    (a : (linearMaps qB qC fB fC : SSet.{u}).obj d)
    (b : (linearMaps qC qD fC fD : SSet.{u}).obj d) :
    (overMaps e).app d (⟨(sHomComp B C D).app d (a.1, b.1), comp_mem_linearMaps a.2 b.2⟩ :
        (linearMaps qB qD fB fD : SSet.{u}).obj d) =
      (sHomComp _ _ _).app d ((overMaps e).app d a, (overMaps e).app d b) := by
  refine Subtype.ext (Functor.HomObj.ext ?_)
  funext m f
  ext x
  refine ext ((arrow_action x _).trans (Eq.trans ?_ (arrow_action _ _).symm))
    ((toBase_action x _).trans ((toBase_action _ _).trans (toBase_action x _)).symm)
    ((toAlgebra_action x _).trans ((toAlgebra_action _ _).trans (toAlgebra_action x _)).symm)
  exact congrArg (fun t => (sHomComp Δ[1] C D).app m
    (t, ((linearMaps qC qD fC fD).toSSet.map f b).1))
    (arrow_action x ((linearMaps qB qC fB fC).toSSet.map f a)).symm

end functorModule

end InfinityCat
