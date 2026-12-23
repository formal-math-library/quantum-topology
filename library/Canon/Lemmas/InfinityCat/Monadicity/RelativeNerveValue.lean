/-
Values of a relative nerve pushed along chains.
-/
import Canon.Lemmas.InfinityCat.Monadicity.ConeLift
import Canon.Lemmas.InfinityCat.Monadicity.RelativeNerveFibre

/-!
# Values of relative nerves pushed along chains

A map into a relative nerve over one object is a map into the value there.  Pushed to the last
value along a chain through the object it is moved by the diagram.

## Main results

* `InfinityCat.Monadicity.exists_eq_comp_valueIncl`
* `InfinityCat.Monadicity.pushLast_valueIncl`
* `InfinityCat.Monadicity.pushEdge_zero`, `InfinityCat.Monadicity.pushEdge_one`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat.Monadicity

open Export (RelativeNerveSimplex relativeNerve)

noncomputable section

variable {I : Type u} [SmallCategory I] {F G : I ⥤ SSet.{u}} {n : SimplexCategory} {A : SSet.{u}}

/-- A map of relative nerves moves an included value by its component. -/
theorem valueIncl_nerveMapNat (α : F ⟶ G) (X : I) :
    valueIncl F X ≫ nerveMapNat α = α.app X ≫ valueIncl G X := by
  refine hom_ext (b := SSet.const (objVertex X)) rfl rfl fun k a => ?_
  refine (Family.ofHom_nerveMapNat α (valueIncl F X) (valueIncl_proj X) k a).trans ?_
  refine Eq.trans ?_ (Family.ofHom_comp (valueIncl G X) (valueIncl_proj X) (α.app X) k a).symm
  refine (congrArg ((α.app _).app (op k)) (congrArg (fun φ : Family _ F => φ.val k a)
    (constFamily F X).ofHom_toHom)).trans ?_
  exact (congrArg (fun φ : Family _ G => φ.val k ((α.app X).app (op k) a))
    (constFamily G X).ofHom_toHom).symm

/-- A map over one object factors through the value there. -/
theorem exists_eq_comp_valueIncl {X : I} (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = SSet.const (objVertex X)) :
    ∃ v : A ⟶ F.obj X, v ≫ valueIncl F X = σ := by
  let v : A ⟶ F.obj X :=
    { app := fun k => ↾fun a => (Family.ofHom σ h).val k.unop a
      naturality := fun k l f => ConcreteCategory.hom_ext _ _ fun a => by
        refine Eq.trans ?_ ((Family.ofHom σ h).compat f.unop a)
        change _ = (F.map (𝟙 X ≫ 𝟙 X)).app l _
        rw [Category.comp_id, F.map_id]
        rfl }
  refine ⟨v, hom_ext (b := SSet.const (objVertex X)) ?_ h fun k a => ?_⟩
  · rw [Category.assoc, valueIncl_proj, comp_const]
  · refine (Family.ofHom_comp _ (valueIncl_proj X) v k a).trans ?_
    exact congrArg (fun φ : Family _ F => φ.val k (v.app (op k) a))
      (constFamily F X).ofHom_toHom

/-- Two readings of the family of a map differ by the identification of last objects. -/
theorem Family.ofHom_congr {b b' : A ⟶ nerve I} (σ : A ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = b) (h' : σ ≫ Export.relativeNerve.proj F = b')
    (k : SimplexCategory) (a : A.obj (op k)) :
    (Family.ofHom σ h').val k a =
      (F.map (eqToHom (congrArg (fun c : A ⟶ nerve I => lastObj c a) (h.symm.trans h')))).app
        (op k) ((Family.ofHom σ h).val k a) := by
  subst h h'
  rw [eqToHom_refl, F.map_id]
  rfl

/-- The object at a vertex of a chain. -/
theorem lastObj_vertex (b : stdSimplex.obj n ⟶ nerve I) {v₀ : (stdSimplex.{u}.obj n) _⦋0⦌} {X : I}
    (hX : b.app _ v₀ = objVertex X) : X = lastObj b v₀ :=
  congrArg (fun c : ComposableArrows I 0 => c.obj (Fin.last 0)) hX.symm

/-- An included value, read over a vertex of a chain at its object, is pushed to the last value
by the diagram. -/
theorem pushLast_valueIncl_const (b : stdSimplex.obj n ⟶ nerve I)
    (v₀ : (stdSimplex.{u}.obj n) _⦋0⦌) (X : I) (hX : b.app _ v₀ = objVertex X)
    (h : valueIncl F X ≫ Export.relativeNerve.proj F = SSet.const v₀ ≫ b) :
    pushLast b (SSet.const v₀) (valueIncl F X) h = F.map (eqToHom (lastObj_vertex b hX) ≫
      toLast b v₀) := by
  have hX' := lastObj_vertex b hX
  ext ⟨k⟩ a
  refine (pushLast_app b _ _ h k a).trans ?_
  rw [Family.ofHom_congr (valueIncl F X) (valueIncl_proj X) h k a]
  refine (map_map_apply F _ _ _).trans ?_
  refine (congrArg ((F.map _).app (op k)) (congrArg (fun φ : Family _ F => φ.val k a)
    (constFamily F X).ofHom_toHom)).trans ?_
  refine congrArg (fun g : X ⟶ lastObj b (topSimplex n) => (F.map g).app (op k) a) ?_
  let ψ : k ⟶ ⦋0⦌ := SimplexCategory.const k ⦋0⦌ 0
  have hψ : lastTransition b ψ v₀ = eqToHom (lastObj_map b ψ v₀ |>.trans
      (congrArg (chainAt b v₀).obj (Subsingleton.elim (α := Fin 1) _ (Fin.last 0)))) := by
    have key : ∀ (i : Fin 1) (hi : i ≤ Fin.last 0),
        (chainAt b v₀).map (homOfLE hi) =
          eqToHom (congrArg (chainAt b v₀).obj (Subsingleton.elim i (Fin.last 0))) := by
      intro i hi
      obtain rfl := Subsingleton.elim i (Fin.last 0)
      exact (chainAt b v₀).map_id _
    rw [lastTransition, key, eqToHom_trans]
  have hb := lastTransition_toLast b ψ v₀
  rw [hψ] at hb
  change _ ≫ toLast b ((stdSimplex.{u}.obj n).map ψ.op v₀) = _
  rw [← hb]
  exact eqToHom_trans_assoc _ _ _

/-- A map into a value, read over a vertex of a chain at its object, is pushed to the last value
by the diagram. -/
theorem pushLast_valueIncl (b : stdSimplex.obj n ⟶ nerve I)
    (v₀ : (stdSimplex.{u}.obj n) _⦋0⦌) (X : I) (hX : b.app _ v₀ = objVertex X)
    (v : A ⟶ F.obj X)
    (h : (v ≫ valueIncl F X) ≫ Export.relativeNerve.proj F = SSet.const v₀ ≫ b) :
    pushLast b (SSet.const v₀) (v ≫ valueIncl F X) h =
      v ≫ F.map (eqToHom (lastObj_vertex b hX) ≫ toLast b v₀) := by
  have h₀ : valueIncl F X ≫ Export.relativeNerve.proj F = SSet.const v₀ ≫ b := by
    rw [valueIncl_proj, const_comp, hX]
  rw [← pushLast_valueIncl_const b v₀ X hX h₀]
  ext ⟨k⟩ a
  refine (pushLast_app b _ _ h k a).trans ?_
  refine Eq.trans ?_ (pushLast_app b _ _ h₀ k (v.app (op k) a)).symm
  rfl

/-! ### Pushing along one morphism -/

variable {X Y : I} (f : X ⟶ Y)

/-- The morphisms to the last object of the chain of one morphism. -/
theorem toLast_homEdge {k : SimplexCategory} (a : (stdSimplex.{u}.obj ⦋1⦌).obj (op k)) :
    toLast (SSet.yonedaEquiv.symm (homEdge f)) a =
      (homEdge f).map (homOfLE
        (Fin.le_last ((stdSimplex.objEquiv a).toOrderHom (Fin.last k.len)))) := by
  rw [toLast, lastTransition, eqToHom_trans_assoc]
  refine (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans ((Category.id_comp _).trans ?_)
  rfl

/-- A map over the edge of a morphism, pushed to the value at its target. -/
abbrev pushEdge {B : SSet.{u}} (g : B ⟶ Δ[1]) (σ : B ⟶ relativeNerve F)
    (h : σ ≫ Export.relativeNerve.proj F = g ≫ SSet.yonedaEquiv.symm (homEdge f)) : B ⟶ F.obj Y :=
  pushLast (SSet.yonedaEquiv.symm (homEdge f)) g σ h

/-- Over the source the pushed map is the image under the diagram. -/
theorem pushEdge_zero (v : A ⟶ F.obj X)
    (h : (v ≫ valueIncl F X) ≫ Export.relativeNerve.proj F =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) ≫ SSet.yonedaEquiv.symm (homEdge f)) :
    pushEdge f (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (v ≫ valueIncl F X) h = v ≫ F.map f := by
  refine (pushLast_valueIncl _ _ X (ComposableArrows.ext₀ rfl) v h).trans ?_
  refine congrArg (fun g : X ⟶ Y => v ≫ F.map g) ?_
  rw [toLast_homEdge]
  exact (congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans (Category.id_comp _)

/-- Over the target the pushed map is the given one. -/
theorem pushEdge_one (v : A ⟶ F.obj Y)
    (h : (v ≫ valueIncl F Y) ≫ Export.relativeNerve.proj F =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) ≫ SSet.yonedaEquiv.symm (homEdge f)) :
    pushEdge f (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (v ≫ valueIncl F Y) h = v := by
  refine (pushLast_valueIncl _ _ Y (ComposableArrows.ext₀ rfl) v h).trans ?_
  refine (congrArg (fun g : Y ⟶ Y => v ≫ F.map g) (a₂ := 𝟙 Y) ?_).trans
    ((congrArg (v ≫ ·) (F.map_id Y)).trans (Category.comp_id v))
  rw [toLast_homEdge]
  exact ((congrArg (· ≫ _) (eqToHom_refl _ rfl)).trans (Category.id_comp _)).trans
    ((homEdge f).map_id 1)

/-- Pushing an edge of the relative nerve to the value at the target. -/
abbrev pushedEdge (e : (relativeNerve F) _⦋1⦌)
    (he : (Export.relativeNerve.proj F).app _ e = homEdge f) : (F.obj Y) _⦋1⦌ :=
  SSet.yonedaEquiv (pushEdge f (𝟙 Δ[1]) (SSet.yonedaEquiv.symm e) (by
    rw [SSet.yonedaEquiv_symm_comp, he, Category.id_comp]))

end

end InfinityCat.Monadicity
