import Canon.HigherCat.EquivariantWeakEquivalence
import Canon.Lemmas.CobordismProgram.SequentialTelescope
import Canon.Lemmas.HigherCat.RowPresentationInvariance
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.EquivariantReplacement

/-!
# Equivariant mapping cylinders

For equivariant maps `f : V ⟶ X` and `c : V ⟶ Y` of simplicial sets with an action of a simplicial
monoid there is a simplicial set with an action that receives `X`, `Y` and an equivariant homotopy
between the two composites from `V`.  If `f` is a weak equivalence, so is the map from `Y`.

## Main definitions

* `FurtherProofs.ActionSimplex.prism V`: the product with the interval.
* `FurtherProofs.ActionSimplex.prismEnd V i`: the inclusion of an end.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat Limits

universe u

namespace FurtherProofs

namespace ActionSimplex

variable {G : SSet.{u}} [MonObj G]

/-- The product of a presheaf with the interval, on which `G` acts trivially. -/
def prism (V : (ActionSimplex G)ᵒᵖ ⥤ Type u) : (ActionSimplex G)ᵒᵖ ⥤ Type u where
  obj n := V.obj n × (Δ[1] : SSet.{u}).obj (op n.unop.of)
  map p := ↾fun x => (V.map p x.1, (Δ[1] : SSet.{u}).map p.unop.2.op x.2)
  map_id n := by
    ext x
    · exact V.map_id_apply n x.1
    · exact (Δ[1] : SSet.{u}).map_id_apply (op n.unop.of) x.2
  map_comp p q := by
    ext x
    · exact V.map_comp_apply p q x.1
    · exact (Δ[1] : SSet.{u}).map_comp_apply p.unop.2.op q.unop.2.op x.2

/-- The inclusion of an end of the product with the interval. -/
def prismEnd (V : (ActionSimplex G)ᵒᵖ ⥤ Type u) (i : Fin 2) : V ⟶ prism V where
  app n := ↾fun x => (x, (SSet.const (X := (underlying G).obj V)
    (SSet.stdSimplex.obj₀Equiv.symm i)).app (op n.unop.of) x)

/-- The inclusion of an end of the product with the interval is an anodyne extension. -/
theorem anodyneExtensions_prismEnd (V : (ActionSimplex G)ᵒᵖ ⥤ Type u) (i : Fin 2) :
    SSet.anodyneExtensions ((underlying G).map (prismEnd V i)) :=
  CobordismProgram.anodyne_lift_id_const ((underlying G).obj V) i

/-- The double mapping cylinder of two equivariant maps. -/
theorem exists_prism_homotopy {V X Y : (ActionSimplex G)ᵒᵖ ⥤ Type u} (f : V ⟶ X) (c : V ⟶ Y)
    (hf : IsWeakEquivalence ((underlying G).map f)) :
    ∃ (P : (ActionSimplex G)ᵒᵖ ⥤ Type u) (x : X ⟶ P) (y : Y ⟶ P) (H : prism V ⟶ P),
      prismEnd V 0 ≫ H = f ≫ x ∧ prismEnd V 1 ≫ H = c ≫ y ∧
        IsWeakEquivalence ((underlying G).map y) := by
  classical
  have sq := IsPushout.of_hasPushout (prismEnd V 0) f
  have hend (i : Fin 2) := IsWeakEquivalence.of_anodyneExtensions (anodyneExtensions_prismEnd V i)
  have hinr : IsWeakEquivalence ((underlying G).map (pushout.inr (prismEnd V 0) f)) :=
    .of_anodyneExtensions (MorphismProperty.of_isPushout (sq.map (underlying G)).flip
      (anodyneExtensions_prismEnd V 0))
  have hinl : IsWeakEquivalence ((underlying G).map (pushout.inl (prismEnd V 0) f)) := by
    refine (hend 0).of_comp_left ?_
    rw [← Functor.map_comp, pushout.condition, Functor.map_comp]
    exact hf.comp hinr
  let j : V ⟶ pushout (prismEnd V 0) f := prismEnd V 1 ≫ pushout.inl _ _
  have hj : IsWeakEquivalence ((underlying G).map j) := by
    rw [Functor.map_comp]
    exact (hend 1).comp hinl
  have hm : Mono ((underlying G).map j) := by
    refine @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n =>
      (mono_iff_injective _).2 fun v w h => ?_
    let n' : (ActionSimplex G)ᵒᵖ := op ⟨n.unop⟩
    let top : (Δ[1] : SSet.{u}).obj n := ((prismEnd V 1).app n' v).2
    have hne (x : V.obj n') : ((prismEnd V 0).app n' x).2 ≠ top := fun e =>
      absurd (congrArg (fun s => SSet.stdSimplex.asOrderHom s 0) e) (zero_ne_one (α := Fin 2))
    let d : (pushout (prismEnd V 0) f).obj n' ⟶ Option (V.obj n') :=
      (sq.map ((evaluation _ _).obj n')).desc (↾fun x => if x.2 = top then some x.1 else none)
        (↾fun _ => none) (ConcreteCategory.hom_ext _ _ fun x => if_neg (hne x))
    have hd (x : V.obj n') : d (j.app n' x) = some x :=
      (ConcreteCategory.congr_hom ((sq.map ((evaluation _ _).obj n')).inl_desc _ _ _)
        ((prismEnd V 1).app n' x)).trans (if_pos rfl)
    exact Option.some_injective _ ((hd v).symm.trans ((congrArg d h).trans (hd w)))
  have sq' := IsPushout.of_hasPushout j c
  refine ⟨pushout j c, pushout.inr _ _ ≫ pushout.inl j c, pushout.inr j c,
    pushout.inl _ _ ≫ pushout.inl j c, ?_, ?_, ?_⟩
  · rw [pushout.condition_assoc]
  · rw [← Category.assoc]
    exact pushout.condition
  · exact isWeakEquivalence_inr_of_isPushout (sq'.map (underlying G)) hj

instance isIso_toPresheafToModIso_hom_app (X : Mod SSet.{u} G) :
    IsIso ((toPresheafToModIso G).hom.app X).hom :=
  inferInstanceAs (IsIso ((Mod.forget G).map ((toPresheafToModIso G).hom.app X)))

instance isIso_toPresheafToModIso_inv_app (X : Mod SSet.{u} G) :
    IsIso ((toPresheafToModIso G).inv.app X).hom :=
  inferInstanceAs (IsIso ((Mod.forget G).map ((toPresheafToModIso G).inv.app X)))

/-- For equivariant maps `f : V ⟶ X` and `c : V ⟶ Y` with `f` a weak equivalence there are an
equivariant weak equivalence `Y ⟶ P` and an equivariant map `X ⟶ P` with an equivariant homotopy
between the composites from `V`. -/
theorem exists_equivariant_homotopy {V X Y : Mod SSet.{u} G} (f : V ⟶ X) (c : V ⟶ Y)
    (hf : IsEquivariantWeakEquivalence f) :
    ∃ (P : Mod SSet.{u} G) (x : X ⟶ P) (y : Y ⟶ P) (h : V.X ⊗ (Δ[1] : SSet.{u}) ⟶ P.X),
      SSet.ι₀ ≫ h = (f ≫ x).hom ∧ SSet.ι₁ ≫ h = (c ≫ y).hom ∧
        (∀ (n : SimplexCategoryᵒᵖ) (g : G.obj n) (v : V.X.obj n) (s : (Δ[1] : SSet.{u}).obj n),
          h.app n (smulApp G V.X g v, s) = smulApp G P.X g (h.app n (v, s))) ∧
        IsEquivariantWeakEquivalence y := by
  have hf' : IsWeakEquivalence ((underlying G).map ((toPresheaf G).map f)) := by
    have e : (underlying G).map ((toPresheaf G).map f) ≫ ((toPresheafToModIso G).hom.app X).hom =
        ((toPresheafToModIso G).hom.app V).hom ≫ f.hom :=
      congrArg Mod.Hom.hom ((toPresheafToModIso G).hom.naturality f)
    exact .of_comp_right (g := ((toPresheafToModIso G).hom.app X).hom)
      (@isWeakEquivalence_of_isIso _ _ _ (isIso_toPresheafToModIso_hom_app X))
      (e ▸ (isWeakEquivalence_of_isIso ((toPresheafToModIso G).hom.app V).hom).comp hf)
  obtain ⟨P, x, y, H, h₀, h₁, hy⟩ := exists_prism_homotopy ((toPresheaf G).map f)
    ((toPresheaf G).map c) hf'
  refine ⟨(toMod G).obj P, (toPresheafToModIso G).inv.app X ≫ (toMod G).map x,
    (toPresheafToModIso G).inv.app Y ≫ (toMod G).map y,
    ((toPresheafToModIso G).inv.app V).hom ▷ _ ≫ (underlying G).map H, ?_, ?_, ?_, ?_⟩
  · ext n v
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₀ (op ⟨n.unop⟩)) v
  · ext n v
    exact ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⟨n.unop⟩)) v
  · intro n g v s
    let q : (prism ((toPresheaf G).obj V)).obj (op ((inclusion G).obj n.unop)) := (v, s)
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (H.naturality (ofSimplex g).op) q)
    refine congrArg (H.app (op ⟨n.unop⟩)) (Prod.ext ?_ ?_)
    · exact congrArg (smulApp G V.X g) (V.X.map_id_apply n v).symm
    · exact ((Δ[1] : SSet.{u}).map_id_apply n s).symm
  · exact (isWeakEquivalence_of_isIso ((toPresheafToModIso G).inv.app Y).hom).comp hy

end ActionSimplex

end FurtherProofs
