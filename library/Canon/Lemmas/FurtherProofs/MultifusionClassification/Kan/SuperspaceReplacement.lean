import Canon.HigherFusion.FusionTwo.Classification.Superspace
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Kan.MappingCylinder

/-!
# Kan replacements of a span of superspaces

A span of superspaces whose left leg is a weak equivalence becomes, up to homotopy and after Kan
replacement, a map from left to right.

## Main results

* `FurtherProofs.homotopic_of_equivariant`: equivariantly homotopic maps of superspaces are
  homotopic.
* `FurtherProofs.exists_kanReplacement_span`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherFusion

universe u

namespace FurtherProofs

/-- Maps of superspaces with a strictly equivariant homotopy between them are homotopic. -/
theorem homotopic_of_equivariant {V W : Superspace.{u}} [SSet.KanComplex W.X] {f g : V ⟶ W}
    (h : V.X ⊗ (Δ[1] : SSet.{u}) ⟶ W.X) (h₀ : SSet.ι₀ ≫ h = f.hom) (h₁ : SSet.ι₁ ≫ h = g.hom)
    (hG : ∀ (n : SimplexCategoryᵒᵖ) (z : BZTwo.{u}.X.obj n) (v : V.X.obj n)
      (s : (Δ[1] : SSet.{u}).obj n),
      h.app n (smulApp BZTwo.X V.X z v, s) = smulApp BZTwo.X W.X z (h.app n (v, s))) :
    Superspace.Homotopic f g := by
  let a : (Superspace.mapSpace V W) _⦋1⦌ :=
    ⟨{ app := fun c b => ↾fun p => h.app c (p.2, SSet.stdSimplex.objEquiv.symm b.unop)
       naturality := fun {c d} φ b => by
         ext p
         let q : (V.X ⊗ (Δ[1] : SSet.{u})).obj c := (p.2, SSet.stdSimplex.objEquiv.symm b.unop)
         exact ConcreteCategory.congr_hom (h.naturality φ) q },
      fun c b z p => hG c z p.2 _⟩
  refine SSet.π₀.sound { edge := a, src_eq := Subtype.ext ?_, tgt_eq := Subtype.ext ?_ }
  · refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h₀ c) p.2)
    refine congrArg (h.app c) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    change (SimplexCategory.δ (1 : Fin 2)).toOrderHom (b.unop.toOrderHom i) = 0
    rw [Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom i) 0]
    rfl
  · refine Functor.HomObj.ext (funext fun c => funext fun b => ?_)
    ext p
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ c) p.2)
    refine congrArg (h.app c) (Prod.ext rfl (SSet.stdSimplex.ext _ _ fun i => ?_))
    change (SimplexCategory.δ (0 : Fin 2)).toOrderHom (b.unop.toOrderHom i) = 1
    rw [Subsingleton.elim (α := Fin 1) (b.unop.toOrderHom i) 0]
    rfl

/-- In a span of superspaces `X ⟵ V ⟶ Y` whose left leg is a weak equivalence, `X` and `Y` have Kan
replacements with a map between them that agrees up to homotopy with the right leg. -/
theorem exists_kanReplacement_span {V X Y : Superspace.{u}} (f : V ⟶ X) (c : V ⟶ Y)
    (hf : IsEquivariantWeakEquivalence f) :
    ∃ (B W : Superspace.{u}) (_ : SSet.KanComplex B.X) (_ : SSet.KanComplex W.X) (v : X ⟶ B)
      (w : Y ⟶ W) (Br : B ⟶ W), IsEquivariantWeakEquivalence v ∧ IsEquivariantWeakEquivalence w ∧
        Superspace.Homotopic (f ≫ v ≫ Br) (c ≫ w) := by
  obtain ⟨P, x, y, h, h₀, h₁, hG, hy⟩ := ActionSimplex.exists_equivariant_homotopy f c hf
  obtain ⟨R, η, hR, hη⟩ := ActionSimplex.exists_functor_mod_anodyneExtensions BZTwo.{u}.X
  refine ⟨R.obj X, R.obj P, hR X, hR P, η.app X, y ≫ η.app P, R.map x, .of_anodyneExtensions (hη X),
    hy.comp (.of_anodyneExtensions (hη P)), ?_⟩
  have := hR P
  refine homotopic_of_equivariant (h ≫ (η.app P).hom) ?_ ?_ fun n z v s => ?_
  · rw [← Category.assoc, h₀]
    exact congrArg Mod.Hom.hom (show (f ≫ x) ≫ η.app P = f ≫ η.app X ≫ R.map x by
      rw [Category.assoc, ← η.naturality]; rfl)
  · rw [← Category.assoc, h₁]
    exact congrArg Mod.Hom.hom (Category.assoc c y (η.app P))
  · exact (congrArg ((η.app P).hom.app n) (hG n z v s)).trans
      ((isModHom_iff_smulApp _ _ _ (η.app P).hom).1 inferInstance n z _)

end FurtherProofs
