import Mathlib.Algebra.Homology.ShortComplex.Exact
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# Moving a splitting of the unit of a monad along equivalences

If two adjunctions correspond under equivalences of their categories and the unit of the monad of
the first extends to pointwise split short sequences, then so does that of the second.  This is
how the splitting found in monoidal homotopy categories gives the one for the homotopy categories
of the underlying infinity-categories.

## Main results

* `IntegralTransform.exists_splitting_unit_of_equivalence`
-/

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

open CategoryTheory Limits

noncomputable section

namespace IntegralTransform

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {C' : Type u₃} [Category.{v₃} C'] {D' : Type u₄} [Category.{v₄} D']

/-- **A splitting of the unit of a monad moves along equivalences**: let `F' ⊣ G'` correspond to
`F ⊣ G` under the equivalences `e` and `e'`, the first additive.  A splitting of the unit of
`F ⋙ G` with quotient `N` gives one of the unit of `F' ⋙ G'` with the conjugate quotient. -/
theorem exists_splitting_unit_of_equivalence [Preadditive C] [Preadditive C'] (e : C' ≌ C)
    [e.inverse.Additive] (e' : D' ≌ D) {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G)
    {F' : C' ⥤ D'} {G' : D' ⥤ C'} (adj' : F' ⊣ G') (i : F' ⋙ e'.functor ≅ e.functor ⋙ F)
    {N : C ⥤ C} (q : F ⋙ G ⟶ N) (w : ∀ X, adj.unit.app X ≫ q.app X = 0)
    (hS : ∀ X, Nonempty (ShortComplex.mk _ _ (w X)).Splitting) :
    ∃ (q' : F' ⋙ G' ⟶ e.functor ⋙ N ⋙ e.inverse)
      (w' : ∀ X, adj'.unit.app X ≫ q'.app X = 0),
      ∀ X, Nonempty (ShortComplex.mk _ _ (w' X)).Splitting := by
  let A : F' ⋙ e'.functor ⊣ e'.inverse ⋙ G' := adj'.comp e'.toAdjunction
  let B : e.functor ⋙ F ⊣ G ⋙ e.inverse := e.toAdjunction.comp adj
  let B' : F' ⋙ e'.functor ⊣ G ⋙ e.inverse := B.ofNatIsoLeft i.symm
  let θ := Adjunction.rightAdjointUniq A B'
  -- the monad of `adj'` against that of `adj` between the equivalences
  let Θ : ∀ X, G'.obj (F'.obj X) ≅ e.inverse.obj (G.obj (F.obj (e.functor.obj X))) := fun X =>
    G'.mapIso (e'.unitIso.app (F'.obj X)) ≪≫ θ.app _ ≪≫
      e.inverse.mapIso (G.mapIso (i.app X))
  have hΘ : ∀ X, adj'.unit.app X ≫ (Θ X).hom =
      e.unitIso.hom.app X ≫ e.inverse.map (adj.unit.app (e.functor.obj X)) := by
    intro X
    have h := congr_app (Adjunction.unit_rightAdjointUniq_hom A B') X
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app] at h
    have hA : A.unit.app X = adj'.unit.app X ≫ G'.map (e'.unitIso.hom.app (F'.obj X)) := by
      simp [A, Adjunction.comp_unit_app]
    have hB : B'.unit.app X = e.unitIso.hom.app X ≫
        e.inverse.map (adj.unit.app (e.functor.obj X)) ≫ e.inverse.map (G.map (i.inv.app X)) := by
      simp [B', B, Adjunction.comp_unit_app, Adjunction.ofNatIsoLeft_unit]
    rw [hA, hB, Category.assoc] at h
    simp only [Θ, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom]
    rw [reassoc_of% h, ← e.inverse.map_comp (G.map _), ← G.map_comp, Iso.inv_hom_id_app]
    erw [G.map_id, e.inverse.map_id, Category.comp_id]
  let q' : F' ⋙ G' ⟶ e.functor ⋙ N ⋙ e.inverse :=
    { app := fun X => (Θ X).hom ≫ e.inverse.map (q.app (e.functor.obj X))
      naturality := fun X Y f => by
        have hq := congrArg e.inverse.map (q.naturality (e.functor.map f))
        have hθ := θ.hom.naturality (e'.functor.map (F'.map f))
        have hu := congrArg G'.map (e'.unitIso.hom.naturality (F'.map f))
        have hi := congrArg (fun m => e.inverse.map (G.map m)) (i.hom.naturality f)
        simp only [Functor.comp_obj, Functor.comp_map, Functor.id_map,
          Functor.map_comp] at hq hθ hu hi
        simp only [Θ, Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom,
          Category.assoc]
        rw [reassoc_of% hu, reassoc_of% hθ, reassoc_of% hi, hq] }
  have w' : ∀ X, adj'.unit.app X ≫ q'.app X = 0 := fun X => by
    rw [show q'.app X = (Θ X).hom ≫ e.inverse.map (q.app (e.functor.obj X)) from rfl,
      reassoc_of% hΘ X, ← e.inverse.map_comp, w, e.inverse.map_zero, comp_zero]
  refine ⟨q', w', fun X => ?_⟩
  obtain ⟨S⟩ := hS (e.functor.obj X)
  refine ⟨(S.map e.inverse).ofIso
    (ShortComplex.isoMk (e.unitIso.app X).symm (Θ X).symm (Iso.refl _) ?_ ?_)⟩
  · show e.unitIso.inv.app X ≫ adj'.unit.app X =
      e.inverse.map (adj.unit.app (e.functor.obj X)) ≫ (Θ X).inv
    rw [Iso.eq_comp_inv, Category.assoc, hΘ X, Iso.inv_hom_id_app_assoc]
  · show (Θ X).inv ≫ (Θ X).hom ≫ e.inverse.map (q.app (e.functor.obj X)) =
      e.inverse.map (q.app (e.functor.obj X)) ≫ 𝟙 _
    rw [Iso.inv_hom_id_assoc, Category.comp_id]

end IntegralTransform
