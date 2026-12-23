/-
The family of a visit at a fusion vertex as moves of a point.
-/
import Canon.Lemmas.LatticeConjectures.Modular.FusionVisitCups

/-!
# A visit at a fusion vertex as moves of a point

In the labels of its points a visit at a fusion vertex creates two opposite points, the end being
the one that runs against the string, undoes the walk and annihilates the end with the point at
which it leaves.  No scalar remains of the renamings.

## Main definitions

* `LatticeConjectures.Modular.pointEnter`, `LatticeConjectures.Modular.pointLeave`: the entry and
  the exit.

## Main results

* `LatticeConjectures.Modular.fusionVisitFamily_app`.
-/

open CategoryTheory MonoidalCategory BraidSlide FusionTheory FusionTheory.SplittingVertex

universe u

namespace LatticeConjectures.Modular

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- The end brought into the word of the legs from the entering point. -/
noncomputable def pointEnter (s : M) : ∀ (i : Leg) (A X : T.Obj),
    exitObj T s i .root ⊗ (A ⊗ X) ⟶
      insWord (simpleObj T (T.dual s)) [exitObj T s i .fst ⊗ A, exitObj T s i .snd ⊗ X]
        (gap (i, true))
  | .root, A, X => simpleObj T (T.dual s) ◁ ((λ_ A).inv ⊗ₘ ((λ_ X).inv ≫ (ρ_ _).inv))
  | .fst, A, X => (λ_ _).hom ≫ cupInsert (s, false) A ▷ X ≫ (α_ _ _ _).hom ≫
      simpleObj T (T.dual s) ◁ (_ ◁ ((λ_ X).inv ≫ (ρ_ _).inv))
  | .snd, A, X => (λ_ _).hom ≫
      ((λ_ A).inv ⊗ₘ (cupInsert (s, false) X ≫ simpleObj T (T.dual s) ◁ (ρ_ _).inv))

/-- The end joined to the bundle of the leaving point. -/
noncomputable def pointLeave (s : M) : ∀ (o : Leg) (A X : T.Obj),
    entryObj T s o .root ⊗ insWord (simpleObj T (T.dual s)) [A, X] (gap (o, true)) ⟶
      (entryObj T s o .fst ⊗ A) ⊗ (entryObj T s o .snd ⊗ X)
  | .root, A, X => (α_ _ _ _).inv ≫ adjointHom (cup (s, true)) ▷ _ ≫ (λ_ _).hom ≫
      ((λ_ A).inv ⊗ₘ ((ρ_ X).hom ≫ (λ_ X).inv))
  | .fst, _, X => (λ_ _).hom ≫ (α_ _ _ _).inv ≫ _ ◁ ((ρ_ X).hom ≫ (λ_ X).inv)
  | .snd, A, X => (λ_ _).hom ≫ ((λ_ A).inv ⊗ₘ simpleObj T (T.dual s) ◁ (ρ_ X).hom)

/-- The entry of the dual string renamed is the entry of the point. -/
theorem rename_comp_enter (s : M) : ∀ (i : Leg) (A X : T.Obj),
    renameEntry T s i .root ▷ (A ⊗ X) ≫ enter (T.dual s) i A X ≫
        insMap (simpleObj T (T.dual s)) (adjointHom (renameEntry T s i .fst) ▷ A)
          (adjointHom (renameEntry T s i .snd) ▷ X) (gap (i, true)) =
      pointEnter s i A X
  | .root, A, X => by
    simp [renameEntry, adjointHom_id, enter, pointEnter, insMap, gap, exitObj, entryObj]
  | .fst, A, X => by
    refine Eq.trans ?_ (enter_fst_comp_doubleDual s A X)
    simp [renameEntry, adjointHom_id, exitObj, entryObj]
  | .snd, A, X => by
    refine Eq.trans ?_ (enter_snd_comp_doubleDual s A X)
    simp [renameEntry, adjointHom_id, exitObj, entryObj]

/-- The exit of the dual string renamed is the exit of the point. -/
theorem rename_comp_leave (s : M) : ∀ (o : Leg) (A X : T.Obj),
    renameExit T s o .root ▷ insWord (simpleObj T (T.dual s)) [A, X] (gap (o, true)) ≫
        leave (T.dual s) o A X ≫ ((adjointHom (renameExit T s o .fst) ▷ A) ⊗ₘ
          (adjointHom (renameExit T s o .snd) ▷ X)) =
      pointLeave s o A X
  | .root, A, X => by
    refine Eq.trans ?_ (doubleDual_comp_leave_root s A X)
    simp only [entryObj, exitObj, renameExit, adjointHom_id, id_whiskerRight, tensorHom_id,
      whiskerRight_tensor, whiskerRight_id, Category.id_comp, Iso.hom_inv_id, Iso.inv_hom_id]
    exact congrArg (_ ≫ ·) (Category.comp_id _)
  | .fst, A, X => by
    simp [renameExit, adjointHom_id, leave, pointLeave, exitObj, entryObj]
  | .snd, A, X => by
    simp [renameExit, adjointHom_id, leave, pointLeave, exitObj, entryObj]

/-- **The family of a visit at a fusion vertex** enters as a point, undoes the walk and leaves. -/
theorem fusionVisitFamily_app (B : T.Braiding) (s : M) {i o : Leg}
    (w : Walk (o, true) (i, true)) (A X : T.Obj) :
    (fusionVisitFamily B s w).app A X = (α_ _ _ _).hom ≫
      entryObj T s o .root ◁
          (pointEnter s i A X ≫ (walkHom B (simpleObj T (T.dual s)) _ _ w).inv) ≫
        pointLeave s o _ _ ≫ ((α_ _ _ A).inv ⊗ₘ (α_ _ _ X).inv) := by
  let g := renameExit T s o .root
  let h := renameEntry T s i .root
  let g₁ := adjointHom (renameExit T s o .fst)
  let g₂ := adjointHom (renameExit T s o .snd)
  let h₁ := adjointHom (renameEntry T s i .fst)
  let h₂ := adjointHom (renameEntry T s i .snd)
  change (g ⊗ₘ h) ▷ (A ⊗ X) ≫ ((α_ _ _ _).hom ≫
      _ ◁ (enter (T.dual s) i A X ≫ (walkHom B (simpleObj T (T.dual s)) _ _ w).inv) ≫
      leave (T.dual s) o _ _ ≫ ((α_ _ _ A).inv ⊗ₘ (α_ _ _ X).inv)) ≫
      (adjointHom (renameExit T s o .fst ⊗ₘ renameEntry T s i .fst) ▷ A ⊗ₘ
        adjointHom (renameExit T s o .snd ⊗ₘ renameEntry T s i .snd) ▷ X) = _
  rw [adjointHom_tensorHom, adjointHom_tensorHom, ← rename_comp_enter, ← rename_comp_leave]
  simp only [Category.assoc]
  rw [tensorHom_comp_tensorHom, tensorHom_def' g₁ h₁, tensorHom_def' g₂ h₂]
  have e : ∀ {E E' I I' Y : T.Obj} (x : E ⟶ E') (y : I ⟶ I'),
      (α_ E I Y).inv ≫ (E ◁ y ≫ x ▷ I') ▷ Y =
        E ◁ (y ▷ Y) ≫ x ▷ (I' ⊗ Y) ≫ (α_ E' I' Y).inv := fun x y => by monoidal
  rw [e, e, ← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom,
    ← reassoc_of% leave_naturality (T.dual s) o (h₁ ▷ A) (h₂ ▷ X),
    ← whiskerLeft_comp_assoc, Category.assoc (enter _ _ _ _),
    ← walkHom_inv_naturality B, whisker_exchange_assoc, tensorHom_def g h]
  monoidal

end LatticeConjectures.Modular
