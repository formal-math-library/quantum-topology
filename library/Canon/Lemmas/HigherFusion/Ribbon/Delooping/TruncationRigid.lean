import Canon.Lemmas.HigherFusion.Ribbon.Delooping.PlaneDuals

/-!
# The truncation of a delooping with adjoints is rigid

The 2-morphisms and 3-morphisms of a twice delooped category are the levels of its second
direction over the interval, so adjoints of the 2-morphisms are dual objects of the truncation.

## Main results

* `HigherFusion.nonempty_rigidCategory_braidedTruncation`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace
open CobordismLow.DualLink (zeroSliceFunctor)

noncomputable section

namespace HigherFusion

variable (Y : NUpleSimplicialSpace.{0} (2 + 1))

/-- The index of a level of the second direction over the interval. -/
abbrev planeIndex (a b : SimplexCategory) : Fin 3 → SimplexCategory :=
  (consFunctor 2).obj (⦋1⦌, (consFunctor 1).obj (a, (consFunctor 0).obj (b, zeroIndex 0)))

/-- The index of 2-morphisms and 3-morphisms is that of the second direction. -/
theorem cellIndex_two (a b : SimplexCategory) :
    (cellIndexFunctor 2 3).obj (a, b) = planeIndex a b :=
  funext fun i => by fin_cases i <;> rfl

/-- The identification of the indices commutes with operators. -/
theorem cellIndex_two_map {a a' b b' : SimplexCategory} (f : a ⟶ a') (g : b ⟶ b')
    (q : (consFunctor 0).obj (b, zeroIndex 0) ⟶ (consFunctor 0).obj (b', zeroIndex 0))
    (hq : q 0 = g) :
    eqToHom (cellIndex_two a b).symm ≫ (cellIndexFunctor 2 3).map (Prod.mkHom f g) =
      (consFunctor 2).map (Prod.mkHom (𝟙 ⦋1⦌) ((consFunctor 1).map (Prod.mkHom f q))) ≫
        eqToHom (cellIndex_two a' b').symm := by
  have place : ∀ {A B : Fin 3 → SimplexCategory} (h : A = B) (i : Fin 3),
      (eqToHom h : A ⟶ B) i = eqToHom (congrFun h i) := by
    rintro A B rfl i
    rfl
  funext i
  rw [Pi.comp_apply, Pi.comp_apply]
  erw [place, place]
  subst hq
  fin_cases i <;> exact (Category.id_comp (obj := SimplexCategory) _).trans
    (Category.comp_id (obj := SimplexCategory) _).symm

/-- The 2-morphisms and 3-morphisms are the second direction over the interval. -/
def planeIso : Y.cells 2 ≅ secondDirection Y ⦋1⦌ ⋙ zeroSliceFunctor :=
  NatIso.ofComponents (fun a => NatIso.ofComponents
    (fun b => Y.mapIso (eqToIso (cellIndex_two a.unop b.unop).symm).op)
    (fun {b b'} g => by
      change Y.map _ ≫ Y.map _ = Y.map _ ≫ Y.map _
      rw [← Y.map_comp, ← Y.map_comp]
      exact congrArg Y.map (Quiver.Hom.unop_inj (cellIndex_two_map (𝟙 a.unop) g.unop _ rfl))))
    (fun {a a'} f => NatTrans.ext (funext fun b => by
      change Y.map _ ≫ Y.map _ = Y.map _ ≫ Y.map _
      rw [← Y.map_comp, ← Y.map_comp]
      exact congrArg Y.map (Quiver.Hom.unop_inj (cellIndex_two_map f.unop (𝟙 b.unop) _ rfl))))

variable {Y}

/-- Comparisons on the truncation are comparisons along the identity. -/
def BraidedTruncationComparisons.along [MonoidalCategory (BraidedTruncation Y)]
    [BraidedCategory (BraidedTruncation Y)] (B : BraidedTruncationComparisons Y) :
    AlongComparisons (𝟭 (BraidedTruncation Y)) where
  tensorIso := NatIso.ofComponents (fun t => B.tensorIso.app t)
    fun f => B.tensorIso.hom.naturality f
  unitIso := NatIso.ofComponents (fun t => B.unitIso.app t) fun f => B.unitIso.hom.naturality f
  stackIso := NatIso.ofComponents (fun t => B.stackIso.app t) fun f => B.stackIso.hom.naturality f
  stackUnitIso := NatIso.ofComponents (fun t => B.stackUnitIso.app t)
    fun f => B.stackUnitIso.hom.naturality f
  associator_eq := B.associator_eq
  leftUnitor_eq := B.leftUnitor_eq
  stackLeftUnitor_eq := B.stackLeftUnitor_eq
  stackRightUnitor_eq := B.stackRightUnitor_eq
  interchange_eq := B.interchange_eq

/-- **Every object of the truncation of a delooping with adjoints has both duals.** -/
theorem nonempty_rigidCategory_braidedTruncation (hY : IsNFoldSegal Y) (hc : IsJConnected 1 Y)
    (ha : HasAdjoints Y) [m : MonoidalCategory (BraidedTruncation Y)]
    [BraidedCategory (BraidedTruncation Y)] (B : BraidedTruncationComparisons Y) :
    Nonempty (RigidCategory (BraidedTruncation Y)) := by
  let A : AlongComparisons (𝟭 (BraidedTruncation Y)) := B.along
  let h₂ := isSegalObject_secondDirection hY hc
  let X := secondDirection Y ⦋1⦌
  let Φ := (planeIso Y).hom
  let Ψ := (planeIso Y).inv
  have hΦ : ∀ p, ((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) p) = p := fun p =>
    congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) p) (planeIso Y).inv_hom_id
  have pairs : ∀ l r : (X _⦋1⦌).Obj, AdmitsAdjoints.IsAdjointPair (X ⋙ zeroSliceFunctor)
      ((X _⦋1⦌).objZero l) ((X _⦋1⦌).objZero r) →
      Nonempty (@ExactPairing (BraidedTruncation Y) _ m (hoCat.mk l) (hoCat.mk r)) := fun l r h =>
    nonempty_exactPairing_of_isAdjointPair (X := X) h₂.isSegalSpace_zeroSlice A.stackIso
      A.stackUnitIso (A.isAssociator_stackIso hY hc) A.stackLeftUnitor_eq A.stackRightUnitor_eq
      l r h
  have both : ∀ x : (X _⦋1⦌).Obj, Nonempty (HasLeftDual (hoCat.mk x : BraidedTruncation Y)) ∧
      Nonempty (HasRightDual (hoCat.mk x : BraidedTruncation Y)) := by
    intro x
    obtain ⟨⟨l, hl⟩, ⟨r, hr⟩⟩ :=
      ha 2 two_pos (by decide) (((Ψ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) ((X _⦋1⦌).objZero x))
    obtain ⟨l', hl'⟩ := (CobordismLow.DualLink.bijective_objZero (X _⦋1⦌)).2
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
    obtain ⟨r', hr'⟩ := (CobordismLow.DualLink.bijective_objZero (X _⦋1⦌)).2
      (((Φ.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r)
    have hl₀ := CobordismLow.DualLink.isAdjointPair_map Φ hl
    have hr₀ := CobordismLow.DualLink.isAdjointPair_map Φ hr
    rw [hΦ, ← hl'] at hl₀
    rw [hΦ, ← hr'] at hr₀
    obtain ⟨p⟩ := pairs _ _ hl₀
    obtain ⟨q⟩ := pairs _ _ hr₀
    exact ⟨⟨⟨hoCat.mk l'⟩⟩, ⟨⟨hoCat.mk r'⟩⟩⟩
  choose hl hr using fun w : BraidedTruncation Y => both w.as
  exact ⟨{ rightDual := fun w => (hr w).some, leftDual := fun w => (hl w).some }⟩

end HigherFusion

end
