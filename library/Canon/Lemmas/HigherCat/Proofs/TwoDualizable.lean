import Canon.Lemmas.SharedLemmasB.Proofs.FullyDualizableParts
import Canon.Lemmas.Checks.Proofs.HigherCat.AdjointsWithoutEnd
import Canon.Lemmas.HigherCat.Proofs.AdjointClasses
import Canon.Lemmas.StatementNotions.HomotopyBicategory.ClassDiagram
import Canon.Lemmas.StatementNotions.HomotopyBicategory.Products
import Canon.StandardForms.AnySize.ConformalNets.Proofs.PairingCells
import Canon.FieldTheoryResults.ConformalNets.FramedTheory.Proofs.CellClasses

/-!
# Fully dualizable objects of a symmetric monoidal (∞, 2)-category

The isomorphism classes of 1-morphisms of a symmetric monoidal (∞, 2)-category form a symmetric
monoidal category. An object is fully dualizable exactly when it has a dual there whose evaluation
and coevaluation have right adjoints. The right adjoint of the coevaluation is dual to a left
adjoint of the evaluation, which is what the criterion of the sources names.

## Main results

* `HigherCat.TwoDualizable.isFullyDualizable_of_adjointRelation`
* `HigherCat.TwoDualizable.isFullyDualizable_iff_exists_exactPairing`: the criterion.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat HigherCat.Bridge
open HigherCat.NUpleSimplicialSpace StatementNotions CobordismLurie FusionFieldTheory
open CobordismGeneral.Values (AdjointRelation)
open StandardForms.AnySize (raise morClass morClass_comp_left morClass_comp_right
  morClass_eq_of_arrowIso isFullyDualizable_of_adjointsAmong isSymmetricMonoidalComplete_line
  lineDiagramMap)
open StatementNotions.HomotopyOneCategory (AreAdjoint)

noncomputable section

namespace HigherCat.TwoDualizable

section Cells

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)}
  (hA : IsSymmetricMonoidalComplete A) {P : SegalGamma ⥤ Cat.{u, u}} (Φ : P ⟶ hoDiagram A)

/-- The component, among the 2-morphisms of the bar construction, of a morphism that lies over one
of the homotopy category. -/
def overClass {p q : gammaLevel P 1} (φ : p ⟶ q) :
    SSet.π₀ ((((deloopingSpace A).cells (1 + 1)) _⦋1⦌) _⦋0⦌) :=
  morClass hA ((SegalDiagram.levelFunctor Φ 1).map φ)

/-- An isomorphism before keeps the component. -/
theorem overClass_comp_left {p q r : gammaLevel P 1} (i : p ⟶ q) [IsIso i] (φ : q ⟶ r) :
    overClass hA Φ (i ≫ φ) = overClass hA Φ φ :=
  (congrArg (morClass hA) ((SegalDiagram.levelFunctor Φ 1).map_comp i φ)).trans
    (@morClass_comp_left _ _ hA _ _ _ _ (Functor.map_isIso (SegalDiagram.levelFunctor Φ 1) i) _)

/-- An isomorphism after keeps the component. -/
theorem overClass_comp_right {p q r : gammaLevel P 1} (φ : p ⟶ q) (i : q ⟶ r) [IsIso i] :
    overClass hA Φ (φ ≫ i) = overClass hA Φ φ :=
  (congrArg (morClass hA) ((SegalDiagram.levelFunctor Φ 1).map_comp φ i)).trans
    (@morClass_comp_right _ _ hA _ _ _ _ _ (Functor.map_isIso (SegalDiagram.levelFunctor Φ 1) i))

/-- An exact pairing gives an adjunction cell of the bar construction. -/
theorem exists_cells_overClass (hP : SegalDiagram P) {x y : gammaLevel P 1}
    (p : letI := hP.monoidalCategory; ExactPairing x y) :
    letI := hP.monoidalCategory
    ∃ (ω : levelPoint ((deloopingSpace A).cells 1) 4)
      (η ε : HoArrow (((deloopingSpace A).cells 1) _⦋1⦌)),
      UnitCounitCellOf ((deloopingSpace A).cells 1) ω η ε ∧
        SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 1 2) =
          SSet.π₀.mk (deloopingArrow A ((SegalDiagram.levelFunctor Φ 1).obj x).as) ∧
        SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 1) ω 2 3) =
          SSet.π₀.mk (deloopingArrow A ((SegalDiagram.levelFunctor Φ 1).obj y).as) ∧
        raise η.edgeClass = overClass hA Φ p.coevaluation' ∧
        raise ε.edgeClass = overClass hA Φ p.evaluation' := by
  let hQ := segalDiagram_hoDiagram hA
  let _ := hP.monoidalCategory
  let _ := hP.symmetricCategory
  let _ : MonoidalCategory (gammaLevel (hoDiagram A) 1) := hQ.monoidalCategory
  let _ : SymmetricCategory (gammaLevel (hoDiagram A) 1) := hQ.symmetricCategory
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map Φ hP hQ
  let _ := b.toMonoidal
  obtain ⟨q, ⟨i⟩, ⟨j⟩⟩ := FieldTheoryResults.exists_exactPairing_obj (SegalDiagram.levelFunctor Φ 1) p
  obtain ⟨ω, η, ε, hω, h₁, h₂, hη, hε⟩ := StandardForms.AnySize.exists_cells_of_exactPairing hA q
  exact ⟨ω, η, ε, hω, h₁, h₂, hη.trans (morClass_eq_of_arrowIso hA i),
    hε.trans (morClass_eq_of_arrowIso hA j)⟩

end Cells

/-- **Full dualizability from right adjoints of the evaluation and the coevaluation.** The adjoints
may be taken in any symmetric monoidal category over the homotopy category. -/
theorem isFullyDualizable_of_adjointRelation {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 2)}
    (hA : IsSymmetricMonoidalComplete A) {P : SegalGamma ⥤ Cat.{u, u}} (Φ : P ⟶ hoDiagram A)
    (hP : SegalDiagram P)
    (R : letI := hP.monoidalCategory; AdjointRelation (MonoidalSingleObj (gammaLevel P 1)))
    (hR : letI := hP.monoidalCategory
      ∀ ⦃p q : gammaLevel P 1⦄ ⦃φ : p ⟶ q⦄ ⦃ψ : q ⟶ p⦄, R.rel (a := .star _) (b := .star _) φ ψ →
        ∃ (ω : levelPoint ((deloopingSpace A).cells 2) 4)
          (u v : HoArrow (((deloopingSpace A).cells 2) _⦋1⦌)),
          UnitCounitCellOf ((deloopingSpace A).cells 2) ω u v ∧
            SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 2) ω 1 2) = overClass hA Φ φ ∧
            SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 2) ω 2 3) = overClass hA Φ ψ)
    {x y : gammaLevel P 1} (p : letI := hP.monoidalCategory; ExactPairing x y)
    (he : letI := hP.monoidalCategory
      ∃ r, R.rel (a := .star _) (b := .star _) p.evaluation' r)
    (hc : letI := hP.monoidalCategory
      ∃ r, R.rel (a := .star _) (b := .star _) p.coevaluation' r) :
    IsFullyDualizable A ((SegalDiagram.levelFunctor Φ 1).obj x).as := by
  let _ := hP.monoidalCategory
  let _ := hP.symmetricCategory
  obtain ⟨r, he⟩ := he
  obtain ⟨r', hc⟩ := hc
  obtain ⟨s, hr, hr'⟩ := R.exists_iso p he hc
  have e₁ : overClass hA Φ r = overClass hA Φ p.coevaluation' := by
    rw [hr, overClass_comp_right, overClass_comp_right]
  have e₂ : overClass hA Φ r' = overClass hA Φ p.evaluation' := by
    rw [hr', overClass_comp_left, overClass_comp_left]
  obtain ⟨ω₁, u₁, v₁, hω₁, h₁, k₁⟩ := hR he
  obtain ⟨ω₂, u₂, v₂, hω₂, h₂, k₂⟩ := hR hc
  let := p
  obtain ⟨ω₃, η₃, ε₃, hω₃, h₃, k₃, hη₃, hε₃⟩ := exists_cells_overClass hA Φ hP p
  obtain ⟨ω₄, η₄, ε₄, hω₄, h₄, k₄, hη₄, hε₄⟩ :=
    exists_cells_overClass hA Φ hP (BraidedCategory.exactPairing_swap x y)
  replace hη₄ := hη₄.trans (overClass_comp_right hA Φ _ (β_ y x).inv)
  replace hε₄ := hε₄.trans (overClass_comp_left hA Φ (β_ x y).hom _)
  let G : ∀ k, Set (SSet.π₀ ((((deloopingSpace A).cells k) _⦋1⦌) _⦋0⦌)) := fun k =>
    match k with
    | 1 => {SSet.π₀.mk (deloopingArrow A ((SegalDiagram.levelFunctor Φ 1).obj x).as),
        SSet.π₀.mk (deloopingArrow A ((SegalDiagram.levelFunctor Φ 1).obj y).as)}
    | 2 => {overClass hA Φ p.coevaluation', overClass hA Φ p.evaluation'}
    | _ => Set.univ
  refine isFullyDualizable_of_adjointsAmong (n := 1) A hA G (fun k hk₀ hk c hcG => ?_) _
    (Or.inl rfl)
  obtain rfl | rfl : k = 1 ∨ k = 2 := by omega
  · obtain rfl | rfl := hcG
    · exact ⟨⟨ω₃, η₃, ε₃, hω₃, h₃, Or.inr k₃, Or.inl hη₃, Or.inr hε₃⟩,
        ω₄, η₄, ε₄, hω₄, k₄, Or.inr h₄, Or.inl hη₄, Or.inr hε₄⟩
    · exact ⟨⟨ω₄, η₄, ε₄, hω₄, h₄, Or.inl k₄, Or.inl hη₄, Or.inr hε₄⟩,
        ω₃, η₃, ε₃, hω₃, k₃, Or.inl h₃, Or.inl hη₃, Or.inr hε₃⟩
  · obtain rfl | rfl := hcG
    · exact ⟨⟨ω₂, u₂, v₂, hω₂, h₂, Or.inr (k₂.trans e₂), trivial, trivial⟩,
        ω₁, u₁, v₁, hω₁, k₁.trans e₁, Or.inr h₁, trivial, trivial⟩
    · exact ⟨⟨ω₁, u₁, v₁, hω₁, h₁, Or.inl (k₁.trans e₁), trivial, trivial⟩,
        ω₂, u₂, v₂, hω₂, k₂.trans e₂, Or.inl h₂, trivial, trivial⟩

section Duals

/-- The levels `(k, 0, …, 0)` are those of the first direction. -/
theorem underlyingOne_succ (n : ℕ) : underlyingOne.{u} (n + 1) = lineFunctor n := by
  have h : firstIndexFunctor (n + 1) = Pi.eval (fun _ : Fin 1 => SimplexCategory) 0 ⋙
      CategoryTheory.Prod.sectL SimplexCategory (zeroIndex n) ⋙ consFunctor n :=
    Functor.pi_ext _ _ fun i => by induction i using Fin.cases <;> rfl
  unfold underlyingOne
  rw [h]
  rfl

/-- When the objects of the first direction have duals, so does every object of the homotopy
category. -/
theorem exists_exactPairing_of_isDualizable {n : ℕ}
    {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 1)} (hA : IsSymmetricMonoidalComplete A)
    (h : ∀ x : ((A ⋙ underlyingOne (n + 1)).obj (1 : ℕ)).Obj,
      CobordismLow.IsDualizable (isSymmetricMonoidal_comp_underlyingOne hA) x)
    (x : (A.obj (1 : ℕ)).Obj) :
    letI : MonoidalCategory (gammaLevel (hoDiagram A) 1) :=
      (segalDiagram_hoDiagram hA).monoidalCategory
    ∃ y, Nonempty (ExactPairing (C := gammaLevel (hoDiagram A) 1) (hoCat.mk x) y) := by
  let hL := isSymmetricMonoidalComplete_line hA
  let hQ := segalDiagram_hoDiagram hA
  let hR := CobordismLow.DualLink.segalDiagram_hoDiagram hL.1
  let _ : MonoidalCategory (gammaLevel (hoDiagram A) 1) := hQ.monoidalCategory
  let _ : SymmetricCategory (gammaLevel (hoDiagram A) 1) := hQ.symmetricCategory
  let _ : MonoidalCategory (gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1) := hR.monoidalCategory
  let _ : SymmetricCategory (gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1) := hR.symmetricCategory
  have key : ∀ (U : SegalGamma ⥤ NUpleSimplicialSpace.{u} 1) (_ : A ⋙ underlyingOne (n + 1) = U)
      (hU : IsSymmetricMonoidal U) (x : (U.obj (1 : ℕ)).Obj), CobordismLow.IsDualizable hU x := by
    rintro _ rfl hU x
    exact h x
  obtain ⟨r⟩ := (CobordismLow.DualLink.isDualizable_iff_hasRightDual hL.1
    ((A.obj (1 : ℕ)).objZero x)).1 (key _ (congrArg (A ⋙ ·) (underlyingOne_succ n)) hL.1 _)
  let Φ := SegalDiagram.levelFunctor (lineDiagramMap A) 1
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map (lineDiagramMap A) hR hQ
  let _ := b.toMonoidal
  let x₀ : gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1 := hoCat.mk ((A.obj (1 : ℕ)).objZero x)
  let y₀ : gammaLevel (hoDiagram (A ⋙ lineFunctor n)) 1 := r.rightDual
  have p : ExactPairing (Φ.obj x₀) (Φ.obj y₀) :=
    let _ : ExactPairing x₀ y₀ := r.exact
    Functor.Monoidal.mapExactPairing Φ x₀ y₀
  let i : (hoCat.mk x : hoCat (A.obj (1 : ℕ))) ≅ Φ.obj x₀ :=
    eqToIso (congrArg hoCat.mk (objectOf_objZero x)).symm
  exact ⟨Φ.obj y₀, ⟨exactPairingCongrLeft (C := gammaLevel (hoDiagram A) 1) i⟩⟩

/-- A dual in an equivalent symmetric monoidal category gives a dual. -/
theorem exists_exactPairing_over {P Q : SegalGamma ⥤ Cat.{u, u}} (Φ : P ⟶ Q)
    (hP : SegalDiagram P) (hQ : SegalDiagram Q)
    (hΦ : (SegalDiagram.levelFunctor Φ 1).IsEquivalence) {x : gammaLevel P 1} {y : gammaLevel Q 1}
    (p : letI := hQ.monoidalCategory; ExactPairing ((SegalDiagram.levelFunctor Φ 1).obj x) y) :
    letI := hP.monoidalCategory
    ∃ y' : gammaLevel P 1, Nonempty (ExactPairing x y') := by
  let _ := hP.monoidalCategory
  let _ := hP.symmetricCategory
  let _ := hQ.monoidalCategory
  let _ := hQ.symmetricCategory
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map Φ hP hQ
  let _ := b.toMonoidal
  let F := SegalDiagram.levelFunctor Φ 1
  let _ : ExactPairing (F.obj x) (F.obj (F.objPreimage y)) :=
    exactPairingCongrRight (F.objObjPreimageIso y)
  exact ⟨F.objPreimage y, ⟨ExactPairing.ofFullyFaithful F x _⟩⟩

end Duals

section Maps

variable {n : ℕ} {J : Type*} [Category J] {T T' : J ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hT : ∀ j, IsNFoldSegal (T.obj j)) (hT' : ∀ j, IsNFoldSegal (T'.obj j))

/-- A map of diagrams of Segal spaces acts on their homotopy 2-categories. -/
def homotopyBicategoriesMap (F : T ⟶ T') :
    homotopyBicategories T hT ⟶ homotopyBicategories T' hT' where
  app j := homotopyBicategoryMap (F.app j)
  naturality i j f := (homotopyBicategoryMap_comp (T.map f) (F.app j)).symm.trans
    ((congrArg homotopyBicategoryMap (F.naturality f)).trans
      (homotopyBicategoryMap_comp (F.app i) (T'.map f)))

/-- Maps to the factors of a product of Segal spaces are together an equivalence on the categories
of 1-morphisms. -/
theorem isEquivalence_pi'_homotopyBicategories {ι : Type} [Finite ι] {j : J} {k : ι → J}
    (f : ∀ i, j ⟶ k i) (h : ∀ K, IsWeakEquivalence (Limits.Pi.lift fun i => (T.map (f i)).app K)) :
    ∀ x y : (homotopyBicategories T hT).obj j, (Functor.pi' fun i =>
      ((homotopyBicategories T hT).map (f i)).mapFunctor x y).IsEquivalence :=
  have h' : ∀ x y : HomotopyBicategory (T.obj j) (hT j), (Functor.pi' fun i =>
      (homotopyBicategoryMap (hY := hT (k i)) (T.map (f i))).mapFunctor x y).IsEquivalence :=
    isEquivalence_pi'_mapFunctor _ h
  h'

end Maps

section Classes

variable {n : ℕ} {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (n + 2)}
  (hA : IsSymmetricMonoidalComplete A)

/-- The isomorphism classes of 1-morphisms form a symmetric monoidal category. -/
theorem segalDiagram_homotopyOne :
    SegalDiagram (homotopyBicategories A (fun m => (hA.2 m).1) ⋙ HomotopyOneCategory.functor) :=
  segalDiagram_classDiagram hA.2 (segalDiagram_hoDiagram hA)

/-- It lies over the homotopy category. -/
def homotopyOneMap :
    homotopyBicategories A (fun m => (hA.2 m).1) ⋙ HomotopyOneCategory.functor ⟶ hoDiagram A :=
  classDiagramMap hA.2

/-- Adjoints of classes of 1-morphisms have the formal properties of adjoints. -/
def adjointRelationClasses :
    letI := (segalDiagram_homotopyOne hA).monoidalCategory
    AdjointRelation (MonoidalSingleObj (gammaLevel (homotopyBicategories A (fun m => (hA.2 m).1) ⋙
      HomotopyOneCategory.functor) 1)) :=
  HomotopyOneCategory.adjointRelation (segalDiagram_homotopyOne hA)
    (isEquivalence_pi'_homotopyBicategories (fun m => (hA.2 m).1) _ (hA.1.2 2))

/-- Adjoint classes of 1-morphisms give adjunction cells of the bar construction. -/
theorem exists_cells_of_areAdjoint {p q : gammaLevel (homotopyBicategories A
      (fun m => (hA.2 m).1) ⋙ HomotopyOneCategory.functor) 1} {φ : p ⟶ q} {ψ : q ⟶ p}
    (h : AreAdjoint φ ψ) (hc : IsCompleteSegalSpace (((deloopingSpace A).cells 2) _⦋1⦌)) :
    ∃ (ω : levelPoint ((deloopingSpace A).cells 2) 4)
      (u v : HoArrow (((deloopingSpace A).cells 2) _⦋1⦌)),
      UnitCounitCellOf ((deloopingSpace A).cells 2) ω u v ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 2) ω 1 2) =
        overClass hA (homotopyOneMap hA) φ ∧
      SSet.π₀.mk (edgeOf ((deloopingSpace A).cells 2) ω 2 3) =
        overClass hA (homotopyOneMap hA) ψ := by
  obtain ⟨f, g, rfl, rfl, ⟨adj⟩⟩ := h
  obtain ⟨ω, u, v, hω, h₁, h₂⟩ := FieldTheoryResults.exists_arrClass_cells_of_adjunction (hA.2 (1 : ℕ))
    (DualizablePart.deloopingCells A one_pos) hc (hX' := (hA.2 (1 : ℕ)).1) (f := f) (g := g) adj
  exact ⟨ω, u, v, hω, h₁.trans (StandardForms.AnySize.arrClass_eq_morClass hA _),
    h₂.trans (StandardForms.AnySize.arrClass_eq_morClass hA _)⟩

end Classes

/-- Dual pairs are preserved with right adjoints of the evaluation and the coevaluation, and may be
moved along an isomorphism. -/
theorem exists_exactPairing_areAdjoint {D D' : SegalGamma ⥤ Bicat.{u, u, u}} (α : D ⟶ D')
    (hP : SegalDiagram (D ⋙ HomotopyOneCategory.functor))
    (hP' : SegalDiagram (D' ⋙ HomotopyOneCategory.functor))
    (h : ∀ ⦃p q : gammaLevel (D ⋙ HomotopyOneCategory.functor) 1⦄ (φ : p ⟶ q), ∃ ψ, AreAdjoint φ ψ)
    {x y : gammaLevel (D ⋙ HomotopyOneCategory.functor) 1}
    (p : letI := hP.monoidalCategory; ExactPairing x y)
    {z : gammaLevel (D' ⋙ HomotopyOneCategory.functor) 1}
    (k : z ≅ (SegalDiagram.levelFunctor
      (Functor.whiskerRight α HomotopyOneCategory.functor) 1).obj x) :
    letI := hP'.monoidalCategory
    ∃ p' : ExactPairing z ((SegalDiagram.levelFunctor
        (Functor.whiskerRight α HomotopyOneCategory.functor) 1).obj y),
      (∃ r, AreAdjoint p'.evaluation' r) ∧ ∃ r, AreAdjoint p'.coevaluation' r := by
  let _ := hP.monoidalCategory
  let _ := hP.symmetricCategory
  let _ := hP'.monoidalCategory
  let _ := hP'.symmetricCategory
  let G := SegalDiagram.levelFunctor (Functor.whiskerRight α HomotopyOneCategory.functor) 1
  obtain ⟨b⟩ := SegalDiagram.nonempty_braided_map
    (Functor.whiskerRight α HomotopyOneCategory.functor) hP hP'
  let _ := b.toMonoidal
  obtain ⟨q, ⟨i⟩, ⟨j⟩⟩ := FieldTheoryResults.exists_exactPairing_obj G p
  obtain ⟨r, hr⟩ := h p.coevaluation'
  obtain ⟨r', hr'⟩ := h p.evaluation'
  obtain ⟨r, hr⟩ := (hr.map (α.app (1 : ℕ))).exists_of_arrowIso i
  obtain ⟨r', hr'⟩ := (hr'.map (α.app (1 : ℕ))).exists_of_arrowIso j
  exact ⟨exactPairingCongrLeft k,
    ⟨_, (HomotopyOneCategory.areAdjoint_iso (whiskerLeftIso (G.obj y) k)).comp hr'⟩,
    _, hr.comp (HomotopyOneCategory.areAdjoint_iso (whiskerRightIso k.symm (G.obj y)))⟩

/-- An object of a symmetric monoidal (∞, 2)-category is fully dualizable exactly when it has a dual
whose evaluation and coevaluation have right adjoints. -/
theorem isFullyDualizable_iff_of_zero {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} (0 + 2)}
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    letI := (segalDiagram_homotopyOne hA).monoidalCategory
    IsFullyDualizable A x ↔ ∃ (y : gammaLevel (homotopyBicategories A (fun m => (hA.2 m).1) ⋙
        HomotopyOneCategory.functor) 1) (p : ExactPairing ⟨⟨x⟩⟩ y),
      (∃ r, AreAdjoint p.evaluation' r) ∧ ∃ r, AreAdjoint p.coevaluation' r := by
  constructor
  · intro h
    obtain ⟨D, hD, F, d, hd, he⟩ :=
      (SharedLemmasB.FullyDualizableParts.isFullyDualizable_iff_exists_hasDualsRec (n := 0 + 2)
        one_le_two hA x).1 h
    obtain ⟨y, ⟨p⟩⟩ := exists_exactPairing_of_isDualizable hD hd.1 d
    obtain ⟨y', ⟨p'⟩⟩ := exists_exactPairing_over (homotopyOneMap hD) (segalDiagram_homotopyOne hD)
      (segalDiagram_hoDiagram hD) (isEquivalence_toHoCat (hD.2 (1 : ℕ))) (x := ⟨⟨d⟩⟩) p
    obtain ⟨e⟩ := hoCat.nonempty_iso_of_isEquivalentObj he
    have : (SegalDiagram.levelFunctor (homotopyOneMap hA) 1).IsEquivalence :=
      isEquivalence_toHoCat (hA.2 (1 : ℕ))
    have hr : ∀ (a b : HomotopyBicategory (D.obj (1 : ℕ)) (hD.2 (1 : ℕ)).1) (f : a ⟶ b),
        ∃ g : b ⟶ a, Nonempty (Bicategory.Adjunction f g) :=
      fun a b f => (hd.2 1 one_pos one_lt_two a b f).2
    have h' := HomotopyOneCategory.exists_areAdjoint
      (B := (homotopyBicategories D fun m => (hD.2 m).1).obj (1 : ℕ)) hr
    obtain ⟨q, hq⟩ := exists_exactPairing_areAdjoint (homotopyBicategoriesMap _ _ F)
      (segalDiagram_homotopyOne hD) (segalDiagram_homotopyOne hA) h' p' (z := ⟨⟨x⟩⟩)
      ((SegalDiagram.levelFunctor (homotopyOneMap hA) 1).preimageIso e.symm)
    exact ⟨_, q, hq⟩
  · rintro ⟨y, p, he, hc⟩
    have hR := fun p q φ ψ => exists_cells_of_areAdjoint (p := p) (q := q) (φ := φ) (ψ := ψ) hA
    have h := isFullyDualizable_of_adjointRelation hA (homotopyOneMap hA)
      (segalDiagram_homotopyOne hA) (adjointRelationClasses hA) (fun p q φ ψ h => hR p q φ ψ h
        (Checks.DualizableDegrees.isCompleteSegalSpace_cells_deloopingSpace hA two_pos le_rfl))
      p he hc
    exact h

/-- **Fully dualizable objects of a symmetric monoidal (∞, 2)-category**: an object is fully
dualizable exactly when it has a dual whose evaluation and coevaluation have right adjoints. -/
theorem isFullyDualizable_iff_exists_exactPairing {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} 2}
    (hA : IsSymmetricMonoidalComplete A) (x : (A.obj (1 : ℕ)).Obj) :
    letI := (segalDiagram_homotopyOne (n := 0) hA).monoidalCategory
    IsFullyDualizable A x ↔ ∃ (y : gammaLevel (homotopyBicategories (n := 0) A
        (fun m => (hA.2 m).1) ⋙ HomotopyOneCategory.functor) 1) (p : ExactPairing ⟨⟨x⟩⟩ y),
      (∃ r, AreAdjoint p.evaluation' r) ∧ ∃ r, AreAdjoint p.coevaluation' r :=
  isFullyDualizable_iff_of_zero hA x

end HigherCat.TwoDualizable
