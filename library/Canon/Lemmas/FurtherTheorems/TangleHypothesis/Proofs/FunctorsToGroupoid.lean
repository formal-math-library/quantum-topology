import Canon.CobordismProgram.Realisation.Proofs.Comparison
import Canon.HigherCat.EssentiallyConstant
import Canon.HigherCat.Pointed
import Canon.HigherFusion.Condensation.Proofs.Completion
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.CellRealisation
import Canon.Lemmas.FurtherTheorems.TangleHypothesis.Proofs.MappingSpaces

/-!
# Functors into an ∞-groupoid

The functors from any diagram to an `∞`-groupoid form an `∞`-groupoid: into a constant diagram they
are the maps out of the realisation of the source, and the realisation of a walking cell is
contractible.

Conversely, if the functors from a diagram with an object to an `(∞, n)`-category form an
`∞`-groupoid, then so is the target, a retract by the constant functors.

## Main results

* `FurtherTheorems.TangleHypothesis.isWeakEquivalence_precomp_const`
* `FurtherTheorems.TangleHypothesis.isEssentiallyConstant_coherentHom`
* `FurtherTheorems.TangleHypothesis.isEssentiallyConstant_of_coherentHom`
-/

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat CobordismProgram
open CobordismLurie.FunctorCategory (mapsToCoherent isWeakEquivalence_mapsToCoherent cellMaps
  cellMapsEval)

attribute [local instance 10000] FunctorToTypes.monoidalClosed

namespace FurtherTheorems.TangleHypothesis

variable {n : ℕ}

/-- The constant maps from a constant diagram into the right adjoint of the realisation. -/
noncomputable def constSing (n : ℕ) (D : SSet.{0}) :
    NUpleSimplicialSpace.const n D ⟶ sing (diagonalIndex n) D :=
  toSing
    { app := fun _ => 𝟙 _
      naturality := fun _ _ _ => rfl }

/-- The constant maps are weak equivalences for a Kan complex. -/
theorem isWeakEquivalence_constSing (D : SSet.{0}) [SSet.KanComplex D]
    (k : (Fin n → SimplexCategory)ᵒᵖ) : IsWeakEquivalence ((constSing n D).app k) :=
  (HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_constPower (n := n) (E := Discrete PUnit) (H := (Functor.const _).obj D)
      (fun _ => ‹_›) (⟨⟨⟩⟩, k))

/-- A map of diagrams with a weak equivalence of realisations gives a weak equivalence of functors
into a constant diagram. -/
theorem isWeakEquivalence_precomp_const {F F' : NUpleSimplicialSpace.{0} n} (α : F' ⟶ F)
    (h : IsWeakEquivalence ((realisation n).map α)) (D : SSet.{0}) [SSet.KanComplex D] :
    IsWeakEquivalence (coherentNat.precomp α (NUpleSimplicialSpace.const n D)) := by
  let S := sing (diagonalIndex n) D
  have hS : Canon.IsInjectivelyFibrant S :=
    isInjectivelyFibrant_sing (fun α hα => isWeakEquivalence_realisation_map α hα) D
  have h₁ : IsWeakEquivalence (Canon.mapSpace.precomp α S) := by
    refine IsWeakEquivalence.of_comp_right
      (isWeakEquivalence_of_isIso (mapSpaceSingIso (δ := diagonalIndex n) F' D).hom) ?_
    rw [precomp_mapSpaceSingIso]
    exact (isWeakEquivalence_of_isIso _).comp (h.pre_app D)
  have h₂ : IsWeakEquivalence (coherentNat.precomp α S) := by
    refine IsWeakEquivalence.of_comp_left
      ((HigherCat.Bridge.isWeakEquivalence_iff _).1 (isWeakEquivalence_mapsToCoherent F hS)) ?_
    rw [mapsToCoherent_comp_precomp]
    exact h₁.comp ((HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isWeakEquivalence_mapsToCoherent F' hS))
  have hc : ∀ F₁ : NUpleSimplicialSpace.{0} n,
      IsWeakEquivalence (coherentNat.postcomp F₁ (constSing n D)) := fun F₁ =>
    HigherCat.Bridge.isWeakEquivalence_postcomp F₁ (isWeakEquivalence_constSing D) (fun _ => ‹_›)
      (kanComplex_obj hS)
  refine (hc F').of_comp_right ?_
  rw [← coherentNat.precomp_postcomp]
  exact (hc F).comp h₂

/-- The functors from any diagram to an `∞`-groupoid form an `∞`-groupoid. -/
theorem isEssentiallyConstant_coherentHom (A : NUpleSimplicialSpace.{0} n)
    {C : NUpleSimplicialSpace.{0} n} (hC : IsEssentiallyConstant C)
    (hKan : ∀ k, SSet.KanComplex (C.obj k)) :
    IsEssentiallyConstant (coherentHom (𝟭 _) A C) := by
  intro K
  let t := (NUpleSimplicialSpace.cell.{0} n).map (toZero K)
  have : SSet.KanComplex C.core := hKan _
  have h₁ : IsWeakEquivalence (coherentNat.precomp (A ◁ t) (NUpleSimplicialSpace.const n C.core)) :=
    isWeakEquivalence_precomp_const (A ◁ t)
      ((isWeakEquivalence_realisation_cell K).tensor_left ((realisation n).obj A)) C.core
  have hc : ∀ F : NUpleSimplicialSpace.{0} n,
      IsWeakEquivalence (coherentNat.postcomp F C.constCoreMap) := fun F =>
    HigherCat.Bridge.isWeakEquivalence_postcomp F (fun k => hC k.unop) (fun _ => this) hKan
  refine (hc _).of_comp_left (f := coherentNat.postcomp _ C.constCoreMap)
    (g := coherentNat.precomp (A ◁ t) C) ?_
  rw [coherentNat.precomp_postcomp]
  exact h₁.comp (hc _)

/-- If a map of sources becomes a weak equivalence on coherent maps after the product with a diagram
that has an object, it was one before: the constant maps make it a retract. -/
theorem isWeakEquivalence_precomp_of_whiskerLeft {A E E' : NUpleSimplicialSpace.{0} n} (p : A.Obj)
    (t : E ⟶ E') (C : NUpleSimplicialSpace.{0} n)
    (h : IsWeakEquivalence (coherentNat.precomp (A ◁ t) C)) :
    IsWeakEquivalence (coherentNat.precomp t C) := by
  let s (F : NUpleSimplicialSpace.{0} n) : F ⟶ A ⊗ F := lift (F.constAt p) (𝟙 F)
  have hs : ∀ F : NUpleSimplicialSpace.{0} n,
      coherentNat.precomp (snd A F) C ≫ coherentNat.precomp (s F) C = 𝟙 _ := fun F => by
    rw [← coherentNat.precomp_comp, lift_snd, coherentNat.precomp_id]
  have e : s E ≫ A ◁ t = t ≫ s E' := by
    ext1 <;> simp [s, NUpleSimplicialSpace.comp_constAt]
  have hr : ∀ {F F' G G' : NUpleSimplicialSpace.{0} n} {a : F ⟶ F'} {b : F' ⟶ G'} {c : F ⟶ G}
      {d : G ⟶ G'}, a ≫ b = c ≫ d → coherentNat.precomp b C ≫ coherentNat.precomp a C =
        coherentNat.precomp d C ≫ coherentNat.precomp c C := fun h => by
    rw [← coherentNat.precomp_comp, ← coherentNat.precomp_comp, h]
  exact IsWeakEquivalence.of_retractArrow
    { i := Arrow.homMk _ _ (hr (whiskerLeft_snd A t))
      r := Arrow.homMk _ _ (hr e.symm)
      retract := Arrow.hom_ext _ _ (hs _) (hs _) } h

/-- An `(∞, n)`-category is an `∞`-groupoid if the functors to it from some diagram with an object
form one. -/
theorem isEssentiallyConstant_of_coherentHom {A C : NUpleSimplicialSpace.{0} n}
    (hC : IsCompleteNFoldSegal C) (p : A.Obj)
    (h : IsEssentiallyConstant (coherentHom (𝟭 _) A C)) : IsEssentiallyConstant C := by
  let Z := Canon.InjectiveReplacement.obj C
  obtain ⟨hN, hZ⟩ := HigherFusion.Condensation.canon_isCompleteNFoldSegalSpace_replacement hC
  have hu : ∀ K, IsWeakEquivalence ((Canon.InjectiveReplacement.unit C).app K) := fun K =>
    (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (isLevelwiseWeakEquivalence_unit C K)
  have hev : ∀ K, IsWeakEquivalence ((cellMapsEval Z).app K) := fun K =>
    (HigherCat.Bridge.isWeakEquivalence_iff _).1
      (Powers.isWeakEquivalence_mapEval_cellShape hZ hN.toIsNFoldSegalSpace K.unop)
  have hi : ∀ F : NUpleSimplicialSpace.{0} n,
      IsWeakEquivalence (HigherCat.Bridge.coherentNatIso F C).hom := fun F =>
    isWeakEquivalence_of_isIso _
  intro K
  let t := (NUpleSimplicialSpace.cell.{0} n).map (toZero K)
  have h₁ : IsWeakEquivalence ((cellMaps Z).map (toZero K).op) := by
    refine IsWeakEquivalence.of_comp_left (hi _) ?_
    have e := HigherCat.Bridge.precomp_coherentNatIso t C
    exact e ▸ (isWeakEquivalence_precomp_of_whiskerLeft p t C (h K)).comp (hi _)
  have h₂ : IsWeakEquivalence (Z.map (toZero K).op) := by
    refine IsWeakEquivalence.of_comp_left (hev _) ?_
    rw [← (cellMapsEval Z).naturality]
    exact h₁.comp (hev _)
  refine IsWeakEquivalence.of_comp_right (hu _) ?_
  rw [(Canon.InjectiveReplacement.unit C).naturality]
  exact (hu _).comp h₂

end FurtherTheorems.TangleHypothesis
