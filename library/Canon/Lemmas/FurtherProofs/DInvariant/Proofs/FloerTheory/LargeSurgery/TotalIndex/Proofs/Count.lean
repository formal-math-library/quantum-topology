import Canon.Lemmas.FloerTheory.LargeSurgery.TotalIndex.Algebra
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusSteps
import Canon.Lemmas.FloerAnalysis.MINUS.PointedGenericPath
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.SystemInputs
import Canon.Lemmas.HeegaardFloer.DiagramPushforward
import Canon.Lemmas.NegativeDefiniteFilling.Proofs.ReducedRank
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.MovesConnectDiagrams.Proofs

/-!
# The number of towers

The index of `U` on the total plus group over the field with two elements.  The group is unique
up to isomorphism, its variable has finite index, and an orientation preserving diffeomorphism
carries one group to one of the image.  So the number is an invariant of connected oriented
manifolds.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.towerCount`: the number.
* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.towerCount_eq`: it is the index on any copy of
  the group.
* `FurtherProofs.DInvariant.FloerTheory.LargeSurgery.towerCount_congr`: invariance. -/

open scoped Manifold ContDiff Polynomial

open Function Set HeegaardFloer FloerAnalysis FurtherProofs.DInvariant.FloerAnalysis
  FloerAnalysis.FlavourLevels

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.LargeSurgery

open _root_.FloerTheory.LargeSurgery

/-- The number of towers of the total plus group: the index of `U` on one copy of it. -/
def towerCount (M : BordismB.ClosedOrientedManifold 3) : ℤ :=
  open scoped Classical in
  if h : ∃ V : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology M.orientation V then
    variableIndex (ZMod 2) h.choose
  else 0

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

/-- The plus groups are invariant under the moves. -/
theorem plusMoveInputs : PlusMoveInputs :=
  plusStepInputs.moveInputs MinusParity.systemInputs

variable [ConnectedSpace Y]

/-- The total plus group exists. -/
theorem exists_totalPlus (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ V : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o V :=
  exists_isTotalPlusHomology plusMoveInputs (hasPlusSquareZero MinusParity.systemInputs)
    (moves_connect_pointed_diagrams_proved o).2.2

/-- The total plus group is unique. -/
theorem nonempty_equiv_totalPlus {V W : ModuleCat.{0} (ZMod 2)[X]}
    (hV : IsTotalPlusHomology o V) (hW : IsTotalPlusHomology o W) :
    Nonempty (V ≃ₗ[(ZMod 2)[X]] W) :=
  nonempty_linearEquiv_totalPlus plusMoveInputs (hasPlusSquareZero MinusParity.systemInputs)
    (moves_connect_pointed_diagrams_proved o).2.2 hV hW

/-- The variable has finite index on the total plus group. -/
theorem variableHasFiniteIndex_totalPlus {V : ModuleCat.{0} (ZMod 2)[X]}
    (hV : IsTotalPlusHomology o V) : VariableHasFiniteIndex (ZMod 2) V := by
  obtain ⟨N, hN⟩ := GradedTower.exists_totalPlus_divisible_finrank_le plusMoveInputs
    (hasPlusSquareZero MinusParity.systemInputs) hV
  let : Module (ZMod 2) V := Module.compHom V (Polynomial.C : ZMod 2 →+* (ZMod 2)[X])
  have : IsScalarTower (ZMod 2) (ZMod 2)[X] V := .of_algebraMap_smul fun _ _ => rfl
  exact (hN V ⟨LinearEquiv.refl _ _⟩).1

omit [ConnectedSpace Y] in
/-- Every element of a total plus group is killed by a power of the variable. -/
theorem exists_pow_smul_eq_zero_totalPlus {V : ModuleCat.{0} (ZMod 2)[X]}
    (hV : IsTotalPlusHomology o V) (v : V) :
    ∃ n : ℕ, (Polynomial.X : (ZMod 2)[X]) ^ n • v = 0 := by
  obtain ⟨D, -, hP⟩ := hV
  obtain ⟨J, ⟨e⟩⟩ := AnalyticBridge.exists_of_holdsForGenericPath hP
  have hb : BddBelow Flavour.plus.levels := bddBelow_Ici
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (Polynomial.X : (ZMod 2)[X]) ^ n • e.symm v = 0 :=
    exists_pow_smul_eq_zero hb _
  exact ⟨n, e.symm.injective (by rw [map_smul, hn, map_zero])⟩

/-- **The count is the index on any copy of the group.** -/
theorem towerCount_eq {V : ModuleCat.{0} (ZMod 2)[X]} (hV : IsTotalPlusHomology o V) :
    towerCount { carrier := Y, orientation := o } = variableIndex (ZMod 2) V := by
  have h : ∃ W : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o W := ⟨V, hV⟩
  rw [towerCount, dif_pos h]
  obtain ⟨e⟩ := nonempty_equiv_totalPlus h.choose_spec hV
  exact variableIndex_congr e (variableHasFiniteIndex_totalPlus h.choose_spec)
    (variableHasFiniteIndex_totalPlus hV)

omit [ConnectedSpace Y] in
/-- An orientation preserving diffeomorphism carries a total plus group to one of the image. -/
theorem isTotalPlusHomology_of_diffeomorph {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
    [CompactSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
    {o' : Manifold.Orientation (𝓡 3) Y'} (Φ : Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ Y') (hΦ : o.Preserves o' Φ)
    {V : ModuleCat.{0} (ZMod 2)[X]} (hV : IsTotalPlusHomology o V) : IsTotalPlusHomology o' V := by
  obtain ⟨D, hD, hP⟩ := hV
  refine ⟨pushforwardDiagram D Φ hΦ, ?_, hP⟩
  have h := Manifold3.IsAdmissibleDiagram.image (f := ⇑Φ) Φ.toHomeomorph.isEmbedding hD
  change Manifold3.IsAdmissibleDiagram (Φ '' D.lowerBody ∩ Φ '' D.upperBody)
    (fun i => Φ ∘ (D.inclusion ∘ D.lower i)) (fun i => Φ ∘ (D.inclusion ∘ D.upper i))
    {Φ (D.inclusion D.basepoint)}
  rw [image_inter (show Injective ⇑Φ from Φ.injective), image_singleton] at h
  exact h

/-- **The count does not see orientation preserving diffeomorphisms**, on connected manifolds. -/
theorem towerCount_congr (M N : BordismB.ClosedOrientedManifold 3)
    (h : ∃ φ : M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ N.carrier, M.orientation.Preserves N.orientation φ) :
    towerCount M = towerCount N := by
  obtain ⟨φ, hφ⟩ := h
  by_cases hM : ConnectedSpace M.carrier
  · have : ConnectedSpace N.carrier :=
      φ.toHomeomorph.surjective.connectedSpace φ.toHomeomorph.continuous
    obtain ⟨V, hV⟩ := exists_totalPlus M.orientation
    exact (towerCount_eq hV).trans
      (towerCount_eq (isTotalPlusHomology_of_diffeomorph φ hφ hV)).symm
  · rw [towerCount, towerCount, dif_neg, dif_neg]
    · rintro ⟨V, D, -, -⟩
      have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
      exact hM (φ.symm.toHomeomorph.surjective.connectedSpace φ.symm.toHomeomorph.continuous)
    · rintro ⟨V, D, -, -⟩
      exact hM D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace

end FurtherProofs.DInvariant.FloerTheory.LargeSurgery
