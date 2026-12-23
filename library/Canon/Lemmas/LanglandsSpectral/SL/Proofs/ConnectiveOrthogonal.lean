import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohHomotopy
import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.DerivedGeometry.CoherentSheavesIso
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.QCohTStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.Proofs.TStructure
import Canon.Lemmas.DerivedGeometry.IndCoherent.QCohColimits
import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.DerivedGeometry.PointCohomology.Evaluation
import Canon.Lemmas.DerivedGeometry.SmoothDescent.AtlasVanishing
import Mathlib.CategoryTheory.Triangulated.TStructure.TruncLTGE

/-!
# Sheaves orthogonal to the connective ones

Write `connectiveHo X` for the connective sheaves in the homotopy category of quasi-coherent
sheaves on a prestack.  On a prestack with a strongly initial dg point `w` these are the sheaves
with connective value at `w`, the sheaves receiving only zero maps from them are those whose value
at `w` has homology in negative degrees only, and a sheaf with only zero maps to these is
connective: this is the t-structure of modules.

See more: Gaitsgory–Rozenblyum, *A study in derived algebraic geometry* I.3, 1.5.

## Main definitions and results

* `LanglandsSpectral.connectiveHo`, `LanglandsSpectral.IsOrthogonalToConnective`;
* `LanglandsSpectral.isOrthogonalToConnective_iff_value`: the values of the orthogonal;
* `LanglandsSpectral.connectiveHo_of_forall_orthogonal`: connectivity by orthogonality.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated CategoryTheory.Triangulated
  SSet Simplicial Opposite InfinityFoundations InfinityCat
open DerivedGeometry DerivedGeometry.Prestack

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

/-- The connective sheaves in the homotopy category. -/
def connectiveHo (X : Prestack k) : ObjectProperty (qcohHo.obj (op X)) :=
  fun M => M.as.as ∈ connectiveSheaves X

instance : (connectiveHo X).IsStableUnderRetracts where
  of_retract r h := mem_connectiveSheaves_of_retract r h

/-- A sheaf receiving only one map from each connective sheaf. -/
def IsOrthogonalToConnective (M : qcohHo.obj (op X)) : Prop :=
  ∀ N, connectiveHo X N → Subsingleton (N ⟶ M)

/-- Pullback keeps connective sheaves connective. -/
theorem connectiveHo_pullback (f : X ⟶ Y) {M : qcohHo.obj (op Y)} (h : connectiveHo Y M) :
    connectiveHo X ((sheafPullback f).obj M) := fun y a n hn => by
  exact (congrArg (fun T : SemifreeTuple k => ∀ a, (T.obj a).toDGModule.HomologyVanishes n)
    (valueTuple_pullback f M.as.as y)).mpr (fun a => h _ a n hn) a

section Shift

variable [HasShift (hoFunctor.obj (QCoh X : SSet.{u + 1})) ℤ]
  (ψ : SuspensionIso (QCoh X : SSet.{u + 1})
    (shiftFunctor (hoFunctor.obj (QCoh X : SSet.{u + 1})) (1 : ℤ)))

include ψ

/-- Shifting a sheaf shifts the homology of its values. -/
theorem homologyVanishes_valueTuple_shift_iff (M : hoFunctor.obj (QCoh X : SSet.{u + 1}))
    (y : (dgPoints X : SSet.{u + 1}) _⦋0⦌) (n m : ℤ) :
    (∀ a, ((valueTuple X (M⟦n⟧).as.as y).obj a).toDGModule.HomologyVanishes m) ↔
      ∀ a, ((valueTuple X M.as.as y).obj a).toDGModule.HomologyVanishes (m - n) := by
  have hD := isStableCategory_qcoh X
  have := hD.quasicategory
  have hM := isStableCategory_underlying_modProj (k := k) (v := (dgPoints.algebra X).app _ y)
  have := hM.quasicategory
  have hev := preservesSmallColimits_underlyingEvaluation X y
  exact forall_homologyVanishes_shift_iff ψ hD (underlyingEvaluation X y)
    ((preservesSmallColimits_iff _).1 hev _ fun _ => inferInstance)
    (fun x hx => isZeroVertex_app_of_preservesSmallColimits hev hM.exists_zero hx) M n m

end Shift

variable {w : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hw : IsStronglyInitial w)

include hw

/-- On a prestack with a strongly initial dg point connectivity is read there. -/
theorem connectiveHo_of_value {M : qcohHo.obj (op X)}
    (h : ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple X M.as.as w).obj a).toDGModule.HomologyVanishes n) :
    connectiveHo X M := fun y a n hn => by
  have := quasicategory_dgAlgebra k
  obtain ⟨e⟩ := hw.nonempty_edge y
  exact connective_valueTuple_of_edge M.as.as (isCoCartesianFibration_moduleFamilyProj k) e h a n hn

/-- The t-structure of the values at a strongly initial dg point, on sheaves. -/
theorem orthogonality_value :
    (∀ N M : qcohHo.obj (op X),
      (∀ a, ∀ n : ℤ, n < 0 → ((valueTuple X N.as.as w).obj a).toDGModule.HomologyVanishes n) →
      (∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple X M.as.as w).obj a).toDGModule.HomologyVanishes n) →
        Subsingleton (N ⟶ M)) ∧
    (∀ N : qcohHo.obj (op X),
      (∀ M : qcohHo.obj (op X),
        (∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple X M.as.as w).obj a).toDGModule.HomologyVanishes n) →
          Subsingleton (N ⟶ M)) →
      ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple X N.as.as w).obj a).toDGModule.HomologyVanishes n) ∧
    ∀ M : qcohHo.obj (op X),
      (∀ N : qcohHo.obj (op X),
        (∀ a, ∀ n : ℤ, n < 0 → ((valueTuple X N.as.as w).obj a).toDGModule.HomologyVanishes n) →
          Subsingleton (N ⟶ M)) →
      ∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple X M.as.as w).obj a).toDGModule.HomologyVanishes n := by
  let C : SSet.{u + 1} := (underlying (modProj ((dgPoints.algebra X).app _ w)) : SSet.{u + 1})
  have hC : IsStableCategory C :=
    isStableCategory_underlying_modProj (k := k) (v := (dgPoints.algebra X).app _ w)
  have := hC.quasicategory
  let _ : HasShift (hoFunctor.obj C) ℤ := suspensionHasShift hC
  let _ : Preadditive (hoFunctor.obj C) := hoPreadditive hC
  have : HasZeroObject (hoFunctor.obj C) := hasZeroObject_hoFunctor hC.exists_zero
  have : ∀ n : ℤ, (shiftFunctor (hoFunctor.obj C) n).Additive :=
    additive_shiftFunctor_hoFunctor hC
  let _ : Pretriangulated (hoFunctor.obj C) :=
    cofiberPretriangulated hC (suspensionShiftIso hC)
  obtain ⟨t, ht⟩ := exists_tStructure_underlying_modProj (suspensionShiftIso hC) fun _ => Iff.rfl
  have := (isStableCategory_qcoh X).quasicategory
  let P : qcohHo.obj (op X) ⥤ hoFunctor.obj C :=
    (hoFunctor.map (underlyingEvaluation X w)).toFunctor
  have : P.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_underlyingEvaluation_of_isStronglyInitial X hw)
  have hle : ∀ N : qcohHo.obj (op X), t.IsLE (P.obj N) 0 ↔
      ∀ a, ∀ n : ℤ, n < 0 → ((valueTuple X N.as.as w).obj a).toDGModule.HomologyVanishes n :=
    fun N => ⟨fun h a n hn => (ht 0 _).1.1 h.le a n (by omega),
      fun h => ⟨(ht 0 _).1.2 fun a n hn => h a n (by omega)⟩⟩
  have hge : ∀ N : qcohHo.obj (op X), t.IsGE (P.obj N) 1 ↔
      ∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple X N.as.as w).obj a).toDGModule.HomologyVanishes n :=
    fun N => ⟨fun h a n hn => (ht 1 _).2.1 h.ge a n (by omega),
      fun h => ⟨(ht 1 _).2.2 fun a n hn => h a n (by omega)⟩⟩
  refine ⟨fun N M hN hM => ?_, fun N h => (hle N).1 ?_, fun M h => (hge M).1 ?_⟩
  · have := (hle N).2 hN
    have := (hge M).2 hM
    exact ⟨fun f g => P.map_injective ((t.zero _ 0 1 (by omega)).trans
      (t.zero _ 0 1 (by omega)).symm)⟩
  · rw [t.isLE_iff_orthogonal 0 1 rfl]
    intro Y f hY
    have := (hge (P.objPreimage Y)).1 (t.isGE_of_iso (P.objObjPreimageIso Y).symm 1)
    have := h _ this
    have hs : Subsingleton (P.obj N ⟶ P.obj (P.objPreimage Y)) := ⟨fun f g => by
      rw [← P.map_preimage f, ← P.map_preimage g, Subsingleton.elim (P.preimage f) (P.preimage g)]⟩
    exact (cancel_mono (P.objObjPreimageIso Y).inv).1 (Subsingleton.elim _ _)
  · rw [t.isGE_iff_orthogonal 0 1 rfl]
    intro Y f hY
    have := (hle (P.objPreimage Y)).1 (t.isLE_of_iso (P.objObjPreimageIso Y).symm 0)
    have := h _ this
    have hs : Subsingleton (P.obj (P.objPreimage Y) ⟶ P.obj M) := ⟨fun f g => by
      rw [← P.map_preimage f, ← P.map_preimage g, Subsingleton.elim (P.preimage f) (P.preimage g)]⟩
    exact (cancel_epi (P.objObjPreimageIso Y).hom).1 (Subsingleton.elim _ _)

/-- On a prestack with a strongly initial dg point the sheaves orthogonal to the connective ones
are those whose value there has homology in negative degrees only. -/
theorem isOrthogonalToConnective_iff_value {M : qcohHo.obj (op X)} :
    IsOrthogonalToConnective M ↔
      ∀ a, ∀ n : ℤ, 0 ≤ n → ((valueTuple X M.as.as w).obj a).toDGModule.HomologyVanishes n := by
  obtain ⟨h₁, -, h₃⟩ := orthogonality_value hw
  exact ⟨fun h => h₃ M fun N hN => h N (connectiveHo_of_value hw hN),
    fun h N hN => h₁ N M (fun a n hn => hN w a n hn) h⟩

/-- A sheaf with one map to each sheaf orthogonal to the connective ones is connective. -/
theorem connectiveHo_of_forall_orthogonal {N : qcohHo.obj (op X)}
    (h : ∀ M, IsOrthogonalToConnective M → Subsingleton (N ⟶ M)) : connectiveHo X N :=
  connectiveHo_of_value hw ((orthogonality_value hw).2.1 N fun M hM =>
    h M ((isOrthogonalToConnective_iff_value hw).2 hM))

end LanglandsSpectral

end
