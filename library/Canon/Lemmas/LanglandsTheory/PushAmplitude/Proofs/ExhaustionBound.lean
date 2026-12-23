import Canon.Bridge.Proofs.DerivedGeometry.ModuleTStructure
import Canon.Lemmas.LanglandsTheory.PushAmplitude.SequenceColimit
import Canon.Lemmas.DerivedGeometry.DGModule.UnitHomology
import Canon.Lemmas.InfinityCat.Generation.PreservesCoproducts
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.FieldBound
import Mathlib.CategoryTheory.Triangulated.Adjunction

/-!
# Bounds along exhausting sequences

Let sheaves `W n ⟶ M` on a prestack become isomorphisms at each field point for large `n`, and let
field points detect zero sheaves.  Then `M` is the cone of one minus the shift of the sequence, so
a left adjoint of a pullback takes `M` to a sheaf bounded at field points by `m` as soon as it
takes every `W n` to one: pushes of bounded stages bound the push from an ind-scheme.

## Main results

* `LanglandsTheory.exists_triangle_exhaustion`: the telescope;
* `LanglandsTheory.fieldBound_leftAdjoint_of_exhaustion`: the bound.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite
open InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
open CategoryTheory.Triangulated

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k] [CharZero k] {X Y : Prestack k}

variable [HasShift (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) ℤ]
  (φ : SuspensionIso (QCoh X : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))]
    [Preadditive (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))]
      [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  (hdist : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})), T ∈ distTriang
    (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) ↔ IsCofiberTriangle φ T)

include φ hdist in
/-- Homology of the values at a point in one degree is given by a homological functor to groups
with finitely supported elements on the images of countable coproducts. -/
theorem exists_valueDegree {R : {R : CommDGAlgCat.{u} k // IsSemifree R}}
    {p : (dgPoints X : SSet.{u + 1}) _⦋0⦌} (hp : (dgPoints.algebra X).app _ p = algebraVertex R)
    (n : ℤ) :
    ∃ K : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) ⥤ AddCommGrpCat.{u + 1}, K.IsHomological ∧
      (∀ M : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})), IsZero (K.obj M) ↔
        (moduleOf R ((pointValue hp).app _ M.as.as)).toDGModule.HomologyVanishes n) ∧
      (∀ {M N : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))} (f : M ⟶ N),
        IsIso ((SSet.hoFunctor.map (pointValue hp)).toFunctor.map f) →
        ∀ j : ℤ, IsIso (K.map (f⟦j⟧' ))) ∧
      ∀ {A : Type (u + 1)} [Category.{u + 1} A] [Preadditive A] [HasCoproducts.{u} A]
        (F : A ⥤ (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))) [F.Additive]
          [PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) F]
        (V : ℕ → A),
        CompactLocalizing.HasFiniteSupports.{u} (F ⋙ K) V := by
  have hC := isStableCategory_qcoh X
  have := hC.quasicategory
  have := quasicategory_moduleCategory R
  have hS := isStableCategory_moduleCategory R
  let := hoPreadditive hS
  let := suspensionHasShift hS
  have := hasZeroObject_hoFunctor hS.exists_zero
  have := fun j => additive_shiftFunctor_hoFunctor hS j
  let ψ := suspensionShiftIso hS
  let := cofiberPretriangulated hS ψ
  obtain ⟨_, _⟩ := exists_isTriangulated_of_preservesSmallColimits
    (preservesSmallColimits_pointValue hp) hS.exists_zero φ ψ hC.exists_zero
    (hasColimitsOfShape_of_isCocomplete (isCocomplete_qcoh X) fun _ => inferInstance) hdist
    (fun _ => Iff.rfl)
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ))
      (SSet.hoFunctor.map (pointValue hp)).toFunctor :=
    DiscreteDiagram.preservesCoproducts.{u, u + 1} _ (isCocomplete_qcoh X)
      (fun _ _ => (preservesSmallColimits_iff _).1 (preservesSmallColimits_pointValue hp) _
        fun _ => ‹Small.{u} _›) _
  let G := (SSet.hoFunctor.map (pointValue hp)).toFunctor
  let E : SSet.hoFunctor.obj (moduleCategory R) :=
    SSet.hoObj (moduleObject R ((SemifreeModule.unit R.1.obj).shift n))
  refine ⟨G ⋙ preadditiveCoyoneda.obj (op E), inferInstance, fun M => ?_, fun f hf j => ?_,
    fun F _ _ V => CompactLocalizing.hasFiniteSupports_coyoneda (F ⋙ G)
      (factorsFiniteSums_shift_unit R n) V⟩
  · obtain ⟨F, rfl⟩ : ∃ F : (QCoh X : SSet.{u + 1}) _⦋0⦌,
    (SSet.hoObj F : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))) = M :=
      SSet.Truncated.HomotopyCategory.mk_surjective M
    change IsZero ((preadditiveCoyoneda.obj (op E)).obj (SSet.hoObj ((pointValue hp).app _ F))) ↔
      (moduleOf R ((pointValue hp).app _ F)).toDGModule.HomologyVanishes n
    obtain ⟨N, hN⟩ := exists_eq_moduleObject ((pointValue hp).app _ F)
    rw [hN, moduleOf_moduleObject, ← forall_hom_shift_unit_eq_zero_iff R n N]
    exact ⟨fun h f => @Subsingleton.elim _ (AddCommGrpCat.subsingleton_of_isZero h) f 0,
      fun h => @AddCommGrpCat.isZero_of_subsingleton _
        ⟨fun f g => (h f).trans (h g).symm⟩⟩
  · have : IsIso (G.map f) := hf
    have : IsIso (G.map (f⟦j⟧' )) := (NatIso.isIso_map_iff (G.commShiftIso j) f).2
      (inferInstanceAs (IsIso ((G.map f)⟦j⟧' )))
    exact inferInstanceAs (IsIso ((preadditiveCoyoneda.obj (op E)).map (G.map (f⟦j⟧' ))))

variable [HasCoproducts.{u} (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))]
  {W : ℕ → (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))} {t : ∀ n, W n ⟶ W (n + 1)}
    {M : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))}
  (a : ∀ n, W n ⟶ M)

include φ hdist in
/-- **The telescope of an exhaustion**: a sheaf is the cone of one minus the shift of a sequence
over it that becomes constant at each field point, where field points detect zero sheaves. -/
theorem exists_triangle_exhaustion (ha : ∀ n, t n ≫ a (n + 1) = a n)
    (hdet : ∀ N : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})), (∀ m, fieldBound X m N) → IsZero N)
    (hiso : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (hp : (dgPoints.algebra X).app _ p = algebraVertex R),
      IsFieldAlgebra R → ∃ N, ∀ n, N ≤ n →
        IsIso ((SSet.hoFunctor.map (pointValue hp)).toFunctor.map (a n))) :
    ∃ δ, Triangle.mk (CompactLocalizing.oneSubShift.{u} W t)
      (Sigma.desc fun n : ULift.{u} ℕ => a n.down) δ ∈ distTriang
        (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) := by
  let I := {q : Σ R : {R : CommDGAlgCat.{u} k // IsSemifree R},
    (dgPoints X : SSet.{u + 1}) _⦋0⦌ //
      (dgPoints.algebra X).app _ q.2 = algebraVertex q.1 ∧ IsFieldAlgebra q.1}
  choose K hK hz hi hs using fun q : I × ℤ => exists_valueDegree φ hdist q.1.2.1 q.2
  refine CompactLocalizing.exists_triangle_of_eventually_isIso ha K (fun N hN => hdet N
    fun m => fieldBound_iff.2 fun R p hp hR n _ => (hz (⟨⟨R, p⟩, hp, hR⟩, n) N).1
      ((hN _ 0).of_iso ((K _).mapIso ((shiftFunctorZero _ ℤ).app N).symm)))
    (fun q j => hs q (shiftFunctor _ j) W) fun q j => ?_
  obtain ⟨N, hN⟩ := hiso _ _ q.1.2.1 q.1.2.2
  exact ⟨N, fun n hn => hi q (a n) (hN n hn) j⟩

variable [HasShift (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ℤ]
  (φ' : SuspensionIso (QCoh Y : SSet.{u + 1})
    (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) (1 : ℤ)))
  [HasZeroObject (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
    [Preadditive (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
      [∀ n : ℤ, (shiftFunctor (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) n).Additive]
  [Pretriangulated (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))]
  (hdist' : ∀ T : Triangle (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})), T ∈ distTriang
    (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ↔ IsCofiberTriangle φ' T)

include φ hdist φ' hdist' in
/-- **Bounds on the pushes of an exhaustion bound the push**: a left adjoint that takes every
stage below the bound takes the exhausted sheaf below it. -/
theorem fieldBound_leftAdjoint_of_exhaustion
  {L : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})) ⥤ (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1}))}
    {Q : (SSet.hoFunctor.obj (QCoh Y : SSet.{u + 1})) ⥤
      (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1}))}
    (adj : L ⊣ Q)
    [Q.CommShift ℤ] [Q.IsTriangulated] (ha : ∀ n, t n ≫ a (n + 1) = a n)
    (hdet : ∀ N : (SSet.hoFunctor.obj (QCoh X : SSet.{u + 1})), (∀ m, fieldBound X m N) → IsZero N)
    (hiso : ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R})
      (p : (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (hp : (dgPoints.algebra X).app _ p = algebraVertex R),
      IsFieldAlgebra R → ∃ N, ∀ n, N ≤ n →
        IsIso ((SSet.hoFunctor.map (pointValue hp)).toFunctor.map (a n)))
    {m : ℤ} (hW : ∀ n, fieldBound Y m (L.obj (W n))) : fieldBound Y m (L.obj M) := by
  obtain ⟨δ, hT⟩ := exists_triangle_exhaustion φ hdist a ha hdet hiso
  refine fieldBound_iff.2 fun R p hp hR n hn => ?_
  let := adj.leftAdjointCommShift ℤ
  have := adj.commShift_of_rightAdjoint ℤ
  have := adj.isTriangulated_leftAdjoint
  have : PreservesColimitsOfShape (Discrete (ULift.{u} ℕ)) L :=
    adj.leftAdjoint_preservesColimits.preservesColimitsOfShape
  obtain ⟨K, _, hz, -, hs⟩ := exists_valueDegree φ' hdist' hp n
  have h0 : ∀ N, IsZero ((L ⋙ K).obj (N⟦(0 : ℤ)⟧)) ↔
      (moduleOf R ((pointValue hp).app _ (L.obj N).as.as)).toDGModule.HomologyVanishes n := fun N =>
    ((L ⋙ K).mapIso ((shiftFunctorZero _ ℤ).app N)).isZero_iff.trans (hz (L.obj N))
  exact (h0 M).1 (CompactLocalizing.isZero_of_triangle_oneSubShift (F := L ⋙ K) hT
    (fun j => hs (shiftFunctor _ j ⋙ L) W) 0
    fun j => (h0 (W j)).2 (fieldBound_iff.1 (hW j) R p hp hR n hn))

end LanglandsTheory

end
