/-
Connections on manifolds with a long neck whose slices on the neck are irreducible.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.BasicWedge
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.IrreducibleSlices

/-!
# Irreducible slices on long necks

The connections on a manifold with a long neck whose slices on the neck are irreducible, except near
its ends, are an open set which is invariant under gauge transformations.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.sliceIrreducibles X F W' a`: these connections.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.gaugeTransform_mem_sliceIrreducibles`: they are
  invariant.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isNeighbourhood_sliceIrreducibles`: they are an
  open set.
* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.leftSection_mem`: their parts in the halves.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*}
  [TopologicalSpace L] [ChartedSpace H₁ L] [IsManifold I₁ ∞ L] {E₂ : Type*} [NormedAddCommGroup E₂]
  [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*}
  [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R] {T : MetricFrame I M 4}
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {r : ℝ}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {E' : Type*}
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [MeasurableSpace E']
  [BorelSpace E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*}
  {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- The connections whose slices on the neck are irreducible at the times from `a` up to `a` before
its end. -/
def sliceIrreducibles (X : LongNeck T' s T'' s' T r) (F : QuaternionBundle T)
    (W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)) (a : ℝ) : Set (M → FormSpace) :=
  {A | F.IsConnection A ∧ ∀ k, ∀ t ∈ Icc a (2 * r + 6 - a),
    sliceForm ((W'.endAt (.inl k)).map.trans X.left) t A ∈ (K k).bundle.irreducibles}

variable {X : LongNeck T' s T'' s' T r} (hX : X.JoinsEnds F W' W'') {a : ℝ} (ha : 3 < a)
include hX

omit [FiniteDimensional ℝ E] in
/-- The part of a neck in the left half. -/
theorem JoinsEnds.source_eq (k : η) :
    ((W'.endAt (.inl k)).map.trans X.left).source = Ioo 0 (2 * r + 3) ×ˢ univ := by
  ext p
  have h1 : p ∈ (W'.endAt (.inl k)).map.source ↔ 0 < 1 * p.1 := (W'.endAt (.inl k)).mem_source_map p
  have h2 (h : p ∈ (W'.endAt (.inl k)).map.source) :
      s ((W'.endAt (.inl k)).map p) < 2 * r ↔ 1 * p.1 < 2 * r + 3 := by
    have h3 : s ((W'.endAt (.inl k)).map p) = PropertyP.lateTime (1 * p.1 - 1) :=
      hX.isEndTime_left.apply_map k p h
    rw [h3, PropertyP.lateTime_lt_iff (by linarith [X.pos])]
    constructor <;> intro h <;> linarith
  rw [OpenPartialHomeomorph.trans_source, X.isNeckHalf_left.source_eq]
  rw [one_mul] at h1 h2
  exact ⟨fun h => ⟨⟨h1.1 h.1, (h2 h.1).1 h.2⟩, mem_univ _⟩,
    fun h => ⟨h1.2 h.1.1, (h2 (h1.2 h.1.1)).2 h.1.2⟩⟩

include ha

/-- They are invariant under gauge transformations. -/
theorem JoinsEnds.gaugeTransform_mem_sliceIrreducibles [J.Boundaryless] [I.Boundaryless]
    [T2Space M] {A : M → FormSpace} (hA : A ∈ X.sliceIrreducibles F W' a) {u : M → ℍ[ℝ]}
    (hu : u ∈ F.gaugeGroup) : F.gaugeTransform u A ∈ X.sliceIrreducibles F W' a := by
  refine ⟨hA.1.gaugeTransform hu, fun k t ht => ?_⟩
  have h1 := (W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left
  have h2 (y : (K k).Slice) : (t, y) ∈ ((W'.endAt (.inl k)).map.trans X.left).source :=
    hX.source_eq k ▸ ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_univ _⟩
  rw [sliceForm_gaugeTransform h1 h2 hu.1]
  exact mem_irreducibles_gaugeTransform (hA.2 k t ht) (mem_gaugeGroup_slice h1 h2 hu)

/-- Nearby connections belong to them, too. -/
theorem JoinsEnds.isNeighbourhood_sliceIrreducibles [J.Boundaryless] [Finite η] {A : M → FormSpace}
    (hA : A ∈ X.sliceIrreducibles F W' a) : F.IsNeighbourhood (X.sliceIrreducibles F W' a) A := by
  obtain ⟨C, hC, m, δ, hδ, h⟩ := IsNeighbourhood.iInter fun k => hA.1.isNeighbourhood_slice
    ((W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left) (hX.source_eq k)
    (isCompact_Icc (a := a) (b := 2 * r + 6 - a)) (fun t ht => ⟨by linarith [ht.1],
      by linarith [ht.2]⟩) (hA.2 k)
  exact ⟨C, hC, m, δ, hδ, fun B hB hBA => ⟨hB, fun k => mem_iInter.1 (h B hB hBA) k⟩⟩

/-- **Their part in the left half** has irreducible slices. -/
theorem JoinsEnds.leftSection_mem [FiniteDimensional ℝ E₁] [IsEmpty κ] {A : M → FormSpace}
    (hA : A ∈ X.sliceIrreducibles F W' a) {D : ℝ} (har : a + 1 ≤ r) (hD : D ≤ r + 7 / 2) :
    X.leftSection FormSpace A ∈ {A | F'.IsConnection A ∧ A ∈ W'.irreducibleOn (Ioo a D)} := by
  refine ⟨X.isNeckHalf_left.isConnection_toHalf hX.isIdentification_left X.isNeckTime_left
    (by linarith) hA.1, ?_⟩
  rintro (k | k) t ht
  · have h1 := hA.2 k t ⟨ht.1.le, by linarith [ht.2]⟩
    rw [← one_mul t] at h1
    refine (congrArg (· ∈ (K k).bundle.irreducibles) (funext fun y => ?_)).mp h1
    refine congrArg (tailForm 3 ℍ[ℝ]) (X.leftSection_apply A ?_).symm
    refine hX.isEndTime_left.apply_inl_le (by linarith) k (p := (1 * t, y)) ?_ ?_
    · show 0 < 1 * (1 * t)
      linarith [ht.1]
    · show 1 * (1 * t) ≤ r + 1 + 3
      linarith [ht.2]
  · exact isEmptyElim k

/-- **Their part in the right half** has irreducible slices. -/
theorem JoinsEnds.rightSection_mem [FiniteDimensional ℝ E₂] [IsEmpty κ'] {A : M → FormSpace}
    (hA : A ∈ X.sliceIrreducibles F W' a) {D : ℝ} (har : a + 1 ≤ r) (hD : D ≤ r + 7 / 2) :
    X.swap.leftSection FormSpace A ∈
      {A | F''.IsConnection A ∧ A ∈ W''.irreducibleOn (Ioo a D)} := by
  refine ⟨X.isNeckHalf_right.isConnection_toHalf hX.isIdentification_right X.isNeckTime_right
    (by linarith) hA.1, ?_⟩
  rintro (k | k) t ht
  · have h1 := hA.2 k (2 * r + 6 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
    refine (congrArg (· ∈ (K k).bundle.irreducibles) (funext fun y => ?_)).mp h1
    refine congrArg (tailForm 3 ℍ[ℝ]) (Eq.trans ?_ (X.swap.leftSection_apply A ?_).symm)
    · have h2 := hX.apply_neck k (2 * r + 6 - t) y ⟨by linarith [ht.2], by linarith [ht.1]⟩
      exact congrArg A (h2.trans (congrArg (fun t => X.right ((W''.endAt (.inl k)).map (t, y)))
        (show 2 * r + 6 - t - (2 * r + 6) = -1 * t by ring)))
    · refine hX.isEndTime_right.apply_inl_le (by linarith) k (p := (-1 * t, y)) ?_ ?_
      · show 0 < -1 * (-1 * t)
        linarith [ht.1]
      · show -1 * (-1 * t) ≤ r + 1 + 3
        linarith [ht.2]
  · exact isEmptyElim k

end FurtherProofs.InstantonKnot.LongNeck
