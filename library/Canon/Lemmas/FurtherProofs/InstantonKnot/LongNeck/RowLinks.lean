/-
Data which are joined from three pieces in two orders are linked.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.LinkedLengths
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowClass
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RowFamilies

/-!
# Joining three pieces in two orders

Regular data are given on three pieces, which are joined in two long necks: the first two and then
the third one, or the last two and then the first one.  If all necks are long, then the two joined
data are linked by a path all of whose solutions have positive dimensions.

## Main results

* `FurtherProofs.InstantonKnot.Family.IsRegularIn.exists_forall_isStretchable`: the necks may
  become longer in short slabs.
* `FurtherProofs.InstantonKnot.LongNeck.IsRow.exists_forall_areLinked`: **the joined data are
  linked**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

section Data

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- Multiples of cylindrical terms with functions. -/
private theorem QuaternionBundle.Ends.smul_mem_cylindricalData {κ : Type} {N : κ → SliceDatum J}
    {ε : κ → ℝ} {W : F.Ends N ε} {R : ℝ} {G : T.Stretch} {τ τ' : (M → FormSpace) → M → FormSpace}
    {f : M → ℝ} (h : (G, τ) ∈ W.cylindricalData R)
    (h' : ∀ A, F.IsConnection A → ∀ x, τ' A x = f x • τ A x) : (G, τ') ∈ W.cylindricalData R := by
  obtain ⟨η, Ω, t, N', J', h1, h2⟩ := h
  refine ⟨η, Ω, t, N', J', h1, fun hA hx => ?_, fun j A B x hA hB hx hAB => ?_⟩
  · exact (h' _ hA _).trans ((congrArg (f _ • ·) (h2.eq_zero hA hx)).trans (smul_zero _))
  · exact (h' _ hA _).trans ((congrArg (f _ • ·) (h2.eq_of_slice j hA hB hx hAB)).trans
      (h' _ hB _).symm)

/-- **Regular data** have no solutions of negative dimension. -/
theorem Family.IsRegularIn.hasDimensionsFrom [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
    [BorelSpace M] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends N ε}
    {Q : Perturbation F} {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))} {Λ : Type*}
    [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} (h : P.IsRegularIn W Q 𝒟 0) :
    P.HasDimensionsFrom W univ 0 := fun x d z hz _ => by
  by_contra! hd
  exact ((h.isRegularTo x).nonneg ⟨hz.1, hz.2.1⟩ hz.2.2 hd.le).not_gt hd

/-- **Short slabs** of the ends may become longer, for regular data. -/
theorem Family.IsRegularIn.exists_forall_isStretchable [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [J.Boundaryless] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] {η κ : Type} [Finite η] [Finite κ] {K : η → SliceDatum J}
    {N : κ → SliceDatum J} {ε : κ → ℝ} {W : F.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
    {Q : Perturbation F} {R : ℝ} {P : Family F Unit}
    (h : P.IsRegularIn W Q (W.cylindricalData R) 0) {s : M → ℝ}
    (hs : IsEndTime (fun k => (W.toEnd (.inl k)).toEnd) s) (hE : finrank ℝ E = 4)
    (hE' : finrank ℝ E' = 3) (hN : ∀ k, (Sum.elim K N k).IsMorse)
    (hW : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y) {b : ℝ} (hb : 0 < b) :
    ∃ δ > 0, ∀ {r : ℝ} (S : Slab r), 0 < S.lower → S.upper < b → S.upper - S.lower < δ →
      P.IsStretchable W hs.toIsNeckTime S b 1 :=
  have (k : η ⊕ κ) := (hN k).connectedSpace
  h.toIsCylindrical.exists_forall_isStretchable hs (fun _ =>
    QuaternionBundle.Ends.eq_one_of_mem_cylindricalData (h.mem ())) hE hE' hN hW h.hasDimensionsFrom
      hb

end Data

namespace LongNeck

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {M₁₂ : Type*} [TopologicalSpace M₁₂] [ChartedSpace H M₁₂] [IsManifold I ∞ M₁₂]
  [MeasurableSpace M₁₂] [BorelSpace M₁₂] [T2Space M₁₂] [SigmaCompactSpace M₁₂]
  {M₂₃ : Type*} [TopologicalSpace M₂₃] [ChartedSpace H M₂₃] [IsManifold I ∞ M₂₃]
  [MeasurableSpace M₂₃] [BorelSpace M₂₃] [T2Space M₂₃] [SigmaCompactSpace M₂₃]
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  [MeasurableSpace M₁] [BorelSpace M₁] [T2Space M₁] [SigmaCompactSpace M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  [MeasurableSpace M₂] [BorelSpace M₂] [T2Space M₂] [SigmaCompactSpace M₂]
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H M₃] [IsManifold I ∞ M₃]
  [MeasurableSpace M₃] [BorelSpace M₃] [T2Space M₃] [SigmaCompactSpace M₃]
  {T : MetricFrame I M 4} {T₁₂ : MetricFrame I M₁₂ 4} {T₂₃ : MetricFrame I M₂₃ 4}
  {T₁ : MetricFrame I M₁ 4} {T₂ : MetricFrame I M₂ 4} {T₃ : MetricFrame I M₃ 4}
  {F : QuaternionBundle T} {F₁₂ : QuaternionBundle T₁₂} {F₂₃ : QuaternionBundle T₂₃}
  {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂} {F₃ : QuaternionBundle T₃}
  {u : M₁₂ → ℝ} {v : M₂₃ → ℝ} {s₁ : M₁ → ℝ} {s₂ t₂ : M₂ → ℝ} {s₃ : M₃ → ℝ} {a b : ℝ}
  {A : LongNeck T₁₂ u T₃ s₃ T b} {B : LongNeck T₁ s₁ T₂ s₂ T₁₂ a}
  {C : LongNeck T₁ s₁ T₂₃ v T a} {D : LongNeck T₂ t₂ T₃ s₃ T₂₃ b}
  {η η' κ κ' : Type} {K : η → SliceDatum J} {K' : η' → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}
  {W₁₂ : F₁₂.Ends (Sum.elim K' N) (Sum.elim (fun _ => 1) ε)}
  {W₂₃ : F₂₃.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {P : Family F Unit} {P₁₂ : Family F₁₂ Unit} {P₂₃ : Family F₂₃ Unit} {P₁ : Family F₁ Unit}
  {P₂ : Family F₂ Unit} {P₃ : Family F₃ Unit} {S₁ : Slab a} {S₂ : Slab b} {t e : ℝ}
  {Q : Perturbation F} {Q₂₃ : Perturbation F₂₃}
  {𝒟 : Set (T.Stretch × ((M → FormSpace) → M → FormSpace))}

omit [J.Boundaryless] [I.Boundaryless] [T2Space M] [SigmaCompactSpace M] [T2Space M₁]
  [SigmaCompactSpace M₁] [T2Space M₂₃] [SigmaCompactSpace M₂₃] in
/-- **One long neck** becomes longer. -/
private theorem JoinsEnds.isHalfAt_lengthened [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] [T2Space M₁] [SigmaCompactSpace M₁] [T2Space M₂₃] [SigmaCompactSpace M₂₃]
    (hC : C.JoinsEnds F W₁ W₂₃) (ht : 0 ≤ t) (hS₁ : t ≤ S₁.lower)
    (hS₁' : S₁.upper ≤ 2 * a - t) (h₁ : ∀ y, t < W₁.time y → (P₁.metric ()).toFun y = 1)
    (h₁' : ∀ k, (W₁.toEnd (.inl k)).IsSliceTermAfter (P₁.term ()) t)
    (h₂ : ∀ y, t < W₂₃.time y → (P₂₃.metric ()).toFun y = 1)
    (h₂' : ∀ k, (W₂₃.toEnd (.inl k)).IsSliceTermAfter (P₂₃.term ()) t)
    (h : C.IsHalfAt t P () P₁ ()) (h' : C.swap.IsHalfAt t P () P₂₃ ()) {m : ℝ} (hm : 0 ≤ m)
    {d : Family F Unit} (hd : C.IsLengthOf S₁ (P.metric ()) (P.term ()) m d) {G : Set M}
    (hG : IsCompact G) (hG' : ∀ y ∉ G, (C.longer S₁ m).toFun y = 1) :
    (hC.lengthened S₁ hm).IsHalfAt t (d.stretch hG hG') () P₁ () ∧
      (hC.lengthened S₁ hm).swap.IsHalfAt t (d.stretch hG hG') () P₂₃ () := by
  have h1 (y : M) : (d.metric ()).toFun y = (C.longer S₁ m).toFun y * (P.metric ()).toFun y := by
    rw [hd.metric_eq, MetricFrame.Stretch.mul_toFun]
  refine ⟨h.lengthened_left hC S₁ hm ht hS₁ hS₁' h1 (fun _ => hd.term_eq) hG hG'
    (fun y hy => h₁ y (not_le.1 fun h => ?_)) h₁', h'.lengthened_right hC S₁ hm ht hS₁ hS₁' h1
      (fun _ => hd.term_eq) hG hG' (fun y hy => h₂ y (not_le.1 fun h => ?_)) h₂'⟩
  · exact (hC.isEndTime_left.lt_of_lt (ht.trans_lt hy) (by linarith)).false
  · exact (hC.isEndTime_right.lt_of_lt (ht.trans_lt hy) (by linarith)).false

namespace IsRow

variable (h : IsRow A B C D)
  (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
  (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
  (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)
  (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃)
  -- the slabs
  (ht : 0 ≤ t) (hS₁ : t ≤ S₁.lower) (hS₁' : S₁.upper ≤ 2 * a - t) (hS₂ : t ≤ S₂.lower)
  (hS₂' : S₂.upper ≤ 2 * b - t)
  -- the data on the pieces
  (h₁ : P₁.IsCylindricalAfter W₁ t) (h₂ : P₂.IsCylindricalAfter W₂ t)
  (h₃ : P₃.IsCylindricalAfter W₃ t)
  -- the data on the whole and on the last two pieces
  (hCP : C.IsHalfAt t P () P₁ ()) (hCP' : C.swap.IsHalfAt t P () P₂₃ ())
  (hDP : D.IsHalfAt t P₂₃ () P₂ ()) (hDP' : D.swap.IsHalfAt t P₂₃ () P₃ ())
  (hP₂₃ : ∀ x, t < W₂₃.time x → (P₂₃.metric ()).toFun x = 1)
  (hP₂₃' : ∀ k, (W₂₃.toEnd k).IsSliceTermAfter (P₂₃.term ()) t)
include h hA hA' hC hD hD' ht hS₁ hS₁' hS₂ hS₂' h₁ h₂ h₃ hCP hCP' hDP hDP' hP₂₃ hP₂₃'

omit [J.Boundaryless] [MeasurableSpace M₁₂] [BorelSpace M₁₂] [T2Space M₁₂]
  [SigmaCompactSpace M₁₂] in
/-- The data for all lengths are joined from those of the pieces. -/
private theorem isJoinedRow {m n : ℝ} (hm : 0 ≤ m) (hn : 0 ≤ n) {d : Family F Unit}
    {x : Family F₂₃ Unit} (hd : C.IsLengthOf S₁ (A.longer S₂ n * P.metric ()) (P.term ()) m d)
    (hx : D.IsLengthOf S₂ (P₂₃.metric ()) (P₂₃.term ()) n x) :
    IsJoinedRow hC hD S₁ S₂ hm hn t P₁ P₂ P₃ x d := by
  have h1 {G} (hG : IsCompact G) (hG' : ∀ y ∉ G, (D.longer S₂ n).toFun y = 1) :=
    hD.isHalfAt_lengthened ht hS₂ hS₂' (fun _ => h₂.metric_eq_one) (fun k Z hZ y z hz =>
      h₂.term_map hZ ht hz z) (fun _ => h₃.metric_eq_one) (fun k Z hZ y z hz =>
        h₃.term_map hZ ht hz z) hDP hDP' hn hx hG hG'
  have h4 {G} (hG : IsCompact G) (hG' : ∀ y ∉ G, (C.longer S₁ m).toFun y = 1) :=
    h.isHalfAt_lengthened_left hm hn ht hA hA' hC hd hG hD hD' hS₁ hS₁' hx hCP hCP'
      (fun _ => h₁.metric_eq_one) hP₂₃ (fun k Z hZ y z hz => h₁.term_map (k := .inl k) hZ ht hz z)
      (fun k => hP₂₃' (.inl k)) hG'
  exact ⟨fun hG hG' => (h4 hG hG').1, fun hG hG' => (h4 hG hG').2, fun hG hG' => (h1 hG hG').1,
    fun hG hG' => (h1 hG hG').2⟩

variable [Finite η] [Finite η'] [Finite κ] [Finite κ'] (hE : finrank ℝ E = 4)
  (hE' : finrank ℝ E' = 3) (hK : ∀ k, (K k).IsMorse) (hK' : ∀ k, (K' k).IsMorse)
  (hN : ∀ k, (N k).IsMorse) (hN' : ∀ k, (N' k).IsMorse)
  (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
  (hM₁ : ∀ U : Set M₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
  (hM₂ : ∀ U : Set M₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
  (hM₃ : ∀ U : Set M₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y)
  (hte : t ≤ e) (hea : e < a) (heb : e < b) (hm₁ : P₁.HasDimensionsFrom W₁ univ 0)
  (hm₂ : P₂.HasDimensionsFrom W₂ univ 0) (hm₃ : P₃.HasDimensionsFrom W₃ univ 0)
  (hp₁ : P₁.IsStretchable W₁ C.isNeckTime_left S₁ e 1)
  (hp₂ : P₂.IsStretchable W₂ D.isNeckTime_left S₂ e 1)
include hB hC' hE hE' hK hK' hN hN' hM hM₁ hM₂ hM₃ hte hea heb hm₁ hm₂ hm₃ hp₁ hp₂

omit [MeasurableSpace M₁₂] [BorelSpace M₁₂] [T2Space M₁₂] [SigmaCompactSpace M₁₂] in
/-- **The data for all large lengths** are linked. -/
private theorem exists_forall_areLinked_of_isLengthOf {d : ℝ → ℝ → Family F Unit}
    {x : ℝ → Family F₂₃ Unit} (hd : ∀ m ≥ 0, ∀ n ≥ 0, (d m n).IsIn W Q 𝒟)
    (hd' : ∀ m ≥ 0, ∀ n ≥ 0,
      C.IsLengthOf S₁ (A.longer S₂ n * P.metric ()) (P.term ()) m (d m n))
    (hx : ∀ n ≥ 0, (x n).IsOver W₂₃ Q₂₃)
    (hx' : ∀ n ≥ 0, D.IsLengthOf S₂ (P₂₃.metric ()) (P₂₃.term ()) n (x n))
    (hQ : ∀ y ∈ Q.support, 0 < W.time y) (hQ₂₃ : ∀ y ∈ Q₂₃.support, 0 < W₂₃.time y)
    (h𝒟 : ∀ {G τ τ'} {f : M → ℝ}, (G, τ) ∈ 𝒟 →
      (∀ A, F.IsConnection A → ∀ x, τ' A x = f x • τ A x) → (G, τ') ∈ 𝒟) :
    ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, ∀ m' ≥ k, ∀ n' ≥ k,
      Family.AreLinked W Q 𝒟 (d (m : ℕ) (n : ℕ)) (d (m' : ℕ) (n' : ℕ)) := by
  have hs : IsEndTime (fun k => (W₂.toEnd (.inr k)).toEnd) s₂ := hB.isEndTime_right
  refine LongNeck.exists_forall_areLinked (P₁ := P₁) (P₂ := P₂) (P₃ := P₃) hC hC' hD hD'
    (fun n hn => h.isStretchedRight S₂ hs hn hD.isEndTime_left)
    (fun n hn => hA.longer_eq_one_of_time_pos S₂ hn hA') hE hE' hK hK' hN hN' hM hM₁ hM₂ hM₃ hte hea
    (x := x) (D := d) (fun {m n} hm hn => h.isJoinedRow hA hA' hC hD hD' ht hS₁ hS₁' hS₂ hS₂' h₁ h₂
      h₃ hCP hCP' hDP hDP' hP₂₃ hP₂₃' hm hn (hd' m hm n hn) (hx' n hn)) hd hQ h𝒟 hp₁ hp₂
    h₁.isCylindrical h₂.isCylindrical h₃.isCylindrical hm₁ hm₂ hm₃ (by linarith) hA hA'
    (fun y hy => ?_) h.isThreePieces.time_right (fun n hn m hm => hd' m hm n hn)
    (G₂ := fun m => C.longer S₁ m * P.metric ())
    (fun m hm n hn => ⟨?_, fun hZ => (hd' m hm n hn).term_eq hZ⟩) hx hQ₂₃ hx'
  · obtain ⟨h1, h2⟩ := h.left_left y (by
      rwa [B.isNeckHalf_left.source_eq, ← C.isNeckHalf_left.source_eq])
    have h3 := A.isNeckHalf_left.apply_eq (B.left y) (by linarith [A.pos])
    rw [h2] at h3
    linarith
  · rw [(hd' m hm n hn).metric_eq]
    refine MetricFrame.Stretch.ext (funext fun y => ?_)
    show (C.longer S₁ m).toFun y * ((A.longer S₂ n).toFun y * (P.metric ()).toFun y) =
      (A.longer S₂ n).toFun y * ((C.longer S₁ m).toFun y * (P.metric ()).toFun y)
    rw [hC.longer_eq S₁ hm, hA.longer_eq S₂ hn, ← mul_assoc, ← mul_assoc]
    refine congrArg (· * _) ?_
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul]
    module

end IsRow

/-- **Three pieces in a row** with regular data.  Let `p` be joined first in the neck `B` and then
in `A`, and let `p'` be joined first in `D` and then in `C`.  If all necks are long, then `p` and
`p'` are linked. -/
theorem IsRow.exists_forall_areLinked [Finite η] [Finite η'] [Finite κ] [Finite κ']
    (h : IsRow A B C D)
    (hA : A.JoinsEnds F W₁₂ W₃) (hA' : A.HasOuterEnds W₁₂ W₃ W)
    (hB : B.JoinsEnds F₁₂ W₁ W₂.swap) (hB' : B.HasOuterEnds W₁ W₂.swap W₁₂.swap)
    (hC : C.JoinsEnds F W₁ W₂₃) (hC' : C.HasOuterEnds W₁ W₂₃ W)
    (hD : D.JoinsEnds F₂₃ W₂ W₃) (hD' : D.HasOuterEnds W₂ W₃ W₂₃) {c R R₀ : ℝ} (hc : 0 < c)
    (hce : c + 3 ≤ e) (hea : e < a) (heb : e + 2 ≤ b) (hS₁ : c + 3 ≤ S₁.lower)
    (hS₂ : c + 3 ≤ S₂.lower) (h₁ : P₁.IsCylindricalAfter W₁ c) (h₂ : P₂.IsCylindricalAfter W₂ c)
    (h₃ : P₃.IsCylindricalAfter W₃ c) (hR : 0 < R)
    {Q₁ : Perturbation F₁} {Q₂ : Perturbation F₂} {Q₃ : Perturbation F₃}
    (hQ₁ : W₁.IsLate Q₁.toFun R) (hQ₂ : W₂.IsLate Q₂.toFun R) (hQ₃ : W₃.IsLate Q₃.toFun R)
    (hr₁ : P₁.IsRegularIn W₁ Q₁ (W₁.cylindricalData R) 0)
    (hr₂ : P₂.IsRegularIn W₂ Q₂ (W₂.cylindricalData R) 0)
    (hr₃ : P₃.IsRegularIn W₃ Q₃ (W₃.cylindricalData R) 0)
    (hR₀ : 0 < R₀) (hQ : W.IsLateTerm Q R₀) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).IsMorse) (hK' : ∀ k, (K' k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hM : ∀ U : Set M, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y)
    (hM₁ : ∀ U : Set M₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
    (hM₂ : ∀ U : Set M₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
    (hM₃ : ∀ U : Set M₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y)
    (hp₁ : P₁.IsStretchable W₁ C.isNeckTime_left S₁ e 1)
    (hp₂ : P₂.IsStretchable W₂ D.isNeckTime_left S₂ e 1) :
    ∃ k : ℕ, ∀ m ≥ k, ∀ n ≥ k, ∀ n' ≥ k, ∀ m' ≥ k, ∀ {y : Family F₁₂ Unit} {y' : Family F₂₃ Unit}
      {p p' : Family F Unit},
      (hB.lengthened S₁ m.cast_nonneg).IsJoinedAt (y.stretch (W₁₂.swap.isEndSystem.isCompact_le 0)
        fun x hx => hB.longer_eq_one_of_time_pos S₁ m.cast_nonneg hB' x (not_le.1 hx))
          () P₁ () P₂ () →
      (hA.lengthened S₂ n.cast_nonneg).IsJoinedAt (p.stretch (W.isEndSystem.isCompact_le 0)
        fun x hx => hA.longer_eq_one_of_time_pos S₂ n.cast_nonneg hA' x (not_le.1 hx))
          () y () P₃ () →
      (hD.lengthened S₂ n'.cast_nonneg).IsJoinedAt (y'.stretch (W₂₃.isEndSystem.isCompact_le 0)
        fun x hx => hD.longer_eq_one_of_time_pos S₂ n'.cast_nonneg hD' x (not_le.1 hx))
          () P₂ () P₃ () →
      (hC.lengthened S₁ m'.cast_nonneg).IsJoinedAt (p'.stretch (W.isEndSystem.isCompact_le 0)
        fun x hx => hC.longer_eq_one_of_time_pos S₁ m'.cast_nonneg hC' x (not_le.1 hx))
          () P₁ () y' () → Family.AreLinked W Q (W.cylindricalData R) p p' := by
  have (k : η) := (hK k).connectedSpace
  have (k : η') := (hK' k).connectedSpace
  set t := c + 3 with ht
  have hct : c ≤ t := by linarith
  have hS₁' : S₁.upper ≤ e := hp₁.upper_le
  have hS₂' : S₂.upper ≤ e := hp₂.upper_le
  -- the base data
  obtain ⟨Q₁₂, hQ₁₂⟩ : ∃ Q₁₂, W₁₂.IsLateTerm Q₁₂ 1 := by
    obtain ⟨Q, h1, h2, h3, h4⟩ := W₁₂.exists_isLate one_pos
    exact ⟨Q, h1, h2, h3, _, h4⟩
  obtain ⟨Q₂₃, hQ₂₃⟩ : ∃ Q₂₃, W₂₃.IsLateTerm Q₂₃ 1 := by
    obtain ⟨Q, h1, h2, h3, h4⟩ := W₂₃.exists_isLate one_pos
    exact ⟨Q, h1, h2, h3, _, h4⟩
  obtain ⟨P₁₂, P₂₃, P, k₁₂, k₂₃, k, t₁₂, t₂₃, -, hB₁, hB₂, hD₁, hD₂, hA₁, hA₂, hC₁, hC₂⟩ :=
    h.exists_data hA hA' hB hB' hD hD' hc (by linarith) (by linarith) h₁ h₂ h₃
      (hr₁.isSlicedAfter hR hQ₁) (hr₂.isSlicedAfter hR hQ₂) (hr₃.isSlicedAfter hR hQ₃) one_pos
      hQ₁₂ one_pos hQ₂₃ hR₀ hQ
  have m₁₂ (y) (hy : t < W₁₂.time y) : (P₁₂.metric ()).toFun y = 1 :=
    QuaternionBundle.Ends.eq_one_of_mem_cylindricalData (k₁₂.mem ()) (by linarith)
  have m₂₃ (y) (hy : t < W₂₃.time y) : (P₂₃.metric ()).toFun y = 1 :=
    QuaternionBundle.Ends.eq_one_of_mem_cylindricalData (k₂₃.mem ()) (by linarith)
  have hd : ∀ m ≥ 0, ∀ n ≥ 0, ∃ d : Family F Unit, d.IsIn W Q (W.cylindricalData R) ∧
      C.IsLengthOf S₁ (A.longer S₂ n * P.metric ()) (P.term ()) m d := fun m hm n hn =>
    ⟨_, h.isIn_longerFamily hA hA' hC hC' hD hD' hm hn (t := t) (by linarith) hS₁ (by linarith) hS₂
      (by linarith) hR₀ hQ.le_time k.toIsOver hA₁ (hC₁.mono hct) (hC₂.mono hct) (hD₁.mono hct)
      (hD₂.mono hct) m₁₂ m₂₃ (fun k Z hZ y z hz => t₂₃ _ Z hZ y z (hct.trans_lt hz)) (h₁.mono hct)
      (h₂.mono hct) (h₃.mono hct) (hr₁.mem ()) (hr₂.mem ()) (hr₃.mem ()), rfl, fun _ => rfl⟩
  have hx : ∀ n ≥ 0, ∃ x : Family F₂₃ Unit, x.IsOver W₂₃ Q₂₃ ∧
      D.IsLengthOf S₂ (P₂₃.metric ()) (P₂₃.term ()) n x := fun n hn =>
    ⟨_, hD.isOver_longerFamily hD' hn one_pos hQ₂₃.le_time k₂₃.toIsOver fun _ y hy =>
      (hD₁.mono hct).metric_eq_one_of_mem_slab hS₂ (by linarith) (fun x hx =>
        (h₂.mono hct).metric_eq_one (hD.isEndTime_left.lt_time (by linarith) hx)) hy, rfl,
          fun _ => rfl⟩
  have : Nonempty (Family F Unit) := ⟨P⟩
  have : Nonempty (Family F₂₃ Unit) := ⟨P₂₃⟩
  choose! d hd hd' using hd
  choose! x hx hx' using hx
  obtain ⟨l, hl⟩ := h.exists_forall_areLinked_of_isLengthOf hA hA' hB hC hC' hD hD' (t := t)
    (by linarith) hS₁ (by linarith) hS₂ (by linarith) (h₁.mono hct) (h₂.mono hct) (h₃.mono hct)
    (hC₁.mono hct) (hC₂.mono hct) (hD₁.mono hct) (hD₂.mono hct) m₂₃
    (fun k Z hZ y z hz => t₂₃ k Z hZ y z (hct.trans_lt hz)) hE hE' hK hK' hN hN' hM hM₁ hM₂ hM₃ hce
    hea (by linarith) hr₁.hasDimensionsFrom hr₂.hasDimensionsFrom hr₃.hasDimensionsFrom hp₁ hp₂ hd
    hd' hx hx' (fun y hy => hR₀.trans_le (hQ.le_time y hy))
    (fun y hy => one_pos.trans_le (hQ₂₃.le_time y hy))
    QuaternionBundle.Ends.smul_mem_cylindricalData
  refine ⟨l, fun m hm n hn n' hn' m' hm' y y' p p' hy hp hy' hp' =>
    (hl m hm n hn m' hm' n' hn').congr ?_ ?_⟩
  · have h1 := hB.isHalfAt_lengthened (t := t) (by linarith) hS₁ (by linarith)
      (fun _ => (h₁.mono hct).metric_eq_one) (fun k Z hZ y z hz =>
        (h₁.mono hct).term_map hZ (by linarith) hz z) (fun _ => (h₂.mono hct).metric_eq_one)
      (fun k Z hZ y z hz => (h₂.mono hct).term_map (k := .inr k) hZ (by linarith) hz z)
      (hB₁.mono hct) (hB₂.mono hct) m.cast_nonneg (d := hB.longerFamily hB' S₁ m.cast_nonneg P₁₂)
      ⟨rfl, fun _ => rfl⟩ (W₁₂.swap.isEndSystem.isCompact_le 0)
      fun x hx => hB.longer_eq_one_of_time_pos S₁ m.cast_nonneg hB' x (not_le.1 hx)
    have h2 := hB.joinsEnds_lengthened S₁ m.cast_nonneg
    have h3 := (hy.coincidesAt h2.isIdentification_left h2.isIdentification_right
      ⟨t, by linarith, by linarith [m.cast_nonneg (α := ℝ)], h1.1, h1.2⟩).of_stretch
    have h4 := h.isHalfAt_lengthened_right (t := t) n.cast_nonneg (by linarith) hA hC hC'
      (hd' m m.cast_nonneg n n.cast_nonneg) (W.isEndSystem.isCompact_le 0) m.cast_nonneg hB hB' hS₂
      (by linarith) (Q₁₂ := hB.longerFamily hB' S₁ m.cast_nonneg P₁₂) ⟨rfl, fun _ => rfl⟩ hA₁ hA₂
      m₁₂ (fun _ => (h₃.mono hct).metric_eq_one)
      (fun k Z hZ y z hz => t₁₂ _ Z hZ y z (hct.trans_lt hz))
      (fun k Z hZ y z hz => (h₃.mono hct).term_map hZ (by linarith) hz z)
      fun x hx => hA.longer_eq_one_of_time_pos S₂ n.cast_nonneg hA' x (not_le.1 hx)
    have h5 := hA.joinsEnds_lengthened S₂ n.cast_nonneg
    have h6 : (hA.lengthened S₂ n.cast_nonneg).IsJoinedAt _ _ _ _ _ _ :=
      ⟨t, by linarith, by linarith [n.cast_nonneg (α := ℝ)], h4.1.congr h3.symm, h4.2⟩
    exact (h6.coincidesAt h5.isIdentification_left h5.isIdentification_right hp).of_stretch
  · have h1 := h.isJoinedRow hA hA' hC hD hD' (t := t) (by linarith) hS₁ (by linarith) hS₂
      (by linarith) (h₁.mono hct) (h₂.mono hct) (h₃.mono hct) (hC₁.mono hct) (hC₂.mono hct)
      (hD₁.mono hct) (hD₂.mono hct) m₂₃ (fun k Z hZ y z hz => t₂₃ k Z hZ y z (hct.trans_lt hz))
      m'.cast_nonneg n'.cast_nonneg (hd' m' m'.cast_nonneg n' n'.cast_nonneg)
      (hx' n' n'.cast_nonneg)
    have hG := W₂₃.isEndSystem.isCompact_le 0
    have hG' (x) (hx : x ∉ {x | W₂₃.time x ≤ 0}) : (D.longer S₂ n').toFun x = 1 :=
      hD.longer_eq_one_of_time_pos S₂ n'.cast_nonneg hD' x (not_le.1 hx)
    have hV := W.isEndSystem.isCompact_le 0
    have hV' (x) (hx : x ∉ {x | W.time x ≤ 0}) : (C.longer S₁ m').toFun x = 1 :=
      hC.longer_eq_one_of_time_pos S₁ m'.cast_nonneg hC' x (not_le.1 hx)
    have h2 := hD.joinsEnds_lengthened S₂ n'.cast_nonneg
    have h3 := (hy'.coincidesAt h2.isIdentification_left h2.isIdentification_right
      ⟨t, by linarith, by linarith [n'.cast_nonneg (α := ℝ)], h1.right_left hG hG',
        h1.right_right hG hG'⟩).of_stretch
    have h4 : (hC.lengthened S₁ m'.cast_nonneg).IsJoinedAt _ _ _ _ _ _ :=
      ⟨t, by linarith, by linarith [m'.cast_nonneg (α := ℝ)], h1.left hV hV',
        (h1.right hV hV').congr h3.symm⟩
    have h5 := hC.joinsEnds_lengthened S₁ m'.cast_nonneg
    exact (h4.coincidesAt h5.isIdentification_left h5.isIdentification_right hp').of_stretch

end LongNeck

end FurtherProofs.InstantonKnot
