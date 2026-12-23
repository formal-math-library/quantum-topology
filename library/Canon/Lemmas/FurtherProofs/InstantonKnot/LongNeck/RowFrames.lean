/-
The dimensions of solutions on three pieces which are joined in two necks of any lengths.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.JoinedDimensions
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.StretchedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.ChangedData
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Lengthened
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Mul

/-!
# Two necks of any lengths

Three pieces are joined in two necks, and both necks become longer.  The data for all lengths are
given on one manifold, in the frames of one metric.  If both necks are long, then the solutions have
at least the sum of the dimensions on the pieces.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.isStretchedRight_lengthened`: the second neck
  becomes longer on the right half of the first one.
* `FurtherProofs.InstantonKnot.LongNeck.eventually_hasDimensionsFrom_lengthened`: **the dimensions
  of solutions**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- Functions which are constant on each end do not change if the points of the ends are moved. -/
theorem apply_moveEnds_of_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {L : Type*} [TopologicalSpace L]
    [ChartedSpace H L] [IsManifold I ∞ L] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ}
    {T : MetricFrame I L (n + 1)} {K : Type*} {Φ : K → T.End J}
    (hΦ : Pairwise (Function.onFun Disjoint fun k => (Φ k).map.target)) (κ : TimeChange) {α : Type*}
    {f : L → α} {c : α} (hf : ∀ k, ∀ x ∈ (Φ k).map.target, f x = c) (x : L) :
    f (moveEnds Φ κ x) = f x := by
  by_cases hx : x ∈ ⋃ k, (Φ k).map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 hx
    obtain ⟨p, hp, rfl⟩ := (Φ k).map.image_source_eq_target.superset hk
    rw [moveEnds_map hΦ κ k hp, hf k _ hk,
      hf k _ ((Φ k).map.map_source (changeTime_mem_source κ _ hp))]
  · rw [moveEnds_of_notMem hx]

namespace LongNeck

section Frames

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R] {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''} {s : L → ℝ}
  {s' : R → ℝ} {r a : ℝ} {X : LongNeck T' s T'' s' T r} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {G : T.Stretch} {G' : T''.Stretch}

/-- The metric changes on the right half of a longer neck only, if this is so for the given one. -/
theorem JoinsEnds.isStretchedRight_lengthened (hX : X.JoinsEnds F W' W'')
    (h : X.IsStretchedRight G G') (hG' : ∀ x, 0 < W''.time x → G'.toFun x = 1) (S : Slab r)
    (ha : 0 ≤ a) : (hX.lengthened S ha).IsStretchedRight
      ((X.longer S a).relative (G * X.longer S a)) G' := by
  have h1 (y : M) : ((X.longer S a).relative (G * X.longer S a)).toFun y = G.toFun y :=
    Matrix.mul_nonsing_inv_cancel_right _ _ ((X.longer S a).det_pos y).ne'.isUnit
  exact ⟨fun x hx => (h1 _).trans (h.left _ hx.2), fun x hx => (h1 _).trans ((h.right _ hx.2).trans
    (apply_moveEnds_of_const W''.disjoint_inl _ (fun k y hy => hG' y
      (W''.isEndSystem.iUnion_target.subset (mem_iUnion.2 ⟨.inl k, hy⟩))) x)), h.eventually_eq⟩

end Frames

section Dimensions

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R] [MeasurableSpace R]
  [BorelSpace R] [T2Space R] [SigmaCompactSpace R]
  {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁] [MeasurableSpace L₁]
  [BorelSpace L₁] [T2Space L₁] [SigmaCompactSpace L₁]
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂] [MeasurableSpace L₂]
  [BorelSpace L₂] [T2Space L₂] [SigmaCompactSpace L₂]
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃] [MeasurableSpace L₃]
  [BorelSpace L₃] [T2Space L₃] [SigmaCompactSpace L₃]
  {T : MetricFrame I M 4} {T' : MetricFrame I R 4} {T₁ : MetricFrame I L₁ 4}
  {T₂ : MetricFrame I L₂ 4} {T₃ : MetricFrame I L₃ 4} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₃ : QuaternionBundle T₃} {s' : R → ℝ} {s₁ : L₁ → ℝ} {s₂ : L₂ → ℝ} {s₃ : L₃ → ℝ} {r r' c : ℝ}
  {X : LongNeck T₁ s₁ T' s' T r} {Y : LongNeck T₂ s₂ T₃ s₃ T' r'}
  {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')} {Λ₁ Λ₂ Λ₃ : Type*} [NormedAddCommGroup Λ₁]
  [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂] [NormedAddCommGroup Λ₃]
  [NormedSpace ℝ Λ₃] [FiniteDimensional ℝ Λ₁] [FiniteDimensional ℝ Λ₂] [FiniteDimensional ℝ Λ₃]
  {P₁ : Family F₁ Λ₁} {P₂ : Family F₂ Λ₂} {P₃ : Family F₃ Λ₃}
  {ι : Type*} {l : Filter ι} {a b : ι → ℝ} {P' : ι → Family F' (Λ₂ × Λ₃)}
  {P : ι → Family F (Λ₁ × Λ₂ × Λ₃)} {G : ι → T.Stretch}
  [Finite η] [Finite η'] [Finite κ] [Finite κ'] [I.Boundaryless] [J.Boundaryless]

/-- **Data which are joined in two necks of any lengths.**  The metric `G i` makes the second neck
longer. -/
theorem eventually_hasDimensionsFrom_lengthened (hX : X.JoinsEnds F W₁ W')
    (hX' : X.HasOuterEnds W₁ W' W) (hY : Y.JoinsEnds F' W₂ W₃) (hY' : Y.HasOuterEnds W₂ W₃ W')
    (S : Slab r) (S' : Slab r') (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (hal : Tendsto a l atTop)
    (hbl : Tendsto b l atTop) (hG : ∀ i, X.IsStretchedRight (G i) (Y.longer S' (b i)))
    (hG1 : ∀ i x, 0 < W.time x → (G i).toFun x = 1) (hE : finrank ℝ E = 4) (hE' : finrank ℝ E' = 3)
    (hK : ∀ k, (K k).IsMorse) (hK' : ∀ k, (K' k).IsMorse) (hN : ∀ k, (N k).IsMorse)
    (hN' : ∀ k, (N' k).IsMorse)
    (hL₁ : ∀ U : Set L₁, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₁.time y)
    (hL₂ : ∀ U : Set L₂, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₂.time y)
    (hL₃ : ∀ U : Set L₃, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W₃.time y)
    (h₁ : P₁.IsCylindrical W₁) (h₂ : P₂.IsCylindrical W₂) (h₃ : P₃.IsCylindrical W₃) (hc : 0 ≤ c)
    (hcr : c < r) {C : Set M} (hC : IsCompact C)
    (hC1 : ∀ i, ∀ y ∉ C, (X.longer S (a i)).toFun y = 1)
    {C' : Set R} (hC' : IsCompact C') (hC1' : ∀ i, ∀ y ∉ C', (Y.longer S' (b i)).toFun y = 1)
    (hP : ∀ i l, (hX.lengthened S (ha i)).IsHalfAt c ((P i).stretch hC (hC1 i)) l P₁ l.1)
    (hP' : ∀ i l, (hX.lengthened S (ha i)).swap.IsHalfAt c ((P i).stretch hC (hC1 i)) l (P' i) l.2)
    (hP₂ : ∀ i l, (hY.lengthened S' (hb i)).IsHalfAt c ((P' i).stretch hC' (hC1' i)) l P₂ l.1)
    (hP₃ : ∀ i l, (hY.lengthened S' (hb i)).swap.IsHalfAt c ((P' i).stretch hC' (hC1' i)) l P₃ l.2)
    {U₁ : Set Λ₁} {U₂ : Set Λ₂} {U₃ : Set Λ₃} (hU₁ : IsCompact U₁) (hU₂ : IsCompact U₂)
    (hU₃ : IsCompact U₃) {m₁ m₂ m₃ : ℤ} (hm₁ : P₁.HasDimensionsFrom W₁ U₁ m₁)
    (hm₂ : P₂.HasDimensionsFrom W₂ U₂ m₂) (hm₃ : P₃.HasDimensionsFrom W₃ U₃ m₃) :
    ∀ᶠ i in l, (P i).HasDimensionsFrom W (U₁ ×ˢ U₂ ×ˢ U₃) (m₁ + m₂ + m₃) := by
  have hb1 (i) := hY.longer_eq_one_of_time_pos S' (hb i) hY'
  have h4 (i) := hX.isStretchedRight_lengthened (hG i) (hb1 i) S (ha i)
  have h5 (i) (y : M) : ((X.longer S (a i)).relative (G i * X.longer S (a i))).toFun y =
      (G i).toFun y :=
    Matrix.mul_nonsing_inv_cancel_right _ _ ((X.longer S (a i)).det_pos y).ne'.isUnit
  have h6 (i) (x) (hx : 0 < (W.stretch le_rfl (hX.longer_eq_one_of_time_pos S (ha i) hX')).time x) :
      ((X.longer S (a i)).relative (G i * X.longer S (a i))).toFun x = 1 :=
    (h5 i x).trans (hG1 i x (hx.trans_eq (sub_zero _)))
  have hC₀ := W.isEndSystem.isCompact_le 0
  have h7 (i) (x) (hx : x ∉ {x | W.time x ≤ 0}) :
      ((X.longer S (a i)).relative (G i * X.longer S (a i))).toFun x = 1 :=
    (h5 i x).trans (hG1 i x (not_le.1 hx))
  have h8 := eventually_hasDimensionsFrom_of_isHalfAt (l := l) (X := fun i => (h4 i).neck)
    (Y := fun i => hY.lengthened S' (hb i)) (tendsto_atTop_add_const_left _ r (hal.atTop_div_const
      two_pos)) (tendsto_atTop_add_const_left _ r' (hbl.atTop_div_const two_pos))
    (fun i => (hX.joinsEnds_lengthened S (ha i)).stretchRight (h4 i) (hb1 i))
    (fun i => (hX.hasOuterEnds_lengthened S (ha i) hX').stretchRight (h4 i) (hb1 i) (h6 i))
    (fun i => hY.joinsEnds_lengthened S' (hb i))
    (fun i => hY.hasOuterEnds_lengthened S' (hb i) hY') hE hE' hK hK' hN hN' hL₁ hL₂ hL₃ h₁ h₂ h₃
    (fun i l => (hP i l).stretchRight (h4 i) hc (by linarith [ha i]) hC₀ (h7 i))
    (fun i l => (hP' i l).stretchRight_swap (h4 i) hc (by linarith [ha i]) hC₀ (h7 i) hC' (hC1' i))
    hP₂ hP₃ hU₁ hU₂ hU₃ hm₁ hm₂ hm₃
  filter_upwards [h8] with i h9
  exact (h9.of_stretch hC₀ (h7 i) le_rfl (h6 i)).of_stretch hC (hC1 i) le_rfl _

end Dimensions

end LongNeck

end FurtherProofs.InstantonKnot
