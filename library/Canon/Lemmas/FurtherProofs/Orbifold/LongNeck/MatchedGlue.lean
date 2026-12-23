/-
Glued connections of matched pairs.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Breaks.Neck
import Canon.Lemmas.FurtherProofs.Orbifold.Charge.EndClass
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Matched

/-!
# Glued connections of matched pairs

Let connections on the two halves of a long neck have the same limits on the neck.  As the neck
grows the glued connection tends to each of them on its half.

## Main results

* `FurtherProofs.Orbifold.LongNeck.JoinsEnds.exists_map_eq`: the points of the neck on both
  halves.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreMatched.exists_isNear_glue`: the glued
  connection is near to its parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter MeasureTheory
open FurtherProofs.PropertyP (FormSpace lateTime lateTime_pos_iff lateTime_of_ge)

noncomputable section

namespace FurtherProofs.Orbifold

open FurtherProofs.InstantonKnot (liftForm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {L : Type*} [TopologicalSpace L]
  [OrbifoldSpace I₁ L] {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  [I₂.Boundaryless] {R : Type*} [TopologicalSpace R] [OrbifoldSpace I₂ R] {T' : MetricFrame I₁ L 4}
  {T'' : MetricFrame I₂ R 4} {s : L → ℝ} {s' : R → ℝ} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {a : L → FormSpace} {b : R → FormSpace}

omit [J.Boundaryless] [I₁.Boundaryless] in
/-- The points of positive time lie on the ends. -/
theorem IsEndTime.exists_map_eq {κ η : Type*} {Φ : κ → T'.End J} {f : η → κ} {τ : L → ℝ}
    (hs : IsEndTime (fun k => Φ (f k)) s) (hΦ : IsEndSystem τ Φ)
    {x : L} (hx : 0 < s x) : ∃ k t y, 3 < (Φ (f k)).sign * t ∧ (Φ (f k)).map (t, y) = x ∧
      s x = (Φ (f k)).sign * t - 3 ∧ τ x = (Φ (f k)).sign * t := by
  have h1 : x ∈ ⋃ k, (Φ (f k)).map.target := by
    by_contra h
    linarith [hs.eq_neg_one x h]
  obtain ⟨k, hk⟩ := mem_iUnion.1 h1
  obtain ⟨⟨t, y⟩, hp, rfl⟩ : ∃ p ∈ (Φ (f k)).map.source, (Φ (f k)).map p = x :=
    ⟨_, (Φ (f k)).map.map_target hk, (Φ (f k)).map.right_inv hk⟩
  rw [hs.apply_map k _ hp, lateTime_pos_iff] at hx
  refine ⟨k, t, y, by linarith, rfl, ?_, hΦ.apply_map _ _ hp⟩
  rw [hs.apply_map k _ hp, lateTime_of_ge hx.le]
  ring

variable [MeasurableSpace E'] [BorelSpace E']

omit [J.Boundaryless] in
/-- The limits of a connection at some of the ends. -/
private theorem exists_isAsymptotic [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace L] [BorelSpace L] {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}
    {W : F'.Ends N ε} {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (h : W.IsAsymptotic a B) {η : Type*} {f : η → κ}
    (hs : IsEndTime (fun k => (W.toEnd (f k)).toEnd) s) :
    ∃ a₀, (∀ k t y, 0 < ε k * t → a₀ ((W.endAt k).map (t, y)) = liftForm (B k y)) ∧
      F'.IsAsymptotic s a₀ a := by
  obtain ⟨a₀, ha₀⟩ := W.isEndSystem.exists_map_eq_apply
    (V := FormSpace) fun k p => liftForm (B k p.2)
  replace ha₀ (k : κ) (t : ℝ) (y : (N k).Slice) (ht : 0 < ε k * t) :
      a₀ ((W.endAt k).map (t, y)) = liftForm (B k y) :=
    ha₀ k (t, y) (((W.endAt k).mem_source_map _).2 ht)
  refine ⟨a₀, ha₀, ?_⟩
  obtain ⟨A₀, c, hA₀, h⟩ := h
  have h1 {x : L} (hx : max c 0 < s x) : A₀ x = a₀ x ∧ s x ≤ W.time x := by
    obtain ⟨k, t, y, h3, rfl, h4, h5⟩ := hs.exists_map_eq
      (Φ := fun k => (W.toEnd k).toEnd) W.isEndSystem ((le_max_right _ _).trans_lt hx)
    have h6 : max c 0 < ε (f k) * t := hx.trans_le (h4.trans_le (sub_le_self _ zero_le_three))
    exact ⟨(hA₀ (f k) t y ((le_max_left _ _).trans_lt h6)).trans
      (ha₀ (f k) t y ((le_max_right _ _).trans_lt h6)).symm, by linarith⟩
  obtain ⟨K, u, d, hK, hu⟩ := h.exists_isJet
  refine ⟨⟨K, u, max (max c 0 + 1) d, hK, fun x hx => ?_⟩, fun hε => ?_⟩
  · obtain ⟨h2, h3⟩ := h1 (by linarith [(le_max_left _ _).trans hx])
    rw [← h2]
    exact hu x (((le_max_right _ _).trans hx).trans h3)
  · obtain ⟨d, hd⟩ := h.exists_norm_le hε
    refine ⟨max (max c 0 + 1) d, fun x hx => ?_⟩
    obtain ⟨h2, h3⟩ := h1 (by linarith [(le_max_left _ _).trans hx])
    rw [← h2]
    exact hd x (((le_max_right _ _).trans hx).trans h3)

variable {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J} {N' : κ' → SliceDatum J}
  {ε : κ → ℝ} {ε' : κ' → ℝ} {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

omit [I.Boundaryless] [I₂.Boundaryless] [J.Boundaryless] in
/-- **The points of the neck** on both halves. -/
theorem LongNeck.JoinsEnds.exists_map_eq {M : Type*} [TopologicalSpace M]
    [OrbifoldSpace I M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {r : ℝ}
    {X : LongNeck T' s T'' s' T r} (h : X.JoinsEnds F W' W'') {x : L} (hx : 0 < s x)
    (hx' : s x < 2 * r) : ∃ k t y, t ∈ Ioo 3 (2 * r + 3) ∧ (W'.endAt (.inl k)).map (t, y) = x ∧
      s x = t - 3 ∧
      X.right.symm (X.left x) = (W''.endAt (.inl k)).map (t - (2 * r + 6), y) := by
  obtain ⟨k, t, y, h3, rfl, h4, -⟩ := h.isEndTime_left.exists_map_eq
    (Φ := fun k => (W'.toEnd k).toEnd) W'.isEndSystem hx
  have h5 : (1 : ℝ) * t = t := one_mul t
  change 3 < 1 * t at h3
  change s ((W'.endAt (.inl k)).map (t, y)) = 1 * t - 3 at h4
  rw [h5] at h3 h4
  have ht : t ∈ Ioo 3 (2 * r + 3) := ⟨h3, by
    change s ((W'.endAt (.inl k)).map (t, y)) < 2 * r at hx'
    linarith⟩
  refine ⟨k, t, y, ht, rfl, h4, ?_⟩
  change X.right.symm (X.left ((W'.endAt (.inl k)).map (t, y))) = _
  rw [h.apply_neck k t y ht]
  refine X.swap.left_symm_left ?_
  have h6 : (t - (2 * r + 6), y) ∈ (W''.endAt (.inl k)).map.source :=
    ((W''.endAt (.inl k)).mem_source_map _).2 (by
      change 0 < -1 * (t - (2 * r + 6))
      linarith [ht.2])
  have h7 := h.isEndTime_right.apply_map k _ h6
  change s' ((W''.endAt (.inl k)).map (t - (2 * r + 6), y)) =
    lateTime (-1 * (t - (2 * r + 6)) - 1) at h7
  rw [lateTime_of_ge (by linarith [ht.2])] at h7
  linarith

/-- **Glued connections tend to their parts** on both halves. -/
theorem QuaternionBundle.Ends.AreMatched.exists_isNear_glue
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace E₁] [BorelSpace E₁]
    [MeasurableSpace L] [BorelSpace L] [MeasurableSpace E₂] [BorelSpace E₂]
    [MeasurableSpace R] [BorelSpace R] [T2Space L] [T2Space R] (h : W'.AreMatched W'' a b)
    {ι : Type*} {l : Filter ι} {M : ι → Type*} [∀ i, TopologicalSpace (M i)]
    [∀ i, OrbifoldSpace I (M i)] [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]
    [∀ i, T2Space (M i)] {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)}
    {r : ι → ℝ} (hr : Tendsto r l atTop) {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
    (hX : ∀ i, (X i).JoinsEnds (F i) W' W'') :
    (∃ δ : ι → F'.imaginaryForms.jets, Tendsto δ l (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ i in l, (X i).IsNear ((X i).glue a b) a (δ i) ε) ∧
    ∃ δ : ι → F''.imaginaryForms.jets, Tendsto δ l (𝓝 0) ∧
      ∀ ε > 0, ∀ᶠ i in l, (X i).swap.IsNear ((X i).glue a b) b (δ i) ε := by
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨⟨fun _ => 0, tendsto_const_nhds, fun _ _ => .of_forall hι.elim⟩, fun _ => 0,
      tendsto_const_nhds, fun _ _ => .of_forall hι.elim⟩
  obtain ⟨B, B', hB, hB', hBB⟩ := h
  obtain ⟨a₀, ha₀, ha⟩ := exists_isAsymptotic hB (f := .inl) (hX i₀).isEndTime_left
  obtain ⟨b₀, hb₀, hb⟩ := exists_isAsymptotic hB' (f := .inl) (hX i₀).isEndTime_right
  have h1 (i : ι) {x : L} (hx : 0 < s x) (hx' : s x < 2 * r i) :
      b₀ ((X i).right.symm ((X i).left x)) = a₀ x := by
    obtain ⟨k, t, y, ht, rfl, -, h2⟩ := (hX i).exists_map_eq hx hx'
    rw [h2]
    refine (hb₀ (.inl k) _ y ?_).trans ((congrArg liftForm (congrFun (hBB k) y).symm).trans
      (ha₀ (.inl k) t y ?_).symm)
    · change 0 < -1 * (t - (2 * r i + 6))
      linarith [ht.2]
    · change 0 < 1 * t
      linarith [ht.1]
  refine ⟨LongNeck.exists_isNear_glue X hr (fun i => (hX i).isIdentification_left)
    (fun i => (hX i).isIdentification_right) ha hb fun i x hx hx' => ?_, ?_⟩
  · have hri := (X i).pos
    exact h1 i (by linarith) (by linarith)
  · have h2 := LongNeck.exists_isNear_glue (fun i => (X i).swap) hr
      (fun i => (hX i).isIdentification_right) (fun i => (hX i).isIdentification_left) hb ha
      fun i x hx hx' => ?_
    · simpa only [LongNeck.swap_glue] using h2
    · have hri := (X i).pos
      have h3 := (X i).swap.time_right_symm_left (x := x) (by linarith) (by linarith)
      have h4 : (X i).left ((X i).left.symm ((X i).right x)) = (X i).right x := by
        refine (X i).left.right_inv ?_
        rw [(X i).isNeckHalf_left.target_eq]
        have h5 := (X i).isNeckHalf_right.apply_eq x (by linarith)
        show (X i).time ((X i).right x) < r i
        linarith
      change s ((X i).left.symm ((X i).right x)) = 2 * r i - s' x at h3
      have h5 := h1 i (x := (X i).left.symm ((X i).right x)) (by linarith) (by linarith)
      rw [h4] at h5
      exact h5.symm.trans (congrArg _ ((X i).swap.left_symm_left (by linarith)))

end FurtherProofs.Orbifold
