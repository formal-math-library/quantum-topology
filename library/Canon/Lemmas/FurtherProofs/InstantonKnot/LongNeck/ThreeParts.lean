/-
Connections on four-manifolds with two long necks.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.Before
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckChain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckHalves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.OppositeViews

/-!
# Two long necks

Three four-manifolds are joined in a row by two long necks: the second one to the third one, and the
first one to the result.  A connection on the whole is given by connections on the pieces, which are
defined on the whole infinite ends.  Its charge is the sum of those of the pieces, of the outer ends
and of the necks, which are cut off at given times.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.HasParts`: the connections on the pieces.

## Main results

* `FurtherProofs.InstantonKnot.LongNeck.exists_hasParts`: the parts of a solution.
* `FurtherProofs.InstantonKnot.LongNeck.HasParts.agreeOnNeck_left` and
  `FurtherProofs.InstantonKnot.LongNeck.HasParts.agreeOnNeck_right`: the parts agree on the necks.
* `FurtherProofs.InstantonKnot.LongNeck.HasParts.charge_eq`: the charge.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H}

/-- The charge between two times as an integral over a piece of the cylinder. -/
private theorem SliceDatum.intervalCharge_eq [J.Boundaryless] {N : SliceDatum J}
    {D : ℝ × N.Slice → FormSpace} (hD : N.bundle.cylinder.IsConnection D) {a b : ℝ} (hab : a ≤ b)
    {f : ℝ × N.Slice → ℝ} (hf : ∀ p : ℝ × N.Slice, a < p.1 → p.1 ≤ b →
      f p = N.bundle.cylinder.chargeDensity D p) :
    N.bundle.intervalCharge D a b = (2 * Real.pi ^ 2)⁻¹ *
      ∫ p in {p : ℝ × N.Slice | a < p.1 ∧ p.1 ≤ b}, f p ∂N.frame.cylinder.volume := by
  have h1 : MeasurableSet {p : ℝ × N.Slice | p.1 ≤ b} := measurableSet_le measurable_fst
    measurable_const
  have h2 := SliceDatum.setIntegral_piece (one_mul 1) hab
    (f := {p : ℝ × N.Slice | p.1 ≤ b}.indicator f) (continuous_chargeDensity hD).continuousOn
    (fun p hp hp' => by
      rw [one_mul] at hp hp'
      rw [indicator_of_mem (show p ∈ {p : ℝ × N.Slice | p.1 ≤ b} from hp'.le), hf p hp hp'.le])
    fun p hp => indicator_of_notMem (s := {p : ℝ × N.Slice | p.1 ≤ b})
      (fun h => (hp.trans_eq (one_mul _)).not_ge h) _
  simp only [one_mul] at h2
  rw [QuaternionBundle.intervalCharge, ← h2, setIntegral_indicator h1]
  rfl

variable {L₁ : Type*} [TopologicalSpace L₁] [ChartedSpace H L₁] [IsManifold I ∞ L₁]
  {L₂ : Type*} [TopologicalSpace L₂] [ChartedSpace H L₂] [IsManifold I ∞ L₂]
  {L₃ : Type*} [TopologicalSpace L₃] [ChartedSpace H L₃] [IsManifold I ∞ L₃]
  {R : Type*} [TopologicalSpace R] [ChartedSpace H R] [IsManifold I ∞ R]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {T₁ : MetricFrame I L₁ 4} {T₂ : MetricFrame I L₂ 4} {T₃ : MetricFrame I L₃ 4}
  {T' : MetricFrame I R 4} {T : MetricFrame I M 4} {s₁ : L₁ → ℝ} {s₂ : L₂ → ℝ} {s₃ : L₃ → ℝ}
  {s' : R → ℝ} {r r' : ℝ} {F₁ : QuaternionBundle T₁} {F₂ : QuaternionBundle T₂}
  {F₃ : QuaternionBundle T₃} {F' : QuaternionBundle T'} {F : QuaternionBundle T}
  {η η' κ κ' : Type*} {K : η → SliceDatum J} {K' : η' → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {X : LongNeck T₁ s₁ T' s' T r} {Y : LongNeck T₂ s₂ T₃ s₃ T' r'}
  {W₁ : F₁.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W₂ : F₂.Ends (Sum.elim K' K) (Sum.elim (fun _ => 1) fun _ => -1)}
  {W₃ : F₃.Ends (Sum.elim K' N') (Sum.elim (fun _ => -1) ε')}
  {W' : F'.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}
  {W : F.Ends (Sum.elim N N') (Sum.elim ε ε')}

section Time

/-- The points of the second manifold at the left neck. -/
private theorem LongNeck.exists_map_eq (hY : Y.JoinsEnds F' W₂ W₃)
    (hW' : Y.HasOuterEnds W₂ W₃ W') {x : L₂} (hx : s₂ x < 2 * r')
    (h : Y.left x ∈ ⋃ k, (W'.endAt (.inl k)).map.target) :
    ∃ k, ∃ p : ℝ × (K k).Slice, 0 < -1 * p.1 ∧ (W₂.endAt (.inr k)).map p = x := by
  obtain ⟨k, hk⟩ := mem_iUnion.1 h
  obtain ⟨p, hp, hpx⟩ := (W'.endAt (.inl k)).map.image_source_eq_target.ge hk
  have h2 : 0 < -1 * p.1 := ((W'.endAt (.inl k)).mem_source_map p).1 hp
  refine ⟨k, p, h2, Y.left.injOn ?_ ?_ ((hW'.apply_left k p h2).symm.trans hpx)⟩ <;>
    rw [Y.isNeckHalf_left.source_eq]
  exacts [(hY.isEndTime_left.apply_inr k h2).trans_lt (by linarith [Y.pos]), hx]

/-- The time on the left neck, seen from the second manifold. -/
theorem LongNeck.apply_left_le (hX : X.JoinsEnds F W₁ W') (hY : Y.JoinsEnds F' W₂ W₃)
    (hW' : Y.HasOuterEnds W₂ W₃ W') {c : ℝ} (hc : 0 ≤ c) {x : L₂} (hx : s₂ x < 2 * r')
    (hxc : W₂.time x ≤ c + 3) : s' (Y.left x) ≤ c := by
  by_cases h1 : Y.left x ∈ ⋃ k, (W'.endAt (.inl k)).map.target
  · obtain ⟨k, p, hp, rfl⟩ := LongNeck.exists_map_eq hY hW' hx h1
    have h2 : W₂.time ((W₂.endAt (.inr k)).map p) = -1 * p.1 :=
      W₂.isEndSystem.apply_map (.inr k) p (((W₂.endAt (.inr k)).mem_source_map p).2 hp)
    rw [← hW'.apply_left k p hp]
    exact hX.isEndTime_right.apply_inl_le hc k hp (h2.symm.trans_le hxc)
  · linarith [hX.isEndTime_right.eq_neg_one _ h1]

/-- The right neck does not meet the left one. -/
theorem LongNeck.apply_left_map (hX : X.JoinsEnds F W₁ W') (hY : Y.JoinsEnds F' W₂ W₃)
    (hW' : Y.HasOuterEnds W₂ W₃ W') (k : η') {p : ℝ × (K' k).Slice} (hp : 0 < p.1)
    (hx : s₂ ((W₂.endAt (.inl k)).map p) < 2 * r') :
    s' (Y.left ((W₂.endAt (.inl k)).map p)) = -1 := by
  refine hX.isEndTime_right.eq_neg_one _ fun h1 => ?_
  obtain ⟨j, q, hq, h2⟩ := LongNeck.exists_map_eq hY hW' hx h1
  exact disjoint_left.1 (W₂.isEndSystem.disjoint (show Sum.inl k ≠ Sum.inr j from nofun))
    ((W₂.endAt (.inl k)).map.map_source (((W₂.endAt (.inl k)).mem_source_map p).2 (by simpa)))
    (h2 ▸ (W₂.endAt (.inr j)).map.map_source (((W₂.endAt (.inr j)).mem_source_map q).2 hq))

/-- The third manifold does not meet the left neck. -/
theorem LongNeck.apply_right_eq (hX : X.JoinsEnds F W₁ W') (hY : Y.JoinsEnds F' W₂ W₃)
    (hW' : Y.HasOuterEnds W₂ W₃ W') {x : L₃} (hx : s₃ x < 2 * r') : s' (Y.right x) = -1 := by
  refine hX.isEndTime_right.eq_neg_one _ fun h1 => ?_
  obtain ⟨k, hk⟩ := mem_iUnion.1 h1
  obtain ⟨p, hp, hpx⟩ := (W'.endAt (.inl k)).map.image_source_eq_target.ge hk
  have h2 : 0 < -1 * p.1 := ((W'.endAt (.inl k)).mem_source_map p).1 hp
  have h3 := hY.isEndTime_left.apply_inr k h2
  have h4 := Y.isNeckHalf_left.apply_eq _ (h3.trans_lt (by linarith [Y.pos]))
  have h5 := Y.isNeckHalf_right.apply_eq x hx
  rw [← hW'.apply_left k p h2, hpx] at h4
  linarith

end Time

variable [FiniteDimensional ℝ E]

/-- On the three pieces of a manifold with two necks the connection `A` is `B₁`, `B₂` and `B₃`, up
to the other ends of the necks. -/
structure LongNeck.HasParts (X : LongNeck T₁ s₁ T' s' T r) (Y : LongNeck T₂ s₂ T₃ s₃ T' r')
    (F₁ : QuaternionBundle T₁) (F₂ : QuaternionBundle T₂) (F₃ : QuaternionBundle T₃)
    (A : M → FormSpace) (B₁ : L₁ → FormSpace) (B₂ : L₂ → FormSpace) (B₃ : L₃ → FormSpace) :
    Prop where
  isConnection₁ : F₁.IsConnection B₁
  isConnection₂ : F₂.IsConnection B₂
  isConnection₃ : F₃.IsConnection B₃
  eventuallyEq₁ (x : L₁) : s₁ x ≤ 2 * r - 1 → B₁ =ᶠ[𝓝 x] A ∘ X.left
  eventuallyEq₂ (x : L₂) : s₂ x ≤ 2 * r' - 1 → s' (Y.left x) ≤ 2 * r - 1 →
    B₂ =ᶠ[𝓝 x] A ∘ X.right ∘ Y.left
  eventuallyEq₃ (x : L₃) : s₃ x ≤ 2 * r' - 1 → s' (Y.right x) ≤ 2 * r - 1 →
    B₃ =ᶠ[𝓝 x] A ∘ X.right ∘ Y.right

/-- **The parts of a connection**, from its halves and from those of the right half. -/
theorem LongNeck.HasHalves.hasParts {A : M → FormSpace} {B₁ : L₁ → FormSpace} {B' : R → FormSpace}
    {B₂ : L₂ → FormSpace} {B₃ : L₃ → FormSpace} (h : X.HasHalves F₁ F' A B₁ B')
    (h' : Y.HasHalves F₂ F₃ B' B₂ B₃) : X.HasParts Y F₁ F₂ F₃ A B₁ B₂ B₃ where
  isConnection₁ := h.isConnection_left
  isConnection₂ := h'.isConnection_left
  isConnection₃ := h'.isConnection_right
  eventuallyEq₁ := h.eventuallyEq_left
  eventuallyEq₂ x hx hx' := (h'.eventuallyEq_left x hx).trans
    ((Y.left.continuousAt (by
      rw [Y.isNeckHalf_left.source_eq]
      exact hx.trans_lt (sub_one_lt _))).eventually (h.eventuallyEq_right _ hx'))
  eventuallyEq₃ x hx hx' := (h'.eventuallyEq_right x hx).trans
    ((Y.right.continuousAt (by
      rw [Y.isNeckHalf_right.source_eq]
      exact hx.trans_lt (sub_one_lt _))).eventually (h.eventuallyEq_right _ hx'))

/-- **The parts of a solution** solve the equations of the pieces, up to the other ends of the
necks. -/
theorem LongNeck.exists_hasParts [BoundarylessManifold I L₁] [T2Space L₁] [SigmaCompactSpace L₁]
    [BoundarylessManifold I L₂] [T2Space L₂] [SigmaCompactSpace L₂] [BoundarylessManifold I L₃]
    [T2Space L₃] [SigmaCompactSpace L₃] [BoundarylessManifold I R] [T2Space R]
    [SigmaCompactSpace R] [BoundarylessManifold I M] {Λ₁ Λ₂ Λ₃ Φ₁ Φ₂ Φ₃ Φ' : Type*}
    [NormedAddCommGroup Λ₁] [NormedSpace ℝ Λ₁] [NormedAddCommGroup Λ₂] [NormedSpace ℝ Λ₂]
    [NormedAddCommGroup Λ₃] [NormedSpace ℝ Λ₃] [NormedAddCommGroup Φ₁] [NormedSpace ℝ Φ₁]
    [NormedAddCommGroup Φ₂] [NormedSpace ℝ Φ₂] [NormedAddCommGroup Φ₃] [NormedSpace ℝ Φ₃]
    [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']
    {P : Problem F.theory (Λ₁ × Λ₂ × Λ₃) (Φ₁ × Φ')} {P₁ : Problem F₁.theory Λ₁ Φ₁}
    {P' : Problem F'.theory (Λ₂ × Λ₃) Φ'} {Q' : Problem F'.theory (Λ₂ × Λ₃) (Φ₂ × Φ₃)}
    {P₂ : Problem F₂.theory Λ₂ Φ₂} {P₃ : Problem F₃.theory Λ₃ Φ₃} (hP : X.IsGluedProblem P P₁ P')
    (hQ : Y.IsGluedProblem Q' P₂ P₃) (hPQ : Q'.equation = P'.equation) (hr : 1 < r) (hr' : 1 < r')
    {z : (Λ₁ × Λ₂ × Λ₃) × (M → FormSpace)} (hz : F.IsConnection z.2) (h0 : P.equation z = 0) :
    ∃ B₁ B₂ B₃, X.HasParts Y F₁ F₂ F₃ z.2 B₁ B₂ B₃ ∧
      (∀ x, s₁ x < 2 * r - 1 → P₁.equation (z.1.1, B₁) x = 0) ∧
      (∀ x, s₂ x < 2 * r' - 1 → s' (Y.left x) < 2 * r - 1 → P₂.equation (z.1.2.1, B₂) x = 0) ∧
      ∀ x, s₃ x < 2 * r' - 1 → s' (Y.right x) < 2 * r - 1 → P₃.equation (z.1.2.2, B₃) x = 0 := by
  obtain ⟨B₁, B', hB⟩ := LongNeck.exists_hasHalves hP.left.isIdentification
    hP.right.isIdentification hz
  obtain ⟨B₂, B₃, hB'⟩ := LongNeck.exists_hasHalves hQ.left.isIdentification
    hQ.right.isIdentification hB.isConnection_right
  have h1 {y : R} (hy : s' y < 2 * r - 1) : Q'.equation (z.1.2, B') y = 0 := by
    rw [hPQ]
    exact hB.swap.equation_eq_zero hP.right hz h0 hr hy
  refine ⟨B₁, B₂, B₃, hB.hasParts hB', fun x hx => hB.equation_eq_zero hP.left hz h0 hr hx,
    fun x hx hx' => ?_, fun x hx hx' => ?_⟩
  · exact (hQ.left.equation_eq z.1.2 hB.isConnection_right hB'.isConnection_left (by linarith)
      (sub_one_lt _).le (fun x hx => (hB'.eventuallyEq_left x hx.le).eq_of_nhds) hx).trans (h1 hx')
  · exact (hQ.right.equation_eq z.1.2 hB.isConnection_right hB'.isConnection_right (by linarith)
      (sub_one_lt _).le (fun x hx => (hB'.eventuallyEq_right x hx.le).eq_of_nhds) hx).trans (h1 hx')

/-- The two ends of a neck in different pieces. -/
private theorem eventuallyEq_comp_translate {S L R M V : Type*} [TopologicalSpace S]
    [TopologicalSpace L] [TopologicalSpace R] {D C : ℝ × S → V} {e : ℝ × S → L} {e' : ℝ × S → R}
    {B : L → V} {B' : R → V} {j : L → M} {j' : R → M} {A : M → V} {a b c : ℝ} {p : ℝ × S}
    (hp : p.1 ∈ Ioo a b) (he : ContinuousAt e p) (he' : ContinuousAt e' (translate S (-c) p))
    (hD : D =ᶠ[𝓝 p] B ∘ e) (hC : C =ᶠ[𝓝 (translate S (-c) p)] B' ∘ e')
    (hB : B =ᶠ[𝓝 (e p)] A ∘ j) (hB' : B' =ᶠ[𝓝 (e' (translate S (-c) p))] A ∘ j')
    (h : ∀ q : ℝ × S, q.1 ∈ Ioo a b → j (e q) = j' (e' (translate S (-c) q))) :
    D =ᶠ[𝓝 p] C ∘ translate S (-c) := by
  have h1 : ContinuousAt (translate S (-c)) p := (translate S (-c)).continuousAt (mem_univ p)
  filter_upwards [hD, h1.eventually hC, he.eventually hB, h1.eventually (he'.eventually hB'),
    continuousAt_fst.eventually (Ioo_mem_nhds hp.1 hp.2)] with q h2 h3 h4 h5 h6
  exact h2.trans (h4.trans ((congrArg A (h q h6)).trans (h5.symm.trans h3.symm)))

section Neck

variable {A : M → FormSpace} {B₁ : L₁ → FormSpace} {B₂ : L₂ → FormSpace} {B₃ : L₃ → FormSpace}
  (h : X.HasParts Y F₁ F₂ F₃ A B₁ B₂ B₃) (hX : X.JoinsEnds F W₁ W') (hY : Y.JoinsEnds F' W₂ W₃)
  (hW' : Y.HasOuterEnds W₂ W₃ W')
include h hX hY hW'

/-- **The left neck**, seen from both ends. -/
theorem LongNeck.HasParts.agreeOnNeck_left {k : η} {D C : ℝ × (K k).Slice → FormSpace}
    (hD : (K k).bundle.cylinder.IsConnection D) (hC : (K k).bundle.cylinder.IsConnection C)
    (hDB : ∀ p : ℝ × (K k).Slice, 1 ≤ p.1 → D =ᶠ[𝓝 p] B₁ ∘ (W₁.endAt (.inl k)).map)
    (hCB : ∀ p : ℝ × (K k).Slice, 1 ≤ -1 * p.1 → C =ᶠ[𝓝 p] B₂ ∘ (W₂.endAt (.inr k)).map) :
    (K k).AgreeOnNeck (2 * r + 6) D C where
  isConnection_left := hD
  isConnection_right := hC
  eventuallyEq p hp := by
    obtain ⟨hp, hp'⟩ := hp
    have h1 : 0 < 1 * p.1 := by linarith
    have h2 : 1 ≤ -1 * (translate (K k).Slice (-(2 * r + 6)) p).1 := by
      show 1 ≤ -1 * (p.1 + -(2 * r + 6))
      linarith
    have h3 : 0 < -1 * (translate (K k).Slice (-(2 * r + 6)) p).1 := by linarith
    have h4 := hY.isEndTime_left.apply_inr k h3
    have h5 : W₂.time ((W₂.endAt (.inr k)).map (translate (K k).Slice (-(2 * r + 6)) p)) =
        -1 * (p.1 + -(2 * r + 6)) :=
      W₂.isEndSystem.apply_map (.inr k) _ (((W₂.endAt (.inr k)).mem_source_map _).2 h3)
    have h6 := Y.pos
    refine eventuallyEq_comp_translate (j := X.left) (j' := X.right ∘ Y.left) (a := 3)
      (b := 2 * r + 3) ⟨by linarith, by linarith⟩
      ((W₁.endAt (.inl k)).map.continuousAt (((W₁.endAt (.inl k)).mem_source_map p).2 h1))
      ((W₂.endAt (.inr k)).map.continuousAt (((W₂.endAt (.inr k)).mem_source_map _).2 h3))
      (hDB p (by linarith)) (hCB _ h2)
      (h.eventuallyEq₁ _ (hX.isEndTime_left.apply_inl_le (by linarith) k h1 (by linarith)))
      (h.eventuallyEq₂ _ (by linarith) (LongNeck.apply_left_le hX hY hW' (by linarith)
        (by linarith) (by linarith))) fun q hq => ?_
    have h7 : 0 < -1 * (q.1 - (2 * r + 6)) := by linarith [hq.2]
    exact (hX.apply_neck k q.1 q.2 hq).trans (congrArg X.right (hW'.apply_left k _ h7))

/-- **The right neck**, seen from both ends. -/
theorem LongNeck.HasParts.agreeOnNeck_right {k : η'} {D C : ℝ × (K' k).Slice → FormSpace}
    (hD : (K' k).bundle.cylinder.IsConnection D) (hC : (K' k).bundle.cylinder.IsConnection C)
    (hDB : ∀ p : ℝ × (K' k).Slice, 1 ≤ p.1 → D =ᶠ[𝓝 p] B₂ ∘ (W₂.endAt (.inl k)).map)
    (hCB : ∀ p : ℝ × (K' k).Slice, 1 ≤ -1 * p.1 → C =ᶠ[𝓝 p] B₃ ∘ (W₃.endAt (.inl k)).map) :
    (K' k).AgreeOnNeck (2 * r' + 6) D C where
  isConnection_left := hD
  isConnection_right := hC
  eventuallyEq p hp := by
    obtain ⟨hp, hp'⟩ := hp
    have h1 : 0 < 1 * p.1 := by linarith
    have h2 : 1 ≤ -1 * (translate (K' k).Slice (-(2 * r' + 6)) p).1 := by
      show 1 ≤ -1 * (p.1 + -(2 * r' + 6))
      linarith
    have h3 : 0 < -1 * (translate (K' k).Slice (-(2 * r' + 6)) p).1 := by linarith
    have h4 := hY.isEndTime_left.apply_inl_le (c := 2 * r' - 1) (by linarith) k h1 (by linarith)
    have h5 := hY.isEndTime_right.apply_inl_le (c := 2 * r' - 1) (by linarith) k h3 (by
      show -1 * (p.1 + -(2 * r' + 6)) ≤ _
      linarith)
    have h6 := X.pos
    exact eventuallyEq_comp_translate (j := X.right ∘ Y.left) (j' := X.right ∘ Y.right) (a := 3)
      (b := 2 * r' + 3) ⟨by linarith, by linarith⟩
      ((W₂.endAt (.inl k)).map.continuousAt (((W₂.endAt (.inl k)).mem_source_map p).2 h1))
      ((W₃.endAt (.inl k)).map.continuousAt (((W₃.endAt (.inl k)).mem_source_map _).2 h3))
      (hDB p (by linarith)) (hCB _ h2)
      (h.eventuallyEq₂ _ h4 (by
        linarith [LongNeck.apply_left_map hX hY hW' k (p := p) (by linarith) (by linarith)]))
      (h.eventuallyEq₃ _ h5 (by linarith [LongNeck.apply_right_eq hX hY hW' (by
        linarith : s₃ _ < 2 * r')])) fun q hq => congrArg X.right (hY.apply_neck k q.1 q.2 hq)

end Neck

section Integral

variable [MeasurableSpace E] [BorelSpace E] [J.Boundaryless]
  [MeasurableSpace L₁] [BorelSpace L₁] [BoundarylessManifold I L₁] [SigmaCompactSpace L₁]
  [MeasurableSpace L₂] [BorelSpace L₂] [BoundarylessManifold I L₂] [SigmaCompactSpace L₂]
  [MeasurableSpace L₃] [BorelSpace L₃] [BoundarylessManifold I L₃] [SigmaCompactSpace L₃]
  [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I R] [SigmaCompactSpace R]
  [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M]
  [Fintype η] [Fintype η'] [Fintype κ] [Fintype κ']

/-- Integrals over a manifold with two necks. -/
private theorem LongNeck.integral_eq_add_add (hX : X.JoinsEnds F W₁ W')
    (hW : X.HasOuterEnds W₁ W' W) (hY : Y.JoinsEnds F' W₂ W₃) (hW' : Y.HasOuterEnds W₂ W₃ W')
    {f : M → ℝ} (hi : Integrable f T.volume) {t₁ t₂ t₃ : ℝ} (h₁ : 3 < t₁) (h₂ : 3 < t₂)
    (h₃ : 3 < t₃) (h₁₂ : t₁ + t₂ ≤ 2 * r + 6) (h₂₃ : t₂ + t₃ ≤ 2 * r' + 6) :
    ∫ x, f x ∂T.volume =
      ∫ x in {x | W₁.time x ≤ t₁}, f (X.left x) ∂T₁.volume +
      ∫ x in {x | W₂.time x ≤ t₂}, f (X.right (Y.left x)) ∂T₂.volume +
      ∫ x in {x | W₃.time x ≤ t₃}, f (X.right (Y.right x)) ∂T₃.volume +
      (∑ k, ∫ p in {p | t₁ < ε k * p.1}, f ((W.endAt (.inl k)).map p)
        ∂(N k).frame.cylinder.volume +
      ∑ k, ∫ p in {p | t₃ < ε' k * p.1}, f ((W.endAt (.inr k)).map p)
        ∂(N' k).frame.cylinder.volume) +
      (∑ k, ∫ p in {p : ℝ × (K k).Slice | t₁ < p.1 ∧ p.1 ≤ 2 * r + 6 - t₂},
        f (X.left ((W₁.endAt (.inl k)).map p)) ∂(K k).frame.cylinder.volume +
      ∑ k, ∫ p in {p : ℝ × (K' k).Slice | t₂ < p.1 ∧ p.1 ≤ 2 * r' + 6 - t₃},
        f (X.right (Y.left ((W₂.endAt (.inl k)).map p))) ∂(K' k).frame.cylinder.volume) := by
  have h0 : 0 ≤ t₁ := by linarith
  have h0' : 0 ≤ t₃ := by linarith
  have h1 : ∫ x, f x ∂T.volume =
      ∫ x in W.before (Sum.elim (fun _ => t₁) fun _ => t₃), f x ∂T.volume +
      (∑ k, ∫ p in {p | t₁ < ε k * p.1}, f ((W.endAt (.inl k)).map p)
        ∂(N k).frame.cylinder.volume +
      ∑ k, ∫ p in {p | t₃ < ε' k * p.1}, f ((W.endAt (.inr k)).map p)
        ∂(N' k).frame.cylinder.volume) := by
    rw [W.integral_eq_before_add hi (t := Sum.elim (fun _ => t₁) fun _ => t₃)
      (Sum.forall.2 ⟨fun _ => h0, fun _ => h0'⟩),
      finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    rfl
  have h2 := X.setIntegral_before hX hW (f := f) (a := fun _ => t₁) (b := fun _ => t₂)
    (t := fun _ => t₁) (t' := fun _ => t₃) (fun _ => h₁) (fun _ => h₂) (fun _ => h₁₂)
    (fun _ => h0) (fun _ => h0') hi.integrableOn
  have h3 := Y.setIntegral_before hY hW' (f := fun y => f (X.right y)) (a := fun _ => t₂)
    (b := fun _ => t₃) (t := fun _ => t₂) (t' := fun _ => t₃) (fun _ => h₂) (fun _ => h₃)
    (fun _ => h₂₃) (fun _ => by linarith) (fun _ => h0')
    ((X.isNeckHalf_right.toIsIdentification.integrableOn_comp hi).mono_set fun x hx => by
      rw [X.isNeckHalf_right.source_eq]
      show s' x < 2 * r
      by_cases h4 : x ∈ ⋃ k, (W'.endAt (.inl k)).map.target
      · obtain ⟨k, hk⟩ := mem_iUnion.1 h4
        obtain ⟨p, hp, rfl⟩ := (W'.endAt (.inl k)).map.image_source_eq_target.ge hk
        have h5 : 0 < -1 * p.1 := ((W'.endAt (.inl k)).mem_source_map p).1 hp
        have h6 : -1 * p.1 ≤ t₂ := (Ends.map_mem_before
          (Sum.forall.2 ⟨fun _ => by simp; linarith, fun _ => h0'⟩) h5).1 hx
        linarith [hX.isEndTime_right.apply_inl_le (c := t₂ - 3) (by linarith) k h5 (by linarith)]
      · linarith [hX.isEndTime_right.eq_neg_one x h4, X.pos])
  simp only [Sum.elim_lam_const_lam_const, finsum_eq_sum_of_fintype] at h2 h3
  rw [Ends.before_const _ h0] at h2
  rw [Ends.before_const _ (by linarith), Ends.before_const _ h0'] at h3
  rw [h1, h2, h3]
  ring

/-- **The charge of a connection on a manifold with two necks.** -/
theorem LongNeck.HasParts.charge_eq {A : M → FormSpace} {B₁ : L₁ → FormSpace} {B₂ : L₂ → FormSpace}
    {B₃ : L₃ → FormSpace} (h : X.HasParts Y F₁ F₂ F₃ A B₁ B₂ B₃) (hX : X.JoinsEnds F W₁ W')
    (hW : X.HasOuterEnds W₁ W' W) (hY : Y.JoinsEnds F' W₂ W₃) (hW' : Y.HasOuterEnds W₂ W₃ W')
    (hA : F.IsConnection A) (hi : Integrable (F.chargeDensity A) T.volume)
    {D : ∀ k, ℝ × (K k).Slice → FormSpace} {D' : ∀ k, ℝ × (K' k).Slice → FormSpace}
    (hD : ∀ k, (K k).bundle.cylinder.IsConnection (D k))
    (hD' : ∀ k, (K' k).bundle.cylinder.IsConnection (D' k))
    (hDB : ∀ k (p : ℝ × (K k).Slice), 1 ≤ p.1 → D k =ᶠ[𝓝 p] B₁ ∘ (W₁.endAt (.inl k)).map)
    (hDB' : ∀ k (p : ℝ × (K' k).Slice), 1 ≤ p.1 → D' k =ᶠ[𝓝 p] B₂ ∘ (W₂.endAt (.inl k)).map)
    {t₁ t₂ t₃ : ℝ} (h₁ : 4 < t₁) (h₂ : 4 < t₂) (h₃ : 4 < t₃) (h₁₂ : t₁ + t₂ ≤ 2 * r + 6)
    (h₂₃ : t₂ + t₃ ≤ 2 * r' + 6) : F.charge A =
      (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W₁.time x ≤ t₁}, F₁.chargeDensity B₁ x ∂T₁.volume +
      (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W₂.time x ≤ t₂}, F₂.chargeDensity B₂ x ∂T₂.volume +
      (2 * Real.pi ^ 2)⁻¹ * ∫ x in {x | W₃.time x ≤ t₃}, F₃.chargeDensity B₃ x ∂T₃.volume +
      (∑ k, (2 * Real.pi ^ 2)⁻¹ * ∫ p in {p | t₁ < ε k * p.1},
        F₁.chargeDensity B₁ ((W₁.endAt (.inr k)).map p) ∂(N k).frame.cylinder.volume +
      ∑ k, (2 * Real.pi ^ 2)⁻¹ * ∫ p in {p | t₃ < ε' k * p.1},
        F₃.chargeDensity B₃ ((W₃.endAt (.inr k)).map p) ∂(N' k).frame.cylinder.volume) +
      (∑ k, (K k).bundle.intervalCharge (D k) t₁ (2 * r + 6 - t₂) +
        ∑ k, (K' k).bundle.intervalCharge (D' k) t₂ (2 * r' + 6 - t₃)) := by
  have e₁ {x : L₁} (hx : s₁ x ≤ 2 * r - 1) :
      F.chargeDensity A (X.left x) = F₁.chargeDensity B₁ x := by
    rw [chargeDensity_congr (h.eventuallyEq₁ x hx), chargeDensity_comp hX.isIdentification_left (by
      rw [X.isNeckHalf_left.source_eq]
      exact hx.trans_lt (sub_one_lt _)) (hA.1.isDiffAt _)]
  have e₂ {x : L₂} (hx : s₂ x ≤ 2 * r' - 1) (hx' : s' (Y.left x) ≤ 2 * r - 1) :
      F.chargeDensity A (X.right (Y.left x)) = F₂.chargeDensity B₂ x := by
    rw [chargeDensity_congr (h.eventuallyEq₂ x hx hx')]
    exact (chargeDensity_comp (hY.isIdentification_left.trans hX.isIdentification_right) (by
      rw [OpenPartialHomeomorph.trans_source, Y.isNeckHalf_left.source_eq,
        X.isNeckHalf_right.source_eq]
      exact ⟨hx.trans_lt (sub_one_lt _), hx'.trans_lt (sub_one_lt _)⟩) (hA.1.isDiffAt _)).symm
  have e₃ {x : L₃} (hx : s₃ x ≤ 2 * r' - 1) :
      F.chargeDensity A (X.right (Y.right x)) = F₃.chargeDensity B₃ x := by
    have h1 : s' (Y.right x) = -1 := LongNeck.apply_right_eq hX hY hW' (hx.trans_lt (sub_one_lt _))
    have h2 : s' (Y.right x) ≤ 2 * r - 1 := by linarith [X.pos]
    rw [chargeDensity_congr (h.eventuallyEq₃ x hx h2)]
    exact (chargeDensity_comp (hY.isIdentification_right.trans hX.isIdentification_right) (by
      rw [OpenPartialHomeomorph.trans_source, Y.isNeckHalf_right.source_eq,
        X.isNeckHalf_right.source_eq]
      exact ⟨hx.trans_lt (sub_one_lt _), h2.trans_lt (sub_one_lt _)⟩) (hA.1.isDiffAt _)).symm
  rw [charge, LongNeck.integral_eq_add_add hX hW hY hW' hi (by linarith : 3 < t₁)
    (by linarith : 3 < t₂) (by linarith : 3 < t₃) h₁₂ h₂₃]
  simp only [mul_add, Finset.mul_sum]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·)
    (congrArg _ ?_) (congrArg _ ?_)) (congrArg _ ?_)) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun k _ => congrArg _ ?_)
      (Finset.sum_congr rfl fun k _ => congrArg _ ?_))) (congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun k _ => ?_) (Finset.sum_congr rfl fun k _ => ?_))
  · exact setIntegral_congr_fun (measurableSet_le W₁.isEndSystem.contMDiff.continuous.measurable
      measurable_const) fun x (hx : W₁.time x ≤ t₁) => e₁ (hX.isEndTime_left.lt_of_lt
        (by linarith) (by linarith)).le
  · refine setIntegral_congr_fun (measurableSet_le W₂.isEndSystem.contMDiff.continuous.measurable
      measurable_const) fun x (hx : W₂.time x ≤ t₂) => ?_
    have h1 : s₂ x < 2 * r' - 1 := hY.isEndTime_left.lt_of_lt (by linarith) (by linarith)
    exact e₂ h1.le (LongNeck.apply_left_le hX hY hW' (by linarith) (by linarith) (by linarith))
  · exact setIntegral_congr_fun (measurableSet_le W₃.isEndSystem.contMDiff.continuous.measurable
      measurable_const) fun x (hx : W₃.time x ≤ t₃) => e₃ (hY.isEndTime_right.lt_of_lt
        (by linarith) (by linarith)).le
  · refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_fst.const_mul
      (ε k))) fun p (hp : t₁ < ε k * p.1) => ?_
    have h1 : 0 < ε k * p.1 := by linarith
    exact (congrArg _ (hW.apply_left k p h1)).trans
      (e₁ ((hX.isEndTime_left.apply_inr k h1).trans_le (by linarith)))
  · refine setIntegral_congr_fun (measurableSet_lt measurable_const (measurable_fst.const_mul
      (ε' k))) fun p (hp : t₃ < ε' k * p.1) => ?_
    have h1 : 0 < ε' k * p.1 := by linarith
    exact (congrArg _ ((hW.apply_right k p h1).trans (congrArg _ (hW'.apply_right k p h1)))).trans
      (e₃ ((hY.isEndTime_right.apply_inr k h1).trans_le (by linarith)))
  · refine (SliceDatum.intervalCharge_eq (hD k) (by linarith) fun p hp hp' => ?_).symm
    have h1 : 0 < 1 * p.1 := by linarith
    refine (e₁ (hX.isEndTime_left.apply_inl_le (by linarith) k h1 (by linarith))).trans ?_
    exact ((chargeDensity_congr (hDB k p (by linarith))).trans (chargeDensity_comp
      (W₁.endAt (.inl k)).isIdentification (((W₁.endAt (.inl k)).mem_source_map _).2 h1)
        (h.isConnection₁.1.isDiffAt _))).symm
  · refine (SliceDatum.intervalCharge_eq (hD' k) (by linarith) fun p hp hp' => ?_).symm
    have h1 : 0 < 1 * p.1 := by linarith
    have h2 : s₂ ((W₂.endAt (.inl k)).map p) ≤ 2 * r' - 1 :=
      hY.isEndTime_left.apply_inl_le (by linarith) k h1 (by linarith)
    refine (e₂ h2 ?_).trans ?_
    · linarith [LongNeck.apply_left_map hX hY hW' k (p := p) (by linarith) (by linarith)]
    · exact ((chargeDensity_congr (hDB' k p (by linarith))).trans (chargeDensity_comp
        (W₂.endAt (.inl k)).isIdentification (((W₂.endAt (.inl k)).mem_source_map _).2 h1)
          (h.isConnection₂.1.isDiffAt _))).symm

end Integral

end FurtherProofs.InstantonKnot
