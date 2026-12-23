/-
The neck of a four-manifold with a long neck as a cylinder.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Breaks.NeckIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderIdentification

/-!
# The neck as a cylinder

Ends of two four-manifolds are joined in a long neck.  Each pair of them gives a cylinder in the
whole.  It begins where the end of the left half does, and ends where that of the right half does.

## Main definition

* `FurtherProofs.InstantonKnot.LongNeck.IsContinued X g c`: a map `g` to the left half is
  continued to a map `c` to the whole.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.JoinsEnds.exists_neck`: the identification with the
  cylinder.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (lateTime lateTime_lt_iff lateTime_of_ge monotone_lateTime)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R]
  [IsManifold I₂ ∞ R]
  {T : MetricFrame I M 4} {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4}
  {s : L → ℝ} {s' : R → ℝ} {r : ℝ} {X : LongNeck T' s T'' s' T r}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {F'' : QuaternionBundle T''}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {η κ κ' : Type*} {K : η → SliceDatum J} {N : κ → SliceDatum J}
  {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')}

/-- The map `g` to the left half of a neck is continued to the map `c` to the whole, which has the
same points up to the middle of the neck. -/
structure IsContinued {S : Type*} [TopologicalSpace S] (X : LongNeck T' s T'' s' T r)
    (g : OpenPartialHomeomorph S L) (c : OpenPartialHomeomorph S M) : Prop where
  mem_source {p : S} : p ∈ (g.trans X.left).source → p ∈ c.source
  apply_eq {p : S} : p ∈ (g.trans X.left).source → c p = X.left (g p)
  mem_source_trans {p : S} : p ∈ c.source → X.time (c p) ≤ 0 → p ∈ (g.trans X.left).source

/-- **The neck is a cylinder.** -/
theorem JoinsEnds.exists_neck (hX : X.JoinsEnds F W' W'') (k : η) :
    ∃ c : OpenPartialHomeomorph (ℝ × (K k).Slice) M,
      (K k).bundle.toMetricBundle.cylinder.IsIdentification F.toMetricBundle c ∧
      c.source = Ioo 0 (2 * r + 6) ×ˢ univ ∧
      (∀ p ∈ c.source, X.time (c p) < 0 ↔ p.1 < r + 3) ∧
      (∀ p ∈ c.source, 0 < X.time (c p) ↔ r + 3 < p.1) ∧
      X.IsContinued (W'.endAt (.inl k)).map c ∧ X.swap.IsContinued
        ((translate (K k).Slice (-(2 * r + 6))).trans (W''.endAt (.inl k)).map) c := by
  classical
  have hr := X.pos
  -- the two parts of the neck
  let e : OpenPartialHomeomorph (ℝ × (K k).Slice) M := (W'.endAt (.inl k)).map.trans X.left
  let e' : OpenPartialHomeomorph (ℝ × (K k).Slice) M :=
    ((translate (K k).Slice (-(2 * r + 6))).trans (W''.endAt (.inl k)).map).trans X.right
  have hs (p : ℝ × (K k).Slice) (hp : 0 < p.1) :
      s ((W'.endAt (.inl k)).map p) = lateTime (p.1 - 1) := by
    have h1 := hX.isEndTime_left.apply_inl k (p := p) (by rwa [one_mul])
    rwa [one_mul] at h1
  have hs' (p : ℝ × (K k).Slice) (hp : p.1 < 2 * r + 6) :
      s' ((W''.endAt (.inl k)).map (p.1 - (2 * r + 6), p.2)) = lateTime (2 * r + 5 - p.1) := by
    refine (hX.isEndTime_right.apply_inl k (p := (p.1 - (2 * r + 6), p.2)) ?_).trans
      (congrArg lateTime ?_)
    · linarith
    · ring
  have he (p : ℝ × (K k).Slice) : p ∈ e.source ↔ 0 < p.1 ∧ p.1 < 2 * r + 3 := by
    have h1 : p ∈ (W'.endAt (.inl k)).map.source ↔ 0 < p.1 :=
      ((W'.endAt (.inl k)).mem_source_map p).trans (by change 0 < 1 * p.1 ↔ _; rw [one_mul])
    refine (and_congr_right_iff.2 fun h2 => ?_).trans (and_congr_left' h1)
    change (W'.endAt (.inl k)).map p ∈ X.left.source ↔ _
    rw [X.isNeckHalf_left.source_eq, mem_ofPred_eq, hs p (h1.1 h2), lateTime_lt_iff (by linarith)]
    constructor <;> intro h3 <;> linarith
  have he' (p : ℝ × (K k).Slice) : p ∈ e'.source ↔ 3 < p.1 ∧ p.1 < 2 * r + 6 := by
    have h1 : (p.1 + -(2 * r + 6), p.2) ∈ (W''.endAt (.inl k)).map.source ↔ p.1 < 2 * r + 6 := by
      refine ((W''.endAt (.inl k)).mem_source_map _).trans ?_
      change 0 < -1 * (p.1 + -(2 * r + 6)) ↔ _
      constructor <;> intro h <;> linarith
    refine (and_congr_left' (and_iff_right (mem_univ p))).trans <|
      (and_congr_right_iff.2 fun h2 => ?_).trans ((and_congr_left' h1).trans and_comm)
    change (W''.endAt (.inl k)).map (p.1 - (2 * r + 6), p.2) ∈ X.right.source ↔ _
    rw [X.isNeckHalf_right.source_eq, mem_ofPred_eq, hs' p (h1.1 h2), lateTime_lt_iff (by linarith)]
    constructor <;> intro h3 <;> linarith
  have ht {p : ℝ × (K k).Slice} (hp : p ∈ e.source) : X.time (e p) < 0 ↔ p.1 < r + 3 := by
    obtain ⟨h2, h3⟩ := (he p).1 hp
    change X.time (X.left ((W'.endAt (.inl k)).map p)) < 0 ↔ p.1 < r + 3
    rw [X.isNeckHalf_left.apply_eq _ (by
      rw [hs p h2, lateTime_lt_iff (by linarith)]
      linarith), hs p h2, sub_neg, lateTime_lt_iff hr]
    constructor <;> intro h4 <;> linarith
  have ht' {p : ℝ × (K k).Slice} (hp : p ∈ e'.source) : 0 < X.time (e' p) ↔ r + 3 < p.1 := by
    obtain ⟨h2, h3⟩ := (he' p).1 hp
    change 0 < X.time (X.right ((W''.endAt (.inl k)).map (p.1 - (2 * r + 6), p.2))) ↔ r + 3 < p.1
    rw [← neg_neg_iff_pos, X.isNeckHalf_right.apply_eq _ (by
      rw [hs' p h3, lateTime_lt_iff (by linarith)]
      linarith), hs' p h3, sub_neg, lateTime_lt_iff hr]
    constructor <;> intro h4 <;> linarith
  have h6 {p : ℝ × (K k).Slice} (hp : 3 < p.1) (hp' : p.1 < 2 * r + 3) : e p = e' p :=
    hX.apply_neck k p.1 p.2 ⟨hp, hp'⟩
  let S : Set (ℝ × (K k).Slice) := {p | p.1 < r + 3}
  let S' : Set M := {y | X.time y < 0}
  have h1 : e.IsImage S S' := fun p hp => ht hp
  have h2 : e'.IsImage S S' := fun p hp => by
    change X.time (e' p) < 0 ↔ p.1 < r + 3
    obtain ⟨h2, h3⟩ := (he' p).1 hp
    rcases lt_or_ge p.1 (2 * r + 3) with h4 | h4
    · rw [← h6 h2 h4]
      exact ht ((he p).2 ⟨by linarith, h4⟩)
    · exact iff_of_false ((ht' hp).2 (by linarith)).le.not_gt (by linarith)
  have h3 : frontier S ⊆ {p | p.1 = r + 3} :=
    frontier_lt_subset_eq continuous_fst continuous_const
  have h4 : e.source ∩ frontier S = frontier S :=
    inter_eq_right.2 fun p hp => (he p).2 (by rw [h3 hp]; constructor <;> linarith)
  have h5 : e'.source ∩ frontier S = frontier S :=
    inter_eq_right.2 fun p hp => (he' p).2 (by rw [h3 hp]; constructor <;> linarith)
  have h7 : EqOn e e' (e.source ∩ frontier S) := fun p hp => by
    rw [h4] at hp
    exact h6 (by rw [h3 hp]; linarith) (by rw [h3 hp]; linarith)
  set c := e.piecewise e' S S' h1 h2 (h4.trans h5.symm) h7
  have hc (p : ℝ × (K k).Slice) : p ∈ c.source ↔ 0 < p.1 ∧ p.1 < 2 * r + 6 := by
    change p ∈ S.ite e.source e'.source ↔ _
    rw [Set.ite, mem_union, mem_inter_iff, Set.mem_sdiff, he, he']
    change (0 < p.1 ∧ p.1 < 2 * r + 3) ∧ p.1 < r + 3 ∨ (3 < p.1 ∧ p.1 < 2 * r + 6) ∧
      ¬p.1 < r + 3 ↔ _
    constructor
    · rintro (⟨⟨h8, h9⟩, h10⟩ | ⟨⟨h8, h9⟩, h10⟩) <;> constructor <;> linarith
    · rintro ⟨h8, h9⟩
      rcases lt_or_ge p.1 (r + 3) with h10 | h10
      · exact .inl ⟨⟨h8, by linarith⟩, h10⟩
      · exact .inr ⟨⟨by linarith, h9⟩, h10.not_gt⟩
  have hce {p : ℝ × (K k).Slice} (hp : p.1 < 2 * r + 3) : c p = e p := by
    rcases lt_or_ge p.1 (r + 3) with h | h
    · exact if_pos h
    · exact (if_neg h.not_gt).trans (h6 (by linarith) hp).symm
  have hce' {p : ℝ × (K k).Slice} (hp : 3 < p.1) : c p = e' p := by
    rcases lt_or_ge p.1 (r + 3) with h | h
    · exact (if_pos h).trans (h6 hp (by linarith))
    · exact if_neg h.not_gt
  have hct {p : ℝ × (K k).Slice} (hp : p ∈ c.source) : X.time (c p) < 0 ↔ p.1 < r + 3 := by
    obtain ⟨h8, h9⟩ := (hc p).1 hp
    rcases lt_or_ge p.1 (2 * r + 3) with h | h
    · rw [hce h, ht ((he p).2 ⟨h8, h⟩)]
    · rw [hce' (by linarith)]
      exact iff_of_false ((ht' ((he' p).2 ⟨by linarith, h9⟩)).2 (by linarith)).le.not_gt
        (by linarith)
  have hct' {p : ℝ × (K k).Slice} (hp : p ∈ c.source) : 0 < X.time (c p) ↔ r + 3 < p.1 := by
    obtain ⟨h8, h9⟩ := (hc p).1 hp
    rcases lt_or_ge 3 p.1 with h | h
    · rw [hce' h, ht' ((he' p).2 ⟨h, h9⟩)]
    · rw [hce (by linarith)]
      exact iff_of_false ((ht ((he p).2 ⟨h8, by linarith⟩)).2 (by linarith)).le.not_gt (by linarith)
  refine ⟨c, ?_, ?_, fun p => hct, fun p => hct', ⟨fun {p} hp => ?_, fun {p} hp => ?_,
    fun {p} hp h => ?_⟩, ⟨fun {p} hp => ?_, fun {p} hp => ?_, fun {p} hp h => ?_⟩⟩
  · have hi : (K k).bundle.cylinder.IsIdentification F.toMetricBundle e :=
      (W'.endAt (.inl k)).isIdentification.trans hX.isIdentification_left
    have hi' : (K k).bundle.cylinder.IsIdentification F.toMetricBundle e' :=
      (((K k).bundle.isIdentification_translate _).trans
        (W''.endAt (.inl k)).isIdentification).trans hX.isIdentification_right
    refine .of_forall_exists fun p hp => ?_
    obtain ⟨h7, h8⟩ := (hc p).1 hp
    rcases lt_or_ge p.1 (2 * r + 3) with h9 | h9
    · refine ⟨e, hi, (he p).2 ⟨h7, h9⟩, ?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually_lt_const h9] with q hq using hce hq
    · refine ⟨e', hi', (he' p).2 ⟨by linarith, h8⟩, ?_⟩
      filter_upwards [continuous_fst.continuousAt.eventually_const_lt
        (show 3 < p.1 by linarith)] with q hq using hce' hq
  · ext p
    exact (hc p).trans ⟨fun h => ⟨h, mem_univ _⟩, fun h => h.1⟩
  · exact (hc p).2 ⟨((he p).1 hp).1, by linarith [((he p).1 hp).2]⟩
  · exact hce ((he p).1 hp).2
  · have h8 := not_lt.1 fun h8 => h.not_gt ((hct' hp).2 h8)
    exact (he p).2 ⟨((hc p).1 hp).1, by linarith⟩
  · exact (hc p).2 ⟨by linarith [((he' p).1 hp).1], ((he' p).1 hp).2⟩
  · exact hce' ((he' p).1 hp).1
  · have h8 := not_lt.1 fun h8 => (neg_nonpos.1 h).not_gt ((hct hp).2 h8)
    exact (he' p).2 ⟨by linarith, ((hc p).1 hp).2⟩

end FurtherProofs.InstantonKnot.LongNeck
