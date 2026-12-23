/-
Solutions of small dimension on longer and longer necks have regular limits.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SmallLimits
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.HalfTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.QuietPairs

/-!
# Limits of small dimension on long necks

Solutions of dimension below eight on four-manifolds with longer and longer necks have limits on the
compact sets of both halves, and also near times which tend to infinity on the ends and on the
necks.  The dimensions of these limits are not larger.  So if both halves are regular, then the
limits are regular.

## Main result

* `FurtherProofs.InstantonKnot.LongNeck.IsStretching.hasLimitsBefore`
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.LongNeck

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {E₂ : Type*}
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {L : Type*} [TopologicalSpace L] [ChartedSpace H₁ L]
  [IsManifold I₁ ∞ L] {R : Type*} [TopologicalSpace R] [ChartedSpace H₂ R] [IsManifold I₂ ∞ R]
  {T' : MetricFrame I₁ L 4} {T'' : MetricFrame I₂ R 4} {F' : QuaternionBundle T'}
  {F'' : QuaternionBundle T''} {s : L → ℝ} {s' : R → ℝ} {η κ κ' : Type*} {K : η → SliceDatum J}
  {N : κ → SliceDatum J} {N' : κ' → SliceDatum J} {ε : κ → ℝ} {ε' : κ' → ℝ} {d : ℤ}

omit [J.Boundaryless] in
/-- The time of the neck before the time `2 * r` of its ends. -/
private theorem lt_of_mem_beforeOn {σ r : ℝ}
    {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => σ) ε)}
    (hs : IsEndTime (fun k => (W'.toEnd (.inl k)).toEnd) s) (hr : 1 < r) {x : L}
    (hx : x ∈ W'.beforeOn (range Sum.inl) (2 * r)) : s x < 2 * r - 1 := by
  by_cases h : x ∈ ⋃ k, (W'.toEnd (.inl k)).toEnd.map.target
  · obtain ⟨k, hk⟩ := mem_iUnion.1 h
    have h1 : W'.time x < 2 * r := not_le.1 fun h1 => hx _ ⟨k, rfl⟩ ⟨hk, h1⟩
    exact hs.lt_of_lt (by linarith) (by linarith)
  · rw [hs.eq_neg_one x h]
    linarith

variable [FiniteDimensional ℝ E₁] [FiniteDimensional ℝ E₂] {ι : Type*} {M : ι → Type*}
  [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)] [∀ i, IsManifold I ∞ (M i)]
  {T : ∀ i, MetricFrame I (M i) 4} {F : ∀ i, QuaternionBundle (T i)} {r : ι → ℝ}
  {X : ∀ i, LongNeck T' s T'' s' (T i) (r i)}
  {W' : F'.Ends (Sum.elim K N) (Sum.elim (fun _ => 1) ε)}
  {W'' : F''.Ends (Sum.elim K N') (Sum.elim (fun _ => -1) ε')} {A : ∀ i, M i → FormSpace}
  {B : ι → L → FormSpace} {B' : ι → R → FormSpace}

/-- **Limits on a neck**, seen from the other half. -/
private theorem hasEndLimit_right {l : Filter ι} (hX : ∀ i, (X i).JoinsEnds (F i) W' W'')
    (hB : ∀ i, (X i).HasHalves F' F'' (A i) (B i) (B' i)) {k : η} {t : ι → ℝ}
    (ht : Tendsto t l atTop) (hrt : Tendsto (fun i => 2 * r i - t i) l atTop)
    (h : W'.HasEndLimit l B (.inl k) (fun i => 2 * r i + 6 - t i) d) :
    W''.HasEndLimit l B' (.inl k) t d := by
  obtain ⟨u, v, d', hd', C, hC, h⟩ := h
  refine ⟨u, v, d', hd', C, hC, fun c δ hδ => ?_⟩
  filter_upwards [h c δ hδ, ht.eventually_ge_atTop (c + 4), hrt.eventually_ge_atTop c]
    with i ⟨g, hg, h1⟩ h2 h3
  refine ⟨g, hg, fun p hp => ?_⟩
  have h4 := abs_le.1 hp
  have h5 := ((hX i).eventuallyEq_comp_translate (hB i).eventuallyEq_left
    (hB i).eventuallyEq_right k (fun _ _ => .rfl) (fun _ _ => .rfl)
      (p := (p.1 + 1 * (2 * r i + 6 - t i), p.2)) ⟨by linarith, by linarith⟩).eq_of_nhds
  refine Eq.trans_le ?_ (h1 p hp)
  refine congrArg (fun a => ‖a - C p‖)
    (gaugeTransform_apply_congr (F := (K k).bundle.cylinder) g (Eq.trans ?_ h5.symm))
  refine congrArg (fun t => B' i ((W''.endAt (.inl k)).map (t, p.2))) ?_
  show p.1 + -1 * t i = p.1 + 1 * (2 * r i + 6 - t i) + -(2 * r i + 6)
  ring

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [I.Boundaryless]
  [MeasurableSpace E₁] [BorelSpace E₁] [I₁.Boundaryless] [MeasurableSpace E₂] [BorelSpace E₂]
  [I₂.Boundaryless] [MeasurableSpace L] [BorelSpace L] [SigmaCompactSpace L] [T2Space L]
  [MeasurableSpace R] [BorelSpace R] [SigmaCompactSpace R] [T2Space R]
  [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, T2Space (M i)] [Finite η] [Finite κ] [Finite κ']
  {W : ∀ i, (F i).Ends (Sum.elim N N') (Sum.elim ε ε')} {P' : Perturbation F'}
  {P'' : Perturbation F''} {P : ∀ i, Perturbation (F i)}
  (hL : ∀ U : Set L, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W'.time y)
  (hR : ∀ U : Set R, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W''.time y) (hE : finrank ℝ E = 4)
  (hE₁ : finrank ℝ E₁ = 4) (hE₂ : finrank ℝ E₂ = 4) (hE' : finrank ℝ E' = 3)
  (hP' : W'.IsRegularUpTo P' d) (hP'' : W''.IsRegularUpTo P'' d) (hd0 : 0 ≤ d) (hd : d ≤ 7)
include hL hR hE hE₁ hE₂ hE' hP' hP'' hd0 hd

/-- **Solutions of small dimension** with the same limits at the outer ends. -/
private theorem hasSmallLimits {l : Ultrafilter ι}
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    (hr : ∀ i, 1 < r i) {x : ∀ k, (Sum.elim N N' k).CriticalClass}
    (hA : ∀ i, ((), A i) ∈ (P i).problem.solutions ((W i).ofDimension (P i).problem x d))
    (hB : ∀ i, (X i).HasHalves F' F'' (A i) (B i) (B' i)) :
    W'.HasSmallLimits P' l (range Sum.inl) (fun i => 2 * r i) B d ∧
      W''.HasSmallLimits P'' l (range Sum.inl) (fun i => 2 * r i) B' d := by
  obtain ⟨x, y, rfl⟩ : ∃ x' y', x = Sum.rec x' y' :=
    ⟨fun k => x (.inl k), fun k => x (.inr k), funext (Sum.rec (fun _ => rfl) fun _ => rfl)⟩
  have := Fintype.ofFinite η
  have := Fintype.ofFinite κ
  have := Fintype.ofFinite κ'
  have hK (k : η) : (K k).IsMorse := hP'.isMorse (.inl k)
  have hN (k : κ) : (N k).IsMorse := hP'.isMorse (.inr k)
  have hN' (k : κ') : (N' k).IsMorse := hP''.isMorse (.inr k)
  have (k : η) := (hK k).connectedSpace
  have (k : κ) := (hN k).connectedSpace
  have (k : κ') := (hN' k).connectedSpace
  have hA' (i : ι) := mem_solutions_prod (hA i)
  obtain ⟨c₀', c', h', hc', hi'⟩ := hP'.exists_isGrading hE₁ hE' hd0
  obtain ⟨c₀'', c'', h'', hc'', hi''⟩ := hP''.exists_isGrading hE₂ hE' hd0
  obtain ⟨c₀, h₀, hdc⟩ := h.exists_eq_charge hN hN' hE hE' (z := fun i => (((), ()), A i))
    (d := fun _ => d) (fun i => (hA' i).1.isField) (fun i => (hA' i).1.equation_eq_zero)
    (fun i => (hA' i).2.1) fun i => (hA' i).2.2
  simp only [finrank_zero_of_subsingleton, Nat.cast_zero, add_zero, sub_zero] at hdc
  have hsum := h.eventually_eq_add (fun k => (hK k).isRegular) (fun k => (hN k).isRegular)
    (fun k => (hN' k).isRegular) h' h'' h₀
  obtain ⟨C, hC⟩ := h.exists_eventually_eq (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular)
    h₀ x y
  have key {ρ : ι → ℝ} (hρ : Tendsto ρ l atTop) : ∃ t t' b b' u v q q' p,
      (∀ᶠ i in l, t i ≤ ρ i ∧ t' i ≤ ρ i) ∧ IsBrokenLimit W' W'' F X P'.problem P''.problem l
        (fun i => (((), ()), A i)) B B' t t' x y ((), b) ((), b') u v 0 0 q q' p ∧
      (∃ d' ≤ d, P'.problem.HasDimension ((), b) d') ∧
      (∃ d' ≤ d, P''.problem.HasDimension ((), b') d') ∧
      (∀ k, 8 * q k + (if 0 < ε k then c' (.inr k) (u (.inr k)) (x k) else
        c' (.inr k) (x k) (u (.inr k))) ≤ d) ∧
      (∀ k, 8 * q' k + (if 0 < ε' k then c'' (.inr k) (v (.inr k)) (y k) else
        c'' (.inr k) (y k) (v (.inr k))) ≤ d) ∧
      ∀ k, 8 * p k + c' (.inl k) (u (.inl k)) (v (.inl k)) ≤ d := by
    obtain ⟨t, t', b, b', u, v, m, m', q, q', p, ht, hb⟩ := h.exists_isBrokenLimit hr
      (fun k => (hK k).isRegular) (fun k => (hN k).isRegular) (fun k => (hN' k).isRegular) hL hR
      (z := fun i => (((), ()), A i)) (fun i => (hA i).1.isField.1)
      (fun i => (hA' i).1.equation_eq_zero) tendsto_const_nhds (fun i => (hA' i).2.1)
      ⟨(d - C) / 8, by
        filter_upwards [hC] with i hi
        linarith [hdc i]⟩ hB hρ
    obtain ⟨d', d'', e, e₁, e₂, h1, -, h2, g1, -, g2, h3, g3, h4, h5⟩ :=
      IsStretching.exists_eventually_eq_add (V' := univ) (V'' := univ)
        (c₀ := fun i => c₀ i (Sum.rec x y)) (d := fun _ => d) hb hc' hc'' (mem_univ _) (mem_univ _)
        (hsum.mono fun i hi ξ => hi ξ x y) hdc
    obtain ⟨i, hi⟩ := h5.exists
    simp only [finsum_eq_sum_of_fintype, ← Nat.cast_sum] at hi
    have h6 (k : κ) := Finset.single_le_sum_of_canonicallyOrdered (f := e) (Finset.mem_univ k)
    have h7 (k : κ') := Finset.single_le_sum_of_canonicallyOrdered (f := e₁) (Finset.mem_univ k)
    have h8 (k : η) := Finset.single_le_sum_of_canonicallyOrdered (f := e₂) (Finset.mem_univ k)
    have h9 := h2 rfl
    have h10 := g2 rfl
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ m' = 0 := by omega
    refine ⟨t, t', b, b', u, v, q, q', p, by simpa using ht 0, hb, ⟨d', by omega, h1⟩,
      ⟨d'', by omega, g1⟩, fun k => (h3 k).trans_le ?_, fun k => (g3 k).trans_le ?_,
      fun k => (h4 k).trans_le ?_⟩
    · exact_mod_cast (by have := h6 k; omega : (e k : ℤ) ≤ d)
    · exact_mod_cast (by have := h7 k; omega : (e₁ k : ℤ) ≤ d)
    · exact_mod_cast (by have := h8 k; omega : (e₂ k : ℤ) ≤ d)
  have neck {k : η} {τ : ι → ℝ} (hτ : Tendsto τ l atTop)
      (hrτ : Tendsto (fun i => 2 * r i - τ i) l atTop) : W'.HasEndLimit l B (.inl k) τ d := by
    have hτ2 := hτ.atTop_div_const two_pos
    have hrτ2 := hrτ.atTop_div_const two_pos
    obtain ⟨t, t', b, b', u, v, q, q', p, ht, hb, -, -, -, -, hp⟩ :=
      key (tendsto_inf_atTop _ hτ2 hrτ2)
    obtain ⟨D, hD, h1, h2⟩ := hb.exists_isChain k
    refine Ends.IsSegmentBetween.hasEndLimit (t := t) (b := fun i => 2 * r i + 6 - t' i)
      ⟨D, fun i p hp => hD i p (hp.trans_eq (one_mul _)), (if_pos one_pos).mpr
        ⟨h1, h2.tendsto_charge⟩⟩ (hK k) (hc'.isGrading (.inl k)) (hi' (.inl k))
      ((congrArg (_ + ·) (if_pos one_pos)).trans_le (hp k)) hd hτ
      (tendsto_atTop_mono' _ ?_ hτ2) (tendsto_atTop_mono' _ ?_ hrτ2)
    · filter_upwards [ht] with i hi using by linarith [hi.1.trans (min_le_left _ _)]
    · filter_upwards [ht] with i hi using by linarith [hi.2.trans (min_le_right _ _)]
  obtain ⟨t, t', b, b', u, v, q, q', p, -, hb, ⟨d', hd', h1⟩, ⟨d'', hd'', h2⟩, -⟩ := key h.tendsto
  obtain ⟨C, hC⟩ := hb.exists_lintegral_le
  refine ⟨⟨⟨C, hC.mono fun i hi => (lintegral_mono_set fun x hx => lt_of_mem_beforeOn
      (h.joinsEnds i).isEndTime_left (hr i) hx).trans hi.1⟩,
    ⟨u, d', hd', b, ⟨⟨hb.left.isField, hb.left.equation_eq_zero, rfl⟩, hb.left.mem_withLimits, h1⟩,
      fun c δ => hb.left.eventually_norm_sub_le hb.left.tendsto c⟩, fun {k τ} hτ hk => ?_⟩,
    ⟨C, hC.mono fun i hi => (lintegral_mono_set fun x hx => lt_of_mem_beforeOn
      (h.joinsEnds i).isEndTime_right (hr i) hx).trans hi.2⟩,
    ⟨v, d'', hd'', b', ⟨⟨hb.right.isField, hb.right.equation_eq_zero, rfl⟩,
      hb.right.mem_withLimits, h2⟩, fun c δ => hb.right.eventually_norm_sub_le hb.right.tendsto c⟩,
    fun {k τ} hτ hk => ?_⟩
  · rcases k with k | k
    · exact neck hτ (hk ⟨k, rfl⟩)
    have hτ2 := hτ.atTop_div_const two_pos
    obtain ⟨t, t', b, b', u, v, q, q', p, ht, hb, -, -, hq, -, -⟩ := key hτ2
    obtain ⟨β, hβ, h1⟩ := hb.left.exists_isSegmentBetween k fun i => 2 * τ i
    refine h1.hasEndLimit (hN k) (hc'.isGrading (.inr k)) (hi' (.inr k)) (hq k) hd hτ
      (tendsto_atTop_mono' _ ?_ hτ2) (tendsto_atTop_mono (fun i => ?_) hτ)
    · filter_upwards [ht] with i hi using by linarith [hi.1]
    · linarith [hβ i]
  · rcases k with k | k
    · exact hasEndLimit_right h.joinsEnds hB hτ (hk ⟨k, rfl⟩)
        (neck (tendsto_atTop_mono (fun i => by linarith) (hk ⟨k, rfl⟩))
          ((tendsto_atTop_add_const_right _ (-6) hτ).congr fun i => by ring))
    have hτ2 := hτ.atTop_div_const two_pos
    obtain ⟨t, t', b, b', u, v, q, q', p, ht, hb, -, -, -, hq, -⟩ := key hτ2
    obtain ⟨β, hβ, h1⟩ := hb.right.exists_isSegmentBetween k fun i => 2 * τ i
    refine h1.hasEndLimit (hN' k) (hc''.isGrading (.inr k)) (hi'' (.inr k)) (hq k) hd hτ
      (tendsto_atTop_mono' _ ?_ hτ2) (tendsto_atTop_mono (fun i => ?_) hτ)
    · filter_upwards [ht] with i hi using by linarith [hi.2]
    · linarith [hβ i]

/-- **Solutions of small dimension on longer and longer necks** have regular limits on both
halves. -/
theorem IsStretching.hasLimitsBefore {l : Filter ι} [l.IsCountablyGenerated]
    (h : IsStretching l X W' W'' W (P'.family Unit) (P''.family Unit)
      (fun i => (P i).family (Unit × Unit)) (fun _ _ => ()) (fun _ _ => ()) fun _ _ _ => ((), ()))
    {S : ∀ i, Set (M i → FormSpace)} (hS : ∀ i, ∀ A ∈ S i, 1 < r i ∧
      ∃ x, ((), A) ∈ (P i).problem.solutions ((W i).ofDimension (P i).problem x d)) :
    (W'.HasLimitsBefore l P' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B | ∃ A ∈ S i, ∃ B', (X i).HasHalves F' F'' A B B'}) ∧
    W''.HasLimitsBefore l P'' (range Sum.inl) (fun i => 2 * r i) fun i =>
      {B' | ∃ A ∈ S i, ∃ B, (X i).HasHalves F' F'' A B B'} := by
  have : ∀ k, Finite (Sum.elim N N' k).CriticalClass :=
    Sum.rec (fun k => (hP'.isMorse (.inr k)).finite) fun k => (hP''.isMorse (.inr k)).finite
  have key {i : ℕ → ι} {A : ∀ n, M (i n) → FormSpace} {B : ℕ → L → FormSpace}
      {B' : ℕ → R → FormSpace} (hi : Tendsto i (hyperfilter ℕ) l) (hA : ∀ n, A n ∈ S (i n))
      (hB : ∀ n, (X (i n)).HasHalves F' F'' (A n) (B n) (B' n)) :
      W'.HasSmallLimits P' (hyperfilter ℕ) (range Sum.inl) ((fun i => 2 * r i) ∘ i) B d ∧
        W''.HasSmallLimits P'' (hyperfilter ℕ) (range Sum.inl) ((fun i => 2 * r i) ∘ i) B' d := by
    obtain ⟨x, hx⟩ := (Ultrafilter.eventually_exists_iff (f := hyperfilter ℕ)).1
      (.of_forall fun n => (hS _ _ (hA n)).2)
    obtain ⟨ψ, hψ, h1, h2⟩ := exists_eventually_eq_self hx
    obtain ⟨h3, h4⟩ := hasSmallLimits hL hR hE hE₁ hE₂ hE' hP' hP'' hd0 hd (h.comp (hi.comp hψ))
      (fun n => (hS _ _ (hA (ψ n))).1) h1 fun n => hB (ψ n)
    have h5 : (fun n => 2 * r (i (ψ n))) =ᶠ[hyperfilter ℕ] fun n => 2 * r (i n) :=
      h2.mono fun n hn => congrArg (fun n => 2 * r (i n)) hn
    exact ⟨h3.congr h5 (h2.mono fun n hn => congrArg B hn),
      h4.congr h5 (h2.mono fun n hn => congrArg B' hn)⟩
  have h0 {i : ι} {A : M i → FormSpace} {x : ∀ k, (Sum.elim N N' k).CriticalClass}
      (hA : ((), A) ∈ (P i).problem.solutions ((W i).ofDimension (P i).problem x d)) (y : M i) :
      (P i).equation A y = 0 :=
    congrFun (Perturbation.isSolution_iff.1 (Perturbation.isSolution_of_problem hA.1)).2 y
  have hb : Tendsto (fun i => 2 * r i) l atTop := h.tendsto.const_mul_atTop two_pos
  refine ⟨hP'.hasLimitsBefore hb ?_ fun i B hi hB => ?_,
    hP''.hasLimitsBefore hb ?_ fun i B hi hB => ?_⟩
  · rintro i B ⟨A, hA, B', hB⟩
    obtain ⟨hr, x, hx⟩ := hS i A hA
    exact ⟨hB.isConnection_left, fun y hy => ((h.isGluedProblem i).left.isHalfTerm.equation_eq
      hx.1.isField.1 hB.isConnection_left (by linarith) (sub_le_self _ zero_le_one)
      (fun y hy => (hB.eventuallyEq_left y hy.le).eq_of_nhds.symm) (lt_of_mem_beforeOn
        (h.joinsEnds i).isEndTime_left hr hy)).symm.trans (h0 hx _)⟩
  · choose A hA B' hB using hB
    exact (key hi hA hB).1
  · rintro i B' ⟨A, hA, B, hB⟩
    obtain ⟨hr, x, hx⟩ := hS i A hA
    exact ⟨hB.isConnection_right, fun y hy => ((h.isGluedProblem i).right.isHalfTerm.equation_eq
      hx.1.isField.1 hB.isConnection_right (by linarith) (sub_le_self _ zero_le_one)
      (fun y hy => (hB.eventuallyEq_right y hy.le).eq_of_nhds.symm) (lt_of_mem_beforeOn
        (h.joinsEnds i).isEndTime_right hr hy)).symm.trans (h0 hx _)⟩
  · choose A hA B' hB using hB
    exact (key hi hA hB).2

end FurtherProofs.InstantonKnot.LongNeck
