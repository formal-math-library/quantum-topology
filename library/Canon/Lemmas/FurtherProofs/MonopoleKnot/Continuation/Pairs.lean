/-
Pairs of monopoles on the halves of a long neck.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Count.Parts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.RegularFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.FiniteClasses
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.LateEnds
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.PairSystem
import Canon.Lemmas.FurtherProofs.MonopoleKnot.LongNeck.TwistedPairs

/-!
# Pairs of monopoles on the halves of a long neck

If the gauge transformations of the slice of a neck extend over one half, then monopoles on the two
halves are matched after gauge transformations if their limits in the middle have the same class. So
the matched pairs of dimension zero are counted by products.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.IsShift.isAsymptotic_iff`: limits do not change if
  the ends begin at other times.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.ExtendsGauge.exists_isMatched`: matched pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Ends.ExtendsGauge.exists_isPairSystem`: the sum over
  these pairs.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

section Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {κ : Type*}
  {N : κ → SliceDatum} {ε : κ → ℝ} {W W' : S.Ends N ε} {v : M → PairSpace}
  {x : ∀ k, MonopoleFloer.Field (N k).Slice}

/-- **Limits at the ends** do not change if the ends begin at other times. -/
theorem SpincBundle.Ends.IsShift.isAsymptotic_iff [Finite κ] (h : W.IsShift W') :
    SpincBundle.IsAsymptotic W'.toEnd v x ↔ SpincBundle.IsAsymptotic W.toEnd v x :=
  ⟨h.symm.isAsymptotic, h.isAsymptotic⟩

end Shift

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {L : Type*} [TopologicalSpace L] [ChartedSpace H L] [IsManifold I ∞ L] [MeasurableSpace L]
  [BorelSpace L] [BoundarylessManifold I L] [T2Space L] [SigmaCompactSpace L]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {R : Type*} [TopologicalSpace R] [ChartedSpace H' R]
  [IsManifold I' ∞ R] [MeasurableSpace R] [BorelSpace R] [BoundarylessManifold I' R] [T2Space R]
  [SigmaCompactSpace R] {T' : MetricFrame I L 4} {T'' : MetricFrame I' R 4} {S' : SpincBundle T'}
  {S'' : SpincBundle T''} {D : SliceDatum} {κ κ' : Type*} [Finite κ] [Finite κ']
  {N₁ : κ → SliceDatum} {N₂ : κ' → SliceDatum} {δ δ' : ℝ} {ε₁ : κ → ℝ} {ε₂ : κ' → ℝ}
  {W' : S'.Ends (Sum.elim (fun _ : Unit => D) N₁) (Sum.elim (fun _ => δ) ε₁)}
  {W'' : S''.Ends (Sum.elim (fun _ : Unit => D) N₂) (Sum.elim (fun _ => δ') ε₂)}
  {Λ Λ' Φ Φ' : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup Λ']
  [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ] [NormedSpace ℝ Φ] [NormedAddCommGroup Φ']
  [NormedSpace ℝ Φ'] {P : S'.Family Λ} {C : Λ → (L → PairSpace) → Φ} {Q : S''.Family Λ'}
  {C' : Λ' → (R → PairSpace) → Φ'} {c : ∀ k, (N₁ k).CriticalClass} {c' : ∀ k, (N₂ k).CriticalClass}

omit [SigmaCompactSpace L] [SigmaCompactSpace R] in
/-- **Monopoles with the same limit** in the middle are matched after gauge transformations. -/
theorem SpincBundle.Ends.ExtendsGauge.exists_isMatched (hW : W''.ExtendsGauge)
    (hP : P.HasRegularSlices W' C) (hQ : Q.HasRegularSlices W'' C') {z : Λ × (L → PairSpace)}
    {z' : Λ' × (R → PairSpace)} {s : Unit → D.CriticalClass} (hz : (P.problem C).IsSolution z)
    (hz' : (Q.problem C').IsSolution z') (h : z.2 ∈ withLimits W'.toEnd (Sum.rec s c))
    (h' : z'.2 ∈ withLimits W''.toEnd (Sum.rec s c')) :
    ∃ a b, IsGaugeEquivalent T' z.2 a ∧ IsGaugeEquivalent T'' z'.2 b ∧
      IsMatched W' W'' (P.problem C) (Q.problem C') c c' (z.1, a) (z'.1, b) := by
  obtain ⟨v, hv, a, b, x, y, w, ha, hb, hx, hy, hw, h3, h4⟩ := exists_isMatchedBy hP hQ hz hz' h h'
  obtain ⟨g, t₀, hg, hg1, hgl, hgr⟩ := hW (fun k y => (v k y)⁻¹) fun k => inv_mem_gaugeGroup (hv k)
  have hs := W''.isShift_late (le_max_right t₀ 0)
  have h1 : IsMatchedBy W' (W''.late (le_max_right t₀ 0)) v c c' z.2 z'.2 :=
    ⟨a, b, x, y, w, ha, hb, hx, hy, hw, h3, hs.isAsymptotic_iff.2 h4⟩
  have h2 := h1.twist hv (v' := fun _ _ => 1)
    (fun _ => ⟨contMDiff_const, fun _ => norm_one⟩) (g := fun _ => 1) contMDiff_const
    (fun _ => norm_one) (p := fun _ _ => 1) (fun _ _ _ _ => rfl) hg hg1
    (p' := Sum.rec (fun k y => (v k y)⁻¹) fun k y => g (W''.map (.inr k) (ε₂ k * t₀, y))) ?_
    fun k y => (one_mul _).trans (mul_inv_cancel₀ (norm_pos_iff.1 ((hv k).2 y ▸ one_pos))).symm
  · obtain ⟨a, b, x, y, w, ha, hb, hx, hy, hw, h3, h4⟩ := h2
    have h5 := SpincBundle.exists_norm_le_of_isAsymptotic W'.isEndSystem h3.1 (Sum.rec
      (fun k => (hx k).smooth) fun k => (hy k).isMonopole.smooth) h3.2
    have h4 := hs.isAsymptotic_iff.1 h4
    have h6 := SpincBundle.exists_norm_le_of_isAsymptotic W''.isEndSystem h4.1 (Sum.rec
      (fun k => (congrArg (IsSmoothField (Y := D.Slice)) (gaugeField_one (x k))).mpr
        (hx k).smooth) fun k => (hw k).isMonopole.smooth) h4.2
    refine ⟨a, b, ha, hb, (((P.isGaugeInvariant_problem hP.isCondition).isInvariant (K := univ)
      fun _ _ _ _ => trivial).mem_solutions ⟨hz, trivial⟩ ⟨h3.1, h5⟩ ha).1,
        (((Q.isGaugeInvariant_problem hQ.isCondition).isInvariant (K := univ)
          fun _ _ _ _ => trivial).mem_solutions ⟨hz', trivial⟩ ⟨h4.1, h6⟩ hb).1,
            x, y, w, hx, hy, hw, h3, ?_⟩
    refine (congrArg (SpincBundle.IsAsymptotic W''.toEnd b) (funext ?_)).mp h4
    exact Sum.rec (fun k => gaugeField_one (x k)) fun _ => rfl
  · let η : Unit ⊕ κ' → ℝ := Sum.elim (fun _ => δ') ε₂
    have h5 (k) (t : ℝ) : η k * (η k * t + max t₀ 0) = t + η k * max t₀ 0 := by
      rw [mul_add, ← mul_assoc, W''.sign_mul_self, one_mul]
    have h6 {t : ℝ} (ht : 1 ≤ t) : t₀ ≤ t + max t₀ 0 :=
      (le_max_left t₀ 0).trans (le_add_of_nonneg_left (zero_le_one.trans ht))
    rintro (k | k) t y ht
    · exact (congrArg (fun t => g (W''.map (.inl k) (t, y))) (h5 (.inl k) t).symm).trans
        (hgl k _ y (h6 ht))
    · exact (congrArg (fun t => g (W''.map (.inr k) (t, y))) (h5 (.inr k) t).symm).trans
        (hgr k _ y (h6 ht))

variable {U : Set Λ} {U' : Set Λ'}

/-- **The pairs of monopoles** of dimension zero. The sum of their signs is the sum over the classes
in the middle of the products of the numbers, also with weights `f` that depend on these classes. -/
theorem SpincBundle.Ends.ExtendsGauge.exists_isPairSystem [CompleteSpace Λ] [CompleteSpace Λ']
    [CompleteSpace Φ] [CompleteSpace Φ'] (hW : W''.ExtendsGauge) (hP : P.IsRegularOver W' C U 0)
    (hQ : Q.IsRegularOver W'' C' U' 0) {σ : (Unit → D.CriticalClass) → Λ × (L → PairSpace) → ℤ}
    {σ' : (Unit → D.CriticalClass) → Λ' × (R → PairSpace) → ℤ}
    (hσ : ∀ s, (P.problem C).IsCounted
      {z | z.2 ∈ withLimits W'.toEnd (Sum.rec s c) ∧ z.1 ∈ U} (σ s))
    (hσ' : ∀ s, (Q.problem C').IsCounted
      {z | z.2 ∈ withLimits W''.toEnd (Sum.rec s c') ∧ z.1 ∈ U'} (σ' s)) :
    ∃ (n : ℕ) (z : Fin n → (Λ × (L → PairSpace)) × (Λ' × (R → PairSpace)))
      (s : Fin n → Unit → D.CriticalClass),
      IsPairSystem W' W'' (P.problem C) (Q.problem C') U U' c c' z ∧
      (∀ j, (z j).1.2 ∈ withLimits W'.toEnd (Sum.rec (s j) c) ∧
        (z j).2.2 ∈ withLimits W''.toEnd (Sum.rec (s j) c')) ∧
      ∀ f : (Unit → D.CriticalClass) → ℤ, ∑ j, f (s j) * (σ (s j) (z j).1 * σ' (s j) (z j).2) =
        ∑ᶠ s, f s * ((P.problem C).count
          {z | z.2 ∈ withLimits W'.toEnd (Sum.rec s c) ∧ z.1 ∈ U} (σ s) * (Q.problem C').count
            {z | z.2 ∈ withLimits W''.toEnd (Sum.rec s c') ∧ z.1 ∈ U'} (σ' s)) := by
  have hf : Finite D.CriticalClass := (hP.hasRegularEnds.isRegular (.inl ())).finite_criticalClass
  have hg := equivalence_isGaugeEquivalent T'
  have hg' := equivalence_isGaugeEquivalent T''
  choose A hA hA' using fun s => (hσ s).exists_finset
  choose B hB hB' using fun s => (hσ' s).exists_finset
  choose a b ha hb hab using fun p : Σ s, A s × B s => hW.exists_isMatched
    hP.hasRegularEnds.toHasRegularSlices hQ.hasRegularEnds.toHasRegularSlices
      (hA p.1 _ p.2.1.2).1.1 (hB p.1 _ p.2.2.2).1.1 (hA p.1 _ p.2.1.2).1.2.1
        (hB p.1 _ p.2.2.2).1.2.1
  have h1 (p) : a p ∈ withLimits W'.toEnd (Sum.rec p.1 c) :=
    IsGaugeEquivalent.mem_withLimits (ha p) (hA p.1 _ p.2.1.2).1.2.1
  have h2 (p) : b p ∈ withLimits W''.toEnd (Sum.rec p.1 c') :=
    IsGaugeEquivalent.mem_withLimits (hb p) (hB p.1 _ p.2.2.2).1.2.1
  have h3 : IsPairSystem W' W'' (P.problem C) (Q.problem C') U U' c c'
      fun p : Σ s, A s × B s => ((p.2.1.1.1, a p), (p.2.2.1.1, b p)) := by
    refine ⟨fun p => ?_, fun w hw => ?_⟩
    · obtain ⟨⟨h3, -, h4⟩, h5⟩ := hA p.1 _ p.2.1.2
      obtain ⟨⟨h6, -, h7⟩, h8⟩ := hB p.1 _ p.2.2.2
      exact ⟨hab p, (P.isGaugeInvariant_problem hP.hasRegularEnds.isCondition).hasDimension
        h3.isField (hab p).left.isField (ha p) h5.hasDimension,
          (Q.isGaugeInvariant_problem hQ.hasRegularEnds.isCondition).hasDimension h6.isField
            (hab p).right.isField (hb p) h8.hasDimension, h4, h7⟩
    · obtain ⟨x, y, z, hx, hy, hz, h3, h4⟩ := hw.exists_limits
      choose s hs using fun k => (hx k).exists_isRepresentedBy
      have h5 : w.1.2 ∈ withLimits W'.toEnd (Sum.rec s c) :=
        h3.mem_withLimits W'.isEndSystem (Sum.rec hs hy)
      have h6 : w.2.2 ∈ withLimits W''.toEnd (Sum.rec s c') :=
        h4.mem_withLimits W''.isEndSystem (Sum.rec hs hz)
      obtain ⟨r, ⟨hr, hr1, hr2⟩, hr3⟩ := hA' s w.1 ⟨hw.left, h5, hw.mem_left⟩
        ((hP.isRegularTo _).isRegular ⟨hw.left, h5, subset_closure hw.mem_left⟩ hw.hasDimension_left
          le_rfl)
      obtain ⟨q, ⟨hq, hq1, hq2⟩, hq3⟩ := hB' s w.2 ⟨hw.right, h6, hw.mem_right⟩
        ((hQ.isRegularTo _).isRegular ⟨hw.right, h6, subset_closure hw.mem_right⟩
          hw.hasDimension_right le_rfl)
      refine ⟨⟨s, ⟨r, hr⟩, ⟨q, hq⟩⟩, ⟨⟨hr1, hg.trans (hg.symm (ha _)) hr2⟩, hq1,
        hg'.trans (hg'.symm (hb _)) hq2⟩, ?_⟩
      rintro ⟨s', ⟨r', hr'⟩, ⟨q', hq'⟩⟩ ⟨⟨h7, h8⟩, h9, h10⟩
      have h11 := hg.trans (ha ⟨s', ⟨r', hr'⟩, ⟨q', hq'⟩⟩) h8
      have h12 := hg'.trans (hb ⟨s', ⟨r', hr'⟩, ⟨q', hq'⟩⟩) h10
      have h13 := hP.hasRegularEnds.eq_of_mem_withLimits hw.left h5
        (IsGaugeEquivalent.mem_withLimits h11 (hA s' r' hr').1.2.1)
      obtain rfl : s = s' := funext fun k => congrFun h13 (.inl k)
      obtain rfl := hr3 r' ⟨hr', h7, h11⟩
      obtain rfl := hq3 q' ⟨hq', h9, h12⟩
      rfl
  have h4 (p) : σ p.1 (p.2.1.1.1, a p) = σ p.1 p.2.1.1 :=
    ((hσ p.1).eq_of_isGaugeEquivalent _ (hA p.1 _ p.2.1.2).1 _ ⟨(hab p).left, h1 p,
      (hA p.1 _ p.2.1.2).1.2.2⟩ rfl (ha p) (hA p.1 _ p.2.1.2).2).2.symm
  have h5 (p) : σ' p.1 (p.2.2.1.1, b p) = σ' p.1 p.2.2.1 :=
    ((hσ' p.1).eq_of_isGaugeEquivalent _ (hB p.1 _ p.2.2.2).1 _ ⟨(hab p).right, h2 p,
      (hB p.1 _ p.2.2.2).1.2.2⟩ rfl (hb p) (hB p.1 _ p.2.2.2).2).2.symm
  have := Fintype.ofFinite (Unit → D.CriticalClass)
  let e := Fintype.equivFin (Σ s, A s × B s)
  refine ⟨_, _, fun j => (e.symm j).1, ⟨fun j => h3.isZeroPair (e.symm j), fun w hw =>
    e.existsUnique_congr_left.1 (h3.existsUnique w hw)⟩, fun j => ⟨h1 _, h2 _⟩, fun f => ?_⟩
  refine (e.symm.sum_comp fun p => f p.1 * (σ p.1 (p.2.1.1.1, a p) *
    σ' p.1 (p.2.2.1.1, b p))).trans ((Fintype.sum_congr _ _ fun p => congrArg (f p.1 * ·)
      (congrArg₂ (· * ·) (h4 p) (h5 p))).trans ?_)
  rw [finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun s => ?_
  dsimp only
  rw [(P.problem C).count_eq_sum (hσ s).eq_of_isGaugeEquivalent (hA s) (hA' s),
    (Q.problem C').count_eq_sum (hσ' s).eq_of_isGaugeEquivalent (hB s) (hB' s),
    ← Finset.sum_coe_sort (A s), ← Finset.sum_coe_sort (B s), Finset.sum_mul_sum, ← Finset.mul_sum,
    Fintype.sum_prod_type]

end FurtherProofs.MonopoleKnot
