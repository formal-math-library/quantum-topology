/-
Compact sets in a strip, ordered from left to right, lie in columns.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PartitionOfUnity

/-!
# Columns of a strip

Compact sets in the plane are ordered from left to right when, at every height, all points of one
lie to the left of all points of the next. Then they are separated by graphs of continuous
functions of the height, and these graphs can have any suitable values at the top and at the bottom
of a strip.

## Main results

* `Jordan.exists_separating_graph`: two sets are separated by a graph.
* `Jordan.exists_columns`: finitely many sets lie in columns between graphs.
-/

open Set Topology Filter

namespace Jordan

/-- Two compact sets of real numbers, one below the other, are separated by a number. -/
theorem exists_between_of_isCompact {L U : Set ℝ} (hL : IsCompact L) (hU : IsCompact U)
    (h : ∀ x ∈ L, ∀ y ∈ U, x < y) : ∃ c, (∀ x ∈ L, x < c) ∧ ∀ y ∈ U, c < y := by
  rcases L.eq_empty_or_nonempty with rfl | hL0
  · obtain ⟨m, hm⟩ := hU.bddBelow
    exact ⟨m - 1, by simp, fun y hy => by linarith [hm hy]⟩
  rcases U.eq_empty_or_nonempty with rfl | hU0
  · obtain ⟨M, hM⟩ := hL.bddAbove
    exact ⟨M + 1, fun x hx => by linarith [hM hx], by simp⟩
  obtain ⟨M, hM, hM'⟩ := hL.exists_isGreatest hL0
  obtain ⟨m, hm, hm'⟩ := hU.exists_isLeast hU0
  have := h M hM m hm
  exact ⟨(M + m) / 2, fun x hx => by linarith [hM' hx], fun y hy => by linarith [hm' hy]⟩

/-- **Separation by a graph.** Two compact sets in the plane, the first to the left of the second at
every height, are separated by the graph of a continuous function of the height, with two given
values. -/
theorem exists_separating_graph {A B : Set ℂ} (hA : IsCompact A) (hB : IsCompact B)
    (h : ∀ z ∈ A, ∀ z' ∈ B, z.im = z'.im → z.re < z'.re) {a b u v : ℝ} (hab : a ≠ b)
    (hu : ∀ z, z.im = a → (z ∈ A → z.re < u) ∧ (z ∈ B → u < z.re))
    (hv : ∀ z, z.im = b → (z ∈ A → z.re < v) ∧ (z ∈ B → v < z.re)) :
    ∃ w : ℝ → ℝ, Continuous w ∧ w a = u ∧ w b = v ∧ (∀ z ∈ A, z.re < w z.im) ∧
      ∀ z ∈ B, w z.im < z.re := by
  have hopen : ∀ {C : Set ℂ} (_ : IsCompact C) (P : Set ℂ) (_ : IsClosed P) (y : ℝ),
      (∀ z ∈ C, z.im = y → z ∉ P) → ∀ᶠ y' in 𝓝 y, ∀ z ∈ C, z.im = y' → z ∉ P := by
    intro C hC P hP y hy
    have h1 : IsClosed (Complex.im '' (C ∩ P)) :=
      ((hC.inter_right hP).image Complex.continuous_im).isClosed
    filter_upwards [h1.isOpen_compl.mem_nhds (x := y) fun ⟨z, hz, hzy⟩ => hy z hz.1 hzy hz.2]
      with y' hy' z hz hzy hzP
    exact hy' ⟨z, ⟨hz, hzP⟩, hzy⟩
  let t : ℝ → Set ℝ := fun y => {c | (∀ z ∈ A, z.im = y → z.re < c) ∧
    (∀ z ∈ B, z.im = y → c < z.re) ∧ (y = a → c = u) ∧ (y = b → c = v)}
  have hconv : ∀ y, Convex ℝ (t y) := fun y => by
    refine OrdConnected.convex ⟨fun c h₁ c' h₂ x hx => ⟨fun z hz hzy =>
      (h₁.1 z hz hzy).trans_le hx.1, fun z hz hzy => hx.2.trans_lt (h₂.2.1 z hz hzy),
      fun hy => ?_, fun hy => ?_⟩⟩
    · exact le_antisymm (h₂.2.2.1 hy ▸ hx.2) (h₁.2.2.1 hy ▸ hx.1)
    · exact le_antisymm (h₂.2.2.2 hy ▸ hx.2) (h₁.2.2.2 hy ▸ hx.1)
  have hloc : ∀ y, ∃ c, ∀ᶠ y' in 𝓝 y, c ∈ t y' := by
    intro y
    have key : ∀ c, (∀ z ∈ A, z.im = y → z.re < c) → (∀ z ∈ B, z.im = y → c < z.re) →
        (∀ᶠ y' in 𝓝 y, (y' = a → c = u) ∧ (y' = b → c = v)) → ∀ᶠ y' in 𝓝 y, c ∈ t y' := by
      intro c h1 h2 h3
      filter_upwards [h3, hopen hA {z | c ≤ z.re} (isClosed_le continuous_const
        Complex.continuous_re) y fun z hz hzy => not_le.2 (h1 z hz hzy),
        hopen hB {z | z.re ≤ c} (isClosed_le Complex.continuous_re continuous_const) y
          fun z hz hzy => not_le.2 (h2 z hz hzy)] with y' h4 h5 h6
      exact ⟨fun z hz hzy => not_le.1 (h5 z hz hzy), fun z hz hzy => not_le.1 (h6 z hz hzy), h4⟩
    by_cases hya : y = a
    · subst hya
      refine ⟨u, key u (fun z hz hzy => (hu z hzy).1 hz) (fun z hz hzy => (hu z hzy).2 hz) ?_⟩
      filter_upwards [isOpen_ne.mem_nhds hab] with y' hy'
      exact ⟨fun _ => rfl, fun h => absurd h hy'⟩
    by_cases hyb : y = b
    · subst hyb
      refine ⟨v, key v (fun z hz hzy => (hv z hzy).1 hz) (fun z hz hzy => (hv z hzy).2 hz) ?_⟩
      filter_upwards [isOpen_ne.mem_nhds hya] with y' hy'
      exact ⟨fun h => absurd h hy', fun _ => rfl⟩
    have hcl : IsClosed {z : ℂ | z.im = y} := isClosed_eq Complex.continuous_im continuous_const
    obtain ⟨c, hc, hc'⟩ := exists_between_of_isCompact
      ((hA.inter_right hcl).image Complex.continuous_re)
      ((hB.inter_right hcl).image Complex.continuous_re) (by
        rintro - ⟨z, ⟨hz, hzy⟩, rfl⟩ - ⟨z', ⟨hz', hzy'⟩, rfl⟩
        exact h z hz z' hz' (Eq.trans hzy hzy'.symm))
    refine ⟨c, key c (fun z hz hzy => hc _ ⟨z, ⟨hz, hzy⟩, rfl⟩)
      (fun z hz hzy => hc' _ ⟨z, ⟨hz, hzy⟩, rfl⟩) ?_⟩
    filter_upwards [isOpen_ne.mem_nhds hya, isOpen_ne.mem_nhds hyb] with y' h1 h2
    exact ⟨fun h => absurd h h1, fun h => absurd h h2⟩
  obtain ⟨g, hg⟩ := exists_continuous_forall_mem_convex_of_local_const hconv hloc
  exact ⟨g, g.continuous, (hg a).2.2.1 rfl, (hg b).2.2.2 rfl, fun z hz => (hg z.im).1 z hz rfl,
    fun z hz => (hg z.im).2.1 z hz rfl⟩

/-- **Columns.** Finitely many compact sets in a strip that are ordered from left to right at every
height lie in columns between the graphs of continuous functions of the height, which have given
values at the top and at the bottom. -/
theorem exists_columns {K : ℕ} {O : ℕ → Set ℂ} (hO : ∀ k < K, IsCompact (O k))
    (hord : ∀ k l, k < l → l < K → ∀ z ∈ O k, ∀ z' ∈ O l, z.im = z'.im → z.re < z'.re)
    {h : ℝ} (hh : 0 < h) {u v : ℕ → ℝ} (hu : StrictMono u) (hv : StrictMono v)
    (hOu : ∀ k < K, ∀ z ∈ O k, z.im = 0 → z.re ∈ Ioo (u k) (u (k + 1)))
    (hOv : ∀ k < K, ∀ z ∈ O k, z.im = -h → z.re ∈ Ioo (v k) (v (k + 1))) :
    ∃ w : ℕ → ℝ → ℝ, (∀ k, Continuous (w k)) ∧ (∀ k, w k 0 = u k ∧ w k (-h) = v k) ∧
      (∀ k, ∀ y ∈ Icc (-h) 0, w k y < w (k + 1) y) ∧
      ∀ k < K, ∀ z ∈ O k, w k z.im < z.re ∧ z.re < w (k + 1) z.im := by
  let P : ℕ → (ℝ → ℝ) → Prop := fun k w => Continuous w ∧ (w 0 = u k ∧ w (-h) = v k) ∧
    (∀ i < K, i < k → ∀ z ∈ O i, z.re < w z.im) ∧ ∀ i < K, k ≤ i → ∀ z ∈ O i, w z.im < z.re
  have key : ∀ (k : ℕ) (C : Set ℂ), IsCompact C →
      (∀ i < K, k ≤ i → ∀ z ∈ C, ∀ z' ∈ O i, z.im = z'.im → z.re < z'.re) →
      (∀ z ∈ C, (z.im = 0 → z.re < u k) ∧ (z.im = -h → z.re < v k)) →
      ∃ w, P k w ∧ ∀ z ∈ C, z.re < w z.im := by
    intro k C hC hCO hCu
    have hfin : ∀ p : ℕ → Prop, {i | i < K ∧ p i}.Finite := fun p =>
      (finite_lt_nat K).subset fun i hi => hi.1
    have hlt : ∀ z ∈ C ∪ ⋃ i ∈ {i | i < K ∧ i < k}, O i, ∀ z' ∈ ⋃ i ∈ {i | i < K ∧ k ≤ i}, O i,
        z.im = z'.im → z.re < z'.re := by
      intro z hz z' hz' hzz'
      obtain ⟨j, ⟨hj, hkj⟩, hz'⟩ := mem_iUnion₂.1 hz'
      rcases hz with hz | hz
      · exact hCO j hj hkj z hz z' hz' hzz'
      · obtain ⟨i, ⟨hi, hik⟩, hz⟩ := mem_iUnion₂.1 hz
        exact hord i j (hik.trans_le hkj) hj z hz z' hz' hzz'
    have hend : ∀ {y : ℝ} {u : ℕ → ℝ}, StrictMono u → (∀ z ∈ C, z.im = y → z.re < u k) →
        (∀ i < K, ∀ z ∈ O i, z.im = y → z.re ∈ Ioo (u i) (u (i + 1))) → ∀ z : ℂ, z.im = y →
        (z ∈ C ∪ ⋃ i ∈ {i | i < K ∧ i < k}, O i → z.re < u k) ∧
          (z ∈ ⋃ i ∈ {i | i < K ∧ k ≤ i}, O i → u k < z.re) := by
      refine fun hu hC hO z hzy => ⟨?_, fun hz => ?_⟩
      · rintro (hz | hz)
        · exact hC z hz hzy
        · obtain ⟨i, ⟨hi, hik⟩, hz⟩ := mem_iUnion₂.1 hz
          exact (hO i hi z hz hzy).2.trans_le (hu.monotone hik)
      · obtain ⟨i, ⟨hi, hik⟩, hz⟩ := mem_iUnion₂.1 hz
        exact (hu.monotone hik).trans_lt (hO i hi z hz hzy).1
    obtain ⟨w, hw, hwu, hwv, hA, hB⟩ := exists_separating_graph
      (hC.union ((hfin _).isCompact_biUnion fun i hi => hO i hi.1))
      ((hfin _).isCompact_biUnion fun i hi => hO i hi.1) hlt (by linarith : (0 : ℝ) ≠ -h)
      (hend hu (fun z hz => (hCu z hz).1) hOu) (hend hv (fun z hz => (hCu z hz).2) hOv)
    exact ⟨w, ⟨hw, ⟨hwu, hwv⟩, fun i hi hik z hz => hA z (Or.inr (mem_biUnion ⟨hi, hik⟩ hz)),
      fun i hi hik z hz => hB z (mem_biUnion ⟨hi, hik⟩ hz)⟩, fun z hz => hA z (Or.inl hz)⟩
  have hstep : ∀ (k : ℕ) (w : {w // P k w}), ∃ w' : {w' // P (k + 1) w'},
      ∀ y ∈ Icc (-h) 0, w.1 y < w'.1 y := by
    rintro k ⟨w, hw, ⟨hw0, hwh⟩, -, hw'⟩
    have hwg : Continuous fun y : ℝ => (⟨w y, y⟩ : ℂ) :=
      Complex.equivRealProdCLM.symm.continuous.comp (hw.prodMk continuous_id)
    have h1 : ∀ z ∈ (fun y : ℝ => (⟨w y, y⟩ : ℂ)) '' Icc (-h) 0,
        (z.im = 0 → z.re < u (k + 1)) ∧ (z.im = -h → z.re < v (k + 1)) := by
      rintro - ⟨y, -, rfl⟩
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact hw0.trans_lt (hu k.lt_succ_self)
      · rintro rfl
        exact hwh.trans_lt (hv k.lt_succ_self)
    obtain ⟨w', h2, h3⟩ := key (k + 1) _ (isCompact_Icc.image hwg) (by
      rintro i hi hik - ⟨y, -, rfl⟩ z' hz' rfl
      exact hw' i hi (by lia) z' hz') h1
    exact ⟨⟨w', h2⟩, fun y hy => h3 _ ⟨y, hy, rfl⟩⟩
  obtain ⟨w₀, h₀, -⟩ := key 0 ∅ isCompact_empty (by simp) (by simp)
  choose F hF using hstep
  let w : ∀ k, {w // P k w} := fun k => Nat.rec ⟨w₀, h₀⟩ F k
  refine ⟨fun k => (w k).1, fun k => (w k).2.1, fun k => (w k).2.2.1, fun k y hy => hF k (w k) y hy,
    fun k hk z hz => ⟨(w k).2.2.2.2 k hk le_rfl z hz, (w (k + 1)).2.2.2.1 k hk k.lt_succ_self z hz⟩⟩

end Jordan
