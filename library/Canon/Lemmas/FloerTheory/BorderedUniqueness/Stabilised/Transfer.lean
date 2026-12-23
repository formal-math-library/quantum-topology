/-
Codes of diagrams joined by an embedding that carries curves to curves.
-/
import Canon.Lemmas.BorderedFloer.CodeGluing.LoopCode
import Canon.Lemmas.FloerAnalysis.HAT.CodeOrientation
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Code
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Germs
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Stabilised.Transition

/-!
# Codes under embeddings that carry curves to curves

An orientation preserving embedding of one Riemann surface in another carries the circles and
loops of a diagram to those of a second one, whose further circles miss the image and each meet
the other family once.  Then any code of the first diagram lies in any code of the second: at
each crossing the two charts differ by no turn or a half turn, and an arc has only two ends.

## Main definitions

* `FloerTheory.BorderedUniqueness.Stabilised.IsCurveSystem`: circles that keep apart as in a
  bordered diagram.
* `FloerTheory.BorderedUniqueness.Stabilised.IsCurveEmbedding`: such embeddings.

## Main results

* `exists_isCodeEmbedding`: any code of the first diagram lies in any code of the second.
-/

open Set Metric Filter Topology Function HeegaardFloer BorderedFloer
open scoped Manifold

noncomputable section

namespace FloerTheory.BorderedUniqueness.Stabilised

/-- A quarter comes arbitrarily near the centre. -/
theorem exists_mem_sector_ball (j : ZMod 4) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ z ∈ sector j, z ∈ ball (0 : ℂ) ρ := by
  obtain ⟨z₀, hz₀⟩ := Manifold3.sector_nonempty j
  obtain ⟨hn, h1, h2⟩ := (Manifold3.mem_sector_iff j z₀).1 hz₀
  set k := min 1 ρ
  have hk : 0 < k := lt_min one_pos hρ
  have hnorm : ‖(k : ℂ) * z₀‖ < k := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hk.le]
    nlinarith
  refine ⟨(k : ℂ) * z₀, (Manifold3.mem_sector_iff _ _).2
    ⟨hnorm.trans_le (min_le_left _ _), ?_, ?_⟩,
    mem_ball_zero_iff.2 (hnorm.trans_le (min_le_right _ _))⟩
  · rw [Complex.re_ofReal_mul, mul_left_comm]
    exact mul_pos hk h1
  · rw [Complex.im_ofReal_mul, mul_left_comm]
    exact mul_pos hk h2

variable {M M' : Type*} {g g' : ℕ}

section Sets

variable [TopologicalSpace M] (a : Fin g → Circle → M) (b : Fin (g + 1) → Circle → M)
  (l : Fin 2 → Circle → M)

/-- The circles and loops are simple and keep apart as in a bordered diagram. -/
structure IsCurveSystem : Prop where
  /-- The α-circles are simple. -/
  alpha : ∀ i, IsEmbedding (a i)
  /-- So are the β-circles. -/
  beta : ∀ j, IsEmbedding (b j)
  /-- So are the loops. -/
  loop : ∀ s, IsEmbedding (l s)
  /-- The α-circles are disjoint. -/
  alpha_disjoint : Pairwise fun i i' => Disjoint (range (a i)) (range (a i'))
  /-- So are the β-circles. -/
  beta_disjoint : Pairwise fun j j' => Disjoint (range (b j)) (range (b j'))
  /-- The α-circles miss the loops. -/
  alpha_loop : ∀ i s, Disjoint (range (a i)) (range (l s))
  /-- The loops meet only at their common point. -/
  loop_inter : range (l 0) ∩ range (l 1) ⊆ {l 0 1}

variable {a b l}

/-- Two α-curves meet only at the common point of the loops. -/
theorem IsCurveSystem.eq_of_mem (h : IsCurveSystem a b l) {k k' : Fin g ⊕ Fin 2} {y : M}
    (hy : y ∈ range (Sum.elim a l k)) (hy' : y ∈ range (Sum.elim a l k')) (h0 : y ≠ l 0 1) :
    k = k' := by
  by_contra hne
  rcases k with i | s <;> rcases k' with i' | s'
  · exact disjoint_left.1 (h.alpha_disjoint fun e => hne (congrArg Sum.inl e)) hy hy'
  · exact disjoint_left.1 (h.alpha_loop i s') hy hy'
  · exact disjoint_left.1 (h.alpha_loop i' s) hy' hy
  · fin_cases s <;> fin_cases s'
    exacts [hne rfl, h0 (h.loop_inter ⟨hy, hy'⟩), h0 (h.loop_inter ⟨hy', hy⟩), hne rfl]

omit [TopologicalSpace M] in
/-- An α-curve is among the α-curves. -/
theorem mem_alphaCurves {k : Fin g ⊕ Fin 2} {y : M} (hy : y ∈ range (Sum.elim a l k)) :
    y ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s) := by
  rcases k with i | s
  exacts [.inl (mem_iUnion.2 ⟨i, hy⟩), .inr (mem_iUnion.2 ⟨s, hy⟩)]

omit [TopologicalSpace M] in
/-- A point of the α-curves is on one of them. -/
theorem exists_mem_alphaCurves {y : M} (hy : y ∈ (⋃ i, range (a i)) ∪ ⋃ s, range (l s)) :
    ∃ k, y ∈ range (Sum.elim a l k) := by
  rcases hy with hy | hy
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨.inl i, hi⟩
  · obtain ⟨s, hs⟩ := mem_iUnion.1 hy
    exact ⟨.inr s, hs⟩

end Sets

/-- The embedding `f` carries the circles and loops `a`, `b`, `l` to `a'`, `b'`, `l'`, renumbering
by `τ` and `υ`; the further circles miss its values and each meets the other family once. -/
structure IsCurveEmbedding [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace ℂ M]
    [ChartedSpace ℂ M'] (f : OpenPartialHomeomorph M M') (a : Fin g → Circle → M)
    (b : Fin (g + 1) → Circle → M) (l : Fin 2 → Circle → M) (a' : Fin g' → Circle → M')
    (b' : Fin (g' + 1) → Circle → M') (l' : Fin 2 → Circle → M') (τ : Fin g → Fin g')
    (υ : Fin (g + 1) → Fin (g' + 1)) : Prop where
  /-- The embedding is defined on the curves. -/
  subset_source : ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ (⋃ j, range (b j)) ⊆ f.source
  /-- It preserves orientation. -/
  positive : ∀ y : M', FloerAnalysis.Cells.IsPositive (f.trans (chartAt ℂ y))
  /-- The α-circles correspond. -/
  alpha_image : ∀ i, f '' range (a i) = range (a' (τ i))
  /-- The β-circles correspond. -/
  beta_image : ∀ j, f '' range (b j) = range (b' (υ j))
  /-- The loops correspond with their parameters. -/
  loop_eq : ∀ s u, f (l s u) = l' s u
  /-- α-circles keep apart. -/
  low_injective : Injective τ
  /-- So do β-circles. -/
  up_injective : Injective υ
  /-- A further α-circle misses the values. -/
  further_alpha : ∀ i, i ∉ range τ → Disjoint (range (a' i)) f.target
  /-- So does a further β-circle. -/
  further_beta : ∀ j, j ∉ range υ → Disjoint (range (b' j)) f.target
  /-- A further α-circle meets the β-circles once. -/
  alpha_meet : ∀ i, i ∉ range τ → ∃! y, y ∈ range (a' i) ∩ ⋃ j, range (b' j)
  /-- A further β-circle meets the α-curves once. -/
  beta_meet : ∀ j, j ∉ range υ →
    ∃! y, y ∈ range (b' j) ∩ ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s))

namespace IsCurveEmbedding

variable [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace ℂ M] [ChartedSpace ℂ M']
  {f : OpenPartialHomeomorph M M'} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {a' : Fin g' → Circle → M'} {b' : Fin (g' + 1) → Circle → M'}
  {l' : Fin 2 → Circle → M'} {τ : Fin g → Fin g'} {υ : Fin (g + 1) → Fin (g' + 1)}
  (hf : IsCurveEmbedding f a b l a' b' l' τ υ) {x : M} (hx : x ∈ f.source)

include hf

theorem image_loop (s : Fin 2) : f '' range (l s) = range (l' s) := by
  rw [← range_comp]
  exact congrArg range (funext fun u => hf.loop_eq s u)

theorem image_curve (k : Fin g ⊕ Fin 2) :
    f '' range (Sum.elim a l k) = range (Sum.elim a' l' (Sum.map τ id k)) := by
  rcases k with i | s
  exacts [hf.alpha_image i, hf.image_loop s]

include hx

/-- A point goes to a loop exactly if it is on it. -/
theorem mem_loop_iff (s : Fin 2) : f x ∈ range (l' s) ↔ x ∈ range (l s) := by
  rw [← hf.image_loop s]
  exact f.injOn.mem_image_iff
    (fun y hy => hf.subset_source (.inl (mem_alphaCurves (k := .inr s) hy))) hx

/-- A point goes to the α-curves exactly if it is on them. -/
theorem mem_alpha_iff :
    f x ∈ ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s)) ↔
      x ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) := by
  have hsub : ∀ k, range (Sum.elim a l k) ⊆ f.source := fun k y hy =>
    hf.subset_source (.inl (mem_alphaCurves hy))
  constructor
  · intro hy
    obtain ⟨k, hk⟩ := exists_mem_alphaCurves hy
    obtain ⟨k, rfl⟩ : k ∈ range (Sum.map τ (id : Fin 2 → Fin 2)) := by
      rcases k with i | s
      · by_cases hi : i ∈ range τ
        · obtain ⟨i, rfl⟩ := hi
          exact ⟨.inl i, rfl⟩
        · exact absurd (f.map_source hx) (disjoint_left.1 (hf.further_alpha i hi) hk)
      · exact ⟨.inr s, rfl⟩
    rw [← hf.image_curve] at hk
    exact mem_alphaCurves ((f.injOn.mem_image_iff (hsub k) hx).1 hk)
  · intro hy
    obtain ⟨k, hk⟩ := exists_mem_alphaCurves hy
    exact mem_alphaCurves (k := Sum.map τ id k)
      (by rw [← hf.image_curve]; exact mem_image_of_mem f hk)

/-- A point goes to the β-circles exactly if it is on them. -/
theorem mem_beta_iff : f x ∈ (⋃ j, range (b' j)) ↔ x ∈ (⋃ j, range (b j)) := by
  have hsub : ∀ j, range (b j) ⊆ f.source := fun j y hy =>
    hf.subset_source (.inr (mem_iUnion.2 ⟨j, hy⟩))
  constructor
  · intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    by_cases hjr : j ∈ range υ
    · obtain ⟨j, rfl⟩ := hjr
      rw [← hf.beta_image] at hj
      exact mem_iUnion.2 ⟨j, (f.injOn.mem_image_iff (hsub j) hx).1 hj⟩
    · exact absurd (f.map_source hx) (disjoint_left.1 (hf.further_beta j hjr) hj)
  · intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact mem_iUnion.2 ⟨υ j, hf.beta_image j ▸ mem_image_of_mem f hj⟩

end IsCurveEmbedding

/-! ### Reading a code in charts of the surface -/

section Code

variable [TopologicalSpace M] {m : ℕ} {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M}
  {l : Fin 2 → Circle → M} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph (univ : Set M) ℂ} {w : M}
  (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w)
include h

theorem flatChart_target_eq (p : Fin m) : (flatChart (c p)).target = ball 0 1 :=
  (flatChart_target _).trans (h.2.2.1 p).1

theorem flatChart_symm_zero (p : Fin m) : (flatChart (c p)).symm 0 = pt p :=
  (h.2.2.1 p).2.1

/-- A crossing is on the curves. -/
theorem pt_mem (p : Fin m) :
    pt p ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ (⋃ j, range (b j)) := by
  rcases (h.1.2.2.2 (pt p)).1 ⟨p, rfl⟩ with e | e
  · exact .inl (.inr (mem_iUnion.2 ⟨0, 1, e.symm⟩))
  · exact .inl e.1

/-- Other crossings are not the extra point and are on both families. -/
theorem pt_mem_inter {p : Fin m} (hp : p ≠ p₀) :
    pt p ≠ l 0 1 ∧ pt p ∈ ((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∩ (⋃ j, range (b j)) := by
  have hne : pt p ≠ l 0 1 := fun e => hp (h.1.1 (e.trans h.1.2.1.symm))
  exact ⟨hne, ((h.1.2.2.2 (pt p)).1 ⟨p, rfl⟩).resolve_left hne⟩

/-- An arc runs from one of its ends to the other. -/
theorem exists_arc (d : Fin m × ZMod 4) :
    ∃ η : ℝ → M, ContinuousOn η (Icc 0 1) ∧
      MapsTo η (Ioo 0 1) ((((⋃ i, range (a i)) ∪ ⋃ s, range (l s)) ∪ (⋃ j, range (b j))) \
        range pt) ∧
      StartsAlong (flatChart (c d.1)) d.2 η ∧
      StartsAlong (flatChart (c (edge d).1)) (edge d).2 (fun t => η (1 - t)) := by
  obtain ⟨-, -, H, hH, hH0, hH1, hmid, ⟨ε, hε, hs⟩, ⟨ε', hε', hs'⟩, -⟩ := h.2.2.2.2.2.1 d
  have hc : ContinuousOn (fun t => H t 0) (Icc 0 1) :=
    hH.comp (continuousOn_id.prodMk continuousOn_const)
      fun t ht => ⟨ht, left_mem_Icc.2 zero_le_one⟩
  have hc' : ContinuousOn (fun t => H (1 - t) 0) (Icc 0 1) :=
    hc.comp (continuousOn_const.sub continuousOn_id) fun t ht =>
      ⟨sub_nonneg.2 ht.2, sub_le_self _ ht.1⟩
  have hlim : ∀ {η : ℝ → M}, ContinuousOn η (Icc 0 1) → Tendsto η (𝓝[>] 0) (𝓝 (η 0)) :=
    fun {η} hη => by
      rw [← nhdsWithin_Ioo_eq_nhdsGT (zero_lt_one' ℝ)]
      exact ((hη 0 (left_mem_Icc.2 zero_le_one)).mono Ioo_subset_Icc_self).tendsto
  refine ⟨fun t => H t 0, hc, fun t ht => hmid t ht, ⟨?_, ?_⟩, ?_, ?_⟩
  · rw [flatChart_symm_zero h, ← hH0]
    exact hlim hc
  · filter_upwards [Ioo_mem_nhdsGT hε] with t ht using hs t ht
  · have := hlim hc'
    rw [sub_zero, hH1] at this
    rwa [flatChart_symm_zero h]
  · filter_upwards [Ioo_mem_nhdsGT hε'] with t ht
    exact hs' (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩

/-- Backwards the loop `s` leaves along the end `s`. -/
theorem loop_startsAlong {s : Fin 2} (hs : IsEmbedding (l s)) (hs1 : l s 1 = l 0 1) :
    StartsAlong (flatChart (c p₀)) (s.val : ZMod 4)
      (fun t => l s (Circle.exp (2 * Real.pi * -t))) := by
  obtain ⟨ε, hε, hll⟩ := h.2.2.2.1
  refine ⟨?_, ?_⟩
  · rw [flatChart_symm_zero h, h.1.2.1, ← hs1]
    have hc : Continuous fun t : ℝ => l s (Circle.exp (2 * Real.pi * -t)) :=
      hs.continuous.comp (Circle.exp.continuous.comp (by fun_prop))
    have := hc.tendsto 0
    simp only [neg_zero, mul_zero, Circle.exp_zero] at this
    exact this.mono_left nhdsWithin_le_nhds
  · filter_upwards [Ioo_mem_nhdsGT hε] with t ht
    obtain ⟨⟨r, hr, hr'⟩, r', hr₂, hr''⟩ := hll t ht
    fin_cases s
    · exact ⟨r, hr, by simpa [flatChart_symm_apply] using hr'⟩
    · exact ⟨r', hr₂,
        by simpa [flatChart_symm_apply, show (1 : ZMod 4).val = 1 from rfl] using hr''⟩

end Code

/-! ### The crossings and the signs -/

variable [TopologicalSpace M] [TopologicalSpace M'] [ChartedSpace ℂ M] [ChartedSpace ℂ M']
  {f : OpenPartialHomeomorph M M'} {τ : Fin g → Fin g'} {υ : Fin (g + 1) → Fin (g' + 1)}
  {m m' : ℕ}
  {a : Fin g → Circle → M} {b : Fin (g + 1) → Circle → M} {l : Fin 2 → Circle → M}
  {a' : Fin g' → Circle → M'} {b' : Fin (g' + 1) → Circle → M'} {l' : Fin 2 → Circle → M'}
  {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {up : Fin m → Fin (g + 1)} {P : Finset (Fin m × ZMod 4)}
  {pt : Fin m → M} {c : Fin m → OpenPartialHomeomorph (univ : Set M) ℂ} {w : M}
  {p₀' : Fin m'} {edge' : Fin m' × ZMod 4 → Fin m' × ZMod 4}
  {low' : Fin m' → Fin g' ⊕ Fin 2} {up' : Fin m' → Fin (g' + 1)}
  {P' : Finset (Fin m' × ZMod 4)}
  {pt' : Fin m' → M'} {c' : Fin m' → OpenPartialHomeomorph (univ : Set M') ℂ} {w' : M'}
  (hf : IsCurveEmbedding f a b l a' b' l' τ υ)
  (h : IsBorderedCodeAt univ a b l p₀ edge low up P pt c w)
  (h' : IsBorderedCodeAt univ a' b' l' p₀' edge' low' up' P' pt' c' w')

include hf h h'

/-- A crossing of the second diagram among the values is the image of one of the first. -/
theorem exists_pt_eq {q : Fin m'} (hq : pt' q ∈ f.target) : ∃ p, f (pt p) = pt' q := by
  have hx := f.map_target hq
  have he : f (f.symm (pt' q)) = pt' q := f.right_inv hq
  by_cases hq0 : q = p₀'
  · exact ⟨p₀, by rw [hq0, h'.1.2.1, h.1.2.1, hf.loop_eq]⟩
  obtain ⟨-, hA, hB⟩ := pt_mem_inter h' hq0
  rw [← he] at hA hB
  obtain ⟨p, hp⟩ := (h.1.2.2.2 (f.symm (pt' q))).2
    (.inr ⟨(hf.mem_alpha_iff hx).1 hA, (hf.mem_beta_iff hx).1 hB⟩)
  exact ⟨p, by rw [hp, he]⟩

/-- Each crossing goes to one, the extra point to the extra point and no other. -/
theorem exists_index (p : Fin m) : ∃ q, pt' q = f (pt p) ∧ (q = p₀' ↔ p = p₀) := by
  have hx : pt p ∈ f.source := hf.subset_source (pt_mem h p)
  by_cases hp : p = p₀
  · exact ⟨p₀', by rw [h'.1.2.1, hp, h.1.2.1, hf.loop_eq], iff_of_true rfl hp⟩
  obtain ⟨hne, hA, hB⟩ := pt_mem_inter h hp
  obtain ⟨q, hq⟩ := (h'.1.2.2.2 (f (pt p))).2
    (.inr ⟨(hf.mem_alpha_iff hx).2 hA, (hf.mem_beta_iff hx).2 hB⟩)
  refine ⟨q, hq, iff_of_false (fun e => hne ?_) hp⟩
  have h0 : l 0 1 ∈ f.source :=
    hf.subset_source (.inl (mem_alphaCurves (k := .inr 0) ⟨1, rfl⟩))
  exact f.injOn hx h0 (by rw [← hq, e, h'.1.2.1, hf.loop_eq])

/-- The embedding is read near such crossings by a map that keeps the axes. -/
theorem exists_keepsAxes_at {p : Fin m} {q : Fin m'} (hq : pt' q = f (pt p))
    (hiff : q = p₀' ↔ p = p₀) :
    ∃ ρ, IsTransitionRadius f (flatChart (c p)) (flatChart (c' q)) ρ ∧
      KeepsAxes (transitionMap f (flatChart (c p)) (flatChart (c' q))) ρ := by
  have hax : ∀ z ∈ ball (0 : ℂ) 1,
      ((flatChart (c p)).symm z ∈
        (if p = p₀ then range (l 0) else ((⋃ i, range (a i)) ∪ ⋃ s, range (l s))) ↔ z.im = 0) ∧
      ((flatChart (c p)).symm z ∈
        (if p = p₀ then range (l 1) else (⋃ j, range (b j))) ↔ z.re = 0) :=
    fun z hz => ⟨((h.2.2.1 p).2.2 z hz).1, ((h.2.2.1 p).2.2 z hz).2.1⟩
  have hax' : ∀ z ∈ ball (0 : ℂ) 1,
      ((flatChart (c' q)).symm z ∈
        (if q = p₀' then range (l' 0) else ((⋃ i, range (a' i)) ∪ ⋃ s, range (l' s))) ↔
          z.im = 0) ∧
      ((flatChart (c' q)).symm z ∈
        (if q = p₀' then range (l' 1) else (⋃ j, range (b' j))) ↔ z.re = 0) :=
    fun z hz => ⟨((h'.2.2.1 q).2.2 z hz).1, ((h'.2.2.1 q).2.2 z hz).2.1⟩
  refine exists_keepsAxes (flatChart_target_eq h p) (flatChart_target_eq h' q) ?_ ?_ ?_ ?_ hax
    hax'
  · rw [flatChart_symm_zero h]
    exact hf.subset_source (pt_mem h p)
  · rw [flatChart_symm_zero h, flatChart_symm_zero h', hq]
  all_goals
    intro x hx
    by_cases hp : p = p₀
  · rw [if_pos hp, if_pos (hiff.2 hp)]
    exact hf.mem_loop_iff hx 0
  · rw [if_neg hp, if_neg (fun e => hp (hiff.1 e))]
    exact hf.mem_alpha_iff hx
  · rw [if_pos hp, if_pos (hiff.2 hp)]
    exact hf.mem_loop_iff hx 1
  · rw [if_neg hp, if_neg (fun e => hp (hiff.1 e))]
    exact hf.mem_beta_iff hx

variable (hsys : IsCurveSystem a b l) (hl : l 1 1 = l 0 1)
include hsys hl

/-- At the extra point both signs are one. -/
theorem signs_extra {ρ : ℝ} (hρ : 0 < ρ) {e₁ e₂ : ℤ} (h₁ : e₁ = 1 ∨ e₁ = -1)
    (h₂ : e₂ = 1 ∨ e₂ = -1)
    (hre : ∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 →
      0 < (e₁ : ℝ) * (z.re * (transitionMap f (flatChart (c p₀)) (flatChart (c' p₀')) z).re))
    (him : ∀ z ∈ ball (0 : ℂ) ρ, z.im ≠ 0 →
      0 < (e₂ : ℝ) * (z.im * (transitionMap f (flatChart (c p₀)) (flatChart (c' p₀')) z).im)) :
    e₁ = 1 ∧ e₂ = 1 := by
  obtain ⟨ε, hε, hll⟩ := h'.2.2.2.1
  refine signs_eq_one (flatChart_target_eq h p₀) (flatChart_target_eq h' p₀') hρ h₁ h₂ hre him
    (η := fun s t => l s (Circle.exp (2 * Real.pi * -t)))
    (fun s => loop_startsAlong h (hsys.loop s) (by fin_cases s; exacts [rfl, hl])) fun s => ?_
  filter_upwards [Ioo_mem_nhdsGT hε] with t ht
  obtain ⟨⟨r₀, hr₀, he₀⟩, r₁, hr₁, he₁⟩ := hll t ht
  rw [hf.loop_eq]
  fin_cases s
  · exact ⟨r₀, hr₀, by simpa [flatChart_symm_apply] using he₀⟩
  · exact ⟨r₁, hr₁,
      by simpa [flatChart_symm_apply, show (1 : ZMod 4).val = 1 from rfl] using he₁⟩

/-- **One sign at each crossing**, the sign one at the extra point. -/
theorem exists_sign [RiemannSurface M] [RiemannSurface M'] (p : Fin m) :
    ∃ (q : Fin m') (ρ : ℝ) (e : ℤ), pt' q = f (pt p) ∧ (q = p₀' ↔ p = p₀) ∧
      (e = 1 ∨ e = -1) ∧ (p = p₀ → e = 1) ∧
      IsTransitionRadius f (flatChart (c p)) (flatChart (c' q)) ρ ∧
      KeepsAxes (transitionMap f (flatChart (c p)) (flatChart (c' q))) ρ ∧
      (∀ z ∈ ball (0 : ℂ) ρ, z.re ≠ 0 →
        0 < (e : ℝ) * (z.re * (transitionMap f (flatChart (c p)) (flatChart (c' q)) z).re)) ∧
      ∀ z ∈ ball (0 : ℂ) ρ, z.im ≠ 0 →
        0 < (e : ℝ) * (z.im * (transitionMap f (flatChart (c p)) (flatChart (c' q)) z).im) := by
  choose ι hι hι0 using exists_index hf h h'
  choose ρ hrad hk using fun p => exists_keepsAxes_at hf h h' (hι p) (hι0 p)
  choose e₁ e₂ h₁ h₂ hre him using fun p => (hk p).exists_signs
  -- the signs of the two codes against positive charts
  set χ : Fin m → OpenPartialHomeomorph M' ℂ := fun p => chartAt ℂ (pt' (ι p))
  set χ' : Fin m' → OpenPartialHomeomorph M' ℂ := fun q => chartAt ℂ (pt' q)
  set σ : Fin m' → ℝ := fun q =>
    Complex.localSign (fun z => χ' q ((flatChart (c' q)).symm z)) 0
  have hσ : ∀ q q', σ q = σ q' :=
    FloerAnalysis.CodeOrientation.localSign_eq_of_areCoherentlyOriented h'.2.2.2.2.1 (χ := χ')
      (fun q => FloerAnalysis.CodeOrientation.isPositive_chartAt _)
      fun q => by rw [(h'.2.2.1 q).2.1]; exact mem_chart_source ℂ _
  have hprod : ∀ p, Complex.localSign (fun z => f.trans (χ p) ((flatChart (c p)).symm z)) 0 =
      σ (ι p) * ((e₁ p : ℝ) * e₂ p) := fun p => by
    have hmem : (flatChart (c' (ι p))).symm 0 ∈ (χ' (ι p)).source := by
      rw [flatChart_symm_zero h']; exact mem_chart_source ℂ _
    rw [← FloerAnalysis.CodeOrientation.localSign_eq_mul (hk p).pos (hk p).continuousOn
      (hk p).injOn (hk p).map_zero (h₁ p) (h₂ p) (hre p) (him p)]
    exact (hrad p).localSign_eq (hk p).pos (hk p).continuousOn (hk p).injOn
      (flatChart_target_eq h' _) (hk p).map_zero hmem
  have hcoh : ∀ p p', Complex.localSign (fun z => f.trans (χ p) ((flatChart (c p)).symm z)) 0 =
      Complex.localSign (fun z => f.trans (χ p') ((flatChart (c p')).symm z)) 0 :=
    FloerAnalysis.CodeOrientation.localSign_eq_of_areCoherentlyOriented h.2.2.2.2.1
      (χ := fun p => f.trans (χ p)) (fun p => hf.positive _) fun p => by
      rw [(h.2.2.1 p).2.1]
      exact ⟨hf.subset_source (pt_mem h p), by
        show f (pt p) ∈ (χ p).source
        rw [← hι p]; exact mem_chart_source ℂ _⟩
  have h0 : e₁ p₀ = 1 ∧ e₂ p₀ = 1 := by
    have hq : ι p₀ = p₀' := (hι0 p₀).2 rfl
    have hre' := hre p₀
    have him' := him p₀
    rw [hq] at hre' him'
    exact signs_extra hf h h' hsys hl (hk p₀).pos (h₁ p₀) (h₂ p₀) hre' him'
  have hee : e₁ p = e₂ p := by
    have := hcoh p p₀
    rw [hprod, hprod, hσ (ι p) (ι p₀), h0.1, h0.2, Int.cast_one, mul_one, mul_one] at this
    have hne : σ (ι p₀) ≠ 0 := by
      simp only [σ, Complex.localSign]
      split_ifs <;> norm_num
    have h1 : (e₁ p : ℝ) * e₂ p = 1 := mul_left_cancel₀ hne (this.trans (mul_one _).symm)
    rcases h₁ p with e | e <;> rcases h₂ p with e' | e' <;> simp_all <;> norm_num at h1
  exact ⟨ι p, ρ p, e₁ p, hι p, hι0 p, h₁ p, fun hp => hp ▸ h0.1, hrad p, hk p, hre p,
    fun z hz hz0 => hee ▸ him p z hz hz0⟩

end FloerTheory.BorderedUniqueness.Stabilised

end
