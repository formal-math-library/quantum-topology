/-
The places of vertical strands, in relation to an interval.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.VerticalStrands

/-!
# Rows of vertical strands

The strands of a vertical tangle pass to the left of an interval, through it, or to its right.  Two
rows of strands with the same directions in these three parts differ by a rescaling.

## Main definitions

* `Kirby.IsRow L₁ L₂ L₃ s t W`: the places of the strands to the left of `(s, t)`, in it, and to its
  right.
* `Kirby.places d w`: the places of the strands of a word.

## Main results

* `Kirby.exists_isRow`: the strands of a vertical tangle form a row.
* `Kirby.IsRow.exists_isIncrDiffeo`: rows with the same directions differ by a diffeomorphism.
-/

open Set TangleB
open scoped ContDiff

noncomputable section

namespace Kirby

/-! ### Rows of points -/

/-- The points of `L₁`, `L₂` and `L₃` lie in the intervals `(0, s)`, `(s, t)` and `(t, W)`, each
list from left to right. -/
def IsRow (L₁ L₂ L₃ : List (ℝ × Bool)) (s t W : ℝ) : Prop :=
  ((0 : ℝ) :: (L₁.map Prod.fst ++ s :: (L₂.map Prod.fst ++ t :: (L₃.map Prod.fst ++
    [W])))).Pairwise (· < ·)

variable {L₁ L₂ L₃ L₁' L₂' L₃' : List (ℝ × Bool)} {s t W s' t' W' : ℝ}

theorem pairwise_cons_append {L : List (ℝ × Bool)} {R : List ℝ} {p q : ℝ} (hpq : p < q)
    (hL : L.Pairwise fun x y => x.1 < y.1) (hm : ∀ x ∈ L, x.1 ∈ Ioo p q)
    (hR : (q :: R).Pairwise (· < ·)) : (p :: (L.map Prod.fst ++ q :: R)).Pairwise (· < ·) := by
  have hq := (List.pairwise_cons.1 hR).1
  rw [List.pairwise_cons, List.pairwise_append, List.pairwise_map]
  simp only [List.mem_append, List.mem_map, List.mem_cons]
  refine ⟨?_, hL, hR, ?_⟩
  · rintro _ (⟨x, hx, rfl⟩ | rfl | h)
    exacts [(hm x hx).1, hpq, hpq.trans (hq _ h)]
  · rintro _ ⟨x, hx, rfl⟩ _ (rfl | h)
    exacts [(hm x hx).2, (hm x hx).2.trans (hq _ h)]

theorem isRow_of_mem (h₁ : L₁.Pairwise fun p q => p.1 < q.1) (h₂ : L₂.Pairwise fun p q => p.1 < q.1)
    (h₃ : L₃.Pairwise fun p q => p.1 < q.1) (hs : 0 < s) (hst : s < t) (ht : t < W)
    (m₁ : ∀ p ∈ L₁, p.1 ∈ Ioo 0 s) (m₂ : ∀ p ∈ L₂, p.1 ∈ Ioo s t) (m₃ : ∀ p ∈ L₃, p.1 ∈ Ioo t W) :
    IsRow L₁ L₂ L₃ s t W :=
  pairwise_cons_append hs h₁ m₁ (pairwise_cons_append hst h₂ m₂
    (pairwise_cons_append ht h₃ m₃ (List.pairwise_singleton _ _)))

theorem eq_map_of_map_eq {f : ℝ → ℝ} : ∀ {L L' : List (ℝ × Bool)},
    (L'.map Prod.fst).map f = L.map Prod.fst → L'.map Prod.snd = L.map Prod.snd →
      L = L'.map fun p => (f p.1, p.2)
  | [], L', h, _ => by
    rw [show L' = [] by simpa using h, List.map_nil]
  | p :: L, [], h, _ => by simp at h
  | p :: L, p' :: L', h, h' => by
    simp only [List.map_cons, List.cons.injEq] at h h' ⊢
    exact ⟨Prod.ext h.1.symm h'.1.symm, eq_map_of_map_eq h.2 h'.2⟩

/-- Two rows of points with the same directions differ by a diffeomorphism of the line. -/
theorem IsRow.exists_isIncrDiffeo (h : IsRow L₁ L₂ L₃ s t W) (h' : IsRow L₁' L₂' L₃' s' t' W')
    (e₁ : L₁'.map Prod.snd = L₁.map Prod.snd) (e₂ : L₂'.map Prod.snd = L₂.map Prod.snd)
    (e₃ : L₃'.map Prod.snd = L₃.map Prod.snd) :
    ∃ f : ℝ → ℝ, IsIncrDiffeo f ∧ f 0 = 0 ∧ f s' = s ∧ f t' = t ∧ f W' = W ∧
      L₁ ++ L₂ ++ L₃ = (L₁' ++ L₂' ++ L₃').map fun p => (f p.1, p.2) := by
  have l₁ : L₁'.length = L₁.length := by simpa using congrArg List.length e₁
  have l₂ : L₂'.length = L₂.length := by simpa using congrArg List.length e₂
  have l₃ : L₃'.length = L₃.length := by simpa using congrArg List.length e₃
  obtain ⟨f, hf, hf0, hm⟩ := exists_isIncrDiffeo_map_eq _ _ 0 (by simp [l₁, l₂, l₃]) h' h
  simp only [List.map_append, List.map_cons] at hm
  obtain ⟨m₁, hm⟩ := List.append_inj hm (by simp [l₁])
  obtain ⟨hs, hm⟩ := List.cons.inj hm
  obtain ⟨m₂, hm⟩ := List.append_inj hm (by simp [l₂])
  obtain ⟨ht, hm⟩ := List.cons.inj hm
  obtain ⟨m₃, hm⟩ := List.append_inj hm (by simp [l₃])
  refine ⟨f, hf, hf0 0 le_rfl, hs, ht, by simpa using hm, ?_⟩
  rw [List.map_append, List.map_append, ← eq_map_of_map_eq m₁ e₁, ← eq_map_of_map_eq m₂ e₂,
    ← eq_map_of_map_eq m₃ e₃]

/-! ### The strands of a word -/

/-- The places of the strands of the word `w`, to the right of `d`. -/
def places (d : ℝ) (w : List Bool) : List (ℝ × Bool) :=
  List.ofFn fun i : Fin w.length => (d + 1 / 2 + i, w.get i)

theorem map_snd_places (d : ℝ) (w : List Bool) : (places d w).map Prod.snd = w := by
  rw [places, List.map_ofFn]
  exact List.ofFn_get w

theorem pairwise_places (d : ℝ) (w : List Bool) : (places d w).Pairwise fun p q => p.1 < q.1 :=
  List.pairwise_ofFn.2 fun i j h => by simpa using h

theorem mem_places {d : ℝ} {w : List Bool} {p : ℝ × Bool} (hp : p ∈ places d w) :
    d + 1 / 2 ≤ p.1 ∧ p.1 ≤ d + max 1 (w.length : ℝ) - 1 / 2 := by
  obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
  have h0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have h1 : ((i : ℕ) : ℝ) + 1 ≤ w.length := by exact_mod_cast i.2
  have h2 := le_max_right 1 (w.length : ℝ)
  constructor <;> simp only <;> linarith

theorem orientedCarrier_strands_eq (w : List Bool) :
    (strands w).orientedCarrier = strandRays (places 0 w) 1 := by
  ext q
  rw [mem_orientedCarrier_strands]
  constructor
  · rintro ⟨n, hn, h1, h⟩
    exact ⟨_, (List.mem_ofFn' _ _).2 ⟨⟨n, hn⟩, rfl⟩, by simpa using h1, h⟩
  · rintro ⟨p, hp, h1, h⟩
    obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hp
    exact ⟨i, i.2, by simpa using h1, h⟩

theorem strandRays_append (L L' : List (ℝ × Bool)) (h : ℝ) :
    strandRays (L ++ L') h = strandRays L h ∪ strandRays L' h := by
  ext q
  simp only [strandRays, mem_ofPred_eq, mem_union, List.mem_append, or_and_right, exists_or]

theorem image_add_strandRays_places (W d : ℝ) (w : List Bool) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (W, 0, 0), q.2)) '' strandRays (places d w) 1 =
      strandRays (places (W + d) w) 1 := by
  have key (q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)) : q ∈ strandRays (places d w) 1 ↔
      (q.1 + (W, 0, 0), q.2) ∈ strandRays (places (W + d) w) 1 := by
    simp only [strandRays, places, List.mem_ofFn', mem_ofPred_eq, mem_range, exists_exists_eq_and,
      Prod.fst_add, Prod.snd_add, add_zero]
    refine exists_congr fun i => and_congr_left' ⟨fun h => ?_, fun h => ?_⟩ <;> linarith
  ext q
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact (key q).1 hq
  · intro hq
    exact ⟨(q.1 - (W, 0, 0), q.2), (key _).2 (by simpa using hq), by simp⟩

/-- Vertical strands in a rescaled box. -/
theorem image_rescale_strandRays (L : List (ℝ × Bool)) (f : ℝ → ℝ) {h : ℝ} (hh : 0 < h) :
    (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => ((f q.1.1, q.1.2.1, h * q.1.2.2),
        (deriv f q.1.1 * q.2.1, q.2.2.1, deriv (h * ·) q.1.2.2 * q.2.2.2))) '' strandRays L 1 =
      strandRays (L.map fun p => (f p.1, p.2)) h := by
  have hd (z : ℝ) : deriv (h * ·) z = h := by simp
  simp only [hd]
  ext q
  constructor
  · rintro ⟨q, ⟨p, hp, h1, h2, h3, h4, h5, h6⟩, rfl⟩
    refine ⟨_, List.mem_map_of_mem hp, congrArg f h1, h2, ⟨mul_nonneg hh.le h3.1, ?_⟩,
      by simp [h4], h5, ?_⟩
    · simpa using mul_le_mul_of_nonneg_left h3.2 hh.le
    · split_ifs at h6 ⊢
      exacts [mul_neg_of_pos_of_neg hh h6, mul_pos hh h6]
  · rintro ⟨_, hm, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hm
    refine ⟨((p.1, 0, q.1.2.2 / h), (0, 0, q.2.2.2 / h)), ⟨p, hp, rfl, rfl, ⟨div_nonneg h3.1 hh.le,
      (div_le_one hh).2 h3.2⟩, rfl, rfl, ?_⟩, ?_⟩
    · simp only at h6 ⊢
      split_ifs at h6 ⊢
      exacts [div_neg_of_neg_of_pos h6 hh, div_pos h6 hh]
    · simp only at h1
      refine Prod.ext (Prod.ext h1.symm (Prod.ext h2.symm ?_)) (Prod.ext ?_ (Prod.ext h5.symm ?_))
      · exact mul_div_cancel₀ _ hh.ne'
      · simp [h4]
      · exact mul_div_cancel₀ _ hh.ne'

/-- The position of the strands of a vertical tangle to a disk. -/
theorem exists_isRow {a : ℕ} {T : FramedTangleB a 0}
    (hT : ∀ j ∈ T.jets, j.1.2.1 = 0 ∧ j.2.1 = 0 ∧ j.2.2.1 = 0) {x r : ℝ} (hr : 0 < r)
    (hx : r < x ∧ x + r < T.width) (hTx : ∀ p ∈ T.carrier, |p.1 - x| ≠ r) :
    ∃ L₁ L₂ L₃ : List (ℝ × Bool), IsRow L₁ L₂ L₃ (x - r) (x + r) T.width ∧
      (∀ p ∈ L₁ ++ L₂ ++ L₃, p.1 ≠ x - r ∧ p.1 ≠ x + r) ∧
        T.orientedCarrier = strandRays (L₁ ++ L₂ ++ L₃) T.height := by
  obtain ⟨L, hs, hL, hc⟩ := exists_orientedCarrier_eq_strandRays hT
  have hne : ∀ p ∈ L, p.1 ≠ x - r ∧ p.1 ≠ x + r := fun p hp => by
    have h : ((p.1, 0, 0), (0, 0, if p.2 then (-1 : ℝ) else 1)) ∈ T.orientedCarrier := by
      rw [hc]
      refine ⟨p, hp, rfl, rfl, left_mem_Icc.2 T.height_pos.le, rfl, rfl, ?_⟩
      cases p.2 <;> simp
    have h' := hTx _ (T.image_fst_orientedCarrier.subset ⟨_, h, rfl⟩)
    simp only at h'
    constructor <;> rintro e <;> rw [e] at h'
    · exact h' (by simp [abs_of_pos hr])
    · exact h' (by simp [abs_of_pos hr])
  refine ⟨L.filter fun p => p.1 < x - r, L.filter fun p => x - r < p.1 ∧ p.1 < x + r,
    L.filter fun p => x + r < p.1, isRow_of_mem (hs.filter _) (hs.filter _) (hs.filter _)
      (by linarith) (by linarith) hx.2 (fun p hp => ?_) (fun p hp => ?_) fun p hp => ?_,
    fun p hp => hne p ?_, ?_⟩
  · have h := List.mem_filter.1 hp
    exact ⟨(hL p h.1).1, by simpa using h.2⟩
  · have h := List.mem_filter.1 hp
    simpa using h.2
  · have h := List.mem_filter.1 hp
    exact ⟨by simpa using h.2, (hL p h.1).2⟩
  · simp only [List.mem_append, List.mem_filter, ← and_or_left] at hp
    exact hp.1
  · rw [hc]
    ext q
    refine exists_congr fun p => and_congr_left' ?_
    simp only [List.mem_append, List.mem_filter, decide_eq_true_eq, ← and_or_left]
    refine (and_iff_left_of_imp fun hp => ?_).symm
    obtain h | h := (hne p hp).1.lt_or_gt
    · exact Or.inl (Or.inl h)
    · obtain h' | h' := (hne p hp).2.lt_or_gt
      exacts [Or.inl (Or.inr ⟨h, h'⟩), Or.inr h']

end Kirby

end
