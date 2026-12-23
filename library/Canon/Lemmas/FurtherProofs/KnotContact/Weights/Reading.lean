/-
Readings are put together.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Word
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Readings are put together

Along the boundary of a disc a word is read from the left to the right.  Here readings on intervals
about some points of the line are put into a reading of the whole line: between these intervals the
coordinates are near those of a given lift, and a triple of coordinates is turned back to this lift.

## Main definitions and results

* `KnotContact.nearTurns`: the whole turns between near triples.
* `KnotContact.IsSpread`: disjoint intervals about points in an interval.
* `KnotContact.exists_isReading`: a reading from readings on disjoint intervals.
-/

open Set Filter Topology

noncomputable section

namespace KnotContact

/-- The whole turns that carry `v` near to `w`, if there are such turns. -/
def nearTurns (v w : Fin 3 → ℝ) : Fin 3 → ℤ :=
  fun j => round ((w j - v j) / (2 * Real.pi))

theorem nearTurns_eq {v w : Fin 3 → ℝ} {n : Fin 3 → ℤ} (h : dist (v + turns n) w ≤ 3) :
    nearTurns v w = n := by
  funext j
  have h1 := abs_le.1 ((dist_pi_le_iff (by norm_num)).1 h j)
  have h2 := Real.pi_gt_three
  simp only [Pi.add_apply, turns] at h1
  refine round_eq_iff.2 ⟨?_, ?_⟩
  · rw [le_div_iff₀ Real.two_pi_pos]
    linarith [h1.2]
  · rw [div_lt_iff₀ Real.two_pi_pos]
    linarith [h1.1]

theorem nearTurns_add_turns (v w : Fin 3 → ℝ) (n : Fin 3 → ℤ) :
    nearTurns (v + turns n) w = nearTurns v w - n := by
  funext j
  have h : (w j - (v + turns n) j) / (2 * Real.pi) = (w j - v j) / (2 * Real.pi) - n j := by
    simp only [Pi.add_apply, turns]
    field_simp
    ring
  simp only [nearTurns, h, round_sub_intCast, Pi.sub_apply]

theorem turns_zero : turns 0 = 0 := by
  funext j
  simp [turns]

theorem nearTurns_eq_zero {v w : Fin 3 → ℝ} (h : dist v w ≤ 3) : nearTurns v w = 0 :=
  nearTurns_eq (by rwa [turns_zero, add_zero])

theorem nearTurns_eq_nearTurns {v v' w w' : Fin 3 → ℝ} {n : Fin 3 → ℤ}
    (h : dist v w ≤ 1) (hv : dist v' (v + turns n) ≤ 1) (hw : dist w' w ≤ 1) :
    nearTurns v' w' = nearTurns (v + turns n) w := by
  have h1 : dist (v' + turns (-n)) v = dist v' (v + turns n) := by
    rw [← dist_add_right v' _ (turns (-n))]
    congr 1
    funext j
    simp [turns]
  rw [nearTurns_add_turns, nearTurns_eq_zero (v := v) (w := w) (by linarith), zero_sub]
  refine nearTurns_eq ((dist_triangle4 _ v w _).trans ?_)
  rw [dist_comm w w']
  linarith

/-- Letters between the terms of a product, gathered from the left or from the right. -/
theorem prod_ofFn_mul {W : Type*} [Monoid W] {k : ℕ} (f : Fin (k + 1) → W) (ω : Fin k → W) :
    f 0 * (List.ofFn fun i => ω i * f i.succ).prod =
      (List.ofFn fun i => f i.castSucc * ω i).prod * f (Fin.last k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := ih (fun i => f i.succ) fun i => ω i.succ
    simp only [List.ofFn_succ, List.prod_cons, Fin.castSucc_zero, mul_assoc] at h ⊢
    rw [h]
    rfl

/-- A property holds near a point of a set if it does so in each part of a finite closed cover. -/
theorem eventually_nhdsWithin_of_cover {k : ℕ} {X : Type*} [TopologicalSpace X] {I U : Set X}
    {E : Fin k → Set X} (hU : IsClosed U) (hE : ∀ i, IsClosed (E i)) (hI : I ⊆ U ∪ ⋃ i, E i) {t : X}
    {P : X → Prop} (h : t ∈ U → ∀ᶠ q in 𝓝[U] t, P q)
    (h' : ∀ i, t ∈ E i → ∀ᶠ q in 𝓝[E i] t, P q) : ∀ᶠ q in 𝓝[I] t, P q := by
  have key : ∀ V : Set X, IsClosed V → (t ∈ V → ∀ᶠ q in 𝓝[V] t, P q) → ∀ᶠ q in 𝓝[V] t, P q := by
    intro V hV hP
    by_cases ht : t ∈ V
    · exact hP ht
    · rw [notMem_closure_iff_nhdsWithin_eq_bot.1 (by rwa [hV.closure_eq])]
      exact eventually_bot
  refine Eventually.filter_mono (nhdsWithin_mono t hI) ?_
  rw [nhdsWithin_union, nhdsWithin_iUnion, eventually_sup, eventually_iSup]
  exact ⟨key U hU h, fun i => key _ (hE i) (h' i)⟩

variable {W : Type*} [Monoid W] {κ : Multiplicative (Fin 3 → ℤ) →* W} {ι : Type*}
  {C C' : ℝ → (Fin 3 → ℝ) → Prop} {y : ι → ℝ} {left right : ι → Fin 3 → ℝ} {letter : ι → W}

namespace IsReading

variable {a b : ℝ} {F : ℝ → (Fin 3 → ℝ) → W}

theorem eq_mul (h : IsReading κ C y left right letter a b F) {t : ℝ} (ht : t ∈ Icc a b)
    (hy : ∀ j, t ≠ y j) {v : Fin 3 → ℝ} {n : Fin 3 → ℤ} (hv : C t v) (hv' : C t (v + turns n)) :
    F t (v + turns n) = F t v * κ (Multiplicative.ofAdd (-n)) := by
  rw [← h.turn t ht hy v n hv hv', mul_assoc, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero,
    map_one, mul_one]

theorem congr (h : IsReading κ C y left right letter a b F) (hC : ∀ t ∈ Icc a b, C' t = C t)
    (hy : ∀ j, y j ∈ Icc a b → y j ∈ Ioo a b) : IsReading κ C' y left right letter a b F where
  exists_mem t ht := by rw [hC t ht]; exact h.exists_mem t ht
  turn t ht := by rw [hC t ht]; exact h.turn t ht
  arc t ht ht' v hv := by
    rw [hC t ht] at hv
    filter_upwards [h.arc t ht ht' v hv, self_mem_nhdsWithin] with q hq hq'
    rwa [hC q hq']
  puncture j hj := by
    have h1 : ∀ᶠ q in 𝓝 (y j), C' q = C q :=
      mem_of_superset (isOpen_Ioo.mem_nhds (hy j hj)) fun q hq => hC q (Ioo_subset_Icc_self hq)
    obtain ⟨w, h2, h3⟩ := h.puncture j hj
    refine ⟨w, ?_, ?_⟩
    · filter_upwards [h2, nhdsWithin_le_nhds h1] with q hq hq'
      rwa [hq']
    · filter_upwards [h3, nhdsWithin_le_nhds h1] with q hq hq'
      rwa [hq']

end IsReading

/-- Intervals of half widths `s i` about the points `x i`, in their order between `a` and `b`. -/
structure IsSpread {k : ℕ} (x s : Fin k → ℝ) (a b : ℝ) : Prop where
  /-- The half widths are positive. -/
  pos : ∀ i, 0 < s i
  /-- The intervals are disjoint. -/
  lt : ∀ i j, i < j → x i + s i < x j - s j
  /-- They are to the right of `a`. -/
  left_lt : ∀ i, a < x i - s i
  /-- They are to the left of `b`. -/
  lt_right : ∀ i, x i + s i < b
  /-- The points `a` and `b` are in their order. -/
  le : a ≤ b

namespace IsSpread

variable {k : ℕ} {x s : Fin k → ℝ} {a b : ℝ}

theorem eq_of_le (h : IsSpread x s a b) {t : ℝ} {i j : Fin k} (hi : |t - x i| ≤ s i)
    (hj : |t - x j| ≤ s j) : i = j := by
  rw [abs_le] at hi hj
  rcases lt_trichotomy i j with hij | hij | hij
  · linarith [h.lt i j hij]
  · exact hij
  · linarith [h.lt j i hij]

theorem card_left (h : IsSpread x s a b) (i : Fin k) :
    (Finset.univ.filter fun j => x j < x i - s i).card = i := by
  rw [← Fin.card_Iio i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact iff_of_false (by linarith [h.lt i j hij, h.pos i, h.pos j]) hij.not_gt
  · exact iff_of_false (by linarith [h.pos i]) (lt_irrefl i)
  · exact iff_of_true (by linarith [h.lt j i hij, h.pos i, h.pos j]) hij

theorem card_right (h : IsSpread x s a b) (i : Fin k) :
    (Finset.univ.filter fun j => x j < x i + s i).card = i + 1 := by
  rw [← Fin.card_Iic i]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iic]
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact iff_of_false (by linarith [h.lt i j hij, h.pos i, h.pos j]) hij.not_ge
  · exact iff_of_true (by linarith [h.pos i]) le_rfl
  · exact iff_of_true (by linarith [h.lt j i hij, h.pos i, h.pos j]) hij.le

end IsSpread

variable {k : ℕ} {x s : Fin k → ℝ} {a b : ℝ}

/-- **Readings are put together.** The words `w i` are read on disjoint intervals, which are reached
with the classes `A i` and left with the class zero; between them the class `T t v` of a triple
does not change along the line. -/
theorem exists_isReading (h : IsSpread x s a b)
    (hC : ∀ t v v', C t v → C t v' → ∃ n, v' = v + turns n)
    (hy : ∀ j, y j ∈ Icc a b → ∃ i, |y j - x i| < s i) {T : ℝ → (Fin 3 → ℝ) → Fin 3 → ℤ}
    (hT : ∀ t v n, T t (v + turns n) = T t v - n)
    (hmem : ∀ t ∈ Icc a b, (∀ i, s i ≤ |t - x i|) → ∃ v, C t v)
    (harc : ∀ t ∈ Icc a b, (∀ i, s i ≤ |t - x i|) → ∀ v, C t v →
      ∀ᶠ q in 𝓝[{q ∈ Icc a b | ∀ i, s i ≤ |q - x i|}] t,
        ∃ v', C q v' ∧ dist v' v ≤ 1 ∧ T q v' = T t v)
    {A : Fin (k + 1) → Fin 3 → ℤ} {w : Fin k → W} {F : Fin k → ℝ → (Fin 3 → ℝ) → W}
    (hF : ∀ i, IsReading κ C y left right letter (x i - s i) (x i + s i) (F i))
    (hl : ∀ i, ∃ v, C (x i - s i) v ∧ T (x i - s i) v = A i.castSucc ∧ F i (x i - s i) v = 1)
    (hr : ∀ i, ∃ v, C (x i + s i) v ∧ T (x i + s i) v = 0 ∧ F i (x i + s i) v = w i) :
    ∃ F', IsReading κ C y left right letter a b F' ∧
      (∀ v, F' a v = κ (Multiplicative.ofAdd (T a v))) ∧
      ∀ v, F' b v = (List.ofFn fun i => κ (Multiplicative.ofAdd (A i.castSucc)) * w i).prod *
        κ (Multiplicative.ofAdd (T b v)) := by
  classical
  set P : ℕ → W := fun n =>
    ((List.ofFn fun i => κ (Multiplicative.ofAdd (A i.castSucc)) * w i).take n).prod with hP
  obtain ⟨N, hN⟩ : ∃ N : ℝ → ℕ, ∀ t, N t = (Finset.univ.filter fun j => x j < t).card :=
    ⟨_, fun t => rfl⟩
  have hP' : ∀ i : Fin k, P (i + 1) = P i * (κ (Multiplicative.ofAdd (A i.castSucc)) * w i) :=
    fun i => by
      simp only [hP]
      rw [List.prod_take_succ _ _ (by simp)]
      simp
  obtain ⟨F', h1, h2⟩ : ∃ F' : ℝ → (Fin 3 → ℝ) → W,
      (∀ i t v, |t - x i| ≤ s i →
        F' t v = P i * κ (Multiplicative.ofAdd (A i.castSucc)) * F i t v) ∧
      ∀ t v, (∀ i, s i < |t - x i|) → F' t v = P (N t) * κ (Multiplicative.ofAdd (T t v)) := by
    refine ⟨fun t v => if h : ∃ i, |t - x i| ≤ s i then
      P h.choose * κ (Multiplicative.ofAdd (A h.choose.castSucc)) * F h.choose t v else
      P (N t) * κ (Multiplicative.ofAdd (T t v)), fun i t v hi => ?_, fun t v ht => ?_⟩
    · have h3 : ∃ i, |t - x i| ≤ s i := ⟨i, hi⟩
      refine (dif_pos h3).trans ?_
      rw [h.eq_of_le h3.choose_spec hi]
    · exact dif_neg (by simpa using ht)
  have hq : ∀ t ∈ Icc a b, ∀ i, |t - x i| = s i → ∀ j, t ≠ y j := by
    rintro t ht i hi j rfl
    obtain ⟨i', hi'⟩ := hy j ht
    rw [h.eq_of_le hi.le hi'.le] at hi
    exact hi'.ne hi
  have h3 : ∀ t ∈ Icc a b, (∀ i, s i ≤ |t - x i|) → ∀ v, C t v →
      F' t v = P (N t) * κ (Multiplicative.ofAdd (T t v)) := by
    intro t ht hi v hv
    by_cases h4 : ∀ i, s i < |t - x i|
    · exact h2 t v h4
    push Not at h4
    obtain ⟨i, h4⟩ := h4
    have h5 := le_antisymm h4 (hi i)
    have h6 := hq t ht i h5
    have h0 := h.pos i
    rw [h1 i t v h4]
    rcases (abs_eq (h.pos i).le).1 h5 with h7 | h7
    · obtain rfl : t = x i + s i := by linarith
      obtain ⟨v₀, hv₀, h8, h9⟩ := hr i
      obtain ⟨n, rfl⟩ := hC _ _ _ hv₀ hv
      rw [(hF i).eq_mul ⟨by linarith, le_rfl⟩ h6 hv₀ hv, h9, hT, h8, zero_sub, hN, h.card_right,
        hP']
      simp only [mul_assoc]
    · obtain rfl : t = x i - s i := by linarith
      obtain ⟨v₀, hv₀, h8, h9⟩ := hl i
      obtain ⟨n, rfl⟩ := hC _ _ _ hv₀ hv
      rw [(hF i).eq_mul ⟨le_rfl, by linarith⟩ h6 hv₀ hv, h9, hT, h8, one_mul, hN, h.card_left,
        sub_eq_add_neg (A i.castSucc), ofAdd_add, map_mul, mul_assoc]
  refine ⟨F', ⟨fun t ht hty => ?_, fun t ht hty v n hv hv' => ?_, fun t ht hty v hv => ?_,
    fun j hj => ?_⟩, fun v => ?_, fun v => ?_⟩
  · by_cases hi : ∀ i, s i ≤ |t - x i|
    · exact hmem t ht hi
    push Not at hi
    obtain ⟨i, hi⟩ := hi
    have h4 := abs_le.1 hi.le
    exact (hF i).exists_mem t ⟨by linarith, by linarith⟩ hty
  · by_cases hi : ∀ i, s i ≤ |t - x i|
    · rw [h3 t ht hi v hv, h3 t ht hi _ hv', hT, mul_assoc, ← map_mul, ← ofAdd_add, sub_add_cancel]
    push Not at hi
    obtain ⟨i, hi⟩ := hi
    have h4 := abs_le.1 hi.le
    rw [h1 i t v hi.le, h1 i t _ hi.le, mul_assoc,
      (hF i).turn t ⟨by linarith, by linarith⟩ hty v n hv hv']
  · have hU : IsClosed {q ∈ Icc a b | ∀ i, s i ≤ |q - x i|} := by
      simp only [ofPred_and, ofPred_forall]
      exact isClosed_Icc.inter (isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop))
    refine eventually_nhdsWithin_of_cover hU (E := fun i => Icc (x i - s i) (x i + s i))
      (fun i => isClosed_Icc) (fun q hq => ?_) (fun ht' => ?_) fun i hi => ?_
    · by_cases hi : ∀ i, s i ≤ |q - x i|
      · exact Or.inl ⟨hq, hi⟩
      push Not at hi
      obtain ⟨i, hi⟩ := hi
      have h4 := abs_le.1 hi.le
      exact Or.inr (mem_iUnion.2 ⟨i, by linarith, by linarith⟩)
    · have h4 : ∀ᶠ q in 𝓝 t, ∀ i, x i < q ↔ x i < t := eventually_all.2 fun i => by
        have h5 : x i ≠ t := by
          rintro rfl
          have h6 := ht'.2 i
          rw [sub_self, abs_zero] at h6
          exact (h.pos i).not_ge h6
        rcases h5.lt_or_gt with h5 | h5
        · exact (eventually_gt_nhds h5).mono fun q hq => iff_of_true hq h5
        · exact (eventually_lt_nhds h5).mono fun q hq => iff_of_false hq.not_gt h5.not_gt
      filter_upwards [harc t ht ht'.2 v hv, self_mem_nhdsWithin, nhdsWithin_le_nhds h4] with
        q ⟨v', hv', hd, hT'⟩ hq hN'
      refine ⟨v', hv', hd, ?_⟩
      rw [h3 q hq.1 hq.2 v' hv', h3 t ht ht'.2 v hv, hT', hN, hN]
      simp only [hN']
    · filter_upwards [(hF i).arc t hi hty v hv, self_mem_nhdsWithin] with q ⟨v', hv', hd, he⟩ hq
      exact ⟨v', hv', hd, by rw [h1 i q v' (abs_le.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩),
        h1 i t v (abs_le.2 ⟨by linarith [hi.1], by linarith [hi.2]⟩), he]⟩
  · obtain ⟨i, hi⟩ := hy j hj
    have h4 := abs_le.1 hi.le
    obtain ⟨w', h5, h6⟩ := (hF i).puncture j ⟨by linarith, by linarith⟩
    have h7 : ∀ᶠ q in 𝓝 (y j), |q - x i| < s i :=
      (continuous_id.sub continuous_const).abs.continuousAt.eventually_lt continuousAt_const hi
    refine ⟨P i * κ (Multiplicative.ofAdd (A i.castSucc)) * w', ?_, ?_⟩
    · filter_upwards [h5, nhdsWithin_le_nhds h7] with q ⟨v, hv, hd, he⟩ hq
      exact ⟨v, hv, hd, by rw [h1 i q v hq.le, he]⟩
    · filter_upwards [h6, nhdsWithin_le_nhds h7] with q ⟨v, hv, hd, he⟩ hq
      exact ⟨v, hv, hd, by rw [h1 i q v hq.le, he, ← mul_assoc]⟩
  · have h4 : N a = 0 := by
      rw [hN, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _
      linarith [h.left_lt i, h.pos i]
    rw [h2 a v fun i => lt_abs.2 (Or.inr (by linarith [h.left_lt i])), h4]
    simp [hP]
  · have h4 : N b = k := by
      rw [hN, Finset.filter_true_of_mem fun i _ => by linarith [h.lt_right i, h.pos i]]
      simp
    rw [h2 b v fun i => lt_abs.2 (Or.inl (by linarith [h.lt_right i])), h4]
    exact congrArg (fun L => List.prod L * _) (List.take_of_length_le (by simp))

end KnotContact
