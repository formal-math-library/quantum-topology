import Canon.Lemmas.GarsideBaxter.Garside.Horizontal.Arc

/-!
# The cut lemma for arcs of simple horizontal roots

The Euler form of an arc and a set of simples only sees the two ends of the arc. So if an arc `q`
has vanishing Euler form against an arc `p` that contains its first simple, and the two together
contain no orbit, then `p` contains `q` strictly; the same holds with the roles exchanged and the
last simple of `p`. Two families of arcs, each covering the ends of the other, cannot be
orthogonal in this way.

* `GarsideBaxter.HorizontalSystem.eulerForm_arcSum_left`,
  `GarsideBaxter.HorizontalSystem.eulerForm_arcSum_right`: the Euler form of an arc.
* `GarsideBaxter.HorizontalSystem.false_of_crossing`: the cut lemma.
-/

namespace GarsideBaxter

namespace HorizontalSystem

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {l : List B}
  (H : HorizontalSystem M l)

/-- A set of simples containing no orbit is not closed under the shift. -/
theorem Proper.exists_shift_not_mem {S : Finset (B → ℝ)} (hS : H.Proper S) {x : B → ℝ}
    (hx : x ∈ S) : ∃ y ∈ S, H.shift y ∉ S := by
  by_contra! h
  obtain ⟨k, hk⟩ := hS.2 x hx
  refine hk ?_
  clear hk
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact h _ ih

/-- An element of an arc is an iterate of its start. -/
theorem mem_arc_iff {e x : B → ℝ} {k : ℕ} :
    x ∈ H.arc e k ↔ ∃ i ≤ k, H.shift^[i] e = x := by
  simp only [arc, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]

/-- The simples of a proper arc are distinct. -/
theorem injOn_arc {e : B → ℝ} {k : ℕ} (h : H.Proper (H.arc e k)) :
    Set.InjOn (fun i => H.shift^[i] e) (Finset.range (k + 1) : Finset ℕ) := by
  suffices key : ∀ i j, i < j → j ≤ k + 1 → H.shift^[i] e ≠ H.shift^[j] e by
    intro i hi j hj hij
    simp only [Finset.coe_range, Set.mem_Iio] at hi hj
    rcases lt_trichotomy i j with h' | h' | h'
    · exact absurd hij (key i j h' (by omega))
    · exact h'
    · exact absurd hij.symm (key j i h' (by omega))
  intro i j hij hj heq
  obtain ⟨p, hp⟩ := Nat.exists_eq_add_of_lt hij
  have hwrap : H.shift^[p + 1] e = e := by
    refine (H.shift_injective.iterate i) ?_
    rw [← Function.iterate_add_apply, ← Nat.add_assoc, ← hp, heq]
  obtain ⟨q, hq⟩ := h.2 e (H.self_mem_arc e k)
  obtain ⟨t, ht, ht'⟩ := H.mem_arc_iff.1 (H.iterate_mem_arc hwrap q)
  exact hq (H.mem_arc_iff.2 ⟨t, by omega, ht'⟩)

/-- The simple after a proper arc is not in it. -/
theorem shift_not_mem_arc {e : B → ℝ} {k : ℕ} (h : H.Proper (H.arc e k)) :
    H.shift^[k + 1] e ∉ H.arc e k := by
  intro hmem
  obtain ⟨i, hi, hi'⟩ := H.mem_arc_iff.1 hmem
  obtain ⟨y, hy, hy'⟩ := Proper.exists_shift_not_mem H h (H.self_mem_arc e k)
  obtain ⟨t, ht, rfl⟩ := H.mem_arc_iff.1 hy
  refine hy' (H.mem_arc_iff.2 ?_)
  rcases ht.lt_or_eq with h' | rfl
  · exact ⟨t + 1, h', Function.iterate_succ_apply' _ _ _⟩
  · exact ⟨i, hi, hi'.trans (Function.iterate_succ_apply' _ _ _)⟩

/-- The simple before a proper arc is not in it. -/
theorem not_mem_arc_shift {a : B → ℝ} {k : ℕ} (h : H.Proper (H.arc (H.shift a) k)) :
    a ∉ H.arc (H.shift a) k := by
  intro hmem
  obtain ⟨i, hi, hi'⟩ := H.mem_arc_iff.1 hmem
  have hwrap : H.shift^[i + 1] a = a := by
    rw [Function.iterate_succ_apply]
    exact hi'
  obtain ⟨y, hy, hy'⟩ := Proper.exists_shift_not_mem H h hmem
  obtain ⟨t, ht, rfl⟩ := H.mem_arc_iff.1 hy
  obtain ⟨u, hu, hu'⟩ := H.mem_arc_iff.1 (H.iterate_mem_arc hwrap (t + 2))
  refine hy' (H.mem_arc_iff.2 ?_)
  rw [← Function.iterate_succ_apply' (f := H.shift), ← Function.iterate_succ_apply, ← hu']
  cases u with
  | zero => exact ⟨i, hi, hi'⟩
  | succ u => exact ⟨u, by omega, (Function.iterate_succ_apply _ _ _).symm⟩

/-- The sum of a proper arc, as a sum over indices. -/
theorem arcSum_eq_sum_range {e : B → ℝ} {k : ℕ} (h : H.Proper (H.arc e k)) :
    H.arcSum e k = ∑ i ∈ Finset.range (k + 1), H.shift^[i] e := by
  rw [arcSum, arc, Finset.sum_image (H.injOn_arc h)]

/-- The Euler form of an arc and a set of simples sees the two ends of the arc. -/
theorem eulerForm_arcSum_left {e : B → ℝ} {k : ℕ} (h : H.Proper (H.arc e k))
    {S : Finset (B → ℝ)} (hS : S ⊆ H.simples) :
    eulerForm M l (H.arcSum e k) (∑ g ∈ S, g) =
      (if e ∈ S then 1 else 0) - if H.shift^[k + 1] e ∈ S then 1 else 0 := by
  have he : e ∈ H.simples := h.1 (H.self_mem_arc e k)
  rw [H.arcSum_eq_sum_range h, map_sum (eulerForm M l), LinearMap.sum_apply,
    Finset.sum_congr rfl fun i _ => by
      simpa using H.eulerForm_sum_right hS (fun _ => (1 : ℝ)) (H.iterate_mem he i)]
  simp only [← Function.iterate_succ_apply' (f := H.shift)]
  exact Finset.sum_range_sub' (fun i => if H.shift^[i] e ∈ S then (1 : ℝ) else 0) (k + 1)

/-- The Euler form of a set of simples and an arc sees the two ends of the arc. -/
theorem eulerForm_arcSum_right {a : B → ℝ} {k : ℕ} (ha : a ∈ H.simples)
    (h : H.Proper (H.arc (H.shift a) k)) {S : Finset (B → ℝ)} (hS : S ⊆ H.simples) :
    eulerForm M l (∑ g ∈ S, g) (H.arcSum (H.shift a) k) =
      (if H.shift^[k + 1] a ∈ S then 1 else 0) - if a ∈ S then 1 else 0 := by
  rw [H.arcSum_eq_sum_range h, map_sum]
  simp only [← Function.iterate_succ_apply, Function.iterate_succ_apply' H.shift]
  rw [Finset.sum_congr rfl fun i _ => by
    simpa using H.eulerForm_sum_left hS (fun _ => (1 : ℝ)) (H.map_mem _ (H.iterate_mem ha i)) rfl]
  simp only [← Function.iterate_succ_apply' (f := H.shift)]
  exact Finset.sum_range_sub (fun i => if H.shift^[i] a ∈ S then (1 : ℝ) else 0) (k + 1)

/-- An arc with both ends in a second arc, the two containing no orbit, lies strictly in it. -/
theorem card_arc_lt_left {e a : B → ℝ} {k m : ℕ}
    (h : H.Proper (H.arc e k ∪ H.arc a m)) (he : e ∈ H.arc a m)
    (hn : H.shift^[k + 1] e ∈ H.arc a m) : (H.arc e k).card < (H.arc a m).card := by
  have hq : H.Proper (H.arc e k) := Proper.mono H h Finset.subset_union_left
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
    ⟨_, hn, H.shift_not_mem_arc hq⟩)
  intro x hx
  by_contra hxp
  obtain ⟨y, hy, hy'⟩ := Proper.exists_shift_not_mem H h (Finset.mem_union_left _ hx)
  refine hy' ?_
  rcases Finset.mem_union.1 hy with hy | hy
  · obtain ⟨t, ht, rfl⟩ := H.mem_arc_iff.1 hy
    rw [← Function.iterate_succ_apply' (f := H.shift)]
    rcases ht.lt_or_eq with h' | rfl
    · exact Finset.mem_union_left _ (H.mem_arc_iff.2 ⟨t + 1, h', rfl⟩)
    · exact Finset.mem_union_right _ hn
  · obtain ⟨t, ht, rfl⟩ := H.mem_arc_iff.1 hy
    rw [← Function.iterate_succ_apply' (f := H.shift)]
    rcases ht.lt_or_eq with h' | rfl
    · exact Finset.mem_union_right _ (H.mem_arc_iff.2 ⟨t + 1, h', rfl⟩)
    · -- the second arc ends inside the first, as it does not contain all of it
      obtain ⟨i, hi, rfl⟩ := H.mem_arc_iff.1 he
      obtain ⟨j, hj, rfl⟩ := H.mem_arc_iff.1 hx
      refine Finset.mem_union_left _ (H.mem_arc_iff.2 ⟨t + 1 - i, ?_, ?_⟩)
      · by_contra hlt
        refine hxp (H.mem_arc_iff.2 ⟨j + i, by omega, ?_⟩)
        rw [Function.iterate_add_apply]
      · rw [← Function.iterate_add_apply]
        congr 2
        omega

/-- An arc with both ends in a first arc, the two containing no orbit, lies strictly in it. -/
theorem card_arc_lt_right {e a : B → ℝ} {k m : ℕ}
    (h : H.Proper (H.arc e k ∪ H.arc (H.shift a) m)) (hn : H.shift^[m + 1] a ∈ H.arc e k)
    (ha : a ∈ H.arc e k) : (H.arc (H.shift a) m).card < (H.arc e k).card := by
  have hp : H.Proper (H.arc (H.shift a) m) := Proper.mono H h Finset.subset_union_right
  refine Finset.card_lt_card ((Finset.ssubset_iff_of_subset ?_).2
    ⟨_, ha, H.not_mem_arc_shift hp⟩)
  intro x hx
  by_contra hxq
  obtain ⟨i, hi, rfl⟩ := H.mem_arc_iff.1 ha
  obtain ⟨y, hy, hy'⟩ := Proper.exists_shift_not_mem H h (Finset.mem_union_right _ hx)
  obtain ⟨j, hj, rfl⟩ := H.mem_arc_iff.1 hx
  have hlong : k < i + 1 + m := by
    by_contra hle
    refine hxq (H.mem_arc_iff.2 ⟨j + (i + 1), by omega, ?_⟩)
    rw [Function.iterate_add_apply, Function.iterate_succ_apply']
  have hinto : ∀ t ≤ i + 1 + m,
      H.shift^[t] e ∈ H.arc e k ∪ H.arc (H.shift (H.shift^[i] e)) m := by
    intro t ht
    by_cases htk : t ≤ k
    · exact Finset.mem_union_left _ (H.mem_arc_iff.2 ⟨t, htk, rfl⟩)
    · refine Finset.mem_union_right _ (H.mem_arc_iff.2 ⟨t - (i + 1), by omega, ?_⟩)
      conv_rhs => rw [show t = t - (i + 1) + (i + 1) by omega]
      rw [Function.iterate_add_apply, Function.iterate_succ_apply']
  refine hy' ?_
  rcases Finset.mem_union.1 hy with hy | hy
  · obtain ⟨t, ht, rfl⟩ := H.mem_arc_iff.1 hy
    rw [← Function.iterate_succ_apply' H.shift t]
    exact hinto _ (by omega)
  · obtain ⟨t, ht, rfl⟩ := H.mem_arc_iff.1 hy
    rw [← Function.iterate_succ_apply' H.shift t]
    rcases ht.lt_or_eq with h' | rfl
    · exact Finset.mem_union_right _ (H.mem_arc_iff.2 ⟨t + 1, h', rfl⟩)
    · obtain ⟨u, hu, hu'⟩ := H.mem_arc_iff.1 hn
      rw [Function.iterate_succ_apply H.shift t] at hu'
      rw [Function.iterate_succ_apply' H.shift t, ← hu',
        ← Function.iterate_succ_apply' H.shift u]
      exact hinto _ (by omega)

/-- **The cut lemma.** There are no two nonempty families `P`, `Q` of arcs such that any members
of the two contain no orbit together and have vanishing Euler form, the later family first, and
such that each family covers the other. -/
theorem false_of_crossing (P Q : Set ((B → ℝ) × ℕ)) (hne : P.Nonempty)
    (hproper : ∀ p ∈ P, ∀ q ∈ Q, H.Proper (H.arc q.1 q.2 ∪ H.arc p.1 p.2))
    (horth : ∀ p ∈ P, ∀ q ∈ Q, eulerForm M l (H.arcSum q.1 q.2) (H.arcSum p.1 p.2) = 0)
    (hP : ∀ q ∈ Q, ∃ p ∈ P, q.1 ∈ H.arc p.1 p.2)
    (hQ : ∀ p ∈ P, ∃ q ∈ Q, H.shift^[p.2] p.1 ∈ H.arc q.1 q.2) : False := by
  have hlt : ∀ p ∈ P, ∃ p' ∈ P, (H.arc p.1 p.2).card < (H.arc p'.1 p'.2).card := by
    rintro ⟨b, m⟩ hp
    obtain ⟨⟨e, k⟩, hq, hlast⟩ := hQ _ hp
    obtain ⟨⟨b', m'⟩, hp', hfirst⟩ := hP _ hq
    dsimp only at hlast hfirst
    refine ⟨(b', m'), hp', lt_trans (b := (H.arc e k).card) ?_ ?_⟩
    · have hpr := hproper _ hp _ hq
      obtain ⟨a, ha, rfl⟩ :=
        H.exists_shift_eq (hpr.1 (Finset.mem_union_right _ (H.self_mem_arc b m)))
      have h0 := horth _ hp _ hq
      dsimp only at h0 hpr
      rw [arcSum, H.eulerForm_arcSum_right ha (Proper.mono H hpr Finset.subset_union_right)
        ((Finset.subset_union_left).trans hpr.1)] at h0
      rw [← Function.iterate_succ_apply] at hlast
      refine H.card_arc_lt_right hpr hlast ?_
      rw [if_pos hlast] at h0
      by_contra hna
      rw [if_neg hna] at h0
      norm_num at h0
    · have hpr := hproper _ hp' _ hq
      have h0 := horth _ hp' _ hq
      dsimp only at h0 hpr
      rw [show H.arcSum b' m' = ∑ g ∈ H.arc b' m', g from rfl,
        H.eulerForm_arcSum_left (Proper.mono H hpr Finset.subset_union_left)
        (S := H.arc b' m') ((Finset.subset_union_right).trans hpr.1)] at h0
      refine H.card_arc_lt_left hpr hfirst ?_
      rw [if_pos hfirst] at h0
      by_contra hna
      rw [if_neg hna] at h0
      norm_num at h0
  obtain ⟨p₀, hp₀⟩ := hne
  have hbdd : BddAbove ((fun p => (H.arc p.1 p.2).card) '' P) := ⟨H.simples.card, by
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨q, hq, -⟩ := hQ p hp
    exact Finset.card_le_card ((Finset.subset_union_right).trans (hproper p hp q hq).1)⟩
  obtain ⟨p, hp, hmax⟩ := Nat.sSup_mem (Set.Nonempty.image _ ⟨p₀, hp₀⟩) hbdd
  obtain ⟨p', hp', hlt'⟩ := hlt p hp
  have := le_csSup hbdd ⟨p', hp', rfl⟩
  dsimp only at hmax this
  omega

end HorizontalSystem

end GarsideBaxter
