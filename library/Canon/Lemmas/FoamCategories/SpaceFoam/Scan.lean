/-
Left-directed foams scanned upwards.
-/
import Canon.Lemmas.FoamCategories.SpaceFoam.Seams
import Canon.Lemmas.FurtherNotions.PlanarIsotopy.Scanned

/-!
# The seams of a foam scanned upwards

The seams and dots of a left-directed foam form a closed set in the plane.  When the foam is read as
a word, this set consists of graphs over the height, but for the nodes of the word.

## Main definitions

* `FoamCat.SpaceFoam.level`: the words between the layers of a picture.

## Main results

* `FoamCat.SpaceFoam.IsLeftDirected.exists_isScanned`: the seams and dots scanned upwards.
-/

open Set Filter Topology FurtherNotions.PlanarIsotopy

namespace FoamCat.SpaceFoam

variable {ι : Type} {κ : ι → ℕ × ℕ × ℕ} {F : SpaceFoam ι} {N : ℕ} {x y w : List ℕ} {D : List Layer}
  {I : Set ℝ} {t t₀ t₁ : ℝ}

/-- The word below the layer number `k` of the picture `D` that starts from the word `x`. -/
def level (x : List ℕ) (D : List Layer) : ℕ → List ℕ
  | 0 => x
  | k + 1 => (D[k]?.map fun l => l.1 ++ l.2.1.cod ++ l.2.2).getD []

theorem level_cons (x : List ℕ) (l : Layer) (D : List Layer) (k : ℕ) :
    level x (l :: D) (k + 1) = level (l.1 ++ l.2.1.cod ++ l.2.2) D k := by
  cases k <;> rfl

/-! ### The points of a slice -/

/-- The points of the seams on a slice from left to right. -/
theorem IsSlice.exists_row (h : F.IsSlice I t w) : ∃ xs : List ℝ, xs.length = w.length ∧
    xs.Pairwise (· < ·) ∧ row F.trace t ∩ I = {a | a ∈ xs} ∧
      ∀ i (hi : i < xs.length) (hi' : i < w.length), F.gap w[i] ⟨xs[i], t⟩ = 0 := by
  obtain ⟨⟨xs, hl, hxs, h₁⟩, -, h₂⟩ := h
  refine ⟨xs, hl, hxs, Set.ext fun a => ⟨?_, fun ha => ?_⟩, fun i hi hi' => ?_⟩
  · rintro ⟨⟨k, hk⟩ | ⟨i, hi⟩, ha⟩
    · exact (List.of_mem_zip ((h₁ a k).1 ⟨ha, hk⟩)).1
    · exact (h₂ i (by rw [hi]) (by rwa [hi])).elim
  · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 ha
    have := (h₁ xs[i] (w[i]'(hl ▸ hi))).2
      (List.mem_iff_getElem.2 ⟨i, by simpa [hl] using hi, by simp⟩)
    exact ⟨.inl ⟨_, this.2⟩, this.1⟩
  · exact ((h₁ xs[i] w[i]).2 (List.mem_iff_getElem.2 ⟨i, by simp [hi, hi'], by simp⟩)).2

theorem ncard_setOf_mem {xs : List ℝ} (h : xs.Pairwise (· < ·)) :
    {a | a ∈ xs}.ncard = xs.length := by
  rw [← List.toFinset_card_of_nodup (h.imp ne_of_lt), ← Set.ncard_coe_finset]
  congr 1
  ext
  simp

/-- The number of points of the seams on a slice. -/
theorem IsSlice.ncard_inter (h : F.IsSlice I t w) : (row F.trace t ∩ I).ncard = w.length := by
  obtain ⟨xs, hl, hxs, h, -⟩ := h.exists_row
  rw [h, ncard_setOf_mem hxs, hl]

/-- The number of points of the seams at the height of a slice. -/
theorem IsSlice.ncard_row (h : F.IsSlice univ t w) : (row F.trace t).ncard = w.length := by
  rw [← h.ncard_inter, inter_univ]

/-- The colour of a point of the seams at the height of a slice. -/
theorem IsSlice.exists_colour {q : ℂ} (h : F.IsSlice univ q.im w) (hq : q ∈ F.trace) :
    ∃ k, w[leftCount F.trace q]? = some k ∧ F.gap k q = 0 := by
  obtain ⟨xs, hl, hxs, hr, hg⟩ := h.exists_row
  rw [inter_univ] at hr
  obtain ⟨i, hi, hiq⟩ := List.mem_iff_getElem.1 (hr ▸ hq : q.re ∈ {a | a ∈ xs})
  have h₁ := List.pairwise_iff_getElem.1 hxs
  have h₂ : leftCount F.trace q = i := by
    have h₃ : row F.trace q.im ∩ Iio q.re = {a | a ∈ xs.take i} := by
      rw [hr]
      ext a
      simp only [mem_inter_iff, mem_ofPred_eq, mem_Iio, List.mem_take_iff_getElem]
      constructor
      · rintro ⟨ha, haq⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 ha
        refine ⟨j, lt_min (by_contra fun hij => ?_) hj, rfl⟩
        rcases (not_lt.1 hij).eq_or_lt with rfl | hij
        · exact haq.ne hiq
        · exact (haq.trans (hiq ▸ h₁ i j hi hj hij)).false
      · rintro ⟨j, hj, rfl⟩
        exact ⟨List.getElem_mem _, hiq ▸ h₁ j i _ hi (lt_min_iff.1 hj).1⟩
    rw [leftCount_eq, h₃, ncard_setOf_mem (hxs.sublist (List.take_sublist i xs)), List.length_take,
      min_eq_left hi.le]
  have hi' : i < w.length := hl ▸ hi
  refine ⟨w[i], by rw [h₂, List.getElem?_eq_getElem hi'], ?_⟩
  simpa [hiq] using hg i hi hi'

/-! ### The nodes of a picture -/

/-- The nodes from the bottom to the top. -/
theorem Reads.exists_nodes (h : F.Reads κ t₀ x D t₁ y) : t₀ ≤ t₁ ∧ ∃ z : ℕ → ℂ,
    (∀ i j, i < j → j < D.length → (z i).im < (z j).im) ∧
    (∀ k (hk : k < D.length), (t₀ < (z k).im ∧ (z k).im < t₁) ∧ F.IsNodeAt κ (z k) D[k].2.1 ∧
      F.IsSlice (Iio (z k).re) (z k).im D[k].1 ∧ F.IsSlice (Ioi (z k).re) (z k).im D[k].2.2) ∧
    ∀ t ∈ Icc t₀ t₁, (∀ k < D.length, (z k).im ≠ t) →
      F.IsSlice univ t (level x D (storey z D.length t)) := by
  induction h with
  | @nil t₀ t₁ x h slice =>
    refine ⟨h, fun _ => 0, by simp, by simp, fun t ht _ => ?_⟩
    rw [List.length_nil, storey_eq (m := 0) (by simp) le_rfl (by simp)]
    exact slice t ht
  | @cons t₀ t t' t₁ u v y g D h₀ h₁ below node above rest ih =>
    obtain ⟨h₂, z, hz, hn, hs⟩ := ih
    obtain ⟨a, hna, hl, hr⟩ := node
    have hz' : ∀ i j, i < j → j < ((u, g, v) :: D).length →
        ((Nat.casesOn i ⟨a, t⟩ z : ℂ)).im < (Nat.casesOn j ⟨a, t⟩ z : ℂ).im := by
      rintro (_ | i) (_ | j) hij hj
      · exact (lt_irrefl _ hij).elim
      · exact h₁.trans (hn j (by simpa using hj)).1.1
      · exact (not_lt_zero hij).elim
      · exact hz i j (by simpa using hij) (by simpa using hj)
    refine ⟨h₀.le.trans (h₁.le.trans h₂), fun k => Nat.casesOn k ⟨a, t⟩ z, hz', ?_, ?_⟩
    · rintro (_ | k) hk
      · exact ⟨⟨h₀, h₁.trans_le h₂⟩, hna, hl, hr⟩
      · have := hn k (by simpa using hk)
        exact ⟨⟨(h₀.trans h₁).trans this.1.1, this.1.2⟩, this.2⟩
    · intro s hs' hne
      have hst : t ≠ s := hne 0 (by simp)
      rcases hst.lt_or_gt with hts | hts
      · rcases le_or_gt s t' with h | h
        · rw [storey_eq (m := 1) hz' (by simp), level_cons]
          · exact above s ⟨hts, h⟩
          · rintro (_ | i) hi
            · exact iff_of_true hts one_pos
            · exact iff_of_false (h.trans (hn i (by simpa using hi)).1.1.le).not_gt (by simp)
        · rw [storey_eq (m := storey z D.length s + 1) hz' (by simpa using storey_le), level_cons]
          · exact hs s ⟨h.le, hs'.2⟩ fun k hk => hne (k + 1) (by simpa using hk)
          · rintro (_ | i) hi
            · exact iff_of_true hts (by simp)
            · rw [add_lt_add_iff_right, lt_storey_iff hz (by simpa using hi)]
      · rw [storey_eq (m := 0) hz' (by simp)]
        · exact below s ⟨hs'.1, hts⟩
        · rintro (_ | i) hi
          · exact iff_of_false hts.not_gt (by simp)
          · exact iff_of_false (hts.trans (h₁.trans (hn i (by simpa using hi)).1.1)).not_gt
              (by simp)

/-- **The seams and dots scanned upwards.** -/
theorem IsLeftDirected.exists_isScanned (hF : F.IsLeftDirected κ N)
    (h : F.Reads κ (-1) x D 1 y) : ∃ (z : ℕ → ℂ) (a b : ℕ → ℕ),
      IsScanned F.trace z D.length a b ∧
      (∀ k (hk : k < D.length), a k = D[k].2.1.dom.length ∧ b k = D[k].2.1.cod.length ∧
        F.IsNodeAt κ (z k) D[k].2.1 ∧ leftCount F.trace (z k) = D[k].1.length ∧
        |(z k).im| < 1 ∧ F.IsSlice (Iio (z k).re) (z k).im D[k].1 ∧
        F.IsSlice (Ioi (z k).re) (z k).im D[k].2.2) ∧
      ∀ t ∈ Icc (-1 : ℝ) 1, (∀ k < D.length, (z k).im ≠ t) →
        F.IsSlice univ t (level x D (storey z D.length t)) := by
  obtain ⟨-, z, hz, hn, hs⟩ := h.exists_nodes
  have hrow : ∀ t, (∃ w, F.IsSlice univ t w) ∨ ∃ k < D.length, (z k).im = t := fun t => by
    by_contra! h'
    have ht : |t| < 1 := not_le.1 fun h => (hF.ends t h).elim h'.1
    exact h'.1 _ (hs t (abs_le.1 ht.le) h'.2)
  have hpt : ∀ q, (∀ k < D.length, q ≠ z k) → ∃ I w, q.re ∈ I ∧ F.IsSlice I q.im w := fun q hq => by
    rcases hrow q.im with ⟨w, hw⟩ | ⟨k, hk, he⟩
    · exact ⟨univ, w, mem_univ _, hw⟩
    · rcases lt_or_gt_of_ne fun h => hq k hk (Complex.ext h he.symm) with h | h
      exacts [⟨_, _, h, he ▸ (hn k hk).2.2.1⟩, ⟨_, _, h, he ▸ (hn k hk).2.2.2⟩]
  have hd : (range F.dot).Finite := by
    refine ((finite_Iio D.length).image z).subset ?_
    rintro _ ⟨i, rfl⟩
    by_contra! h'
    obtain ⟨I, w, hI, hw⟩ := hpt (F.dot i) fun k hk h => h' ⟨k, hk, h.symm⟩
    exact hw.dot_notMem i rfl hI
  have hfin : ∀ {I t w}, F.IsSlice I t w → (row F.trace t ∩ I).Finite := fun h => by
    obtain ⟨xs, -, -, h, -⟩ := h.exists_row
    rw [h]
    exact xs.finite_toSet
  refine ⟨z, fun k => (D[k]?.map fun l => l.2.1.dom.length).getD 0,
    fun k => (D[k]?.map fun l => l.2.1.cod.length).getD 0, ?_, fun k hk => ?_, hs⟩
  · refine ⟨hF.isClosed_trace hd, ⟨1, fun q hq => not_le.1 fun h => ?_⟩, fun t => ?_, hz,
      fun k hk => ((hn k hk).2.1.exists_hasLegs hF hd).1, fun k hk => ?_, fun k hk => ?_,
      fun q hq hne => ?_⟩
    · rcases hq with ⟨k, hk⟩ | ⟨i, rfl⟩
      · exact hF.side k q h hk
      · exact (hF.dot i _ _ _ rfl).2.2.1.not_ge h
    · rcases hrow t with ⟨w, hw⟩ | ⟨k, hk, rfl⟩
      · simpa using hfin hw
      · refine (((hfin (hn k hk).2.2.1).union (hfin (hn k hk).2.2.2)).union
          (finite_singleton (z k).re)).subset fun a ha => ?_
        rcases lt_trichotomy a (z k).re with h | h | h
        exacts [.inl (.inl ⟨ha, h⟩), .inr h, .inl (.inr ⟨ha, h⟩)]
    · simpa [hk] using ((hn k hk).2.1.exists_hasLegs hF hd).2.1
    · simpa [hk] using ((hn k hk).2.1.exists_hasLegs hF hd).2.2
    · obtain ⟨I, w, hI, hw⟩ := hpt q hne
      exact hF.isRegularAt_slice hd hw hI hq
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := hn k hk
    exact ⟨by simp [hk], by simp [hk], h₂, by rw [leftCount_eq, h₃.ncard_inter], abs_lt.2 h₁, h₃,
      h₄⟩

end FoamCat.SpaceFoam
