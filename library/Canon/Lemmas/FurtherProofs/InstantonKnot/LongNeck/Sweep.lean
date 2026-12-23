/-
A manifold with ends as a union of a bounded number of pieces.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Slab

/-!
# Pieces between places on the ends

There are finitely many places on the ends of a manifold.  The manifold is covered by a part near
the core, by short pieces which contain the places and by long pieces far from them.  So a property
holds on the manifold if it holds on such pieces and passes to unions.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_far`: times far from all places.
* `FurtherProofs.InstantonKnot.QuaternionBundle.Ends.exists_forall_sweep`: the number of unions
  depends only on the number of the places.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M 4} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {F : QuaternionBundle T}
  {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ} (W : F.Ends N ε)

/-- Among the times of an arithmetic progression one is far from all places. -/
theorem exists_far {m : ℕ} {S : Finset (κ × ℕ)} (hS : S.card ≤ m) {r : ℝ} (hr : 0 ≤ r)
    (k : κ) (a : ℝ) : ∃ t ∈ Icc a (a + m * (2 * r + 1)), ∀ j : ℕ, (k, j) ∈ S →
      j < t - r ∨ t + r < j := by
  by_contra! h
  have h1 (i : ℕ) (hi : i ∈ Finset.range (m + 1)) : ∃ j : ℕ, (k, j) ∈ S ∧
      a + i * (2 * r + 1) - r ≤ j ∧ j ≤ a + i * (2 * r + 1) + r := by
    refine h _ ⟨le_add_of_nonneg_right (by positivity), ?_⟩
    have h2 : (i : ℝ) ≤ m := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    gcongr
  choose! f hf hf1 hf2 using h1
  obtain ⟨i, hi, i', hi', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := Finset.range (m + 1)) (t := S) (f := fun i => (k, f i))
    (by rw [Finset.card_range]; omega) fun i hi => hf i hi
  have h3 : f i = f i' := congrArg Prod.snd heq
  have h4 (i i' : ℕ) (hi : i ∈ Finset.range (m + 1)) (hi' : i' ∈ Finset.range (m + 1))
      (h : f i = f i') : i ≤ i' := by
    by_contra! hlt
    have h5 : (i' : ℝ) + 1 ≤ i := by exact_mod_cast hlt
    have h6 := hf1 i hi
    have h7 := hf2 i' hi'
    rw [h] at h6
    nlinarith
  exact hne (le_antisymm (h4 i i' hi hi' h3) (h4 i' i hi' hi h3.symm))

open Classical in
/-- The part of an end after a time which is far from the places. -/
private theorem sweep_end {m : ℕ} {S : Finset (κ × ℕ)} (hS : S.card ≤ m) {L r L' : ℝ} (hL : L ≤ r)
    (hr : 0 ≤ r) (hL' : m * (2 * (r + 5) + 1) + r + 9 ≤ L') {Q : ℕ → Set M → Prop}
    (hmono : ∀ i j U V, i ≤ j → U ⊆ V → Q i V → Q j U)
    (hshort : ∀ k a, L ≤ a → Q 0 (W.piece k (Ioo a (a + L'))))
    (hcalm : ∀ k a b, L ≤ a → (∀ j : ℕ, (k, j) ∈ S → j < a - L ∨ b + L < j) →
      Q 0 (W.piece k (Ioo a b)))
    (hfar : ∀ k a, L ≤ a → (∀ j : ℕ, (k, j) ∈ S → j < a - L) → Q 0 (W.piece k (Ioi a)))
    (hjoin : ∀ i k t U, L ≤ t → (∀ j : ℕ, (k, j) ∈ S → j < t - L ∨ t + L < j) → IsOpen U →
      W.piece k (Ioo (t - 2) (t + 2)) ⊆ U → Q i (U \ W.piece k (Ici (t + 2))) →
      Q i (U ∩ W.piece k (Ioi (t - 2))) → Q (i + 1) U) {k : κ} (n : ℕ) {t : ℝ} (ht : r + 4 ≤ t)
    (h : ∀ j : ℕ, (k, j) ∈ S → j < t - (r + 5) ∨ t + (r + 5) < j)
    (hn : (S.filter fun q => q.1 = k ∧ t < q.2).card ≤ n) :
    Q (2 * n) (W.piece k (Ioi (t - 2))) := by
  have hempty {i : ℕ} {t : ℝ} (ht : r + 4 ≤ t)
      (h : ∀ j : ℕ, (k, j) ∈ S → j < t - (r + 5) ∨ t + (r + 5) < j)
      (h1 : (S.filter fun q => q.1 = k ∧ t < q.2) = ∅) : Q i (W.piece k (Ioi (t - 2))) := by
    refine hmono 0 i _ _ (Nat.zero_le i) Subset.rfl (hfar k (t - 2) (by linarith) fun j hj => ?_)
    refine (h j hj).elim (fun h2 => by linarith) fun h2 => ?_
    exact absurd (Finset.mem_filter.2 ⟨hj, rfl, by linarith⟩ : (k, j) ∈ S.filter _)
      (h1 ▸ Finset.notMem_empty _)
  induction n generalizing t with
  | zero => exact hempty ht h (Finset.card_eq_zero.1 (Nat.le_zero.1 hn))
  | succ n ih =>
    rcases (S.filter fun q => q.1 = k ∧ t < q.2).eq_empty_or_nonempty with h1 | h1
    · exact hempty ht h h1
    -- the first place after the time
    obtain ⟨⟨l, p⟩, hp, hmin⟩ := Finset.exists_min_image _ (fun q : κ × ℕ => q.2) h1
    obtain ⟨hpS, rfl, hpt⟩ := Finset.mem_filter.1 hp
    replace hpt : t + (r + 5) < p := (h p hpS).resolve_left (by linarith [show t < p from hpt])
    replace hmin (j : ℕ) (hj : (l, j) ∈ S) : j < t - (r + 5) ∨ (p : ℝ) ≤ j :=
      (h j hj).imp_right fun h2 => by
        exact_mod_cast hmin (l, j) (Finset.mem_filter.2 ⟨hj, rfl, by linarith⟩)
    -- a time after this place
    obtain ⟨t₂, ht₂, h₂⟩ := exists_far hS (show 0 ≤ r + 5 by linarith) l (p : ℝ)
    have hQ₂ : Q (2 * n) (W.piece l (Ioi (t₂ - 2))) := by
      refine ih (by linarith [ht₂.1]) h₂ (Nat.lt_succ_iff.1 (lt_of_lt_of_le ?_ hn))
      refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun q hq => ?_) |>.2
        ⟨(l, p), hp, fun hq => ?_⟩)
      · obtain ⟨h3, h4, h5⟩ := Finset.mem_filter.1 hq
        exact Finset.mem_filter.2 ⟨h3, h4, by linarith [ht₂.1]⟩
      · exact absurd (Finset.mem_filter.1 hq).2.2 (not_lt.2 ht₂.1)
    -- the piece with this place
    set t₁ := p - (r + 5) with ht₁
    have hQ₁ : Q (2 * n + 1) (W.piece l (Ioi (t₁ - 2))) := by
      refine hjoin (2 * n) l t₂ _ (by linarith [ht₂.1]) (fun j hj => (h₂ j hj).imp (fun h => by
        linarith) fun h => by linarith) (W.isOpen_piece l isOpen_Ioi)
          (inter_subset_inter_right _ fun s hs => ?_)
          (hmono 0 _ _ _ (Nat.zero_le _) (fun x hx => ?_) (hshort l (t₁ - 2) (by linarith)))
          (hmono _ _ _ _ le_rfl inter_subset_right hQ₂)
      · exact (show t₁ - 2 ≤ t₂ - 2 by linarith [ht₂.1]).trans_lt hs.1
      · refine ⟨hx.1.1, hx.1.2, (not_le.1 fun h => hx.2 ⟨hx.1.1, h⟩).trans_le ?_⟩
        linarith [ht₂.2]
    refine hjoin (2 * n + 1) l t₁ _ (by linarith) (fun j hj => (hmin j hj).imp (fun h => by
      linarith) fun h => by linarith) (W.isOpen_piece l isOpen_Ioi)
        (inter_subset_inter_right _ fun s hs => ?_)
        (hmono 0 _ _ _ (Nat.zero_le _) (fun x hx => ?_) (hcalm l (t - 2) (t₁ + 2) (by linarith)
          fun j hj => (hmin j hj).imp (fun h => by linarith) fun h => by linarith))
        (hmono _ _ _ _ le_rfl inter_subset_right hQ₁)
    · exact (show t - 2 ≤ t₁ - 2 by linarith).trans_lt hs.1
    · exact ⟨hx.1.1, hx.1.2, not_le.1 fun h => hx.2 ⟨hx.1.1, h⟩⟩

/-- **A manifold with ends is a union of a bounded number of pieces.**  There are at most `m` places
on the ends.  If a property holds near the core, on all pieces of a fixed length and on all pieces
far from the places, and if it passes to unions at times which are far from the places, then it
holds on the manifold. -/
theorem exists_forall_sweep [Finite κ] (m : ℕ) : ∃ r : ℕ, ∀ L : ℝ, ∃ L' : ℝ,
    ∀ (S : Finset (κ × ℕ)) (Q : ℕ → Set M → Prop), S.card ≤ m →
    (∀ i j U V, i ≤ j → U ⊆ V → Q i V → Q j U) →
    Q 0 {x | W.time x < L'} →
    (∀ k a, L ≤ a → Q 0 (W.piece k (Ioo a (a + L')))) →
    (∀ k a b, L ≤ a → (∀ j : ℕ, (k, j) ∈ S → j < a - L ∨ b + L < j) →
      Q 0 (W.piece k (Ioo a b))) →
    (∀ k a, L ≤ a → (∀ j : ℕ, (k, j) ∈ S → j < a - L) → Q 0 (W.piece k (Ioi a))) →
    (∀ i k t U, L ≤ t → (∀ j : ℕ, (k, j) ∈ S → j < t - L ∨ t + L < j) → IsOpen U →
      W.piece k (Ioo (t - 2) (t + 2)) ⊆ U → Q i (U \ W.piece k (Ici (t + 2))) →
      Q i (U ∩ W.piece k (Ioi (t - 2))) → Q (i + 1) U) → Q r univ := by
  classical
  have := Fintype.ofFinite κ
  refine ⟨2 * m + Fintype.card κ, fun L => ?_⟩
  obtain ⟨r, hL, hr⟩ : ∃ r, L ≤ r ∧ 0 ≤ r := ⟨max L 0, le_max_left _ _, le_max_right _ _⟩
  refine ⟨m * (2 * (r + 5) + 1) + r + 9, fun S Q hS hmono hcore hshort hcalm hfar hjoin => ?_⟩
  choose t ht h using fun k => exists_far hS (show 0 ≤ r + 5 by linarith) k (r + 4)
  have hend (k : κ) : Q (2 * m) (W.piece k (Ioi (t k - 2))) :=
    W.sweep_end hS hL hr le_rfl hmono hshort hcalm hfar hjoin m (ht k).1 (h k)
      ((Finset.card_filter_le _ _).trans hS)
  have key (s : Finset κ) : Q (2 * m + s.card)
      (⋂ k, ⋂ _ : k ∉ s, (W.piece k (Ici (t k + 2)))ᶜ) := by
    induction s using Finset.induction_on with
    | empty =>
      refine hmono 0 _ _ _ (Nat.zero_le _) (fun x hx => ?_) hcore
      show W.time x < _
      refine not_le.1 fun h1 => ?_
      have h2 : x ∈ ⋃ k, (W.endAt k).map.target := W.isEndSystem.iUnion_target.symm ▸
        (lt_of_lt_of_le (by positivity) h1 : 0 < W.time x)
      obtain ⟨k, hk⟩ := mem_iUnion.1 h2
      refine mem_iInter₂.1 hx k (Finset.notMem_empty k) ⟨hk, le_trans ?_ h1⟩
      linarith [(ht k).2]
    | insert k s hk ih =>
      rw [Finset.card_insert_of_notMem hk, ← add_assoc]
      refine hjoin _ k (t k) _ (by linarith [(ht k).1]) (fun j hj => (h k j hj).imp (fun h => by
        linarith) fun h => by linarith) (isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite
          fun _ => (isClosed_piece (by linarith [(ht l).1])).isOpen_compl) (fun x hx => ?_)
          (hmono _ _ _ _ le_rfl (fun x hx => ?_) ih)
          (hmono _ _ _ _ (Nat.le_add_right _ _) inter_subset_right (hend k))
      · refine mem_iInter₂.2 fun l hl h1 => ?_
        have h2 : l ≠ k := fun h => hl (h ▸ Finset.mem_insert_self k s)
        exact disjoint_left.1 (W.isEndSystem.disjoint h2) h1.1 hx.1
      · refine mem_iInter₂.2 fun l hl h1 => ?_
        by_cases h2 : l = k
        · exact hx.2 (h2 ▸ h1)
        · exact mem_iInter₂.1 hx.1 l (by simp [h2, hl]) h1
  simpa using key Finset.univ

end FurtherProofs.InstantonKnot.QuaternionBundle.Ends
