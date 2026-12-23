/-
The boundaries of buildings over a thin knot whose strands move slowly.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ArcTurns
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BuildingChanges
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.NarrowTops
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.WideTops

/-!
# Buildings between two slices

If the strands move little between neighbouring slices, a disc that joins short chords, or long
ones, turns the covector as little as one likes on each arc of its boundary.  So does a building of
such discs: a disc that is no cylinder has a wide top, and its wide ends are shorter by a fixed part
of the size of the knot, so only few discs can hang under each other.

## Main results

* `KnotContact.Thin.exists_margin_of_slow_bound`: bounds for the discs of buildings.
* `KnotContact.Thin.exists_margin_of_slow_building`: buildings between two slices are nearly
  straight.
-/

open Set
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder)

/-- If a disc has two ends or more, each of them is shorter than its top by a fixed amount.  Here
long lengths are counted from `2 - w` on. -/
theorem length_add_le {k : ℕ} (hk : 2 ≤ k) {ℓ : Fin k → ℝ} {ℓ₀ a d w : ℝ} (ha : 0 < a)
    (haℓ : ∀ i, a ≤ ℓ i) (hd : ∀ i, 1 ≤ ℓ i → 2 - d ≤ ℓ i) (hw : a + d ≤ w) (hs : ∑ i, ℓ i ≤ ℓ₀)
    (hc : ℓ₀ < 1 ∨ ∃ i, 1 ≤ ℓ i) (i : Fin k) :
    (if ℓ i < 1 then ℓ i else ℓ i - 2 + w) + a ≤ if ℓ₀ < 1 then ℓ₀ else ℓ₀ - 2 + w := by
  have h1 {i j : Fin k} (h : i ≠ j) : ℓ i + ℓ j ≤ ℓ₀ := by
    rw [← Finset.sum_pair h]
    exact (Finset.sum_le_univ_sum_of_nonneg fun i => ha.le.trans (haℓ i)).trans hs
  obtain ⟨j, hj⟩ : ∃ j, i ≠ j := by
    have : Nontrivial (Fin k) := Fin.nontrivial_iff_two_le.2 hk
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj.symm⟩
  have h2 := h1 hj
  have h3 := haℓ j
  have h4 := haℓ i
  split_ifs with h5 h6 h6
  · linarith
  · obtain ⟨l, hl⟩ := hc.resolve_left h6
    have h7 := h1 (show i ≠ l from fun h => h5.not_ge (h ▸ hl))
    linarith [hd l hl]
  · linarith
  · linarith

/-- **Bounds for buildings.**  If the strands move little between neighbouring slices, each chord
has a small bound.  A disc that joins short chords, or long ones, turns the covector along its arcs
by no more than the bound of its top without the bounds of its ends. -/
theorem exists_margin_of_slow_bound (n : ℕ) {g D κ : ℝ} (hg : 0 < g) (hκ : 0 < κ) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsTame m C ρ r z)
      (_ : ∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D)
      (_ : ∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|)
      (_ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η)
      (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∃ B : Chord (conormalCone K) → ℝ, (∀ c, 0 ≤ B c ∧ B c < κ) ∧
        ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
          (A : Fin (k + 1) → Fin 3 → ℤ),
        S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F c k e A →
        (c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
          ∑ j, |arcChange Θ (fun x => (F x).left) (fun x => (F x).right) c e A j| + ∑ i, B (e i) ≤
            B c := by
  obtain ⟨M, hM⟩ := exists_card_ends_le hg D
  set N₀ := ⌊(12 * D + g) / (g / 2)⌋₊
  set κ' := min 1 (κ / (2 * (2 * M + 2) ^ (N₀ + 1))) with hκ'
  have hκ0 : 0 < κ' := by positivity
  obtain ⟨η, hη, H⟩ := exists_margin_of_slow n (D := D) hg hκ0
  refine ⟨η, hη, fun {m} hm C {k₀} hk hk₀ h1 => ?_⟩
  filter_upwards [H hm C hk hk₀ h1, IsSteep.eventually_turns hm C hk hk₀ h1,
    IsTame.eventually_eq_top hm C hk hk₀ h1, hM hm C, IsSteep.eventually_length hm C g D,
    IsSteep.eventually_sin_left C, IsSteep.eventually_sum_length_le hm C hk hk₀,
    self_mem_nhdsWithin] with ε hslow hturn htop hcard hlen hsin hsum (hε : 0 < ε) ρ r z h hD hs
      hη' K p i₀ hK S Θ hΘ hΘ' F hF
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD i₀ 0).1
  replace hslow := hslow h.toIsSteep hD hs hη' K p i₀ hK S Θ hΘ hΘ' F hF
  replace hturn := hturn h.toIsSteep K p i₀ hK S Θ hΘ hΘ' F hF
  replace htop := htop h K p i₀ hK S Θ hΘ hΘ' F hF
  replace hcard := hcard h.toIsSteep hD hs K ⟨i₀, hK⟩
  replace hlen := hlen h.toIsSteep hD hs K ⟨i₀, hK⟩
  replace hsin c := hsin h.toIsSteep K p i₀ hK S c (F c) (hF c)
  replace hsum := hsum h.toIsSteep K ⟨i₀, hK⟩
  obtain ⟨φ, hφ, hφ'⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  let L (x : Chord (conormalCone K)) : ℝ :=
    if x.length < 1 then x.length else x.length - 2 + (8 * D + g) * ε
  let N (x : Chord (conormalCone K)) : ℕ := ⌊L x / (g / 2 * ε)⌋₊
  let B (x : Chord (conormalCone K)) : ℝ :=
    if Real.cos (2 * m * (n * (F x).left 0)) < 0 then 0 else κ' * (2 * M + 2) ^ (N x + 1)
  have hL (x) : 0 ≤ L x ∧ L x ≤ (12 * D + g) * ε := by
    have h1 := (hlen x).2
    have h2 := x.length_pos
    have h3 := mul_pos hg hε
    have h4 := mul_nonneg hD0 hε.le
    simp only [L]
    split_ifs with h5
    · rw [if_pos h5] at h1
      constructor <;> linarith
    · rw [if_neg h5, abs_le] at h1
      constructor <;> linarith
  have hN (x) : N x ≤ N₀ := Nat.floor_mono <| by
    rw [← mul_div_mul_right _ (g / 2) hε.ne']
    exact div_le_div_of_nonneg_right (hL x).2 (by positivity)
  have hM1 : (1 : ℝ) ≤ 2 * M + 2 := by linarith [M.cast_nonneg (α := ℝ)]
  have hB (x) : B x < κ := by
    have h1 : κ' * (2 * M + 2) ^ (N x + 1) ≤ κ' * (2 * M + 2) ^ (N₀ + 1) :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 (by linarith [hN x])) hκ0.le
    have h2 : κ' * (2 * M + 2) ^ (N₀ + 1) ≤ κ / 2 := by
      refine (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)).trans_eq ?_
      field_simp
    simp only [B]
    split_ifs <;> linarith
  refine ⟨B, fun c => ⟨by positivity, hB c⟩, ?_⟩
  rintro c k e A ⟨x, u, hu, hA⟩ hc
  replace hsum := (hsum c k e x u hu).1
  replace hslow := hslow c k e x u A hu hA _ _ rfl rfl hc
  have htop := fun h => htop c k e x u A hu hA h hc
  have hturn := (hturn c k e x u A hu hA _ _ rfl rfl).1 hc
  by_cases h2 : k = 1 ∧ ∀ i, e i = c
  · obtain ⟨rfl, h2⟩ := h2
    have h3 (j) : arcChange Θ (fun x => (F x).left) (fun x => (F x).right) c e A j = 0 :=
      arcChange_eq_zero hφ hφ' h2 ((hslow j).trans_le (min_le_left _ _))
    simp [h3, h2]
  · have h3 : ¬ Real.cos (2 * m * (n * (F c).left 0)) < 0 := fun h => h2 (htop h)
    have h4 (i) : B (e i) ≤ κ' * (2 * M + 2) ^ N c := by
      simp only [B]
      split_ifs with h5
      · positivity
      · refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hM1 ?_) hκ0.le
        have h6 : 2 ≤ k := by
          by_contra h6
          obtain rfl : k = 1 := by have := i.pos; omega
          refine h2 ⟨rfl, fun i => ?_⟩
          obtain rfl := Subsingleton.elim i 0
          exact eq_top_of_wide hm i₀.pos hF hsin rfl rfl hturn.2.1 hturn.2.2.1 h3 (by convert h5)
        have h7 : L (e i) + g / 2 * ε ≤ L c := by
          refine length_add_le h6 (d := 4 * D * ε) (by positivity) (fun i => (hlen (e i)).1)
            (fun i hi => ?_) ?_ hsum hc i
          · have h8 := (hlen (e i)).2
            rw [if_neg hi.not_gt, abs_le] at h8
            linarith
          · have h8 := mul_pos hg hε
            have h9 := mul_nonneg hD0 hε.le
            linarith
        rw [← Nat.floor_add_one (div_nonneg (hL _).1 (by positivity))]
        refine Nat.floor_mono ?_
        rw [← div_self (show g / 2 * ε ≠ 0 by positivity), ← add_div]
        exact div_le_div_of_nonneg_right h7 (by positivity)
    have h5 : (k : ℝ) ≤ M := by exact_mod_cast hcard c k e hsum hc
    have h6 : ∑ j, |arcChange Θ (fun x => (F x).left) (fun x => (F x).right) c e A j| ≤
        (k + 1) * κ' := by
      refine (Finset.sum_le_card_nsmul _ _ κ' fun j _ => (hslow j).le).trans_eq ?_
      simp
    have h7 : ∑ i, B (e i) ≤ k * (κ' * (2 * M + 2) ^ N c) := by
      refine (Finset.sum_le_card_nsmul _ _ _ fun i _ => h4 i).trans_eq ?_
      simp
    have h8 : κ' ≤ κ' * (2 * M + 2) ^ N c :=
      le_mul_of_one_le_right hκ0.le (one_le_pow₀ hM1)
    have h9 : B c = κ' * (2 * M + 2) ^ N c * (2 * M + 2) := by
      rw [mul_assoc, ← pow_succ]
      exact if_neg h3
    rw [h9]
    nlinarith [M.cast_nonneg (α := ℝ), k.cast_nonneg (α := ℝ)]

/-- **Buildings between two slices are nearly straight.**  If the strands move little between
neighbouring slices, the covector turns as little as one likes along the boundary of a building that
joins short chords, or long ones. -/
theorem exists_margin_of_slow_building (n : ℕ) {g D κ : ℝ} (hg : 0 < g) (hκ : 0 < κ) :
    ∃ η > 0, ∀ {m : ℕ} (_ : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ} (_ : ContDiff ℝ ∞ k₀)
      (_ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) (_ : ∀ a ≤ 4, k₀ a = 1),
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ} (_ : IsTame m C ρ r z)
      (_ : ∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D)
      (_ : ∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|)
      (_ : ∀ i θ θ', |θ - θ'| ≤ Real.pi / m → |r i θ - r i θ'| ≤ η ∧ |z i θ - z i θ'| ≤ η)
      (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (Θ : (Fin 3 → ℝ) → ℝ), Continuous Θ →
      (∀ v, HasAngle (n * v 0) (Θ v) (torusPoint K S.normal (v 0) (v 1)).2) →
      ∀ F : Chord (conormalCone K) → S.FramedChord,
      (∀ c, (F c).IsOver (stripCylinder (c, false))) →
      ∀ (c : Chord (conormalCone K)) (k : ℕ) (e : Fin k → Chord (conormalCone K))
        (A : Fin (k + 1) → Fin 3 → ℤ),
      IsBuildingWord (wordClass _) (fun x => (chordLetter x, 1))
        (S.IsDiscClass (quadricStructure fun q => k₀ (‖q‖ ^ 2)) F) c
        (arcWord (wordClass _) A fun i => (chordLetter (e i), 1)) →
      ∀ s t : Fin (k + 1) → Fin 3 → ℝ,
      s = Fin.cons (F c).left (fun i => (F (e i)).right) →
      t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin (k + 1) → Fin 3 → ℝ) j +
        turns (A j)) →
      (c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) →
        ∀ i, |∑ j ∈ Finset.Iic i, (Θ (t j) - Θ (s j))| < κ := by
  obtain ⟨η, hη, H⟩ := exists_margin_of_slow_bound n (D := D) hg hκ
  refine ⟨η, hη, fun {m} hm C {k₀} hk hk₀ h1 => ?_⟩
  filter_upwards [H hm C hk hk₀ h1, IsSteep.eventually_sum_length_le hm C hk hk₀]
    with ε H hsum ρ r z h hD hs hη' K p i₀ hK S Θ hΘ hΘ' F hF c k e A hw s t hs' ht' hc i
  subst hs' ht'
  replace hsum := hsum h.toIsSteep K ⟨i₀, hK⟩
  obtain ⟨φ, hφ, -⟩ := exists_periods S.isSeifertNormal hΘ hΘ'
  obtain ⟨B, hB, hB'⟩ := H h hD hs hη' K p i₀ hK S Θ hΘ hΘ' F hF
  refine (abs_sum_arcChange_le (left := fun x => (F x).left) (right := fun x => (F x).right)
    (len := Chord.length) (B := B) hφ (fun c => (hB c).1) ?_ ?_ hB' hw hc i).trans_lt (hB c).2
  · exact fun c k e A ⟨x, u, hu, _⟩ i => (Finset.single_le_sum (f := fun i => (e i).length)
      (fun i _ => (e i).length_pos.le) (Finset.mem_univ i)).trans (hsum c k e x u hu).1
  · exact fun c k e A ⟨x, u, hu, _⟩ => (hsum c k e x u hu).2

end KnotContact.Thin
