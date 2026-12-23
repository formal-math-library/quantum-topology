/-
The cone on six arcs between four points of the sphere becomes one on sectors between four vectors.
-/
import Canon.Lemmas.InstantonFloer.Webs.FourSectors

/-!
# Arcs between opposite points

The third local model of a foam is the cone on four points of the sphere and six arcs between them
that do not cross.  An arc between opposite points is half a great circle, and the cone on it is a
half-plane, not a sector.  Such points are moved a little along the arc between them.  The arcs are
cut at their middles for this, so that all parts of the cone are sectors from the beginning.

## Main results

* `InstantonWeb.StandardPosition.isEmbedded_corners`: the parts of the cone meet only in common
  rays.
* `InstantonWeb.StandardPosition.exists_isMovable_edges`: the motion.
-/

open Set Filter Function InstantonWeb ConeMotion FurtherNotions.FoamSeams
open scoped Topology

noncomputable section

namespace InstantonWeb.StandardPosition

/-- The edge between two of four points, which for equal points is the point. -/
def edge (i k : Fin 4) : Fin 4 × Fin 4 := (min i k, max i k)

/-- The halves of the edges of a tetrahedron, between a corner and the middle of an edge. -/
def halves : Set (Set (Fin 4 × Fin 4)) := {s | ∃ i k, i ≠ k ∧ s = {edge i i, edge i k}}

variable {v : Fin 4 → Space} {mid : Fin 4 → Fin 4 → Space}

/-- The middle of an arc does not depend on the order of its ends. -/
theorem middle_comm (i k : Fin 4) : middle mid i k = middle mid k i := by
  rw [middle, middle, min_comm, max_comm]

/-- The corners of the cone on six arcs between four points, with the middles of the arcs. -/
def corners (v : Fin 4 → Space) (mid : Fin 4 → Fin 4 → Space) (p : Fin 4 × Fin 4) : Space :=
  if p.1 = p.2 then v p.1 else middle mid p.1 p.2

/-- The four points are corners. -/
theorem corners_self (i : Fin 4) : corners v mid (edge i i) = v i := by simp [corners, edge]

/-- The middles of the arcs are corners. -/
theorem corners_edge {i k : Fin 4} (h : i ≠ k) : corners v mid (edge i k) = middle mid i k := by
  rw [corners, edge, if_neg (min_lt_max.2 h).ne, middle, middle, min_eq_left min_le_max,
    max_eq_right min_le_max]

/-- A point with coordinates on a half of an edge. -/
theorem exists_of_mem_coords_halves {a : Fin 4 × Fin 4 → ℝ} (ha : a ∈ coords halves) :
    ∃ (i k : Fin 4) (s t : ℝ), i ≠ k ∧ 0 ≤ s ∧ 0 ≤ t ∧
      a = Pi.single (edge i i) s + Pi.single (edge i k) t := by
  obtain ⟨h0, _, ⟨i, k, hik, rfl⟩, hs⟩ := ha
  refine ⟨i, k, a (edge i i), a (edge i k), hik, h0 _, h0 _, ?_⟩
  have hne : edge i i ≠ edge i k := (by decide : ∀ i k : Fin 4, i ≠ k → edge i i ≠ edge i k) i k hik
  ext p
  by_cases h1 : p = edge i i
  · subst h1
    simp [hne]
  by_cases h2 : p = edge i k
  · subst h2
    simp [hne.symm]
  · have : a p = 0 := by
      by_contra h3
      exact (hs h3).elim h1 h2
    simp [this, h1, h2]

/-- Coordinates with respect to an end and the middle of an arc. -/
theorem coords_unique {a b m : Space} {c : ℝ} (h : IsArc a b m c) {s t s' t' : ℝ}
    (e : s • a + t • m = s' • a + t' • m) : s = s' ∧ t = t' := by
  have := LinearIndependent.pair_iff.1 h.linearIndependent (s - s') (t - t') (by
    rw [← sub_eq_zero] at e
    rw [← e]
    module)
  exact ⟨sub_eq_zero.1 this.1, sub_eq_zero.1 this.2⟩

/-- The arcs of a tetrahedral point meet only at their ends, so the halves of the sectors over them
meet only in common rays. -/
theorem isEmbedded_corners (h : IsTetrahedralData v mid) : IsEmbedded halves (corners v mid) := by
  intro a ha b hb hab
  obtain ⟨i, k, s, t, hik, hs, ht, rfl⟩ := exists_of_mem_coords_halves ha
  obtain ⟨j, l, s', t', hjl, hs', ht', rfl⟩ := exists_of_mem_coords_halves hb
  simp only [sum_single, corners_self, corners_edge hik, corners_edge hjl] at hab
  by_cases he : edge i k = edge j l
  · have hA := isArc h hik
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (by decide : ∀ i k j l : Fin 4, edge i k = edge j l →
      i = j ∧ k = l ∨ i = l ∧ k = j) i k j l he
    · obtain ⟨rfl, rfl⟩ := coords_unique hA hab
      rfl
    · rw [middle_comm k, hA.eq_sub] at hab
      obtain ⟨h1, h2⟩ := coords_unique hA (s' := -s') (t' := s' * (2 * (‖v i + v k‖ / 2)) + t')
        (hab.trans (by module))
      obtain rfl : s' = 0 := by linarith
      obtain rfl : s = 0 := by linarith
      rw [zero_mul, zero_add] at h2
      rw [h2, he, Pi.single_zero, Pi.single_zero]
  · -- the common points of different sectors are on common ends
    have key {i k : Fin 4} (hik : i ≠ k) {s t r : ℝ} (hs : 0 ≤ s) (hr : 0 < r) {n : Fin 4}
        (hn : n = i ∨ n = k) (e : s • v i + t • middle mid i k = r • v n) :
        n = i ∧ s = r ∧ t = 0 := by
      have hA := isArc h hik
      obtain rfl | rfl := hn
      · exact ⟨rfl, coords_unique hA (e.trans (by module))⟩
      · rw [hA.eq_sub] at e
        have := coords_unique hA (s' := -r) (t' := r * (2 * (‖v i + v n‖ / 2)))
          (e.trans (by module))
        linarith
    by_cases h0 : s • v i + t • middle mid i k = 0
    · obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 (isArc h hik).linearIndependent s t h0
      obtain ⟨rfl, rfl⟩ := LinearIndependent.pair_iff.1 (isArc h hjl).linearIndependent s' t'
        (hab.symm.trans h0)
      simp
    · obtain ⟨n, h1, h2, e⟩ := exists_common_end h hik hjl he h0 ⟨s, 0, t, hs, le_rfl, ht, by simp⟩
        (hab ▸ ⟨s', 0, t', hs', le_rfl, ht', by simp⟩)
      obtain ⟨rfl, h3, rfl⟩ := key hik hs (norm_pos_iff.2 h0) h1 e
      obtain ⟨rfl, h4, rfl⟩ := key hjl hs' (norm_pos_iff.2 h0) h2 (hab.symm.trans e)
      rw [h3, h4, Pi.single_zero, Pi.single_zero]

/-- The cone on the six arcs is that on their halves. -/
theorem tetrahedralModel_eq_cone (h : IsTetrahedralData v mid) :
    tetrahedralModel v mid = cone halves fun p => ((0 : ℝ), corners v mid p) := by
  ext z
  rw [mem_tetrahedralModel]
  constructor
  · rintro ⟨h0, i, k, hik, p, q, r, hp, hq, hr, e⟩
    have key {i k : Fin 4} (hik : i ≠ k) {p q r : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hpq : q ≤ p)
        (e : z.2 = p • v i + q • v k + r • middle mid i k) :
        z ∈ cone halves fun p => ((0 : ℝ), corners v mid p) := by
      obtain ⟨c, hA⟩ : ∃ c, IsArc (v i) (v k) (middle mid i k) c := ⟨_, isArc h hik⟩
      have hn := hA.nonneg
      have h1 : (0 : ℝ) ≤ q * (2 * c) + r := by positivity
      refine ⟨Pi.single (edge i i) (p - q) + Pi.single (edge i k) (q * (2 * c) + r),
        ⟨?_, _, ⟨i, k, hik, rfl⟩, ?_⟩, ?_⟩
      · exact add_nonneg (Pi.single_nonneg.2 (sub_nonneg.2 hpq)) (Pi.single_nonneg.2 h1)
      · exact (support_add _ _).trans (union_subset (Pi.support_single_subset.trans (by simp))
          (Pi.support_single_subset.trans (by simp)))
      · simp only [sum_single, corners_self, corners_edge hik]
        refine Prod.ext (by simp [h0]) ?_
        rw [e, hA.eq_sub]
        simp only [Prod.snd_add, Prod.smul_snd]
        module
    obtain hpq | hpq := le_total q p
    · exact key hik hq hr hpq e
    · refine key hik.symm hp hr hpq (e.trans ?_)
      rw [middle_comm]
      abel
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨i, k, s, t, hik, hs, ht, rfl⟩ := exists_of_mem_coords_halves ha
    simp only [sum_single, corners_self, corners_edge hik]
    exact ⟨by simp, i, k, hik, s, 0, t, hs, le_rfl, ht, by simp⟩

/-- The middle of an edge as a multiple of the sum of its ends. -/
def subdivision (ρ : Fin 4 × Fin 4 → ℝ) (p : Fin 4 × Fin 4) : Fin 4 → ℝ :=
  if p.1 = p.2 then Pi.single p.1 1 else (ρ p)⁻¹ • (Pi.single p.1 1 + Pi.single p.2 1)

/-- The halves of the edges subdivide the edges. -/
theorem cone_halves {ρ : Fin 4 × Fin 4 → ℝ} (hρ : ∀ p, p.1 ≠ p.2 → 0 < ρ p) :
    cone halves (subdivision ρ) = coords edges := by
  have key {i k : Fin 4} (hik : i ≠ k) (s t : ℝ) :
      ∑ p, (Pi.single (edge i i) s + Pi.single (edge i k) t : Fin 4 × Fin 4 → ℝ) p •
        subdivision ρ p = Pi.single i (s + t / ρ (edge i k)) + Pi.single k (t / ρ (edge i k)) := by
    have h1 : subdivision ρ (edge i i) = Pi.single i 1 := by simp [subdivision, edge]
    have h2 : subdivision ρ (edge i k) =
        (ρ (edge i k))⁻¹ • (Pi.single i 1 + Pi.single k 1 : Fin 4 → ℝ) := by
      have hne : (edge i k).1 ≠ (edge i k).2 := (min_lt_max.2 hik).ne
      rw [subdivision, if_neg hne]
      congr 1
      obtain h | h := le_total i k
      · simp [edge, h]
      · simp [edge, h, add_comm]
    rw [sum_single, h1, h2, smul_smul, smul_add, ← Pi.single_smul, ← Pi.single_smul,
      ← Pi.single_smul, ← add_assoc, ← Pi.single_add]
    simp [div_eq_mul_inv]
  have hpos {i k : Fin 4} (hik : i ≠ k) : 0 < ρ (edge i k) := hρ _ (min_lt_max.2 hik).ne
  ext a
  constructor
  · rintro ⟨b, hb, rfl⟩
    obtain ⟨i, k, s, t, hik, hs, ht, rfl⟩ := exists_of_mem_coords_halves hb
    have h1 := hpos hik
    simp only [key hik]
    refine ⟨add_nonneg (Pi.single_nonneg.2 (by positivity)) (Pi.single_nonneg.2 (by positivity)), _,
      mem_edges i k, ?_⟩
    exact (support_add _ _).trans (union_subset (Pi.support_single_subset.trans (by simp))
      (Pi.support_single_subset.trans (by simp)))
  · rintro ⟨h0, _, ⟨⟨i, k⟩, rfl⟩, hs⟩
    have key' {i k : Fin 4} (hik : i ≠ k) (hs : support a ⊆ {i, k}) (hle : a k ≤ a i) :
        a ∈ cone halves (subdivision ρ) := by
      have h1 := hpos hik
      refine ⟨Pi.single (edge i i) (a i - a k) + Pi.single (edge i k) (ρ (edge i k) * a k),
        ⟨add_nonneg (Pi.single_nonneg.2 (sub_nonneg.2 hle))
          (Pi.single_nonneg.2 (mul_nonneg h1.le (h0 k))), _, ⟨i, k, hik, rfl⟩, ?_⟩, ?_⟩
      · exact (support_add _ _).trans (union_subset (Pi.support_single_subset.trans (by simp))
          (Pi.support_single_subset.trans (by simp)))
      · simp only [key hik]
        rw [mul_div_cancel_left₀ _ h1.ne', sub_add_cancel]
        ext l
        by_cases hi : l = i
        · subst hi
          simp [hik]
        by_cases hk : l = k
        · subst hk
          simp [hik.symm]
        · have : a l = 0 := by
            by_contra h3
            exact (hs h3).elim hi hk
          simp [this, hi, hk]
    obtain rfl | hik := eq_or_ne i k
    · obtain ⟨k, hk⟩ := exists_ne i
      refine key' hk.symm (hs.trans (by simp)) ?_
      have : a k = 0 := by
        by_contra h3
        exact (hs h3).elim hk hk
      exact this ▸ h0 i
    · obtain h | h := le_total (a k) (a i)
      · exact key' hik hs h
      · exact key' hik.symm (hs.trans (pair_comm i k).subset) h

/-- **Opposite points are moved apart:** the cone on six arcs between four points may be moved to
the cone on the sectors between four vectors. -/
theorem exists_isMovable_edges (h : IsTetrahedralData v mid) : ∃ w : Fin 4 → Space,
    IsEmbedded edges w ∧
      IsMovable (tetrahedralModel v mid) (cone edges fun j => ((0 : ℝ), w j)) := by
  -- a point with an opposite one is moved along the arc to it
  let μ : Fin 4 → Space := fun i => ∑ k, if v i + v k = 0 then middle mid i k else 0
  let η : Fin 4 × Fin 4 → Space := fun p =>
    if p.1 = p.2 then μ p.1 else ‖v p.1 + v p.2‖⁻¹ • (μ p.1 + μ p.2)
  let G : ℝ → Fin 4 × Fin 4 → Space := fun ε p => corners v mid p + ε • η p
  let w : ℝ → Fin 4 → Space := fun ε i => v i + ε • μ i
  let ρ : ℝ → Fin 4 × Fin 4 → ℝ := fun ε p =>
    if v p.1 + v p.2 = 0 then 2 * ε else ‖v p.1 + v p.2‖
  have hμ {i k : Fin 4} (hik : v i + v k = 0) : μ i = middle mid i k := by
    refine (Fintype.sum_eq_single k fun l hl => if_neg fun e => hl (h.2.1 ?_)).trans (if_pos hik)
    exact add_left_cancel (e.trans hik.symm)
  have hρ {ε : ℝ} (hε : 0 < ε) (p) : 0 < ρ ε p := by
    by_cases h0 : v p.1 + v p.2 = 0
    · simpa [ρ, h0] using hε
    · simp [ρ, h0]
  have hG {ε : ℝ} (hε : 0 < ε) (p) : G ε p = ∑ i, subdivision (ρ ε) p i • w ε i := by
    obtain ⟨i, k⟩ := p
    by_cases hik : i = k
    · subst hik
      have := sum_single (w ε) i i 1 0
      rw [Pi.single_zero, add_zero, one_smul, zero_smul, add_zero] at this
      simpa [G, η, corners, subdivision, w] using this.symm
    · have h1 := sum_single (w ε) i k 1 1
      rw [one_smul, one_smul] at h1
      have h2 : ∑ j, subdivision (ρ ε) (i, k) j • w ε j = (ρ ε (i, k))⁻¹ • (w ε i + w ε k) := by
        rw [← h1, Finset.smul_sum]
        simp [subdivision, hik, mul_smul]
      rw [h2, eq_inv_smul_iff₀ (hρ hε _).ne']
      have hA := isArc h hik
      have h3 := hA.eq_sub
      rw [mul_div_cancel₀ _ (two_ne_zero' ℝ), eq_sub_iff_add_eq'] at h3
      simp only [G, η, corners, w, if_neg hik, ρ]
      by_cases h0 : v i + v k = 0
      · rw [if_pos h0, h0, norm_zero, inv_zero, zero_smul, smul_zero, add_zero, hμ h0,
          hμ (add_comm (v i) _ ▸ h0), middle_comm k, add_add_add_comm, h0]
        module
      · rw [if_neg h0, smul_add, ← h3, smul_comm ε, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]
        module
  have hc : Continuous G := by fun_prop
  have h0 : G 0 = corners v mid := by
    ext1 p
    simp [G]
  have hF : halves.Nonempty := ⟨_, 0, 1, zero_ne_one, rfl⟩
  have h1 : ∀ᶠ ε in 𝓝 0, IsEmbedded halves (G ε) :=
    (hc.tendsto 0).eventually (h0 ▸ (isEmbedded_corners h).eventually)
  have h2 : ∀ᶠ ε in 𝓝 (0 : ℝ), IsMovable (tetrahedralModel v mid)
      (cone halves fun p => ((0 : ℝ), G ε p)) := by
    have h3 : Tendsto (fun ε : ℝ => ((fun p => ((0 : ℝ), G 0 p), fun p => ((0 : ℝ), G ε p)) :
        (Fin 4 × Fin 4 → SpaceTime) × (Fin 4 × Fin 4 → SpaceTime))) (𝓝 0)
        (𝓝 (fun p => ((0 : ℝ), G 0 p), fun p => ((0 : ℝ), G 0 p))) :=
      Continuous.tendsto (by fun_prop) 0
    rw [tetrahedralModel_eq_cone h, ← h0]
    exact h3.eventually (IsEmbedded.eventually_isMovable
      (isEmbedded_space (h0 ▸ isEmbedded_corners h)) hF)
  obtain ⟨ε, ⟨h1, h2⟩, hε⟩ := (((h1.and h2).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have h3 := cone_halves fun p _ => hρ hε p
  refine ⟨w ε, .of_subdivision h3 ?_, ?_⟩
  · simpa only [← hG hε] using h1
  · rw [← cone_subdivision h3]
    convert h2 using 3 with p
    exact Prod.ext (by simp [Prod.fst_sum]) (by simp [Prod.snd_sum, hG hε])

end InstantonWeb.StandardPosition
