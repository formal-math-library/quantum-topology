/-
Points far apart that every curve through finitely many boxes meets.
-/
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Data.List.GetD
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace

/-!
# Points far apart that every curve meets

In a box of the model `(ℝ × ℝ) × ℝ` a nearly vertical curve follows one of finitely many directions.
For each direction a group of layers of grid points, shifted along it, has a point near every line
of that direction, and points of one layer are far apart.  The heights of the groups leave room to
keep the points of different boxes apart as well.

## Main results

* `exists_separated_hitting`: the points, for finitely many boxes in a metric space.
-/

open Set Metric Module

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Points of a three-dimensional box at mutual distances between `d` and `2 * d`. -/
theorem card_le_of_separated {s : Finset ((ℝ × ℝ) × ℝ)} {d : ℝ} (hd : 0 < d)
    (hs : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → d ≤ dist x y) (hb : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ 2 * d) :
    s.card ≤ 125 := by
  classical
  obtain rfl | ⟨x₀, h₀⟩ := s.eq_empty_or_nonempty
  · simp
  have hinj : Function.Injective fun x : (ℝ × ℝ) × ℝ => d⁻¹ • (x - x₀) := fun x y hxy => by
    simpa [hd.ne'] using hxy
  have hdist : ∀ x y : (ℝ × ℝ) × ℝ, ‖d⁻¹ • (x - x₀) - d⁻¹ • (y - x₀)‖ = d⁻¹ * dist x y :=
    fun x y => by
      rw [← smul_sub, sub_sub_sub_cancel_right, norm_smul, Real.norm_of_nonneg (by positivity),
        dist_eq_norm]
  have := Besicovitch.card_le_of_separated (s.image fun x => d⁻¹ • (x - x₀)) (fun c hc => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    have := hdist x x₀
    rw [sub_self, smul_zero, sub_zero] at this
    rw [this, inv_mul_le_iff₀ hd, mul_comm]
    exact hb x hx x₀ h₀) fun c hc c' hc' hne => by
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hc'
    rw [hdist, le_inv_mul_iff₀ hd, mul_one]
    exact hs x hx y hy fun h => hne (by rw [h])
  rw [Finset.card_image_of_injective _ hinj] at this
  simpa [finrank_prod] using this

/-- One of sufficiently many places is free. -/
theorem exists_free {M ι : Type*} [PseudoMetricSpace M] {T : Finset ι}
    {Y : ι → Set ((ℝ × ℝ) × ℝ)} {f : ι → (ℝ × ℝ) × ℝ → M} {g : ℕ → M} {S : ℕ} {d D e L : ℝ}
    (hS : T.card * 125 < S) (hd : 0 < d) (hL : 0 ≤ L)
    (hY : ∀ i ∈ T, (Y i).Pairwise fun x y => d ≤ dist x y)
    (hf : ∀ i ∈ T, ∀ x ∈ Y i, ∀ y ∈ Y i, dist x y ≤ L * dist (f i x) (f i y))
    (hfar : ∀ s < S, ∀ s' < S, s ≠ s' → 2 * e ≤ dist (g s) (g s'))
    (hnear : ∀ s < S, ∀ s' < S, dist (g s) (g s') ≤ D) (hD : L * (D + 2 * e) ≤ 2 * d) :
    ∃ s < S, ∀ i ∈ T, ∀ y ∈ Y i, e ≤ dist (g s) (f i y) := by
  classical
  by_contra! hne
  have : Nonempty ι := ⟨(hne 0 (by lia)).choose⟩
  choose! i hi y hy hlt using hne
  obtain ⟨j, hj, hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := Finset.range S) (t := T) (f := i) (fun s hs => hi s (Finset.mem_range.1 hs))
    (by simpa using hS)
  set F := (Finset.range S).filter fun s => i s = j with hF
  have hmem : ∀ s ∈ F, s < S ∧ i s = j := fun s hs => by
    simpa [hF] using hs
  have hinj : Set.InjOn y F := fun s hs s' hs' hss => by
    obtain ⟨h1, h2⟩ := hmem s hs
    obtain ⟨h1', h2'⟩ := hmem s' hs'
    by_contra hne
    have a := hlt s h1
    have b := hlt s' h1'
    rw [h2] at a
    rw [h2', ← hss] at b
    have := hfar s h1 s' h1' hne
    linarith [dist_triangle_right (g s) (g s') (f j (y s))]
  refine hcard.not_ge ?_
  rw [← Finset.card_image_of_injOn hinj]
  refine card_le_of_separated hd (fun u hu v hv huv => ?_) fun u hu v hv => ?_
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h1, h2⟩ := hmem s hs
    obtain ⟨h1', h2'⟩ := hmem s' hs'
    exact hY j hj (h2 ▸ hy s h1) (h2' ▸ hy s' h1') huv
  · obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨s', hs', rfl⟩ := Finset.mem_image.1 hv
    obtain ⟨h1, h2⟩ := hmem s hs
    obtain ⟨h1', h2'⟩ := hmem s' hs'
    have a := hlt s h1
    have b := hlt s' h1'
    rw [h2] at a
    rw [h2'] at b
    refine (hf j hj _ (h2 ▸ hy s h1) _ (h2' ▸ hy s' h1')).trans (le_trans ?_ hD)
    refine mul_le_mul_of_nonneg_left ?_ hL
    have h3 := hnear s h1 s' h1'
    have h4 := dist_triangle4 (f j (y s)) (g s) (g s') (f j (y s'))
    rw [dist_comm (f j (y s)) (g s)] at h4
    linarith

/-- The residues of two integers modulo `N`, as one number. -/
def gridColour (N : ℕ) (a b : ℤ) : ℕ := (a % N).toNat + N * (b % N).toNat

theorem gridColour_lt {N : ℕ} (hN : 0 < N) (a b : ℤ) : gridColour N a b + 1 ≤ N ^ 2 := by
  have h0 : (N : ℤ) ≠ 0 := by exact_mod_cast hN.ne'
  have h1 : (a % N).toNat < N := by
    have := Int.emod_lt_of_pos a (by exact_mod_cast hN : (0 : ℤ) < N)
    have := Int.emod_nonneg a h0
    lia
  have h2 : (b % N).toNat + 1 ≤ N := by
    have := Int.emod_lt_of_pos b (by exact_mod_cast hN : (0 : ℤ) < N)
    have := Int.emod_nonneg b h0
    lia
  have := Nat.mul_le_mul_left N h2
  rw [gridColour]
  nlinarith

theorem le_abs_sub_of_gridColour_eq {N : ℕ} (hN : 0 < N) {a b a' b' : ℤ}
    (h : gridColour N a b = gridColour N a' b') :
    (a ≠ a' → (N : ℤ) ≤ |a - a'|) ∧ (b ≠ b' → (N : ℤ) ≤ |b - b'|) := by
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hlt : ∀ c : ℤ, (c % N).toNat < N := fun c => by
    have := Int.emod_lt_of_pos c hN'
    have := Int.emod_nonneg c hN'.ne'
    lia
  have h1 := congrArg (· % N) h
  have h2 := congrArg (· / N) h
  simp only [gridColour, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hlt _)] at h1
  simp only [gridColour, Nat.add_mul_div_left _ _ hN, Nat.div_eq_of_lt (hlt _), zero_add] at h2
  have key : ∀ {c c' : ℤ}, (c % N).toNat = (c' % N).toNat → c ≠ c' → (N : ℤ) ≤ |c - c'| := by
    intro c c' hc hne
    have hc' : c % N = c' % N := by
      have := Int.emod_nonneg c hN'.ne'
      have := Int.emod_nonneg c' hN'.ne'
      lia
    obtain ⟨k, hk⟩ := Int.ModEq.dvd (hc'.symm : c' % N = c % N)
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hne (by lia)
    rw [hk, abs_mul, abs_of_pos hN']
    nlinarith [Int.one_le_abs hk0]
  exact ⟨key h1, key h2⟩

/-- The point over the grid point `(a, b)` in the group `j` of layers, along the direction `v`, with
the offset `u`. -/
def boxPoint (ρ μ : ℝ) (N : ℕ) (v : ℝ × ℝ) (j : ℕ) (a b : ℤ) (u : ℝ) : (ℝ × ℝ) × ℝ :=
  ((ρ * a + (gridColour N a b * μ + u) * v.1, ρ * b + (gridColour N a b * μ + u) * v.2),
    j * ((N ^ 2 + 1) * μ) + (gridColour N a b * μ + u))

variable {ρ μ : ℝ} {N : ℕ} {v v' : ℝ × ℝ} {j j' : ℕ} {a b a' b' : ℤ} {u u' : ℝ}

theorem half_le_dist_boxPoint_of_lt (hN : 0 < N) (hμ : 0 < μ) (hu : u ∈ Icc 0 (μ / 4))
    (hu' : u' ∈ Icc 0 (μ / 4)) (h : j < j') :
    μ / 2 ≤ dist (boxPoint ρ μ N v j a b u) (boxPoint ρ μ N v' j' a' b' u') := by
  refine le_trans ?_ (le_max_right _ _)
  have h1 : (gridColour N a b : ℝ) + 1 ≤ N ^ 2 := by exact_mod_cast gridColour_lt hN a b
  have h2 : (0 : ℝ) ≤ gridColour N a' b' := Nat.cast_nonneg _
  have h3 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast h
  rw [dist_comm, Real.dist_eq]
  refine le_trans ?_ (le_abs_self _)
  simp only [boxPoint]
  have h4 : (N ^ 2 + 1 : ℝ) * μ ≤ (j' - j) * ((N ^ 2 + 1) * μ) := by
    have : (0 : ℝ) ≤ (N ^ 2 + 1) * μ := by positivity
    nlinarith
  have h5 := mul_le_mul_of_nonneg_right h1 hμ.le
  have h6 := mul_nonneg h2 hμ.le
  nlinarith [hu.1, hu.2, hu'.1, hu'.2]

theorem half_le_dist_boxPoint (hN : 0 < N) (hμ : 0 < μ) (hρ : μ ≤ ρ * N) (hv : ‖v‖ ≤ 1)
    (hu : u ∈ Icc 0 (μ / 4)) (hu' : u' ∈ Icc 0 (μ / 4)) (h : (a, b) ≠ (a', b')) :
    μ / 2 ≤ dist (boxPoint ρ μ N v j a b u) (boxPoint ρ μ N v j a' b' u') := by
  have hρ0 : 0 < ρ := by
    by_contra hρ0
    have : ρ * N ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hρ0) (Nat.cast_nonneg _)
    linarith
  by_cases hc : gridColour N a b = gridColour N a' b'
  · refine le_trans ?_ (le_max_left _ _)
    have hv1 : |v.1| ≤ 1 := (le_max_left _ _).trans hv
    have hv2 : |v.2| ≤ 1 := (le_max_right _ _).trans hv
    have huu : |u - u'| ≤ μ / 4 := abs_le.2 ⟨by linarith [hu.1, hu'.2], by linarith [hu'.1, hu.2]⟩
    have key : ∀ {c c' : ℤ} {w : ℝ}, |w| ≤ 1 → (N : ℤ) ≤ |c - c'| →
        μ / 2 ≤ |ρ * c + (gridColour N a b * μ + u) * w -
          (ρ * c' + (gridColour N a' b' * μ + u') * w)| := by
      intro c c' w hw hcc
      have h1 : (N : ℝ) ≤ |(c : ℝ) - c'| := by exact_mod_cast hcc
      have h2 : μ ≤ |ρ * (c - c')| := by
        rw [abs_mul, abs_of_pos hρ0]
        exact hρ.trans (mul_le_mul_of_nonneg_left h1 hρ0.le)
      have h3 : |(u - u') * w| ≤ μ / 4 := by
        rw [abs_mul]
        exact (mul_le_mul huu hw (abs_nonneg _) (by positivity)).trans_eq (mul_one _)
      have h4 : ρ * c + (gridColour N a b * μ + u) * w -
          (ρ * c' + (gridColour N a' b' * μ + u') * w) = ρ * (c - c') - -((u - u') * w) := by
        rw [hc]
        ring
      rw [h4]
      refine le_trans ?_ (abs_sub_abs_le_abs_sub _ _)
      rw [abs_neg]
      linarith
    obtain ⟨h1, h2⟩ := le_abs_sub_of_gridColour_eq hN hc
    by_cases ha : a = a'
    · exact (key hv2 (h2 fun hb => h (by rw [ha, hb]))).trans (le_max_right _ _)
    · exact (key hv1 (h1 ha)).trans (le_max_left _ _)
  · refine le_trans ?_ (le_max_right _ _)
    have key : ∀ {k k' : ℕ} {w w' : ℝ}, w ∈ Icc 0 (μ / 4) → w' ∈ Icc 0 (μ / 4) → k < k' →
        μ / 2 ≤ k' * μ + w' - (k * μ + w) := by
      intro k k' w w' hw hw' hk
      have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast hk
      nlinarith [hw.1, hw.2, hw'.1, hw'.2]
    rw [Real.dist_eq]
    simp only [boxPoint, add_sub_add_left_eq_sub]
    rcases lt_or_gt_of_ne hc with h1 | h1
    · rw [abs_sub_comm]
      exact (key hu hu' h1).trans (le_abs_self _)
    · exact (key hu' hu h1).trans (le_abs_self _)

theorem abs_sub_le_of_round {ρ y : ℝ} (hρ : 0 < ρ) : |y - ρ * round (y / ρ)| ≤ ρ / 2 := by
  have h := abs_sub_round (y / ρ)
  rw [show y - ρ * round (y / ρ) = ρ * (y / ρ - round (y / ρ)) by field_simp, abs_mul,
    abs_of_pos hρ]
  nlinarith

/-- A line passes near a point of the group of its direction, whatever the offsets are. -/
theorem exists_dist_boxPoint_le {x m : ℝ × ℝ} {δ : ℝ} (hN : 0 < N) (hμ : 0 < μ) (hρ : 0 < ρ)
    (hx : ‖x‖ ≤ 1) (hm : ‖m‖ ≤ 1) (hδ : ‖m - v‖ ≤ δ) :
    ∃ a b : ℤ, |ρ * a| ≤ 1 + j * ((N ^ 2 + 1) * μ) + ρ / 2 ∧
      |ρ * b| ≤ 1 + j * ((N ^ 2 + 1) * μ) + ρ / 2 ∧ ∀ u ∈ Icc 0 (μ / 4),
        dist (x + (boxPoint ρ μ N v j a b u).2 • m, (boxPoint ρ μ N v j a b u).2)
          (boxPoint ρ μ N v j a b u) ≤ ρ / 2 + (N ^ 2 + 1) * μ * δ := by
  set G : ℝ := (N ^ 2 + 1) * μ with hG
  have hG0 : 0 ≤ G := by positivity
  have hx1 : |x.1| ≤ 1 := (le_max_left _ _).trans hx
  have hx2 : |x.2| ≤ 1 := (le_max_right _ _).trans hx
  have hm1 : |m.1| ≤ 1 := (le_max_left _ _).trans hm
  have hm2 : |m.2| ≤ 1 := (le_max_right _ _).trans hm
  have hd1 : |m.1 - v.1| ≤ δ := (le_max_left _ _).trans hδ
  have hd2 : |m.2 - v.2| ≤ δ := (le_max_right _ _).trans hδ
  have hj : 0 ≤ j * G := by positivity
  have hb : ∀ {y w : ℝ}, |y| ≤ 1 → |w| ≤ 1 →
      |ρ * round ((y + j * G * w) / ρ)| ≤ 1 + j * G + ρ / 2 := by
    intro y w hy hw
    have h1 := abs_sub_le_of_round (y := y + j * G * w) hρ
    have h2 : |y + j * G * w| ≤ 1 + j * G := by
      refine (abs_add_le _ _).trans (add_le_add hy ?_)
      rw [abs_mul, abs_of_nonneg hj]
      exact mul_le_of_le_one_right hj hw
    have h3 := abs_sub_abs_le_abs_sub (ρ * round ((y + j * G * w) / ρ)) (y + j * G * w)
    rw [abs_sub_comm] at h3
    linarith
  refine ⟨round ((x.1 + j * G * m.1) / ρ), round ((x.2 + j * G * m.2) / ρ), hb hx1 hm1,
    hb hx2 hm2, fun u hu => ?_⟩
  set a := round ((x.1 + j * G * m.1) / ρ)
  set b := round ((x.2 + j * G * m.2) / ρ)
  have ht : gridColour N a b * μ + u ∈ Icc 0 G := by
    have h1 : (gridColour N a b : ℝ) + 1 ≤ N ^ 2 := by exact_mod_cast gridColour_lt hN a b
    have h2 : (0 : ℝ) ≤ gridColour N a b := Nat.cast_nonneg _
    constructor
    · have := hu.1
      positivity
    · nlinarith [hu.2]
  set t := gridColour N a b * μ + u
  have key : ∀ {y w w' : ℝ}, |w - w'| ≤ δ →
      |y + (j * G + t) * w - (ρ * round ((y + j * G * w) / ρ) + t * w')| ≤ ρ / 2 + G * δ := by
    intro y w w' hw
    have h1 := abs_sub_le_of_round (y := y + j * G * w) hρ
    have h2 : |t * (w - w')| ≤ G * δ := by
      rw [abs_mul, abs_of_nonneg ht.1]
      exact mul_le_mul ht.2 hw (abs_nonneg _) hG0
    rw [show y + (j * G + t) * w - (ρ * round ((y + j * G * w) / ρ) + t * w') =
      y + j * G * w - ρ * round ((y + j * G * w) / ρ) + t * (w - w') by ring]
    exact (abs_add_le _ _).trans (add_le_add h1 h2)
  refine max_le (max_le ?_ ?_) ?_
  · exact key hd1
  · exact key hd2
  · rw [dist_self]
    have : 0 ≤ δ := (norm_nonneg _).trans hδ
    positivity

/-- The points of all groups of a box, with the offsets `w`. -/
def boxPoints (ρ μ : ℝ) (N n : ℕ) (v : ℕ → ℝ × ℝ) (w : ℕ → ℤ → ℤ → ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | ∃ j < n, ∃ a b : ℤ, |ρ * a| ≤ 3 / 2 ∧ |ρ * b| ≤ 3 / 2 ∧
    p = boxPoint ρ μ N (v j) j a b (w j a b)}

variable {n : ℕ} {d : ℕ → ℝ × ℝ} {w : ℕ → ℤ → ℤ → ℝ}

theorem finite_boxPoints (hρ : 0 < ρ) : (boxPoints ρ μ N n d w).Finite := by
  have h : {a : ℤ | |ρ * a| ≤ 3 / 2}.Finite := by
    refine (Set.finite_Icc (-⌈3 / 2 / ρ⌉) ⌈3 / 2 / ρ⌉).subset fun a ha => ?_
    have h1 : |(a : ℝ)| ≤ 3 / 2 / ρ := by
      rwa [le_div_iff₀ hρ, mul_comm, ← abs_of_pos hρ, ← abs_mul]
    have h2 := (abs_le.1 h1)
    have h3 := Int.le_ceil (3 / 2 / ρ)
    constructor
    · have : (-⌈3 / 2 / ρ⌉ : ℝ) ≤ a := by linarith
      exact_mod_cast this
    · have : (a : ℝ) ≤ ⌈3 / 2 / ρ⌉ := by linarith
      exact_mod_cast this
  refine (((Set.finite_Iio n).prod (h.prod h)).image fun q : ℕ × ℤ × ℤ =>
    boxPoint ρ μ N (d q.1) q.1 q.2.1 q.2.2 (w q.1 q.2.1 q.2.2)).subset ?_
  rintro _ ⟨j, hj, a, b, ha, hb, rfl⟩
  exact ⟨(j, a, b), ⟨hj, ha, hb⟩, rfl⟩

theorem pairwise_boxPoints (hN : 0 < N) (hμ : 0 < μ) (hρ : μ ≤ ρ * N) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hw : ∀ j a b, w j a b ∈ Icc 0 (μ / 4)) :
    (boxPoints ρ μ N n d w).Pairwise fun x y => μ / 2 ≤ dist x y := by
  rintro _ ⟨j, -, a, b, -, -, rfl⟩ _ ⟨j', -, a', b', -, -, rfl⟩ hne
  rcases lt_trichotomy j j' with h | rfl | h
  · exact half_le_dist_boxPoint_of_lt hN hμ (hw _ _ _) (hw _ _ _) h
  · refine half_le_dist_boxPoint hN hμ hρ (hd j) (hw _ _ _) (hw _ _ _) fun h => hne ?_
    obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    rfl
  · rw [dist_comm]
    exact half_le_dist_boxPoint_of_lt hN hμ (hw _ _ _) (hw _ _ _) h

theorem exists_net {δ : ℝ} (hδ : 0 < δ) : ∃ (n : ℕ) (d : ℕ → ℝ × ℝ), (∀ j, ‖d j‖ ≤ 1) ∧
    ∀ m : ℝ × ℝ, ‖m‖ ≤ 1 → ∃ j < n, ‖m - d j‖ ≤ δ := by
  obtain ⟨t, hts, ht, hcov⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).finite_cover_balls hδ
  refine ⟨ht.toFinset.toList.length, fun j => ht.toFinset.toList.getD j 0, fun j => ?_,
    fun m hm => ?_⟩
  · beta_reduce
    by_cases hj : j < ht.toFinset.toList.length
    · rw [List.getD_eq_getElem _ _ hj]
      have := List.getElem_mem hj
      rw [Finset.mem_toList, ht.mem_toFinset] at this
      simpa using hts this
    · rw [List.getD_eq_default _ _ (not_lt.1 hj), norm_zero]
      exact zero_le_one
  · obtain ⟨x, hx, hmx⟩ := mem_iUnion₂.1 (hcov (mem_closedBall_zero_iff.2 hm))
    obtain ⟨j, hj, hjx⟩ := List.mem_iff_getElem.1
      ((Finset.mem_toList (s := ht.toFinset)).2 (ht.mem_toFinset.2 hx))
    refine ⟨j, hj, ?_⟩
    beta_reduce
    rw [List.getD_eq_getElem _ _ hj, hjx, ← dist_eq_norm]
    exact (mem_ball.1 hmx).le

theorem boxPoint_snd_mem (hN : 0 < N) (hμ : 0 < μ) (hu : u ∈ Icc 0 (μ / 4)) (hj : j < n) :
    gridColour N a b * μ + u ∈ Icc 0 (n * ((N ^ 2 + 1) * μ)) ∧
      (boxPoint ρ μ N v j a b u).2 ∈ Icc 0 (n * ((N ^ 2 + 1) * μ)) := by
  have h1 : (gridColour N a b : ℝ) + 1 ≤ N ^ 2 := by exact_mod_cast gridColour_lt hN a b
  have h2 : (0 : ℝ) ≤ gridColour N a b := Nat.cast_nonneg _
  have h3 : (j : ℝ) + 1 ≤ n := by exact_mod_cast hj
  have h4 : 0 ≤ (N ^ 2 + 1) * μ := by positivity
  have h5 : gridColour N a b * μ + u ≤ (N ^ 2 + 1) * μ := by nlinarith [hu.2]
  have h6 : 0 ≤ gridColour N a b * μ + u := by
    have := hu.1
    positivity
  have h7 : 0 ≤ j * ((N ^ 2 + 1) * μ) := by positivity
  have h8 := mul_le_mul_of_nonneg_right h3 h4
  simp only [boxPoint]
  refine ⟨⟨h6, by linarith⟩, by linarith, by linarith⟩

theorem boxPoint_mem_closedBall (hN : 0 < N) (hμ : 0 < μ) (hv : ‖v‖ ≤ 1) (hu : u ∈ Icc 0 (μ / 4))
    (hj : j < n) (hn : n * ((N ^ 2 + 1) * μ) ≤ 1 / 4) (ha : |ρ * a| ≤ 3 / 2)
    (hb : |ρ * b| ≤ 3 / 2) : boxPoint ρ μ N v j a b u ∈ closedBall 0 (7 / 4) := by
  obtain ⟨⟨h1, h2⟩, h3, h4⟩ := boxPoint_snd_mem (ρ := ρ) (v := v) (a := a) (b := b) hN hμ hu hj
  have hv1 : |v.1| ≤ 1 := (le_max_left _ _).trans hv
  have hv2 : |v.2| ≤ 1 := (le_max_right _ _).trans hv
  have key : ∀ {y w : ℝ}, |y| ≤ 3 / 2 → |w| ≤ 1 →
      |y + (gridColour N a b * μ + u) * w| ≤ 7 / 4 := by
    intro y w hy hw
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg h1]
    nlinarith [mul_le_of_le_one_right h1 hw]
  rw [mem_closedBall_zero_iff]
  refine max_le (max_le (key ha hv1) (key hb hv2)) ?_
  rw [Real.norm_of_nonneg h3]
  linarith

/-- The offsets of one more box may be chosen so that its points are far from those of finitely many
other boxes. -/
theorem exists_offsets {M ι : Type*} [PseudoMetricSpace M] {f : ι → (ℝ × ℝ) × ℝ → M} {L e : ℝ}
    {S : ℕ} (hN : 0 < N) (hμ : 0 < μ) (he : 0 < e) (hL : 1 ≤ L)
    (hf : ∀ i, ∀ x ∈ closedBall 0 2, ∀ y ∈ closedBall 0 2,
      dist (f i x) (f i y) ≤ L * dist x y ∧ dist x y ≤ L * dist (f i x) (f i y))
    (hd : ∀ j, ‖d j‖ ≤ 1) (hn : n * ((N ^ 2 + 1) * μ) ≤ 1 / 4) {T : Finset ι}
    (hS : T.card * 125 < S) (hSμ : S * (2 * L * e) ≤ μ / 4)
    (hD : L * (L * (S * (2 * L * e)) + 2 * e) ≤ μ) {Y : ι → Set ((ℝ × ℝ) × ℝ)}
    (hY : ∀ i ∈ T, (Y i).Pairwise fun x y => μ / 2 ≤ dist x y)
    (hY' : ∀ i ∈ T, Y i ⊆ closedBall 0 2) (i : ι) :
    ∃ w : ℕ → ℤ → ℤ → ℝ, (∀ j a b, w j a b ∈ Icc 0 (μ / 4)) ∧
      ∀ i' ∈ T, ∀ x ∈ boxPoints ρ μ N n d w, ∀ y ∈ Y i', e ≤ dist (f i x) (f i' y) := by
  have hσ : 0 < 2 * L * e := by positivity
  have hoff : ∀ {s : ℕ}, s < S → s * (2 * L * e) ∈ Icc 0 (μ / 4) := fun {s} hs => by
    refine ⟨by positivity, le_trans (mul_le_mul_of_nonneg_right ?_ hσ.le) hSμ⟩
    exact_mod_cast hs.le
  have key : ∀ (j : ℕ) (a b : ℤ), ∃ s < S, j < n → |ρ * a| ≤ 3 / 2 → |ρ * b| ≤ 3 / 2 →
      ∀ i' ∈ T, ∀ y ∈ Y i', e ≤ dist (f i (boxPoint ρ μ N (d j) j a b (s * (2 * L * e))))
        (f i' y) := by
    intro j a b
    by_cases h : j < n ∧ |ρ * a| ≤ 3 / 2 ∧ |ρ * b| ≤ 3 / 2
    · obtain ⟨hj, ha, hb⟩ := h
      have hmem : ∀ s < S, boxPoint ρ μ N (d j) j a b (s * (2 * L * e)) ∈ closedBall 0 2 :=
        fun s hs => closedBall_subset_closedBall (by norm_num)
          (boxPoint_mem_closedBall hN hμ (hd j) (hoff hs) hj hn ha hb)
      have hdist : ∀ s s' : ℕ, dist (boxPoint ρ μ N (d j) j a b (s * (2 * L * e)))
          (boxPoint ρ μ N (d j) j a b (s' * (2 * L * e))) = |(s : ℝ) - s'| * (2 * L * e) := by
        intro s s'
        have hv1 : |(d j).1| ≤ 1 := (le_max_left _ _).trans (hd j)
        have hv2 : |(d j).2| ≤ 1 := (le_max_right _ _).trans (hd j)
        have h0 : 0 ≤ |(s : ℝ) - s'| * (2 * L * e) := by positivity
        have h1 : ∀ c w : ℝ, dist (c + (gridColour N a b * μ + s * (2 * L * e)) * w)
            (c + (gridColour N a b * μ + s' * (2 * L * e)) * w) =
            |(s : ℝ) - s'| * (2 * L * e) * |w| := fun c w => by
          rw [Real.dist_eq, show c + (gridColour N a b * μ + s * (2 * L * e)) * w -
            (c + (gridColour N a b * μ + s' * (2 * L * e)) * w) =
            (s - s') * (2 * L * e) * w by ring, abs_mul, abs_mul, abs_of_pos hσ]
        rw [Prod.dist_eq, Prod.dist_eq]
        simp only [boxPoint]
        rw [h1, h1, Real.dist_eq, add_sub_add_left_eq_sub, add_sub_add_left_eq_sub, ← sub_mul,
          abs_mul, abs_of_pos hσ]
        exact max_eq_right (max_le (mul_le_of_le_one_right h0 hv1)
          (mul_le_of_le_one_right h0 hv2))
      have hfar : ∀ s < S, ∀ s' < S, s ≠ s' →
          2 * e ≤ dist (f i (boxPoint ρ μ N (d j) j a b (s * (2 * L * e))))
            (f i (boxPoint ρ μ N (d j) j a b (s' * (2 * L * e)))) := by
        intro s hs s' hs' hne
        have h1 := (hf i _ (hmem s hs) _ (hmem s' hs')).2
        rw [hdist] at h1
        have h2 : (1 : ℝ) ≤ |(s : ℝ) - s'| := by
          have : (1 : ℤ) ≤ |(s : ℤ) - s'| := Int.one_le_abs (by lia)
          exact_mod_cast this
        refine le_of_mul_le_mul_left (le_trans ?_ h1) (by linarith : 0 < L)
        nlinarith [mul_le_mul_of_nonneg_right h2 hσ.le]
      have hnear : ∀ s < S, ∀ s' < S,
          dist (f i (boxPoint ρ μ N (d j) j a b (s * (2 * L * e))))
            (f i (boxPoint ρ μ N (d j) j a b (s' * (2 * L * e)))) ≤ L * (S * (2 * L * e)) := by
        intro s hs s' hs'
        refine (hf i _ (hmem s hs) _ (hmem s' hs')).1.trans ?_
        rw [hdist]
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hσ.le) (by linarith)
        have h1 : (s : ℝ) ≤ S := by exact_mod_cast hs.le
        have h2 : (s' : ℝ) ≤ S := by exact_mod_cast hs'.le
        exact abs_le.2 ⟨by linarith [(Nat.cast_nonneg s : (0 : ℝ) ≤ s)],
          by linarith [(Nat.cast_nonneg s' : (0 : ℝ) ≤ s')]⟩
      obtain ⟨s, hs, h⟩ := exists_free hS (by positivity : 0 < μ / 2) (by linarith) hY
        (fun i' hi' x hx y hy => (hf i' x (hY' i' hi' hx) y (hY' i' hi' hy)).2) hfar hnear
        (by linarith)
      exact ⟨s, hs, fun _ _ _ => h⟩
    · exact ⟨0, by lia, fun h1 h2 h3 => (h ⟨h1, h2, h3⟩).elim⟩
  choose s hs h using key
  refine ⟨fun j a b => s j a b * (2 * L * e), fun j a b => hoff (hs j a b), ?_⟩
  rintro i' hi' _ ⟨j, hj, a, b, ha, hb, rfl⟩ y hy
  exact h j a b hj ha hb i' hi' y hy

theorem boxPoints_subset (hN : 0 < N) (hμ : 0 < μ) (hd : ∀ j, ‖d j‖ ≤ 1)
    (hw : ∀ j a b, w j a b ∈ Icc 0 (μ / 4)) (hn : n * ((N ^ 2 + 1) * μ) ≤ 1 / 4) :
    boxPoints ρ μ N n d w ⊆ closedBall 0 (7 / 4) := by
  rintro _ ⟨j, hj, a, b, ha, hb, rfl⟩
  exact boxPoint_mem_closedBall hN hμ (hd j) (hw j a b) hj hn ha hb

/-- The offsets of all boxes may be chosen so that points of different boxes are far apart. -/
theorem exists_all_offsets {M ι : Type*} [PseudoMetricSpace M] [Fintype ι]
    {f : ι → (ℝ × ℝ) × ℝ → M} {L e : ℝ} {S : ℕ} (hN : 0 < N) (hμ : 0 < μ) (hρ : μ ≤ ρ * N)
    (he : 0 < e) (hL : 1 ≤ L)
    (hf : ∀ i, ∀ x ∈ closedBall 0 2, ∀ y ∈ closedBall 0 2,
      dist (f i x) (f i y) ≤ L * dist x y ∧ dist x y ≤ L * dist (f i x) (f i y))
    (hd : ∀ j, ‖d j‖ ≤ 1) (hn : n * ((N ^ 2 + 1) * μ) ≤ 1 / 4)
    (hS : Fintype.card ι * 125 < S) (hSμ : S * (2 * L * e) ≤ μ / 4)
    (hD : L * (L * (S * (2 * L * e)) + 2 * e) ≤ μ) :
    ∃ w : ι → ℕ → ℤ → ℤ → ℝ, (∀ i j a b, w i j a b ∈ Icc 0 (μ / 4)) ∧
      ∀ i i', i ≠ i' → ∀ x ∈ boxPoints ρ μ N n d (w i), ∀ y ∈ boxPoints ρ μ N n d (w i'),
        e ≤ dist (f i x) (f i' y) := by
  classical
  suffices main : ∀ T : Finset ι, ∃ w : ι → ℕ → ℤ → ℤ → ℝ,
      (∀ i j a b, w i j a b ∈ Icc 0 (μ / 4)) ∧ ∀ i ∈ T, ∀ i' ∈ T, i ≠ i' →
        ∀ x ∈ boxPoints ρ μ N n d (w i), ∀ y ∈ boxPoints ρ μ N n d (w i'),
          e ≤ dist (f i x) (f i' y) by
    obtain ⟨w, hw, h⟩ := main Finset.univ
    exact ⟨w, hw, fun i i' => h i (Finset.mem_univ _) i' (Finset.mem_univ _)⟩
  intro T
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ _ _ _ => 0, fun _ _ _ _ => ⟨le_rfl, by positivity⟩, by simp⟩
  | insert i T hi ih =>
    obtain ⟨w, hw, h⟩ := ih
    obtain ⟨w', hw', h'⟩ := exists_offsets (ρ := ρ) (Y := fun i => boxPoints ρ μ N n d (w i)) hN hμ
      he hL hf hd hn (lt_of_le_of_lt (Nat.mul_le_mul_right _ (Finset.card_le_univ T)) hS) hSμ hD
      (fun i _ => pairwise_boxPoints hN hμ hρ hd (hw i))
      (fun i _ => (boxPoints_subset hN hμ hd (hw i) hn).trans
        (closedBall_subset_closedBall (by norm_num))) i
    refine ⟨Function.update w i w', fun k j a b => ?_, fun k hk k' hk' hne => ?_⟩
    · by_cases hki : k = i
      · subst hki
        simpa using hw' j a b
      · simpa [hki] using hw k j a b
    · rcases Finset.mem_insert.1 hk with rfl | hk1 <;> rcases Finset.mem_insert.1 hk' with rfl | hk2
      · exact (hne rfl).elim
      · rw [Function.update_self, Function.update_of_ne (fun h => hne h.symm)]
        exact h' k' hk2
      · rw [Function.update_self, Function.update_of_ne hne]
        intro x hx y hy
        rw [dist_comm]
        exact h' k hk1 y hy x hx
      · rw [Function.update_of_ne (show k ≠ i from fun h => hi (h ▸ hk1)),
          Function.update_of_ne (show k' ≠ i from fun h => hi (h ▸ hk2))]
        exact h k hk1 k' hk2 hne

/-- **Points far apart that every curve meets.**  In a space with finitely many bi-Lipschitz boxes
there are points, as far apart as one likes in proportion to `r`, such that every curve that
crosses the middle plane of a box passes within `r` of one of them. -/
theorem exists_separated_hitting {M ι : Type*} [PseudoMetricSpace M] [Fintype ι]
    {f : ι → (ℝ × ℝ) × ℝ → M} {L K τ C : ℝ} (hL : 1 ≤ L)
    (hf : ∀ i, ∀ x ∈ closedBall 0 2, ∀ y ∈ closedBall 0 2,
      dist (f i x) (f i y) ≤ L * dist x y ∧ dist x y ≤ L * dist (f i x) (f i y))
    (hK : 0 ≤ K) (hτ : 0 < τ) (hC : 0 < C) :
    ∃ r₀ > 0, ∀ r ∈ Ioo 0 r₀, ∃ P : Set M, P.Finite ∧ (P.Pairwise fun p q => C * r ≤ dist p q) ∧
      (∀ p ∈ P, ∃ i, ∃ y ∈ closedBall 0 2, f i y = p) ∧
      ∀ (i : ι) (c : ℝ → (ℝ × ℝ) × ℝ) (x m : ℝ × ℝ), ‖x‖ ≤ 1 → ‖m‖ ≤ 1 →
        (∀ t ∈ Icc 0 τ, dist (c t) (x + t • m, t) ≤ K * t ^ 2) →
        ∃ t ∈ Icc 0 τ, c t ∈ closedBall 0 2 ∧ ∃ p ∈ P, dist (f i (c t)) p ≤ r := by
  set S : ℕ := 125 * Fintype.card ι + 1 with hS
  have hS1 : (1 : ℝ) ≤ S := by
    rw [hS]
    push_cast
    linarith [(Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ _)]
  have hL0 : 0 < L := by linarith
  obtain ⟨A, hA, hA0⟩ : ∃ A, A = 8 * S * L ^ 3 * C ∧ 0 < A := ⟨_, rfl, by positivity⟩
  obtain ⟨N, hNA, hN0⟩ : ∃ N : ℕ, L * A ≤ N ∧ 0 < N :=
    ⟨⌈L * A⌉₊, Nat.le_ceil _, Nat.ceil_pos.2 (by positivity)⟩
  obtain ⟨n, d, hd1, hd⟩ := exists_net (δ := 1 / (4 * L * ((N ^ 2 + 1) * A))) (by positivity)
  obtain ⟨B, hB, hB0⟩ : ∃ B, B = n * ((N ^ 2 + 1) * A) ∧ 0 ≤ B := ⟨_, rfl, by positivity⟩
  refine ⟨min (1 / 4) (min (τ / (B + 1)) (min (1 / (4 * (B + 1)))
    (1 / (4 * L * (K + 1) * (B + 1) ^ 2)))), by positivity, fun r ⟨hr, hr'⟩ => ?_⟩
  obtain ⟨hr1, hr2, hr3, hr4⟩ : r < 1 / 4 ∧ r < τ / (B + 1) ∧ r < 1 / (4 * (B + 1)) ∧
      r < 1 / (4 * L * (K + 1) * (B + 1) ^ 2) := by simpa only [lt_min_iff] using hr'
  rw [lt_div_iff₀ (by positivity)] at hr2 hr3 hr4
  obtain ⟨μ, hμ, hμ0⟩ : ∃ μ, μ = A * r ∧ 0 < μ := ⟨_, rfl, by positivity⟩
  have hBμ : n * ((N ^ 2 + 1) * μ) = B * r := by rw [hB, hμ]; ring
  have hBr : 0 ≤ B * r := by positivity
  have hBτ : B * r ≤ τ := by linarith
  have hB4 : B * r ≤ 1 / 4 := by linarith
  have hρ0 : 0 < r / L := by positivity
  have hrL : r / L ≤ r := div_le_self hr.le hL
  have hρN : μ ≤ r / L * N := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hL0, hμ]
    nlinarith
  have hKB : K * (B * r) ^ 2 ≤ r / (4 * L) := by
    have h1 : K * B ^ 2 ≤ (K + 1) * (B + 1) ^ 2 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ hB0 (by linarith) 2) (by positivity) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ r * (4 * L))
    have h3 : r * (4 * L) * (K * B ^ 2) ≤ 1 := by linarith
    rw [le_div_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h3 hr.le]
  have hL3 : L ≤ L ^ 3 := le_self_pow₀ hL (by norm_num)
  have hSC : 0 ≤ S * C * r := by positivity
  have hμ' : μ = 8 * (S * C * r * L ^ 3) := by rw [hμ, hA]; ring
  have hSL := mul_le_mul_of_nonneg_left hL3 hSC
  have hSμ : S * (2 * L * (C * r)) ≤ μ / 4 := by
    rw [hμ']
    linarith
  have hD : L * (L * (S * (2 * L * (C * r))) + 2 * (C * r)) ≤ μ := by
    have h1 : C * r * L ≤ S * C * r * L := by
      have := mul_le_mul_of_nonneg_right hS1 (by positivity : 0 ≤ C * r * L)
      linarith
    rw [hμ']
    linarith
  obtain ⟨w, hw, hww⟩ := exists_all_offsets (e := C * r) (S := S) (n := n) hN0 hμ0 hρN
    (by positivity) hL hf hd1 (hBμ.trans_le hB4) (by rw [hS]; lia) hSμ hD
  have hsub := fun i => boxPoints_subset (ρ := r / L) (n := n) hN0 hμ0 hd1 (hw i)
    (hBμ.trans_le hB4)
  have hsub' := fun i =>
    (hsub i).trans (closedBall_subset_closedBall (by norm_num : (7 / 4 : ℝ) ≤ 2))
  refine ⟨⋃ i, f i '' boxPoints (r / L) μ N n d (w i),
    finite_iUnion fun i => (finite_boxPoints hρ0).image _, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨i', y, hy, rfl⟩ := mem_iUnion.1 hq
    by_cases hi : i = i'
    · subst hi
      have h1 := pairwise_boxPoints hN0 hμ0 hρN hd1 (hw i) hx hy (fun h => hpq (by rw [h]))
      have h2 := (hf i x (hsub' i hx) y (hsub' i hy)).2
      refine le_of_mul_le_mul_left (le_trans ?_ (h1.trans h2)) hL0
      have h3 : C * r * L ≤ S * C * r * L := by
        have := mul_le_mul_of_nonneg_right hS1 (by positivity : 0 ≤ C * r * L)
        linarith
      rw [hμ']
      linarith
    · exact hww i i' hi x hx y hy
  · intro p hp
    obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 hp
    exact ⟨i, x, hsub' i hx, rfl⟩
  · intro i c x m hx hm hc
    obtain ⟨j, hj, hmj⟩ := hd m hm
    obtain ⟨a, b, ha, hb, h⟩ := exists_dist_boxPoint_le (j := j) (v := d j) hN0 hμ0 hρ0 hx hm hmj
    have hjn : j * ((N ^ 2 + 1) * μ) ≤ 1 / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) (hBμ.trans_le hB4)
      exact_mod_cast hj.le
    have hab : 1 + j * ((N ^ 2 + 1) * μ) + r / L / 2 ≤ 3 / 2 := by linarith
    set y := boxPoint (r / L) μ N (d j) j a b (w i j a b) with hy
    have hyP : y ∈ boxPoints (r / L) μ N n d (w i) := ⟨j, hj, a, b, ha.trans hab, hb.trans hab, rfl⟩
    have hy2 : y.2 ∈ Icc 0 (B * r) := by
      rw [← hBμ]
      exact (boxPoint_snd_mem hN0 hμ0 (hw i j a b) hj).2
    have hyτ : y.2 ∈ Icc 0 τ := ⟨hy2.1, hy2.2.trans hBτ⟩
    have h1 := h _ (hw i j a b)
    rw [← hy] at h1
    have h2 : (N ^ 2 + 1) * μ * (1 / (4 * L * ((N ^ 2 + 1) * A))) = r / L / 4 := by
      rw [hμ]
      field_simp
    rw [h2] at h1
    have h3 : K * y.2 ^ 2 ≤ r / L / 4 := by
      refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy2.1 hy2.2 2) hK).trans (hKB.trans_eq ?_)
      field_simp
    have h4 : dist (c y.2) y ≤ r / L := by
      linarith [dist_triangle (c y.2) (x + y.2 • m, y.2) y, hc _ hyτ]
    have h5 : c y.2 ∈ closedBall 0 2 := by
      have := mem_closedBall.1 (hsub i hyP)
      rw [mem_closedBall]
      linarith [dist_triangle (c y.2) y 0]
    refine ⟨y.2, hyτ, h5, f i y, mem_iUnion.2 ⟨i, y, hyP, rfl⟩, ?_⟩
    refine (hf i _ h5 y (hsub' i hyP)).1.trans ?_
    calc L * dist (c y.2) y ≤ L * (r / L) := mul_le_mul_of_nonneg_left h4 hL0.le
      _ = r := by field_simp

end FurtherProofs.TautFoliation
