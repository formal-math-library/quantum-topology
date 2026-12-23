/-
The lengths of the chords of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.DiscLengths
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.OneCycle

/-!
# The lengths of the chords of a thin knot

A short chord of a thin knot is as long as its strands are far apart, a long one is nearly a
diameter of the circle.  So there is a bound for the number of the ends of discs that join short
chords, or long ones, which depends only on the size of the strands and on their distances.

## Main results

* `KnotContact.Thin.IsSteep.eventually_length`: the lengths of the chords.
* `KnotContact.Thin.IsSteep.eventually_sum_length_le`: the lengths at the ends of a disc.
* `KnotContact.Thin.exists_card_ends_le`: the number of ends.
-/

open Set Braid.ClosedBraid
open scoped ContDiff Topology

noncomputable section

namespace KnotContact.Thin

open Compactness

variable {n m : ℕ}

/-- The length of a vector across the circle is at most the sum of its coordinates. -/
theorem norm_cyl_le (a : ℝ × ℝ) (t : ℝ) : ‖cyl a t‖ ≤ |a.1| + |a.2| := by
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_cyl_sq, ← sq_abs a.1, ← sq_abs a.2]
  nlinarith [mul_nonneg (abs_nonneg a.1) (abs_nonneg a.2)]

/-- The length of a vector across the circle is at least half the sum of its coordinates. -/
theorem le_norm_cyl (a : ℝ × ℝ) (t : ℝ) : (|a.1| + |a.2|) / 2 ≤ ‖cyl a t‖ := by
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).1 ?_
  rw [norm_cyl_sq, ← sq_abs a.1, ← sq_abs a.2]
  nlinarith [sq_nonneg (|a.1| - |a.2|), sq_nonneg (|a.1|), sq_nonneg (|a.2|)]

/-- The length of a vector across the circle is at least its radial coordinate. -/
theorem abs_fst_le_norm_cyl (a : ℝ × ℝ) (t : ℝ) : |a.1| ≤ ‖cyl a t‖ := by
  refine (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_cyl_sq, sq_abs]
  nlinarith [sq_nonneg a.2]

/-- **The lengths of the chords of a thin knot.** -/
theorem IsSteep.eventually_length (hm : 0 < m) (C g D : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      (∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D) →
      (∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|) →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ c : Chord (conormalCone K), g / 2 * ε ≤ c.length ∧
        if c.length < 1 then c.length ≤ 4 * D * ε else |c.length - 2| ≤ 4 * D * ε := by
  have h0 (b : ℝ) : ∀ᶠ ε : ℝ in 𝓝[>] 0, b * ε < 1 :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_lt_const one_pos
  filter_upwards [IsSteep.eventually_exists_name hm C, self_mem_nhdsWithin, h0 (4 * D), h0 (g / 2)]
    with ε h1 hε h2 h3 ρ r z h hD hs K hK c
  replace hε : 0 < ε := hε
  obtain ⟨x, hx, hx'⟩ := h1 h K hK ⟨c.start, c.length, c.length_pos,
    mem_unitConormal c.start_mem c.norm_start, mem_unitConormal c.finish_mem c.norm_start⟩
  have hl : c.length = ‖x.finish r z ε - x.start r z ε‖ := by
    rw [← hx, ← hx']
    simp [ReebChord.finish, reebFlow, norm_smul, c.norm_start, abs_of_pos c.length_pos]
  rcases x with ⟨k, ⟨⟨i, j⟩, hp⟩⟩ | ⟨k, i, j⟩
  · simp only [ChordName.start, ChordName.finish, point_sub_point] at hl
    set t := k * (Real.pi / (2 * m))
    have h4 := le_norm_cyl (ε * (r j t - r i t), ε * (z j t - z i t)) t
    have h5 := norm_cyl_le (ε * (r j t - r i t), ε * (z j t - z i t)) t
    rw [← hl] at h4 h5
    simp only [abs_mul, abs_of_pos hε] at h4 h5
    have h6 : |r j t - r i t| ≤ 2 * D := (abs_sub _ _).trans (by linarith [(hD i t).1, (hD j t).1])
    have h7 : |z j t - z i t| ≤ 2 * D := (abs_sub _ _).trans (by linarith [(hD i t).2, (hD j t).2])
    have h8 : c.length ≤ 4 * D * ε := by nlinarith
    refine ⟨?_, ?_⟩
    · nlinarith [hs j i t (Ne.symm hp)]
    · rwa [if_pos (h8.trans_lt h2)]
  · simp only [ChordName.start, ChordName.finish, point_add_pi_sub_point] at hl
    set t := k * (Real.pi / (2 * m))
    have h4 := norm_cyl_le (-(2 + ε * r i t + ε * r j (t + Real.pi)),
      ε * (z j (t + Real.pi) - z i t)) t
    have h5 := abs_fst_le_norm_cyl (-(2 + ε * r i t + ε * r j (t + Real.pi)),
      ε * (z j (t + Real.pi) - z i t)) t
    rw [← hl] at h4 h5
    simp only [abs_mul, abs_of_pos hε, abs_neg] at h4 h5
    have h6 := h.pos i t
    have h7 := h.pos j (t + Real.pi)
    have h8 := (abs_le.1 (hD i t).1).2
    have h9 := (abs_le.1 (hD j (t + Real.pi)).1).2
    have h10 : |z j (t + Real.pi) - z i t| ≤ 2 * D :=
      (abs_sub _ _).trans (by linarith [(hD i t).2, (hD j (t + Real.pi)).2])
    rw [abs_of_pos (by positivity)] at h4 h5
    have h11 : 2 ≤ c.length := by nlinarith [mul_pos hε h6, mul_pos hε h7]
    refine ⟨by linarith, ?_⟩
    rw [if_neg (by linarith), abs_of_nonneg (by linarith)]
    nlinarith

/-- **The lengths at the ends of a disc over a thin knot.**  The chords at its finite punctures are
together at most as long as that at infinity, and at most one of them is long. -/
theorem IsSteep.eventually_sum_length_le (hm : 0 < m) (C : ℝ) {k₀ : ℝ → ℝ}
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (c : Chord (conormalCone K)) (k : ℕ)
      (e : Fin k → Chord (conormalCone K)) (x : Fin k → ℝ) (u : ℂ → Phase),
      IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
        (stripCylinder (c, false)) (fun i => stripCylinder (e i, false)) →
      ∑ i, (e i).length ≤ c.length ∧ ∀ i j, 1 ≤ (e i).length → 1 ≤ (e j).length → i = j := by
  have h0 : ∀ᶠ ε : ℝ in 𝓝[>] 0, 4 * C * ε < 1 / 4 :=
    ((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp) |>.mono_left
      nhdsWithin_le_nhds).eventually_lt_const (by norm_num)
  filter_upwards [IsSteep.eventually_exists_chords hm C, h0, IsSteep.eventually_length hm C 0 C]
    with ε hε h1 h2 ρ r z h K hK c k e x u hu
  replace h2 := h2 h h.abs_le (fun i j θ _ => by positivity) K hK
  have h3 := hu.sum_length_le (hε h (hK.sameCycle h.toIsConfLoop) K hK).1 hk hk₀
  refine ⟨h3, fun i j hi hj => ?_⟩
  by_contra hij
  have h4 := (Finset.sum_le_univ_sum_of_nonneg (s := {i, j})
    fun i => (e i).length_pos.le).trans h3
  have h5 := (h2 (e i)).2
  have h6 := (h2 (e j)).2
  have h7 := (h2 c).2
  rw [Finset.sum_pair hij] at h4
  rw [if_neg hi.not_gt, abs_le] at h5
  rw [if_neg hj.not_gt, abs_le] at h6
  rw [if_neg (by linarith), abs_le] at h7
  linarith

/-- **The number of ends.**  If short chords, or one long chord and short ones, are together at most
as long as one chord of their kind, then they are few. -/
theorem exists_card_ends_le {g : ℝ} (hg : 0 < g) (D : ℝ) : ∃ M : ℕ, ∀ {n m : ℕ}
    (_ : 0 < m) (C : ℝ), ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ},
      IsSteep m C ρ r z → (∀ i θ, |r i θ| ≤ D ∧ |z i θ| ≤ D) →
      (∀ i j θ, i ≠ j → g ≤ |r i θ - r j θ| + |z i θ - z j θ|) →
      ∀ K : SpaceKnot, IsKnot r z ε K → ∀ (c : Chord (conormalCone K)) (k : ℕ)
      (e : Fin k → Chord (conormalCone K)), ∑ i, (e i).length ≤ c.length →
      (c.length < 1 ∨ ∃ i, 1 ≤ (e i).length) → k ≤ M := by
  refine ⟨⌈16 * D / g⌉₊ + 1, fun hm C => ?_⟩
  filter_upwards [IsSteep.eventually_length hm C g D, self_mem_nhdsWithin]
    with ε h1 hε ρ r z h hD hs K hK c k e he hc
  replace hε : 0 < ε := hε
  replace h1 := h1 h hD hs K hK
  have key (s : Finset (Fin k)) : s.card * (g / 2 * ε) ≤ ∑ i ∈ s, (e i).length := by
    rw [← nsmul_eq_mul]
    exact Finset.card_nsmul_le_sum _ _ _ fun i _ => (h1 (e i)).1
  have h2 : (k : ℝ) - 1 ≤ 16 * D / g := by
    rw [le_div_iff₀ hg]
    refine le_of_mul_le_mul_right ?_ hε
    obtain hc | ⟨i, hi⟩ := hc
    · have h3 := (key Finset.univ).trans he
      have h4 := (h1 c).2
      rw [if_pos hc] at h4
      rw [Finset.card_univ, Fintype.card_fin] at h3
      nlinarith [mul_pos hg hε, c.length_pos]
    · have h3 := key (Finset.univ.erase i)
      have h4 := Finset.add_sum_erase Finset.univ (fun i => (e i).length) (Finset.mem_univ i)
      have h5 := (h1 c).2
      have h6 := (h1 (e i)).2
      have h7 : 0 ≤ ∑ j ∈ Finset.univ.erase i, (e j).length :=
        Finset.sum_nonneg fun j _ => (e j).length_pos.le
      rw [if_neg (by linarith), abs_le] at h5 h6
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        Nat.cast_sub i.pos, Nat.cast_one] at h3
      linarith
  have h3 := Nat.le_ceil (16 * D / g)
  exact_mod_cast (show (k : ℝ) ≤ (⌈16 * D / g⌉₊ + 1 : ℕ) by push_cast; linarith)

end KnotContact.Thin
