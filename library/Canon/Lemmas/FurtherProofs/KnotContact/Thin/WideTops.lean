/-
Discs between wide slices of a thin knot.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.BoundaryAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ChordAngles
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.Trails

/-!
# Discs between wide slices

A disc over a thin knot without a turn joins its top to chords at most one slice away.  If it has
one end only, and both chords lie at wide slices, then they are equal, as no strand moves.

## Main results

* `KnotContact.Thin.eq_top_of_wide`: a disc between two wide slices with one end.
* `KnotContact.Thin.arcChange_eq_zero`: the covector does not turn along the arcs of a cylinder.
-/

open scoped Topology

noncomputable section

namespace KnotContact.Thin

open Compactness (Chord stripCylinder mem_unitConormal)

section

variable {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {c c' : Chord (conormalCone K)}
  {f f' : S.FramedChord}

/-- Two chords of a knot are equal if the coordinates of their ends on the knot differ by whole
turns. -/
theorem eq_of_ends (hf : f.IsOver (stripCylinder (c, false)))
    (hf' : f'.IsOver (stripCylinder (c', false))) {a b : Fin 3 → ℤ}
    (hl : (f'.left + turns a) 0 = f.left 0) (hr : (f.right + turns b) 0 = f'.right 0) : c' = c := by
  have hK (s : ℝ) (q : ℤ) : K 0 (s + 2 * Real.pi * q) = K 0 s := by
    rw [mul_comm]
    exact (K.periodic 0).int_mul q s
  obtain ⟨h1, h2⟩ := torusPoint_ends hf
  obtain ⟨h3, h4⟩ := torusPoint_ends hf'
  have h5 : c'.start.1 = c.start.1 := by
    rw [← congrArg Prod.fst h1, ← congrArg Prod.fst h3]
    exact (congrArg (K 0) hr.symm).trans (hK _ _)
  have h6 : c'.length • c'.start.2 = c.length • c.start.2 := by
    have h7 : (reebFlow c'.length c'.start).1 = (reebFlow c.length c.start).1 := by
      rw [← congrArg Prod.fst h2, ← congrArg Prod.fst h4]
      exact (hK _ _).symm.trans (congrArg (K 0) hl)
    simpa [reebFlow, h5] using h7
  have h7 : c'.length = c.length := by
    simpa [norm_smul, c.norm_start, c'.norm_start, abs_of_pos c.length_pos,
      abs_of_pos c'.length_pos] using congrArg norm h6
  rw [h7] at h6
  exact Chord.ext (Prod.ext h5 (smul_right_injective Space c.length_pos.ne' h6)) h7

end

/-- Two wide slices at most one step apart are equal. -/
theorem eq_of_wide {m : ℕ} (hm : 0 < m) {y y' : ℝ} (hy : Real.sin (2 * m * y) = 0)
    (hy' : Real.sin (2 * m * y') = 0) (hc : ¬ Real.cos (2 * m * y) < 0)
    (hc' : ¬ Real.cos (2 * m * y') < 0) (h : |y' - y| ≤ Real.pi / (2 * m)) : y' = y := by
  have key {x : ℝ} (hx : Real.sin (2 * m * x) = 0) (hx' : ¬ Real.cos (2 * m * x) < 0) :
      ∃ a : ℤ, a * (2 * Real.pi) = 2 * m * x := by
    refine (Real.cos_eq_one_iff _).1 ((Real.sin_eq_zero_iff_cos_eq.1 hx).resolve_right fun h => ?_)
    rw [h] at hx'
    norm_num at hx'
  obtain ⟨a, ha⟩ := key hy hc
  obtain ⟨b, hb⟩ := key hy' hc'
  have hm' : (0 : ℝ) < 2 * m := by positivity
  have h1 : |((b - a : ℤ) : ℝ) * (2 * Real.pi)| ≤ Real.pi := by
    rw [le_div_iff₀ hm', ← abs_of_pos hm', ← abs_mul] at h
    rwa [show ((b - a : ℤ) : ℝ) * (2 * Real.pi) = (y' - y) * (2 * m) by
      push_cast
      linear_combination hb - ha]
  have h2 : b - a = 0 := by
    by_contra h2
    have h3 : (1 : ℝ) ≤ |((b - a : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h1
    nlinarith [Real.pi_pos]
  obtain rfl : b = a := by omega
  exact mul_left_cancel₀ hm'.ne' (hb.symm.trans ha)

/-- The coordinates of the left ends of the chords of a thin knot lie at the slices. -/
theorem IsSteep.eventually_sin_left {n m : ℕ} (C : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ {ρ : Equiv.Perm (Fin n)} {r z : Fin n → ℝ → ℝ}, IsSteep m C ρ r z →
      ∀ (K : SpaceKnot) (p : Space) (i₀ : Fin n),
      (∀ a, K 0 a = point r z ε i₀ (n * a)) →
      ∀ (S : LinkCoordinates K p) (c : Chord (conormalCone K)) (f : S.FramedChord),
      f.IsOver (stripCylinder (c, false)) → Real.sin (2 * m * (n * f.left 0)) = 0 := by
  filter_upwards [IsSteep.eventually_sin_eq_zero C] with ε hε ρ r z h K p i₀ hK S c f hf
  exact hε h K i₀ hK ⟨c.start, c.length, c.length_pos, mem_unitConormal c.start_mem c.norm_start,
    mem_unitConormal c.finish_mem c.norm_start⟩ _ (.inr (congrArg Prod.fst (torusPoint_ends hf).2))

/-- A disc between two wide slices with one end is the cylinder: its end is its top. -/
theorem eq_top_of_wide {K : SpaceKnot} {p : Space} {S : LinkCoordinates K p} {n m : ℕ} (hm : 0 < m)
    (hn : 0 < n) {F : Chord (conormalCone K) → S.FramedChord}
    (hF : ∀ c, (F c).IsOver (stripCylinder (c, false)))
    (hs : ∀ c, Real.sin (2 * m * (n * (F c).left 0)) = 0) {c : Chord (conormalCone K)}
    {e : Fin 1 → Chord (conormalCone K)} {A : Fin 2 → Fin 3 → ℤ} {s t : Fin 2 → Fin 3 → ℝ}
    (hs' : s = Fin.cons (F c).left (fun i => (F (e i)).right))
    (ht' : t = (fun j => (Fin.snoc (fun i => (F (e i)).left) (F c).right : Fin 2 → Fin 3 → ℝ) j +
      turns (A j)))
    (h0 : ∑ j, n * (t j 0 - s j 0) = 0)
    (h1 : ∀ i, |∑ j ∈ Finset.Iic i, n * (t j 0 - s j 0)| ≤ Real.pi / (2 * m))
    (hc : ¬ Real.cos (2 * m * (n * (F c).left 0)) < 0)
    (he : ¬ Real.cos (2 * m * (n * (F (e 0)).left 0)) < 0) : e 0 = c := by
  have hs0 : s 0 = (F c).left := by rw [hs']; rfl
  have hs1 : s 1 = (F (e 0)).right := by rw [hs']; rfl
  have ht0 : t 0 = (F (e 0)).left + turns (A 0) := by rw [ht']; rfl
  have ht1 : t 1 = (F c).right + turns (A 1) := by rw [ht']; rfl
  have h2 : 2 * m * (n * t 0 0) =
      2 * m * (n * (F (e 0)).left 0) + (2 * m * n * A 0 0 : ℤ) * (2 * Real.pi) := by
    rw [ht0]
    simp [turns]
    ring
  have h3 : |n * t 0 0 - n * s 0 0| ≤ Real.pi / (2 * m) := by
    simpa [show Finset.Iic (0 : Fin 2) = {0} from rfl, mul_sub] using h1 0
  have h4 : n * t 0 0 = n * s 0 0 := by
    refine eq_of_wide hm ?_ ?_ ?_ ?_ h3
    · rw [hs0, hs]
    · rw [h2, Real.sin_add_int_mul_two_pi, hs]
    · rwa [hs0]
    · rwa [h2, Real.cos_add_int_mul_two_pi]
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h5 : t 0 0 = s 0 0 := mul_left_cancel₀ hn' h4
  have h6 : t 1 0 = s 1 0 := by
    rw [Fin.sum_univ_two, h5, sub_self, mul_zero, zero_add] at h0
    exact sub_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hn')
  refine eq_of_ends (hF c) (hF (e 0)) (a := A 0) (b := A 1) ?_ ?_
  · rw [← ht0, h5, hs0]
  · rw [← ht1, h6, hs1]

section

variable {X : Type} {Θ : (Fin 3 → ℝ) → ℝ} {φ : ℤ × ℤ →+ ℝ} {left right : X → Fin 3 → ℝ} {c : X}
  {e : Fin 1 → X} {A : Fin 2 → Fin 3 → ℤ}

/-- The covector does not turn along the arcs of a disc with its top as the only end. -/
theorem arcChange_eq_zero (hΘ : ∀ v n, Θ (v + turns n) = Θ v + φ (n 0, n 1))
    (hφ : ∀ x, ∃ q : ℤ, φ x = q * (2 * Real.pi)) (he : ∀ i, e i = c) {j : Fin 2}
    (h : |arcChange Θ left right c e A j| < 1) : arcChange Θ left right c e A j = 0 := by
  obtain ⟨q, hq⟩ := hφ (A j 0, A j 1)
  have h1 : arcChange Θ left right c e A j = q * (2 * Real.pi) := by
    obtain rfl : e = fun _ => c := funext he
    rw [← hq]
    fin_cases j <;> simp [arcChange, hΘ, Fin.snoc]
  rw [h1] at h ⊢
  have h2 : q = 0 := by
    by_contra h2
    have h3 : (1 : ℝ) ≤ |(q : ℝ)| := by exact_mod_cast Int.one_le_abs h2
    rw [abs_mul, abs_of_pos Real.two_pi_pos] at h
    nlinarith [Real.pi_gt_three]
  simp [h2]

end

end KnotContact.Thin
