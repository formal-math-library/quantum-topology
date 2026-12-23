/-
Piercings of two triangles of a family of points, and their behaviour under small changes.
-/
import Canon.Lemmas.Hyperbolic.CuspLink.Finiteness
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Algebra.GroupWithZero

/-!
# Piercings of two triangles, with any common vertices

For two triangles of a family of points, no side of one meeting a side of the other, the sides
of either that pierce the other have the parity of the common vertices at which the links cross.
Whether a geodesic pierces a triangle or two segments of a link cross is stable when no side is
met, and segments whose four chords point the same way do not cross.

## Main results

* `PlanarPolygon.piercings_add_eq_crossings`: the parity.
* `PlanarPolygon.not_cellCross_of_re_pos`: chords pointing one way.
* `PlanarPolygon.eventually_not_pierces`: stability.
-/

open Complex Finset Filter
open FareySet.Developing (hdet hdet_swap hdet_self)
open scoped Real Topology

namespace PlanarPolygon

/-- Piercing does not depend on the vertex of the triangle taken first. -/
theorem pierces_rotate {C : Type*} (W : C → ℂ × ℂ) (p q : ℂ × ℂ) (B : Fin 3 → C) (j : Fin 3) :
    Pierces p q (W (B j)) (W (B (j + 1))) (W (B (j + 2))) ↔
      Pierces p q (W (B 0)) (W (B 1)) (W (B 2)) := by
  fin_cases j
  · exact Iff.rfl
  · exact ⟨fun h => Pierces.rotate (Pierces.rotate h), fun h => Pierces.rotate h⟩
  · exact ⟨fun h => Pierces.rotate h, fun h => Pierces.rotate (Pierces.rotate h)⟩

/-- The vector from a point to itself vanishes. -/
theorem chordAt_self (v a : ℂ × ℂ) : chordAt v a a = 0 := by
  simp [chordAt, hdet_self]

/-- The chord backwards. -/
theorem chordAt_swap (v a b : ℂ × ℂ) : chordAt v b a = -chordAt v a b := by
  simp only [chordAt, hdet_swap a b, mul_comm (hdet v b), neg_div]

/-- Chords add up. -/
theorem chordAt_add {v a b c : ℂ × ℂ} (ha : hdet v a ≠ 0) (hb : hdet v b ≠ 0)
    (hc : hdet v c ≠ 0) : chordAt v a b + chordAt v b c = chordAt v a c := by
  simp only [chordAt]
  field_simp
  simp only [hdet]
  ring

/-- Two segments with a common end do not cross. -/
theorem not_linkCrosses_of_eq {v a b c d : ℂ × ℂ} (h : a = c ∨ b = c ∨ b = d ∨ a = d) :
    ¬ LinkCrosses v a b c d := by
  unfold LinkCrosses CellCross
  rcases h with rfl | rfl | rfl | rfl <;>
    simp [chordAt_self, wedge]

/-- Crossing is symmetric in the two segments. -/
theorem linkCrosses_comm {v a b c d : ℂ × ℂ} :
    LinkCrosses v c d a b ↔ LinkCrosses v a b c d := by
  have flip : ∀ a b c d : ℂ, CellCross a b c d → CellCross (-a) (-d) (-c) (-b) := by
    intro a b c d h
    have e : ∀ u w : ℂ, wedge (-u) (-w) = -wedge w u := fun u w => by simp [wedge]; ring
    simp only [CellCross, e, neg_pos, neg_lt_zero]
    rcases h with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inr ⟨h4, h3, h2, h1⟩
    · exact Or.inl ⟨h4, h3, h2, h1⟩
  have key : ∀ a b c d : ℂ × ℂ, LinkCrosses v a b c d → LinkCrosses v c d a b := by
    intro a b c d h
    unfold LinkCrosses at *
    rw [chordAt_swap v a c, chordAt_swap v a d, chordAt_swap v b d, chordAt_swap v b c]
    exact flip _ _ _ _ h
  exact ⟨key c d a b, key a b c d⟩

variable {C : Type*} (W : C → ℂ × ℂ) {A B : Fin 3 → C}

/-- **Two triangles.**  If no side of one meets a side of the other, the piercings and the
crossings at common vertices agree modulo two. -/
theorem piercings_add_eq_crossings (hA : Function.Injective A) (hB : Function.Injective B)
    (hne : ∀ i j, A i ≠ B j → hdet (W (A i)) (W (B j)) ≠ 0)
    (hcr : ∀ i j, A i ≠ B j → A i ≠ B (j + 1) → A (i + 1) ≠ B j → A (i + 1) ≠ B (j + 1) →
      arg (cr (W (A i)) (W (A (i + 1))) (W (B j)) (W (B (j + 1)))) ≠ π) :
    ∑ i, ind (Pierces (W (A i)) (W (A (i + 1))) (W (B 0)) (W (B 1)) (W (B 2))) +
      ∑ j, ind (Pierces (W (B j)) (W (B (j + 1))) (W (A 0)) (W (A 1)) (W (A 2))) =
    ∑ i, ∑ j, ind (A i = B j ∧ LinkCrosses (W (A i)) (W (A (i + 1))) (W (A (i + 2)))
      (W (B (j + 1))) (W (B (j + 2)))) := by
  by_cases hsh : ∃ i j, A i = B j
  · obtain ⟨i, j, hij⟩ := hsh
    have hv : hdet (W (A i)) (W (B j)) = 0 := by rw [hij, hdet_self]
    have tri : ∀ k : Fin 3, k = i ∨ k = i + 1 ∨ k = i + 2 := by
      fin_cases i <;> decide
    have trj : ∀ k : Fin 3, k = j ∨ k = j + 1 ∨ k = j + 2 := by
      fin_cases j <;> decide
    have f3 : ∀ k : Fin 3, k + 1 + 1 = k + 2 ∧ k + 2 + 1 = k ∧ k + 1 ≠ k ∧ k + 2 ≠ k ∧
        k + 2 ≠ k + 1 ∧ k + 1 + 2 = k ∧ k + 2 + 2 = k + 1 := by decide
    -- only the sides away from the common vertex can pierce
    have hpA : ∀ k, k ≠ i + 1 →
        ¬ Pierces (W (A k)) (W (A (k + 1))) (W (B 0)) (W (B 1)) (W (B 2)) := by
      intro k hk
      rw [← pierces_rotate W _ _ B j]
      refine not_pierces_of_hdet_eq_zero ?_
      rcases tri k with rfl | rfl | rfl
      · exact Or.inl hv
      · exact absurd rfl hk
      · rw [(f3 i).2.1]; exact Or.inr (Or.inr (Or.inr (Or.inl hv)))
    have hv' : hdet (W (B j)) (W (A i)) = 0 := by rw [hij, hdet_self]
    have hpB : ∀ k, k ≠ j + 1 →
        ¬ Pierces (W (B k)) (W (B (k + 1))) (W (A 0)) (W (A 1)) (W (A 2)) := by
      intro k hk
      rw [← pierces_rotate W _ _ A i]
      refine not_pierces_of_hdet_eq_zero ?_
      rcases trj k with rfl | rfl | rfl
      · exact Or.inl hv'
      · exact absurd rfl hk
      · rw [(f3 j).2.1]; exact Or.inr (Or.inr (Or.inr (Or.inl hv')))
    rw [Fintype.sum_eq_single (i + 1) fun k hk => ind_not (hpA k hk),
      Fintype.sum_eq_single (j + 1) fun k hk => ind_not (hpB k hk),
      ← pierces_rotate W _ _ B j, ← pierces_rotate W _ _ A i, (f3 i).1, (f3 j).1]
    by_cases hone : ∀ k l, A k = B l → k = i ∧ l = j
    · rw [Fintype.sum_eq_single i, Fintype.sum_eq_single j]
      · have hn : ∀ k l, k ≠ i ∨ l ≠ j → A k ≠ B l := fun k l h e => by
          obtain ⟨rfl, rfl⟩ := hone k l e
          tauto
        have c := fun k l h => hne k l (hn k l h)
        have hvA : hdet (W (A i)) (W (B (j + 1))) ≠ 0 := c _ _ (Or.inr (f3 j).2.2.1)
        have hvA' : hdet (W (A i)) (W (B (j + 2))) ≠ 0 := c _ _ (Or.inr (f3 j).2.2.2.1)
        have hvB : hdet (W (A i)) (W (A (i + 1))) ≠ 0 := by
          have := c _ j (Or.inl (f3 i).2.2.1)
          rw [← hij, hdet_swap] at this
          exact neg_ne_zero.mp this
        have hvB' : hdet (W (A i)) (W (A (i + 2))) ≠ 0 := by
          have := c _ j (Or.inl (f3 i).2.2.2.1)
          rw [← hij, hdet_swap] at this
          exact neg_ne_zero.mp this
        have g : ∀ k l, (k ≠ i ∨ l ≠ j) → (k ≠ i ∨ l + 1 ≠ j) → (k + 1 ≠ i ∨ l ≠ j) →
            (k + 1 ≠ i ∨ l + 1 ≠ j) →
            arg (cr (W (A k)) (W (A (k + 1))) (W (B l)) (W (B (l + 1)))) ≠ π :=
          fun k l h1 h2 h3 h4 => hcr k l (hn _ _ h1) (hn _ _ h2) (hn _ _ h3) (hn _ _ h4)
        obtain ⟨-, -, i1, i2, -, -, -⟩ := f3 i
        obtain ⟨-, -, j1, j2, -, -, -⟩ := f3 j
        simp only [← hij, true_and]
        refine piercings_eq_linkCrosses hvB hvB' hvA hvA' (c _ _ (Or.inl i1)) (c _ _ (Or.inl i1))
          (c _ _ (Or.inl i2)) (c _ _ (Or.inl i2)) ?_ ?_ ?_ ?_ ?_
        · simpa [(f3 i).1, (f3 j).1] using g (i + 1) (j + 1) (Or.inl i1) (Or.inl i1)
            (Or.inl (by rw [(f3 i).1]; exact i2)) (Or.inl (by rw [(f3 i).1]; exact i2))
        · simpa [(f3 i).1, ← hij] using g (i + 1) j (Or.inl i1) (Or.inl i1)
            (Or.inl (by rw [(f3 i).1]; exact i2)) (Or.inl (by rw [(f3 i).1]; exact i2))
        · simpa [(f3 i).1, (f3 j).2.1, ← hij] using g (i + 1) (j + 2) (Or.inl i1) (Or.inl i1)
            (Or.inl (by rw [(f3 i).1]; exact i2)) (Or.inl (by rw [(f3 i).1]; exact i2))
        · rw [← cr_swap]
          simpa [(f3 j).1, ← hij] using g i (j + 1) (Or.inr j1)
            (Or.inr (by rw [(f3 j).1]; exact j2)) (Or.inl i1) (Or.inl i1)
        · rw [← cr_swap]
          simpa [(f3 i).2.1, (f3 j).1] using g (i + 2) (j + 1) (Or.inl i2) (Or.inl i2)
            (Or.inr j1) (Or.inr (by rw [(f3 j).1]; exact j2))
      · exact fun l hl => ind_not fun h => hl (hone _ _ h.1).2
      · exact fun k hk => Finset.sum_eq_zero fun l _ => ind_not fun h => hk (hone _ _ h.1).1
    · -- two common vertices: nothing pierces and nothing crosses
      push Not at hone
      obtain ⟨k, l, hkl, hne'⟩ := hone
      have hk : k ≠ i := fun h => hne' h (hB (by rw [← hkl, h, hij]))
      have hl : l ≠ j := fun h => hk (hA (by rw [hkl, h, hij]))
      have hz : hdet (W (A k)) (W (B l)) = 0 := by rw [hkl, hdet_self]
      have hz' : hdet (W (B l)) (W (A k)) = 0 := by rw [hkl, hdet_self]
      rw [ind_not, ind_not, zero_add, Finset.sum_eq_zero fun s _ => Finset.sum_eq_zero fun t _ => ?_]
      · refine ind_not fun ⟨hst, hcross⟩ => ?_
        obtain ⟨s', t', hs, ht, he⟩ : ∃ s' t', s' ≠ s ∧ t' ≠ t ∧ A s' = B t' := by
          by_cases hsi : s = i
          · subst hsi
            refine ⟨k, l, hk, ?_, hkl⟩
            rw [show t = j from hB (hst.symm.trans hij)]
            exact hl
          · exact ⟨i, j, Ne.symm hsi, fun h => hsi (hA (hst.trans (by rw [← h, ← hij]))), hij⟩
        have o : ∀ u w : Fin 3, u ≠ w → u = w + 1 ∨ u = w + 2 := by decide
        refine not_linkCrosses_of_eq ?_ hcross
        rcases o s' s hs with rfl | rfl <;> rcases o t' t ht with rfl | rfl
        · exact Or.inl (congrArg W he)
        · exact Or.inr (Or.inr (Or.inr (congrArg W he)))
        · exact Or.inr (Or.inl (congrArg W he))
        · exact Or.inr (Or.inr (Or.inl (congrArg W he)))
      · refine not_pierces_of_hdet_eq_zero ?_
        rcases trj l with rfl | rfl | rfl
        · exact absurd rfl hl
        · rcases tri k with rfl | rfl | rfl
          · exact absurd rfl hk
          · exact Or.inr (Or.inl hz')
          · exact Or.inr (Or.inr (Or.inl hz'))
        · rcases tri k with rfl | rfl | rfl
          · exact absurd rfl hk
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz'))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz'))))
      · refine not_pierces_of_hdet_eq_zero ?_
        rcases tri k with rfl | rfl | rfl
        · exact absurd rfl hk
        · rcases trj l with rfl | rfl | rfl
          · exact absurd rfl hl
          · exact Or.inr (Or.inl hz)
          · exact Or.inr (Or.inr (Or.inl hz))
        · rcases trj l with rfl | rfl | rfl
          · exact absurd rfl hl
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hz))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hz))))
  · push Not at hsh
    refine (sum_piercings_eq_zero (fun i => W (A i)) (fun i => W (B i))
      (fun i j => hne i j (hsh i j))
      (fun i j => hcr i j (hsh _ _) (hsh _ _) (hsh _ _) (hsh _ _))).trans ?_
    exact (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
      ind_not fun h => hsh i j h.1).symm

/-- Chords that point the same way bound no crossing. -/
theorem not_cellCross_of_re_pos {a b c d : ℂ} (hp : a + c = b + d) (h1 : 0 < (b / a).re)
    (h2 : 0 < (c / b).re) (h3 : 0 < (d / c).re) (h4 : 0 < (a / d).re) :
    ¬ CellCross a b c d := by
  have bound : ∀ {u v : ℂ}, 0 < (v / u).re → NotOpposite u v ∧ |angle u v| < π / 2 := by
    intro u v h
    have hu : u ≠ 0 := fun e => by simp [e] at h
    have hv : v ≠ 0 := fun e => by simp [e] at h
    have := abs_arg_lt_pi_div_two_iff.mpr (Or.inl h)
    refine ⟨⟨hu, hv, fun e => ?_⟩, this⟩
    rw [angle] at e
    rw [e, abs_of_pos Real.pi_pos] at this
    linarith [Real.pi_pos]
  obtain ⟨n1, b1⟩ := bound h1
  obtain ⟨n2, b2⟩ := bound h2
  obtain ⟨n3, b3⟩ := bound h3
  obtain ⟨n4, b4⟩ := bound h4
  obtain ⟨k, hk, ho⟩ := cell hp n1 n2 n3 n4
  rw [abs_lt] at b1 b2 b3 b4
  have k1 : (-1 : ℝ) < k := by nlinarith [Real.pi_pos]
  have k2 : (k : ℝ) < 1 := by nlinarith [Real.pi_pos]
  have k1' : (-1 : ℤ) < k := by exact_mod_cast k1
  have k2' : k < 1 := by exact_mod_cast k2
  obtain rfl : k = 0 := by omega
  exact fun h => by simpa using ho.mpr h

/-- **Stability.**  A geodesic that neither meets a side of a triangle nor pierces it does not
pierce it after a small change. -/
theorem eventually_not_pierces {X : Type*} [TopologicalSpace X] {x₀ : X}
    {p q a b c : X → ℂ × ℂ} (hp : ContinuousAt p x₀) (hq : ContinuousAt q x₀)
    (ha : ContinuousAt a x₀) (hb : ContinuousAt b x₀) (hc : ContinuousAt c x₀)
    (h0 : ¬ Pierces (p x₀) (q x₀) (a x₀) (b x₀) (c x₀))
    (hpa : hdet (p x₀) (a x₀) ≠ 0) (hpb : hdet (p x₀) (b x₀) ≠ 0) (hpc : hdet (p x₀) (c x₀) ≠ 0)
    (hqa : hdet (q x₀) (a x₀) ≠ 0) (hqb : hdet (q x₀) (b x₀) ≠ 0) (hqc : hdet (q x₀) (c x₀) ≠ 0)
    (h1 : arg (cr (p x₀) (q x₀) (a x₀) (b x₀)) ≠ π)
    (h2 : arg (cr (p x₀) (q x₀) (b x₀) (c x₀)) ≠ π)
    (h3 : arg (cr (p x₀) (q x₀) (c x₀) (a x₀)) ≠ π) :
    ∀ᶠ x in 𝓝 x₀, ¬ Pierces (p x) (q x) (a x) (b x) (c x) := by
  have ch : ∀ {u v : X → ℂ × ℂ}, ContinuousAt u x₀ → ContinuousAt v x₀ →
      ContinuousAt (fun x => hdet (u x) (v x)) x₀ := fun hu hv =>
    (hu.fst.mul hv.snd).sub (hu.snd.mul hv.fst)
  have key : ∀ {u v : X → ℂ × ℂ}, ContinuousAt u x₀ → ContinuousAt v x₀ →
      hdet (p x₀) (u x₀) ≠ 0 → hdet (p x₀) (v x₀) ≠ 0 → hdet (q x₀) (u x₀) ≠ 0 →
      hdet (q x₀) (v x₀) ≠ 0 → arg (cr (p x₀) (q x₀) (u x₀) (v x₀)) ≠ π →
      ContinuousAt (fun x => arg (cr (p x) (q x) (u x) (v x))) x₀ := fun {u v} hu hv e1 e2 e3 e4 e =>
    ContinuousAt.comp (g := arg) (f := fun x => cr (p x) (q x) (u x) (v x))
      (continuousAt_arg (mem_slitPlane_iff_arg.mpr ⟨e, cr_ne_zero e1 e4 e2 e3⟩))
      (((ch hp hu).mul (ch hq hv)).div ((ch hp hv).mul (ch hq hu)) (mul_ne_zero e2 e3))
  obtain ⟨k, hk, hk'⟩ := exists_winding hpa hpb hpc hqa hqb hqc h1 h2 h3
  rw [ind_not h0] at hk'
  have k0 : k = 0 := by
    have hev : Even k := ZMod.intCast_eq_zero_iff_even.mp hk'.symm
    have := arg_le_pi (cr (p x₀) (q x₀) (a x₀) (b x₀))
    have := neg_pi_lt_arg (cr (p x₀) (q x₀) (a x₀) (b x₀))
    have := arg_le_pi (cr (p x₀) (q x₀) (b x₀) (c x₀))
    have := neg_pi_lt_arg (cr (p x₀) (q x₀) (b x₀) (c x₀))
    have := arg_le_pi (cr (p x₀) (q x₀) (c x₀) (a x₀))
    have := neg_pi_lt_arg (cr (p x₀) (q x₀) (c x₀) (a x₀))
    have u1 : (-2 : ℝ) < k := by nlinarith [Real.pi_pos]
    have u2 : (k : ℝ) < 2 := by nlinarith [Real.pi_pos]
    have u1' : (-2 : ℤ) < k := by exact_mod_cast u1
    have u2' : k < 2 := by exact_mod_cast u2
    obtain ⟨j, rfl⟩ := hev
    omega
  have hlim : Tendsto (fun x => arg (cr (p x) (q x) (a x) (b x)) +
      arg (cr (p x) (q x) (b x) (c x)) + arg (cr (p x) (q x) (c x) (a x))) (𝓝 x₀) (𝓝 0) := by
    have := (((key ha hb hpa hpb hqa hqb h1).add (key hb hc hpb hpc hqb hqc h2)).add
      (key hc ha hpc hpa hqc hqa h3)).tendsto
    simpa [hk, k0, Pi.add_def] using this
  have earg : ∀ {u v : X → ℂ × ℂ}, ContinuousAt u x₀ → ContinuousAt v x₀ →
      hdet (u x₀) (v x₀) ≠ 0 → ∀ᶠ x in 𝓝 x₀, hdet (u x) (v x) ≠ 0 := fun hu hv e =>
    (ch hu hv).eventually_ne e
  filter_upwards [hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) Real.pi_pos),
    earg hp ha hpa, earg hp hb hpb, earg hp hc hpc, earg hq ha hqa, earg hq hb hqb,
    earg hq hc hqc] with x hx e1 e2 e3 e4 e5 e6 hP
  have n : ∀ {u : ℂ}, 0 < u.im ∨ u.im < 0 → arg u ≠ π := fun h e => by
    rw [(arg_eq_pi_iff.mp e).2] at h
    simp at h
  obtain ⟨n1, n2, n3⟩ : arg (cr (p x) (q x) (a x) (b x)) ≠ π ∧
      arg (cr (p x) (q x) (b x) (c x)) ≠ π ∧ arg (cr (p x) (q x) (c x) (a x)) ≠ π := by
    rcases hP with ⟨i1, i2, i3⟩ | ⟨i1, i2, i3⟩
    exacts [⟨n (Or.inl i1), n (Or.inl i2), n (Or.inl i3)⟩,
      ⟨n (Or.inr i1), n (Or.inr i2), n (Or.inr i3)⟩]
  obtain ⟨j, hj, hj'⟩ := exists_winding e1 e2 e3 e4 e5 e6 n1 n2 n3
  rw [ind_of hP] at hj'
  have hj0 : (j : ℝ) ≠ 0 := by
    intro h
    rw [Int.cast_eq_zero.mp h] at hj'
    simp at hj'
  rw [hj, dist_zero_right, Real.norm_eq_abs, abs_mul,
    abs_of_pos Real.two_pi_pos] at hx
  have : (1 : ℝ) ≤ |(j : ℝ)| := by
    exact_mod_cast Int.one_le_abs (Int.cast_ne_zero.mp hj0)
  nlinarith [Real.pi_pos]

end PlanarPolygon
