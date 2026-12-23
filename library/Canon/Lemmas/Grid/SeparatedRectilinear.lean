/-
Links that run alternately above and below the plane along pairwise separated monotone arcs, and
the grid diagrams presenting them.
-/
import Canon.Lemmas.Grid.Rectilinear

/-!
# Separated rectilinear links

A link in rectilinear position (`Canon.Lemmas.Grid.Rectilinear`) follows exact positions of its
vertical and horizontal parts.  Here the positions are only targets.  The link is cut by times
`τ` into parts lying alternately above the plane of the first two coordinates, with monotone
second coordinate, and below it, with monotone first coordinate, and two parts above the plane
are separated by the first or by the second coordinate, in the order of their targets; likewise
two parts below the plane.  These conditions are convex and hold for the standard link of the
grid diagram given by the order of the targets, so the segment to it is an isotopy.

## Main results

* `Grid.Diagram.isotopic_gridLink_of_separated`: a separated link is isotopic to the standard
  link of the diagram.
* `Grid.Diagram.exists_isGridLink_isotopic_of_separated`: the diagram of the target positions
  presents a separated link.
-/

open scoped Manifold ContDiff

namespace Grid

/-- A function with derivative of constant sign on an interval takes its values between those at
the ends. -/
theorem mem_uIcc_of_mul_deriv_pos {f : ℝ → ℝ} {a b m : ℝ} (hab : a < b)
    (hf : ContinuousOn f (Set.Icc a b)) (h : ∀ t ∈ Set.Ioo a b, 0 < m * deriv f t) {s : ℝ}
    (hs : s ∈ Set.Icc a b) : f s ∈ Set.uIcc (f a) (f b) := by
  have hg : StrictMonoOn (fun t => m * f t) (Set.Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) (continuousOn_const.mul hf) fun t ht => ?_
    rw [interior_Icc] at ht
    have h1 : deriv (fun y => m * f y) t = m * deriv f t := deriv_const_mul_field m
    rw [show deriv (fun t => m * f t) t = m * deriv f t from h1]
    exact h t ht
  have h1 := hg.monotoneOn (Set.left_mem_Icc.2 hab.le) hs hs.1
  have h2 := hg.monotoneOn hs (Set.right_mem_Icc.2 hab.le) hs.2
  rcases lt_trichotomy m 0 with hm | rfl | hm
  · exact Set.mem_uIcc.2 (Or.inr ⟨by nlinarith, by nlinarith⟩)
  · have h3 := h ((a + b) / 2) ⟨by linarith, by linarith⟩
    simp at h3
  · exact Set.mem_uIcc.2 (Or.inl ⟨by nlinarith, by nlinarith⟩)

/-- If the differences of the ends of two intervals all have the sign of `d`, so do those of
their points. -/
theorem sub_mul_pos_of_mem_uIcc {A₀ A₁ B₀ B₁ A B d : ℝ} (hA : A ∈ Set.uIcc A₀ A₁)
    (hB : B ∈ Set.uIcc B₀ B₁) (h₀₀ : 0 < (A₀ - B₀) * d) (h₀₁ : 0 < (A₀ - B₁) * d)
    (h₁₀ : 0 < (A₁ - B₀) * d) (h₁₁ : 0 < (A₁ - B₁) * d) : 0 < (A - B) * d := by
  rcases lt_trichotomy d 0 with hd | rfl | hd
  · have e₀₀ : A₀ - B₀ < 0 := by nlinarith
    have e₀₁ : A₀ - B₁ < 0 := by nlinarith
    have e₁₀ : A₁ - B₀ < 0 := by nlinarith
    have e₁₁ : A₁ - B₁ < 0 := by nlinarith
    refine mul_pos_of_neg_of_neg ?_ hd
    rcases Set.mem_uIcc.1 hA with hA | hA <;> rcases Set.mem_uIcc.1 hB with hB | hB <;> linarith
  · simp at h₀₀
  · have e₀₀ := pos_of_mul_pos_left h₀₀ hd.le
    have e₀₁ := pos_of_mul_pos_left h₀₁ hd.le
    have e₁₀ := pos_of_mul_pos_left h₁₀ hd.le
    have e₁₁ := pos_of_mul_pos_left h₁₁ hd.le
    refine mul_pos ?_ hd
    rcases Set.mem_uIcc.1 hA with hA | hA <;> rcases Set.mem_uIcc.1 hB with hB | hB <;> linarith

/-- A difference of values of an increasing function has the sign of the difference of the
arguments. -/
theorem natCast_sub_mul_pos {n : ℕ} {α : Fin n → ℝ} (hα : StrictMono α) {i j : Fin n} {d : ℝ}
    (h : 0 < (α i - α j) * d) : 0 < (((i : ℕ) : ℝ) - (j : ℕ)) * d := by
  rcases lt_trichotomy i j with hij | rfl | hij
  · have h1 := hα hij
    have h2 : ((i : ℕ) : ℝ) < (j : ℕ) := by exact_mod_cast hij
    have hd : d < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg (sub_neg.2 h2) hd
  · simp at h
  · have h1 := hα hij
    have h2 : ((j : ℕ) : ℝ) < (i : ℕ) := by exact_mod_cast hij
    have hd : 0 < d := by nlinarith
    exact mul_pos (sub_pos.2 h2) hd

/-- Convex combinations of two numbers of the same sign do not vanish. -/
theorem convexCombo_ne_zero {a A B : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (h : 0 < A * B) :
    (1 - a) * A + a * B ≠ 0 := by
  intro h0
  have hA : A ≠ 0 := fun hA => by simp [hA] at h
  have h1 := Diagram.convexCombo_pos ha0 ha1 (mul_self_pos.2 hA) h
  have h2 : A * ((1 - a) * A + a * B) = 0 := by rw [h0, mul_zero]
  linarith

namespace Diagram

variable {n l : ℕ} {G : Diagram n} {α β : Fin n → ℝ} {start : Fin l → Fin n}

/-- **A separated link is isotopic to the standard link.**  With `e` the length of a part and `j`
the `q`-th column after `start k`, the `k`-th component has height zero at the multiples of `e`,
increasing at the even and decreasing at the odd ones.  On part `2q` it is above the plane and its
second coordinate moves from the side of `β (X j)` to that of `β (O j)`; on part `2q + 1` it is
below the plane and its first coordinate moves from the side of `α j` to that of the next column.
Two closed parts of even number for different columns are separated by their first coordinates
in the order of the columns, or by their second coordinates in the order of all four rows; two
open parts of odd number are separated in the same way with the coordinates exchanged. -/
theorem isotopic_gridLink_of_separated
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) l}
    (hα : StrictMono α) (hβ : StrictMono β) (hstart : Function.Injective (G.comp ∘ start))
    (hz : ∀ k (m : ℤ), L k (m * (Real.pi / Function.minimalPeriod G.next (start k))) 2 = 0)
    (hz' : ∀ k (q : ℤ),
      0 < deriv (fun t => L k t 2)
          (2 * q * (Real.pi / Function.minimalPeriod G.next (start k))) ∧
        deriv (fun t => L k t 2)
          ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k))) < 0)
    (hV : ∀ k (q : ℤ), ∀ s ∈ Set.Ioo (2 * q * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k))),
      0 < (β (G.O ((G.next ^ q) (start k))) - β (G.X ((G.next ^ q) (start k)))) *
          deriv (fun t => L k t 1) s ∧ 0 < L k s 2)
    (hH : ∀ k (q : ℤ), ∀ s ∈ Set.Ioo
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next (start k))),
      0 < (α ((G.next ^ (q + 1)) (start k)) - α ((G.next ^ q) (start k))) *
          deriv (fun t => L k t 0) s ∧ L k s 2 < 0)
    (hsepV : ∀ k k' (q q' : ℤ), (G.next ^ q) (start k) ≠ (G.next ^ q') (start k') →
      let j := (G.next ^ q) (start k); let j' := (G.next ^ q') (start k')
      let I := Set.Icc (2 * q * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)))
      let I' := Set.Icc (2 * q' * (Real.pi / Function.minimalPeriod G.next (start k')))
        ((2 * q' + 1) * (Real.pi / Function.minimalPeriod G.next (start k')))
      (∀ s ∈ I, ∀ s' ∈ I', 0 < (α j - α j') * (L k s 0 - L k' s' 0)) ∨
        ∀ u ∈ ({G.X j, G.O j} : Set (Fin n)), ∀ u' ∈ ({G.X j', G.O j'} : Set (Fin n)),
          ∀ s ∈ I, ∀ s' ∈ I', 0 < (β u - β u') * (L k s 1 - L k' s' 1))
    (hsepH : ∀ k k' (q q' : ℤ), (G.next ^ q) (start k) ≠ (G.next ^ q') (start k') →
      let j := (G.next ^ q) (start k); let j' := (G.next ^ q') (start k')
      let I := Set.Ioo ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next (start k)))
      let I' := Set.Ioo ((2 * q' + 1) * (Real.pi / Function.minimalPeriod G.next (start k')))
        ((2 * q' + 2) * (Real.pi / Function.minimalPeriod G.next (start k')))
      (∀ s ∈ I, ∀ s' ∈ I', 0 < (β (G.O j) - β (G.O j')) * (L k s 1 - L k' s' 1)) ∨
        ∀ u ∈ ({j, G.next j} : Set (Fin n)), ∀ u' ∈ ({j', G.next j'} : Set (Fin n)),
          ∀ s ∈ I, ∀ s' ∈ I', 0 < (α u - α u') * (L k s 0 - L k' s' 0)) :
    L.IsotopicB (G.gridLink start hstart) := by
  set L' := G.gridLink start hstart with hL'
  have hg : ∀ k, G.IsGridCurve (start k) (L' k) := fun k =>
    isGridCurve_gridLink G start hstart k
  have hd : ∀ k, Differentiable ℝ (L k) := fun k => (L.contDiff k).differentiable (by simp)
  have hd' : ∀ k, Differentiable ℝ (L' k) := fun k => (L'.contDiff k).differentiable (by simp)
  have hn : ∀ k, G.IsNearGridCurve (start k) (L' k) := fun k =>
    isNearGridCurve_gridLink G start hstart k
  -- the convex combinations of the moving coordinates are monotone
  have hmV : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ k (q : ℤ), ∀ s ∈ Set.Ioo
      (2 * q * (Real.pi / Function.minimalPeriod G.next (start k)))
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k))),
      0 < (((G.O ((G.next ^ q) (start k)) : ℕ) : ℝ) - (G.X ((G.next ^ q) (start k)) : ℕ)) *
        ((1 - a) * deriv (fun t => L k t 1) s + a * deriv (fun t => L' k t 1) s) := by
    intro a ha k q s hs
    have h := convexCombo_pos ha.1 ha.2 (natCast_sub_mul_pos hβ (hV k q s hs).1)
      ((hg k q).2.1 s hs).1
    linarith
  have hmH : ∀ a ∈ Set.Icc (0 : ℝ) 1, ∀ k (q : ℤ), ∀ s ∈ Set.Ioo
      ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)))
      ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next (start k))),
      0 < ((((G.next ^ (q + 1)) (start k) : ℕ) : ℝ) - ((G.next ^ q) (start k) : ℕ)) *
        ((1 - a) * deriv (fun t => L k t 0) s + a * deriv (fun t => L' k t 0) s) := by
    intro a ha k q s hs
    have h := convexCombo_pos ha.1 ha.2 (natCast_sub_mul_pos hα (hH k q s hs).1)
      ((hg k q).2.2.2 s hs).1
    linarith
  apply Knot.Link.isotopic_of_segment
  · intro a ha k t h0
    have hj : ∀ j, (1 - a) * deriv (fun t => L k t j) t + a * deriv (fun t => L' k t j) t = 0 := by
      intro j
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v j) h0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h1
      rwa [deriv_euclidean_apply (hd k t) j, deriv_euclidean_apply (hd' k t) j] at h1
    obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part (partLength_pos G (start k)) t
    · have e1 := (hn k).deriv_two_even_nonneg q (hd' k _)
      have e2 := deriv_gridLink_two_ne_zero G start hstart k (2 * q)
      push_cast at e2
      exact convexCombo_ne_zero ha.1 ha.2
        (mul_pos (hz' k q).1 (lt_of_le_of_ne e1 (Ne.symm e2))) (hj 2)
    · have h1 := hmV a ha k q t hq
      rw [hj 1, mul_zero] at h1
      exact lt_irrefl _ h1
    · have e1 := (hn k).deriv_two_odd_nonpos q (hd' k _)
      have e2 := deriv_gridLink_two_ne_zero G start hstart k (2 * q + 1)
      push_cast at e2
      exact convexCombo_ne_zero ha.1 ha.2
        (mul_pos_of_neg_of_neg (hz' k q).2 (lt_of_le_of_ne e1 e2)) (hj 2)
    · have h1 := hmH a ha k q t hq
      rw [hj 0, mul_zero] at h1
      exact lt_irrefl _ h1
  · intro a ha k k' s s' hss
    set γ : Fin l → ℝ → EuclideanSpace ℝ (Fin 3) := fun k t => (1 - a) • L k t + a • L' k t
      with hγ
    have hcoord : ∀ i, (1 - a) * L k s i + a * L' k s i = (1 - a) * L k' s' i + a * L' k' s' i :=
      fun i => by simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v i) hss
    have hγc : ∀ k i, Continuous fun t => γ k t i := fun k i => continuous_coord
      (((hd k).continuous.const_smul (1 - a)).add ((hd' k).continuous.const_smul a)) i
    have hγd : ∀ k i t, deriv (fun t => γ k t i) t =
        (1 - a) * deriv (fun t => L k t i) t + a * deriv (fun t => L' k t i) t := fun k i t =>
      (((differentiableAt_coord (hd k t) i).hasDerivAt.const_mul (1 - a)).add
        ((differentiableAt_coord (hd' k t) i).hasDerivAt.const_mul a)).deriv
    have hγper : ∀ k, Function.Periodic (γ k) (2 * Real.pi) := fun k t => by
      show (1 - a) • L k (t + 2 * Real.pi) + a • L' k (t + 2 * Real.pi) = _
      rw [L.periodic k t, L'.periodic k t]
    have hpos : ∀ k (q : ℤ), ∀ t ∈ Set.Ioo
        (2 * q * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k))),
        0 < (1 - a) * L k t 2 + a * L' k t 2 := fun k q t ht =>
      convexCombo_pos ha.1 ha.2 (hV k q t ht).2 ((hg k q).2.1 t ht).2
    have hneg : ∀ k (q : ℤ), ∀ t ∈ Set.Ioo
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next (start k))),
        (1 - a) * L k t 2 + a * L' k t 2 < 0 := fun k q t ht => by
      have := convexCombo_pos ha.1 ha.2 (neg_pos.2 (hH k q t ht).2)
        (neg_pos.2 ((hg k q).2.2.2 t ht).2)
      linarith
    have hzero : ∀ k (m : ℤ),
        (1 - a) * L k (m * (Real.pi / Function.minimalPeriod G.next (start k))) 2
        + a * L' k (m * (Real.pi / Function.minimalPeriod G.next (start k))) 2 = 0 := by
      intro k m
      obtain ⟨q, rfl | rfl⟩ := Int.even_or_odd' m
      · have h1 := hz k (2 * q)
        have h2 := (hg k).apply_two_even (hd' k).continuous q
        push_cast at h1 ⊢
        rw [h1, h2]
        ring
      · have h1 := hz k (2 * q + 1)
        have h2 := (hg k).apply_two_odd (hd' k).continuous q
        push_cast at h1 ⊢
        rw [h1, h2]
        ring
    -- a point that is not below the plane lies on a closed part of even number
    have hup : ∀ k t, 0 ≤ (1 - a) * L k t 2 + a * L' k t 2 → ∃ q : ℤ, t ∈ Set.Icc
        (2 * q * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k))) := by
      intro k t ht
      have he := partLength_pos G (start k)
      obtain ⟨q, rfl | hq | rfl | hq⟩ := exists_part he t
      · exact ⟨q, le_rfl, by linarith⟩
      · exact ⟨q, hq.1.le, hq.2.le⟩
      · exact ⟨q, by linarith, le_rfl⟩
      · exact absurd ht (not_le.2 (hneg k q t hq))
    -- a point below the plane lies on an open part of odd number
    have hdown : ∀ k t, (1 - a) * L k t 2 + a * L' k t 2 < 0 → ∃ q : ℤ, t ∈ Set.Ioo
        ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)))
        ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next (start k))) := by
      intro k t ht
      obtain ⟨q, hq | hq | hq | hq⟩ := exists_part (partLength_pos G (start k)) t
      · have := hzero k (2 * q)
        push_cast at this
        rw [← hq] at this
        exact absurd ht (not_lt.2 this.ge)
      · exact absurd ht (not_lt.2 (hpos k q t hq).le)
      · have := hzero k (2 * q + 1)
        push_cast at this
        rw [← hq] at this
        exact absurd ht (not_lt.2 this.ge)
      · exact ⟨q, hq⟩
    rcases le_or_gt 0 ((1 - a) * L k s 2 + a * L' k s 2) with hs | hs
    · obtain ⟨q, hq⟩ := hup k s hs
      obtain ⟨q', hq'⟩ := hup k' s' (hcoord 2 ▸ hs)
      by_cases h3 : (G.next ^ q) (start k) = (G.next ^ q') (start k')
      · obtain ⟨rfl, i, hi⟩ := eq_of_zpow_eq hstart h3
        refine ⟨rfl, i, ?_⟩
        have h8 := two_mul_sub_mul_partLength G (start k) hi
        set e := Real.pi / (Function.minimalPeriod G.next (start k) : ℝ)
        have h6 : Set.InjOn (fun t => γ k t 1) (Set.Icc (2 * q * e) ((2 * q + 1) * e)) :=
          injOn_of_mul_deriv_pos (hγc k 1).continuousOn fun t ht => by
            rw [hγd]
            exact hmV a ha k q t ht
        have h7 : s' + i * (2 * Real.pi) ∈ Set.Icc (2 * q * e) ((2 * q + 1) * e) := by
          rw [← h8]
          constructor
          · linarith [hq'.1]
          · linarith [hq'.2]
        have h5 : γ k (s' + i * (2 * Real.pi)) = γ k s' := (hγper k).int_mul i s'
        have h9 : s = s' + i * (2 * Real.pi) := h6 hq h7 (by
          show γ k s 1 = γ k (s' + i * (2 * Real.pi)) 1
          rw [h5]
          exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hss)
        linarith
      · exfalso
        rcases hsepV k k' q q' h3 with hsep | hsep
        · have h4 := natCast_sub_mul_pos hα (hsep s hq s' hq')
          refine convexCombo_ne_zero ha.1 ha.2 (A := L k s 0 - L k' s' 0)
            (B := L' k s 0 - L' k' s' 0) ?_ (by linarith [hcoord 0])
          rw [(hg k q).1 s hq, (hg k' q').1 s' hq', add_sub_add_right_eq_sub, mul_comm]
          exact h4
        · refine convexCombo_ne_zero ha.1 ha.2 (A := L k s 1 - L k' s' 1)
            (B := L' k s 1 - L' k' s' 1) ?_ (by linarith [hcoord 1])
          have hr : ∀ k (q : ℤ), ∀ t ∈ Set.Icc
              (2 * q * (Real.pi / Function.minimalPeriod G.next (start k)))
              ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k))),
              L' k t 1 ∈ Set.uIcc ((G.X ((G.next ^ q) (start k)) : ℕ) + 1 / 2 : ℝ)
                ((G.O ((G.next ^ q) (start k)) : ℕ) + 1 / 2) := by
            intro k q t ht
            rw [← ((hg k).apply_even q).2, ← ((hg k).apply_odd q).2]
            exact mem_uIcc_of_mul_deriv_pos (f := fun t => L' k t 1)
              (by linarith [partLength_pos G (start k)])
              (continuous_coord (hd' k).continuous 1).continuousOn
              (fun u hu => ((hg k q).2.1 u hu).1) ht
          have h4 : ∀ u ∈ ({G.X ((G.next ^ q) (start k)), G.O ((G.next ^ q) (start k))} :
              Set (Fin n)), ∀ u' ∈ ({G.X ((G.next ^ q') (start k')),
                G.O ((G.next ^ q') (start k'))} : Set (Fin n)),
              0 < ((((u : ℕ) : ℝ) + 1 / 2) - ((u' : ℕ) + 1 / 2)) *
                (L k s 1 - L k' s' 1) := fun u hu u' hu' => by
            rw [add_sub_add_right_eq_sub]
            exact natCast_sub_mul_pos hβ (hsep u hu u' hu' s hq s' hq')
          rw [mul_comm]
          exact sub_mul_pos_of_mem_uIcc (hr k q s hq) (hr k' q' s' hq')
            (h4 _ (Or.inl rfl) _ (Or.inl rfl)) (h4 _ (Or.inl rfl) _ (Or.inr rfl))
            (h4 _ (Or.inr rfl) _ (Or.inl rfl)) (h4 _ (Or.inr rfl) _ (Or.inr rfl))
    · obtain ⟨q, hq⟩ := hdown k s hs
      obtain ⟨q', hq'⟩ := hdown k' s' (hcoord 2 ▸ hs)
      by_cases h3 : (G.next ^ q) (start k) = (G.next ^ q') (start k')
      · obtain ⟨rfl, i, hi⟩ := eq_of_zpow_eq hstart h3
        refine ⟨rfl, i, ?_⟩
        have h8 := two_mul_sub_mul_partLength G (start k) hi
        set e := Real.pi / (Function.minimalPeriod G.next (start k) : ℝ)
        have h6 : Set.InjOn (fun t => γ k t 0) (Set.Icc ((2 * q + 1) * e) ((2 * q + 2) * e)) :=
          injOn_of_mul_deriv_pos (hγc k 0).continuousOn fun t ht => by
            rw [hγd]
            exact hmH a ha k q t ht
        have h7 : s' + i * (2 * Real.pi) ∈ Set.Icc ((2 * q + 1) * e) ((2 * q + 2) * e) := by
          rw [← h8]
          constructor
          · linarith [hq'.1]
          · linarith [hq'.2]
        have h5 : γ k (s' + i * (2 * Real.pi)) = γ k s' := (hγper k).int_mul i s'
        have h9 : s = s' + i * (2 * Real.pi) := h6 (Set.Ioo_subset_Icc_self hq) h7 (by
          show γ k s 0 = γ k (s' + i * (2 * Real.pi)) 0
          rw [h5]
          exact congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hss)
        linarith
      · exfalso
        rcases hsepH k k' q q' h3 with hsep | hsep
        · have h4 := natCast_sub_mul_pos hβ (hsep s hq s' hq')
          refine convexCombo_ne_zero ha.1 ha.2 (A := L k s 1 - L k' s' 1)
            (B := L' k s 1 - L' k' s' 1) ?_ (by linarith [hcoord 1])
          rw [(hg k q).2.2.1 s (Set.Ioo_subset_Icc_self hq),
            (hg k' q').2.2.1 s' (Set.Ioo_subset_Icc_self hq'), add_sub_add_right_eq_sub, mul_comm]
          exact h4
        · refine convexCombo_ne_zero ha.1 ha.2 (A := L k s 0 - L k' s' 0)
            (B := L' k s 0 - L' k' s' 0) ?_ (by linarith [hcoord 0])
          have hr : ∀ k (q : ℤ), ∀ t ∈ Set.Icc
              ((2 * q + 1) * (Real.pi / Function.minimalPeriod G.next (start k)))
              ((2 * q + 2) * (Real.pi / Function.minimalPeriod G.next (start k))),
              L' k t 0 ∈ Set.uIcc (((G.next ^ q) (start k) : ℕ) + 1 / 2 : ℝ)
                ((G.next ((G.next ^ q) (start k)) : ℕ) + 1 / 2) := by
            intro k q t ht
            have e2 := ((hg k).apply_even (q + 1)).1
            push_cast at e2
            rw [mul_add, mul_one, next_zpow_add_one] at e2
            rw [← ((hg k).apply_odd q).1, ← e2]
            exact mem_uIcc_of_mul_deriv_pos (f := fun t => L' k t 0)
              (by linarith [partLength_pos G (start k)])
              (continuous_coord (hd' k).continuous 0).continuousOn
              (fun u hu => ((hg k q).2.2.2 u hu).1) ht
          have h4 : ∀ u ∈ ({(G.next ^ q) (start k), G.next ((G.next ^ q) (start k))} :
              Set (Fin n)), ∀ u' ∈ ({(G.next ^ q') (start k'),
                G.next ((G.next ^ q') (start k'))} : Set (Fin n)),
              0 < ((((u : ℕ) : ℝ) + 1 / 2) - ((u' : ℕ) + 1 / 2)) *
                (L k s 0 - L k' s' 0) := fun u hu u' hu' => by
            rw [add_sub_add_right_eq_sub]
            exact natCast_sub_mul_pos hα (hsep u hu u' hu' s hq s' hq')
          rw [mul_comm]
          exact sub_mul_pos_of_mem_uIcc (hr k q s (Set.Ioo_subset_Icc_self hq))
            (hr k' q' s' (Set.Ioo_subset_Icc_self hq'))
            (h4 _ (Or.inl rfl) _ (Or.inl rfl)) (h4 _ (Or.inl rfl) _ (Or.inr rfl))
            (h4 _ (Or.inr rfl) _ (Or.inl rfl)) (h4 _ (Or.inr rfl) _ (Or.inr rfl))

/-- **The target positions of a separated link give a grid presentation.**  Let the component `c`
of a link in `ℝ³` be cut by times `τ c k`, advancing by `2π` every `2 * p c` terms, at which it
crosses the plane of the first two coordinates, upwards at the even and downwards at the odd
ones, and let `a c q`, `b c q` be target positions, pairwise different modulo `p c`.  On the part
`2q` the component is above the plane and its second coordinate moves in the direction from
`b c (q - 1)` to `b c q`; on the part `2q + 1` it is below and its first coordinate moves in the
direction from `a c q` to `a c (q + 1)`.  If two different closed parts of even number are
separated by their first coordinates in the order of the `a`s, or by their second coordinates in
the common order of both pairs of `b`s, and two different open parts of odd number likewise with
the coordinates exchanged, then the diagram of the target positions presents the link. -/
theorem exists_isGridLink_isotopic_of_separated
    (L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l) (p : Fin l → ℕ) (τ a b : Fin l → ℤ → ℝ)
    (hp : ∀ c, 0 < p c) (hτ : ∀ c, StrictMono (τ c))
    (hτper : ∀ c k, τ c (k + 2 * p c) = τ c k + 2 * Real.pi)
    (ha : ∀ c c' q q', a c q = a c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q')
    (hb : ∀ c c' q q', b c q = b c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q')
    (hz : ∀ c k, L c (τ c k) 2 = 0)
    (hz' : ∀ c q, 0 < deriv (fun t => L c t 2) (τ c (2 * q)) ∧
      deriv (fun t => L c t 2) (τ c (2 * q + 1)) < 0)
    (hV : ∀ c q, ∀ s ∈ Set.Ioo (τ c (2 * q)) (τ c (2 * q + 1)),
      0 < (b c q - b c (q - 1)) * deriv (fun t => L c t 1) s ∧ 0 < L c s 2)
    (hH : ∀ c q, ∀ s ∈ Set.Ioo (τ c (2 * q + 1)) (τ c (2 * q + 2)),
      0 < (a c (q + 1) - a c q) * deriv (fun t => L c t 0) s ∧ L c s 2 < 0)
    (hsepV : ∀ c c' q q', ¬(c = c' ∧ (p c : ℤ) ∣ q - q') →
      let I := Set.Icc (τ c (2 * q)) (τ c (2 * q + 1))
      let I' := Set.Icc (τ c' (2 * q')) (τ c' (2 * q' + 1))
      (∀ s ∈ I, ∀ s' ∈ I', 0 < (a c q - a c' q') * (L c s 0 - L c' s' 0)) ∨
        ∀ u ∈ ({b c (q - 1), b c q} : Set ℝ), ∀ u' ∈ ({b c' (q' - 1), b c' q'} : Set ℝ),
          ∀ s ∈ I, ∀ s' ∈ I', 0 < (u - u') * (L c s 1 - L c' s' 1))
    (hsepH : ∀ c c' q q', ¬(c = c' ∧ (p c : ℤ) ∣ q - q') →
      let I := Set.Ioo (τ c (2 * q + 1)) (τ c (2 * q + 2))
      let I' := Set.Ioo (τ c' (2 * q' + 1)) (τ c' (2 * q' + 2))
      (∀ s ∈ I, ∀ s' ∈ I', 0 < (b c q - b c' q') * (L c s 1 - L c' s' 1)) ∨
        ∀ u ∈ ({a c q, a c (q + 1)} : Set ℝ), ∀ u' ∈ ({a c' q', a c' (q' + 1)} : Set ℝ),
          ∀ s ∈ I, ∀ s' ∈ I', 0 < (u - u') * (L c s 0 - L c' s' 0)) :
    ∃ (n : ℕ) (G : Diagram n) (α β : Fin n → ℝ) (col : Fin l → ℤ → Fin n)
      (L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) l),
      (0 < l → 0 < n) ∧ StrictMono α ∧ StrictMono β ∧ (∀ c q, α (col c q) = a c q) ∧
      (∀ c q, β (G.O (col c q)) = b c q) ∧ (∀ c q, β (G.X (col c q)) = b c (q - 1)) ∧
      (∀ c q, G.next (col c q) = col c (q + 1)) ∧
      (∀ c c' q q', col c q = col c' q' ↔ c = c' ∧ (p c : ℤ) ∣ q - q') ∧
      (∀ i, ∃ c q, col c q = i) ∧
      G.IsGridLink L' (fun c => col c 0) ∧ L'.IsotopicB L := by
  have hbne : ∀ c q, b c q ≠ b c (q - 1) := by
    intro c q h0
    have hlt : τ c (2 * q) < τ c (2 * q + 1) := hτ c (by omega)
    have h1 := (hV c q ((τ c (2 * q) + τ c (2 * q + 1)) / 2) ⟨by linarith, by linarith⟩).1
    rw [h0, sub_self, zero_mul] at h1
    exact lt_irrefl _ h1
  obtain ⟨n, G, α, β, col, hn, hα, hβ, hαcol, hβO, hβX, hnext, hcol, hsurj⟩ :=
    exists_diagram_of_positions p hp a b ha hb hbne
  obtain ⟨hmp, hstart⟩ := minimalPeriod_and_bijective_of_forall hnext hcol hsurj
  have hzpow : ∀ c (q : ℤ), (G.next ^ q) (col c 0) = col c q := fun c q =>
    zpow_next_apply_of_forall (f := col c) (hnext c) q
  choose φ hφ hφpos hφper hφval using fun c => exists_retiming (hp c) (hτ c) (hτper c)
  have t0 : ∀ c (q : ℤ), φ c (2 * q * (Real.pi / p c)) = τ c (2 * q) := fun c q => by
    have := hφval c (2 * q)
    push_cast at this
    exact this
  have t1 : ∀ c (q : ℤ), φ c ((2 * q + 1) * (Real.pi / p c)) = τ c (2 * q + 1) := fun c q => by
    have := hφval c (2 * q + 1)
    push_cast at this
    exact this
  have t2 : ∀ c (q : ℤ), φ c ((2 * q + 2) * (Real.pi / p c)) = τ c (2 * q + 2) := fun c q => by
    have := hφval c (2 * q + 2)
    push_cast at this
    exact this
  have hmono : ∀ c, StrictMono (φ c) := fun c => strictMono_of_deriv_pos (hφpos c)
  have hIoo : ∀ c {u v s : ℝ}, s ∈ Set.Ioo u v → φ c s ∈ Set.Ioo (φ c u) (φ c v) :=
    fun c {u v s} hs => ⟨hmono c hs.1, hmono c hs.2⟩
  have hIcc : ∀ c {u v s : ℝ}, s ∈ Set.Icc u v → φ c s ∈ Set.Icc (φ c u) (φ c v) :=
    fun c {u v s} hs => ⟨(hmono c).monotone hs.1, (hmono c).monotone hs.2⟩
  have hdc : ∀ c (j : Fin 3) (s : ℝ), deriv (fun t => L.reparam φ hφ hφpos hφper c t j) s =
      deriv (fun t => L c t j) (φ c s) * deriv (φ c) s := fun c j s =>
    (HasDerivAt.comp s
      (differentiableAt_coord ((L.contDiff c).differentiable (by simp) (φ c s)) j).hasDerivAt
      (((hφ c).differentiable (by simp)) s).hasDerivAt).deriv
  have hiso : (L.reparam φ hφ hφpos hφper).IsotopicB (G.gridLink _ hstart.1) := by
    apply isotopic_gridLink_of_separated hα hβ hstart.1
    · intro c m
      rw [hmp c, Knot.Link.reparam_apply, hφval]
      exact hz c m
    · intro c q
      rw [hmp c, hdc, hdc, t0, t1]
      exact ⟨mul_pos (hz' c q).1 (hφpos c _), mul_neg_of_neg_of_pos (hz' c q).2 (hφpos c _)⟩
    · intro c q s hs
      rw [hmp c] at hs
      have hs' := hIoo c hs
      rw [t0, t1] at hs'
      obtain ⟨h1, h2⟩ := hV c q _ hs'
      rw [hzpow, hβO, hβX, hdc, ← mul_assoc]
      exact ⟨mul_pos h1 (hφpos c s), h2⟩
    · intro c q s hs
      rw [hmp c] at hs
      have hs' := hIoo c hs
      rw [t1, t2] at hs'
      obtain ⟨h1, h2⟩ := hH c q _ hs'
      rw [hzpow, hzpow, hαcol, hαcol, hdc, ← mul_assoc]
      exact ⟨mul_pos h1 (hφpos c s), h2⟩
    · intro c c' q q' hne
      rw [hzpow, hzpow] at hne ⊢
      simp only [hmp]
      have hmem : ∀ c (q : ℤ) {s : ℝ}, s ∈ Set.Icc (2 * q * (Real.pi / p c))
          ((2 * q + 1) * (Real.pi / p c)) → φ c s ∈ Set.Icc (τ c (2 * q)) (τ c (2 * q + 1)) :=
        fun c q {s} hs => by
          have := hIcc c hs
          rwa [t0, t1] at this
      rcases hsepV c c' q q' (fun h => hne ((hcol c c' q q').2 h)) with h | h
      · exact Or.inl fun s hs s' hs' => by
          rw [hαcol, hαcol, Knot.Link.reparam_apply, Knot.Link.reparam_apply]
          exact h _ (hmem c q hs) _ (hmem c' q' hs')
      · refine Or.inr fun u hu u' hu' s hs s' hs' => ?_
        rw [Knot.Link.reparam_apply, Knot.Link.reparam_apply]
        refine h (β u) ?_ (β u') ?_ _ (hmem c q hs) _ (hmem c' q' hs')
        · rcases hu with rfl | rfl
          exacts [Or.inl (hβX c q), Or.inr (hβO c q)]
        · rcases hu' with rfl | rfl
          exacts [Or.inl (hβX c' q'), Or.inr (hβO c' q')]
    · intro c c' q q' hne
      rw [hzpow, hzpow] at hne ⊢
      simp only [hmp]
      have hmem : ∀ c (q : ℤ) {s : ℝ}, s ∈ Set.Ioo ((2 * q + 1) * (Real.pi / p c))
          ((2 * q + 2) * (Real.pi / p c)) →
          φ c s ∈ Set.Ioo (τ c (2 * q + 1)) (τ c (2 * q + 2)) := fun c q {s} hs => by
        have := hIoo c hs
        rwa [t1, t2] at this
      rcases hsepH c c' q q' (fun h => hne ((hcol c c' q q').2 h)) with h | h
      · exact Or.inl fun s hs s' hs' => by
          rw [hβO, hβO, Knot.Link.reparam_apply, Knot.Link.reparam_apply]
          exact h _ (hmem c q hs) _ (hmem c' q' hs')
      · refine Or.inr fun u hu u' hu' s hs s' hs' => ?_
        rw [Knot.Link.reparam_apply, Knot.Link.reparam_apply]
        refine h (α u) ?_ (α u') ?_ _ (hmem c q hs) _ (hmem c' q' hs')
        · rcases hu with rfl | rfl
          exacts [Or.inl (hαcol c q), Or.inr (by rw [hnext, hαcol]; rfl)]
        · rcases hu' with rfl | rfl
          exacts [Or.inl (hαcol c' q'), Or.inr (by rw [hnext, hαcol]; rfl)]
  exact ⟨n, G, α, β, col, G.gridLink _ hstart.1, hn, hα, hβ, hαcol, hβO, hβX, hnext, hcol, hsurj,
    ⟨hstart, fun k => isGridCurve_gridLink G _ hstart.1 k⟩,
    ((Knot.Link.isotopic_reparam L φ hφ hφpos hφper).trans hiso).symm⟩

end Diagram

end Grid
