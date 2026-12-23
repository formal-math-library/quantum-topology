/-
The flux of the level curves of heights on the cusp triangulations.
-/
import Canon.Lemmas.FurtherProofs.StokesIntegrality.LevelSteps
import Canon.Lemmas.ThreeDIndex.SideFlux

/-!
# The flux of the level curves

Through a side of a truncation triangle pass as many level curves as there are integers between the
heights of its ends.  So the flux of all level curves together is the difference of the integral
parts of the heights, and it is a boundary only if these, corrected by integers at the vertices of
the cusp triangulation, are constant on every triangle.
-/

noncomputable section

open Equiv Finset TuraevViro TuraevViro.GluedTetrahedra

namespace FurtherProofs.StokesIntegrality

/-- A sum over a finite set with an injective self-map belongs to a subgroup that contains the sums
over the orbits. -/
theorem sum_mem_of_forall_orbit {X A : Type*} [Fintype X] [AddCommGroup A] (B : AddSubgroup A)
    {e : X → X} (he : Function.Injective e) (F : X → A)
    (h : ∀ x, ∑ i ∈ range (Function.minimalPeriod e x), F (e^[i] x) ∈ B) : ∑ x, F x ∈ B := by
  classical
  suffices ∀ s : Finset X, (∀ x ∈ s, e x ∈ s) → ∑ x ∈ s, F x ∈ B from
    this univ fun _ _ => mem_univ _
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
    intro hs
    rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    set N := Function.minimalPeriod e x
    have hN : 0 < N := Function.minimalPeriod_pos_of_mem_periodicPts (he.mem_periodicPts x)
    set O := (range N).image fun i => e^[i] x
    have hO : O ⊆ s := by
      intro y hy
      obtain ⟨i, -, rfl⟩ := mem_image.1 hy
      exact Function.Iterate.rec (fun y => y ∈ s) hx (fun y hy => hs y hy) i
    have hxO : x ∈ O := mem_image.2 ⟨0, mem_range.2 hN, rfl⟩
    have hsub : s \ O ⊂ s := (Finset.ssubset_iff_of_subset sdiff_subset).2
      ⟨x, hx, fun h => (mem_sdiff.1 h).2 hxO⟩
    rw [← sum_sdiff hO]
    refine B.add_mem (ih _ hsub fun y hy => ?_) ?_
    · obtain ⟨hy, hyO⟩ := mem_sdiff.1 hy
      refine mem_sdiff.2 ⟨hs y hy, fun h => hyO ?_⟩
      obtain ⟨i, hi, hiy⟩ := mem_image.1 h
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · refine mem_image.2 ⟨N - 1, mem_range.2 (by omega), he ?_⟩
        rw [← Function.iterate_succ_apply' e, Nat.succ_eq_add_one, Nat.sub_add_cancel hN,
          Function.iterate_minimalPeriod]
        exact hiy
      · refine mem_image.2 ⟨i - 1, mem_range.2 ((Nat.sub_le i 1).trans_lt (mem_range.1 hi)), he ?_⟩
        rw [← Function.iterate_succ_apply' e, Nat.succ_eq_add_one, Nat.sub_add_cancel hi0]
        exact hiy
    · rw [sum_image fun i hi j hj hij => Function.iterate_injOn_Iio_minimalPeriod
        (mem_range.1 hi) (mem_range.1 hj) hij]
      exact h x

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

namespace CornerHeight

variable {H : CornerHeight T}

open Classical in
/-- The flux of one step of a level curve. -/
def stepFlux (x : H.LevelStep) (t : T.Tet) (a b : Fin 4) : ℤ :=
  (if (x.1.1, x.1.2.1 0, x.1.2.1 3) = (t, a, b) then 1 else 0) -
    if (x.1.1, x.1.2.1 0, x.1.2.1 2) = (t, a, b) then 1 else 0

/-- The flux of a level curve is the sum over its steps. -/
theorem loopFlux_loop (hT : T.IsOrientedIdeal) (x : H.LevelStep) :
    SpineCalculus.loopFlux (loop hT x) =
      ∑ i ∈ range (Function.minimalPeriod (next hT) x), stepFlux ((next hT)^[i] x) := by
  classical
  funext t a b
  rw [Finset.sum_apply, Finset.sum_apply, Finset.sum_apply,
    ← Nat.sub_add_cancel (minimalPeriod_pos hT x), ← Fin.sum_univ_eq_sum_range
      fun i => stepFlux ((next hT)^[i] x) t a b]
  exact Finset.sum_congr rfl fun i _ => rfl

/-- The flux of a step through a side, from the ends of the side. -/
theorem flux_cases : ∀ (σ π : Perm (Fin 4)) (P : Fin 4 → Bool), Perm.sign σ = 1 → π 0 = σ 0 →
    (∀ j, j ≠ 0 → P (π j) = decide (Perm.sign π = if j = 1 then -1 else 1)) →
    ((if π 3 = σ 1 then 1 else 0) - if π 2 = σ 1 then 1 else 0 : ℤ) =
      (if P (σ 3) = true then 1 else 0) - if P (σ 2) = true then 1 else 0 := by
  decide +kernel

/-- A triangle with corners of different height has a step. -/
theorem exists_ordering : ∀ (σ : Perm (Fin 4)) (P : Fin 4 → Bool), P (σ 3) ≠ P (σ 2) →
    ∃ π : Perm (Fin 4), π 0 = σ 0 ∧
      ∀ j, j ≠ 0 → P (π j) = decide (Perm.sign π = if j = 1 then -1 else 1) := by
  decide +kernel

/-- **The flux of all level curves** through a side is the difference of the integral parts of the
heights of its ends. -/
theorem sum_stepFlux (H : CornerHeight T) [Fintype H.LevelStep] (t : T.Tet) (σ : Perm (Fin 4))
    (hσ : Perm.sign σ = 1) : ∑ x : H.LevelStep, stepFlux x t (σ 0) (σ 1) =
      ⌊H.val t (σ 0) (σ 3)⌋ - ⌊H.val t (σ 0) (σ 2)⌋ := by
  classical
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ j, |H.val t (σ 0) (σ j)| ≤ B := by
    choose n hn using fun j => exists_nat_ge |H.val t (σ 0) (σ j)|
    exact ⟨∑ j, n j, fun j => (hn j).trans (by
      exact_mod_cast Finset.single_le_sum (f := n) (fun _ _ => Nat.zero_le _) (mem_univ j))⟩
  have hcount : ∀ j, ∑ k ∈ Icc (-(B : ℤ)) B, (if (k : ℝ) < H.val t (σ 0) (σ j) then 1 else 0 : ℤ) =
      ⌊H.val t (σ 0) (σ j)⌋ + B + 1 := fun j => by
    have hb := abs_le.1 (hB j)
    have hlow : -(B : ℤ) ≤ ⌊H.val t (σ 0) (σ j)⌋ := Int.le_floor.2 (by push_cast; exact hb.1)
    have hup : ⌊H.val t (σ 0) (σ j)⌋ ≤ B := by
      have := (Int.floor_le (H.val t (σ 0) (σ j))).trans hb.2
      exact_mod_cast this
    rw [Finset.sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one,
      show (Icc (-(B : ℤ)) B).filter (fun k : ℤ => (k : ℝ) < H.val t (σ 0) (σ j)) =
        Icc (-(B : ℤ)) ⌊H.val t (σ 0) (σ j)⌋ from ?_, Int.card_Icc, Int.toNat_of_nonneg (by omega)]
    · ring
    · ext k
      simp only [mem_filter, mem_Icc]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        exact ⟨h1, Int.le_floor.2 h3.le⟩
      · rintro ⟨h1, h2⟩
        exact ⟨⟨h1, h2.trans hup⟩, lt_of_le_of_ne (Int.le_floor.1 h2) (H.ne_int _ _ _ _)⟩
  have hsum : ∑ x : H.LevelStep, stepFlux x t (σ 0) (σ 1) = ∑ k ∈ Icc (-(B : ℤ)) B,
      ((if (k : ℝ) < H.val t (σ 0) (σ 3) then 1 else 0 : ℤ) -
        if (k : ℝ) < H.val t (σ 0) (σ 2) then 1 else 0) := by
    have hval : ∀ x : H.LevelStep, x.1.1 = t → x.1.2.1 0 = σ 0 → stepFlux x t (σ 0) (σ 1) =
        (if (x.1.2.2 : ℝ) < H.val t (σ 0) (σ 3) then 1 else 0 : ℤ) -
          if (x.1.2.2 : ℝ) < H.val t (σ 0) (σ 2) then 1 else 0 := by
      rintro ⟨⟨t, π, k⟩, hx⟩ rfl h0
      have h := flux_cases σ π (fun c => decide ((k : ℝ) < H.val t (σ 0) c)) hσ h0
        fun j hj => by rw [← h0]; exact hx j hj
      simp only [decide_eq_true_eq] at h
      dsimp only at h0 ⊢
      rw [← h, stepFlux]
      simp [h0]
    have hzero : ∀ x : H.LevelStep, stepFlux x t (σ 0) (σ 1) ≠ 0 → x.1.1 = t ∧ x.1.2.1 0 = σ 0 := by
      intro x hx
      by_contra hne
      refine hx ?_
      rw [stepFlux, if_neg, if_neg, sub_zero] <;> intro h <;> simp only [Prod.mk.injEq] at h <;>
        exact hne ⟨h.1, h.2.1⟩
    refine Finset.sum_bij_ne_zero (fun x _ _ => x.1.2.2) (fun x _ hx => ?_)
      (fun x _ hx y _ hy hxy => ?_) (fun k hk hne => ?_) fun x _ hx => ?_
    · obtain ⟨h1, h2⟩ := hzero x hx
      rw [hval x h1 h2] at hx
      have hb2 := abs_le.1 (hB 2)
      have hb3 := abs_le.1 (hB 3)
      have : (-(B : ℤ) : ℝ) ≤ x.1.2.2 ∧ (x.1.2.2 : ℝ) ≤ B := by
        push_cast
        by_cases c3 : (x.1.2.2 : ℝ) < H.val t (σ 0) (σ 3) <;>
          by_cases c2 : (x.1.2.2 : ℝ) < H.val t (σ 0) (σ 2) <;> simp [c2, c3] at hx
        · exact ⟨hb2.1.trans (not_lt.1 c2), c3.le.trans hb3.2⟩
        · exact ⟨hb3.1.trans (not_lt.1 c3), c2.le.trans hb2.2⟩
      exact mem_Icc.2 ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
    · obtain ⟨h1, h2⟩ := hzero x hx
      obtain ⟨h1', h2'⟩ := hzero y hy
      exact levelStep_ext (h1.trans h1'.symm) (h2.trans h2'.symm) hxy
    · obtain ⟨π, h0, hπ⟩ := exists_ordering σ (fun c => decide ((k : ℝ) < H.val t (σ 0) c))
        fun h => hne (by simp only [decide_eq_decide] at h; simp [h])
      let x : H.LevelStep := ⟨(t, π, k), fun j hj => by dsimp only; rw [h0]; exact hπ j hj⟩
      exact ⟨x, mem_univ _, by rw [hval x rfl h0]; exact hne, rfl⟩
    · obtain ⟨h1, h2⟩ := hzero x hx
      exact hval x h1 h2
  rw [hsum, sum_sub_distrib, hcount, hcount]
  ring

end CornerHeight

end FurtherProofs.StokesIntegrality

end
