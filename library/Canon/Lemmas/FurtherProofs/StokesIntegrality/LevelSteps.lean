/-
Level curves of heights on the cusp triangulations.
-/
import Canon.Lemmas.ThreeDIndex.Gluing
import Canon.SpineCalculus.NeumannZagier
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Level curves on the cusps

Heights of the corners of the truncation triangles that differ by one integer on the two readings
of a glued side are the values of a piecewise linear map of the cusps to the circle.  If no height
is an integer, the points of integral height are disjoint normal curves that run with the greater
heights to their left.
-/

noncomputable section

open Equiv TuraevViro TuraevViro.GluedTetrahedra

namespace FurtherProofs.StokesIntegrality

variable {M : Type*} [TopologicalSpace M]

/-- Heights of the corners of the truncation triangles, none of them an integer, which on a glued
side agree up to one integer. -/
structure CornerHeight (T : GluedTetrahedra M) where
  /-- The height of the corner at `c` of the triangle at `a`. -/
  val : T.Tet → Fin 4 → Fin 4 → ℝ
  /-- The difference of the heights on the two readings of a side. -/
  shift : T.Tet → Fin 4 → Fin 4 → ℤ
  ne_int : ∀ t a c (k : ℤ), (k : ℝ) ≠ val t a c
  glue : ∀ t a b c, a ≠ b → c ≠ b → c ≠ a →
    val (T.neighbourSide t b).1 (T.gluingPerm t b a) (T.gluingPerm t b c) = val t a c + shift t a b

/-- An ordering is determined by its first vertex and the heights of the others. -/
theorem perm_unique : ∀ (π π' : Perm (Fin 4)) (P : Fin 4 → Bool), π 0 = π' 0 →
    (∀ j, j ≠ 0 → P (π j) = decide (Perm.sign π = if j = 1 then -1 else 1)) →
    (∀ j, j ≠ 0 → P (π' j) = decide (Perm.sign π' = if j = 1 then -1 else 1)) →
    ∀ i, π i = π' i := by
  decide +kernel

/-- A side with ends of different height is entered by exactly one ordering. -/
theorem perm_next : ∀ (ρ : Perm (Fin 4)) (P : Fin 4 → Bool),
    P (ρ 1) = decide (Perm.sign ρ = 1) → P (ρ 2) = decide (Perm.sign ρ = -1) →
    ∃ π' : Perm (Fin 4), π' 0 = ρ 0 ∧ π' 2 = ρ 3 ∧
      ∀ j, j ≠ 0 → P (π' j) = decide (Perm.sign π' = if j = 1 then -1 else 1) := by
  decide +kernel

variable {T : GluedTetrahedra M}

namespace CornerHeight

variable (H : CornerHeight T)

open Classical in
/-- The step ordered by `π` crosses its triangle at the height `k`, with the greater heights to its
left. -/
def IsLevel (x : T.Tet × Perm (Fin 4) × ℤ) : Prop :=
  ∀ j, j ≠ 0 → decide ((x.2.2 : ℝ) < H.val x.1 (x.2.1 0) (x.2.1 j)) =
    decide (Perm.sign x.2.1 = if j = 1 then -1 else 1)

/-- The steps of the level curves. -/
abbrev LevelStep : Type := {x : T.Tet × Perm (Fin 4) × ℤ // H.IsLevel x}

variable {H}

/-- A step is determined by its triangle and its height. -/
theorem levelStep_ext {x y : H.LevelStep} (h1 : x.1.1 = y.1.1) (h2 : x.1.2.1 0 = y.1.2.1 0)
    (h3 : x.1.2.2 = y.1.2.2) : x = y := by
  classical
  obtain ⟨⟨t, π, k⟩, hx⟩ := x
  obtain ⟨⟨t', π', k'⟩, hy⟩ := y
  dsimp only at h1 h2 h3
  subst h1 h3
  have := perm_unique π π' (fun c => decide ((k : ℝ) < H.val t (π 0) c)) h2 (fun j hj => hx j hj)
    fun j hj => by rw [h2]; exact hy j hj
  obtain rfl : π = π' := Equiv.ext this
  rfl

/-- The step after a step of a level curve. -/
theorem exists_next (hT : T.IsOrientedIdeal) (x : H.LevelStep) : ∃ y : H.LevelStep,
    (y.1.1, y.1.2.1 2) = T.neighbourSide x.1.1 (x.1.2.1 3) ∧
      y.1.2.1 0 = T.gluingPerm x.1.1 (x.1.2.1 3) (x.1.2.1 0) ∧
      y.1.2.2 = x.1.2.2 + H.shift x.1.1 (x.1.2.1 0) (x.1.2.1 3) := by
  classical
  obtain ⟨⟨t, π, k⟩, hx⟩ := x
  dsimp only
  set g := T.gluingPerm t (π 3) with hg
  set m := H.shift t (π 0) (π 3)
  have hsign : Perm.sign (g * π) = -Perm.sign π := by
    rw [Perm.sign_mul, hT.sign_gluingPerm, neg_one_mul]
  have hval : ∀ j, j ≠ 0 → j ≠ 3 →
      decide (((k + m : ℤ) : ℝ) < H.val (T.neighbourSide t (π 3)).1 (g (π 0)) (g (π j))) =
        decide ((k : ℝ) < H.val t (π 0) (π j)) := fun j h0 h3 => by
    rw [H.glue t (π 0) (π 3) (π j) (π.injective.ne (by decide)) (π.injective.ne h3)
      (π.injective.ne h0)]
    simp [m]
  obtain ⟨π', h0, h2, h⟩ := perm_next (g * π)
    (fun c => decide (((k + m : ℤ) : ℝ) < H.val (T.neighbourSide t (π 3)).1 (g (π 0)) c))
    (by
      rw [hsign, Perm.mul_apply, hval 1 (by decide) (by decide)]
      exact (hx 1 (by decide)).trans (by simp [neg_eq_iff_eq_neg]))
    (by
      rw [hsign, Perm.mul_apply, hval 2 (by decide) (by decide)]
      exact (hx 2 (by decide)).trans (by simp))
  refine ⟨⟨(_, π', k + m), fun j hj => ?_⟩, Prod.ext rfl ?_, h0, rfl⟩
  · dsimp only
    rw [h0]
    exact h j hj
  · dsimp only
    rw [h2, Perm.mul_apply, hg, T.gluingPerm_apply_self]

/-- The next step along a level curve. -/
def next (hT : T.IsOrientedIdeal) (x : H.LevelStep) : H.LevelStep :=
  (exists_next hT x).choose

/-- The next step enters where the step leaves. -/
theorem next_side (hT : T.IsOrientedIdeal) (x : H.LevelStep) :
    ((next hT x).1.1, (next hT x).1.2.1 2) = T.neighbourSide x.1.1 (x.1.2.1 3) :=
  (exists_next hT x).choose_spec.1

/-- The next step is at the glued vertex. -/
theorem next_vertex (hT : T.IsOrientedIdeal) (x : H.LevelStep) :
    (next hT x).1.2.1 0 = T.gluingPerm x.1.1 (x.1.2.1 3) (x.1.2.1 0) :=
  (exists_next hT x).choose_spec.2.1

/-- The next step is at the height that the gluing prescribes. -/
theorem next_height (hT : T.IsOrientedIdeal) (x : H.LevelStep) :
    (next hT x).1.2.2 = x.1.2.2 + H.shift x.1.1 (x.1.2.1 0) (x.1.2.1 3) :=
  (exists_next hT x).choose_spec.2.2

/-- Different steps have different next steps. -/
theorem next_injective (hT : T.IsOrientedIdeal) : Function.Injective (next (H := H) hT) := by
  intro x y hxy
  have hs : T.neighbourSide x.1.1 (x.1.2.1 3) = T.neighbourSide y.1.1 (y.1.2.1 3) := by
    rw [← next_side hT, ← next_side hT, hxy]
  have hb := T.neighbourSide_neighbourSide x.1.1 (x.1.2.1 3)
  rw [hs, T.neighbourSide_neighbourSide] at hb
  obtain ⟨h1, h3⟩ := Prod.mk.inj hb
  have h0 : x.1.2.1 0 = y.1.2.1 0 := by
    refine (T.gluingPerm x.1.1 (x.1.2.1 3)).injective ?_
    rw [← next_vertex hT x, hxy, next_vertex hT y, h1, h3]
  refine levelStep_ext h1.symm h0 ?_
  have h := next_height hT x
  rw [hxy, next_height hT y, h1, h3, h0] at h
  exact (add_right_cancel h).symm

/-- There are finitely many steps. -/
instance : Finite H.LevelStep := by
  classical
  have hf : ∀ t a c, ∃ n : ℕ, |H.val t a c| ≤ n := fun t a c => exists_nat_ge _
  choose n hn using hf
  let B₀ : ℕ := ∑ t, ∑ a, ∑ c, n t a c
  let B : ℤ := B₀
  have hB : ∀ t a c, |H.val t a c| ≤ B := fun t a c => by
    refine (hn t a c).trans ?_
    have h1 : n t a c ≤ B₀ :=
      (Finset.single_le_sum (f := fun c => n t a c) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c)).trans
        ((Finset.single_le_sum (f := fun a => ∑ c, n t a c) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ a)).trans
          (Finset.single_le_sum (f := fun t => ∑ a, ∑ c, n t a c) (fun _ _ => Nat.zero_le _)
            (Finset.mem_univ t)))
    show (n t a c : ℝ) ≤ ((B₀ : ℤ) : ℝ)
    exact_mod_cast h1
  refine Set.Finite.subset (s := {x : T.Tet × Perm (Fin 4) × ℤ | x.2.2 ∈ Set.Icc (-B) B}) ?_ ?_
  · have h : {x : T.Tet × Perm (Fin 4) × ℤ | x.2.2 ∈ Set.Icc (-B) B} ⊆
        (Set.univ : Set T.Tet) ×ˢ ((Set.univ : Set (Perm (Fin 4))) ×ˢ Set.Icc (-B) B) :=
      fun x hx => ⟨trivial, trivial, hx⟩
    exact (Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_Icc _ _))).subset h
  · rintro ⟨t, π, k⟩ hx
    have h1 := hx 1 (by decide)
    have h2 := hx 2 (by decide)
    dsimp only at h1 h2
    have b1 := abs_le.1 (hB t (π 0) (π 1))
    have b2 := abs_le.1 (hB t (π 0) (π 2))
    have : (-B : ℝ) ≤ k ∧ (k : ℝ) ≤ B := by
      rcases Int.units_eq_one_or (Perm.sign π) with hs | hs
      · simp [hs] at h1 h2
        exact ⟨b1.1.trans h1, h2.le.trans b2.2⟩
      · simp [hs] at h1 h2
        exact ⟨b2.1.trans h2, h1.le.trans b1.2⟩
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩

/-- Every step comes back. -/
theorem minimalPeriod_pos (hT : T.IsOrientedIdeal) (x : H.LevelStep) :
    0 < Function.minimalPeriod (next hT) x :=
  Function.minimalPeriod_pos_of_mem_periodicPts ((next_injective hT).mem_periodicPts x)

/-- The steps of a level curve follow each other cyclically. -/
theorem iterate_succ (hT : T.IsOrientedIdeal) (x : H.LevelStep)
    (i : Fin (Function.minimalPeriod (next hT) x - 1 + 1)) :
    (next hT)^[((i + 1 : Fin (Function.minimalPeriod (next hT) x - 1 + 1)) : ℕ)] x =
      next hT ((next hT)^[(i : ℕ)] x) := by
  have hN : Function.minimalPeriod (next hT) x - 1 + 1 = Function.minimalPeriod (next hT) x :=
    Nat.sub_add_cancel (minimalPeriod_pos hT x)
  rw [← Function.iterate_succ_apply' (next hT), Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  generalize (i : ℕ) = k
  rw [hN]
  exact Function.iterate_mod_minimalPeriod_eq

/-- The level curve through a step, as a normal loop. -/
def loop (hT : T.IsOrientedIdeal) (x : H.LevelStep) : T.CuspLoop where
  n := Function.minimalPeriod (next hT) x - 1
  step i := (((next hT)^[(i : ℕ)] x).1.1, ((next hT)^[(i : ℕ)] x).1.2.1)
  ideal_step _ := hT.1 _ _
  tet_step_succ i := by
    dsimp only
    rw [iterate_succ]
    exact next_side hT _
  vertex_step_succ i := by
    dsimp only
    rw [iterate_succ]
    exact next_vertex hT _

end CornerHeight

end FurtherProofs.StokesIntegrality

end
