/-
The levels of a domain along the rows of the fingered twisted code.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Twist.Generators
import Canon.Lemmas.BorderedFloer.GeometricTwist.Polygons
import Canon.Lemmas.BorderedFloer.CodeGluing.Polygons

/-!
# The levels of a domain beside the finger

A union of faces is constant along the squares of each row of the finger, so at the `k`th crossing
of a side of the finger its boundary tells how the difference of the levels of two neighbouring
rows changes.  At both ends of the rows the levels are zero, except inside the tip and past the
root, when the corner `3` at the extra point is not in the union.

## Main definitions

* `FloerTheory.BorderedUniqueness.multiplicity`: the multiplicity of a union of faces at a corner.

## Main results

* `FloerTheory.BorderedUniqueness.levels_near`, `levels_far`: the two differences.
-/

open Function BorderedFloer BorderedFloer.GeometricTwist BorderedFloer.CodeGluing HeegaardFloer

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {m g n : ℕ} {p₀ : Fin m} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {low : Fin m → Fin g ⊕ Fin 2} {P : Finset (Fin m × ZMod 4)}
  (s : TwistSite p₀ edge low P n) (R : ℕ)

/-- The multiplicity of a union of faces at a corner. -/
def multiplicity {N : ℕ} (S : Finset (Fin N × ZMod 4)) (d : Fin N × ZMod 4) : ℤ :=
  if d ∈ S then 1 else 0

theorem multiplicity_eq_one {N : ℕ} {S : Finset (Fin N × ZMod 4)} {d : Fin N × ZMod 4} :
    multiplicity S d = 1 ↔ d ∈ S := by
  unfold multiplicity; split_ifs with h <;> simp [h]

theorem multiplicity_eq_zero {N : ℕ} {S : Finset (Fin N × ZMod 4)} {d : Fin N × ZMod 4} :
    multiplicity S d = 0 ↔ d ∉ S := by
  unfold multiplicity; split_ifs with h <;> simp [h]

variable {S : Finset (Fin (m + n + (R + R)) × ZMod 4)} {x y : Finset (Fin (m + n + (R + R)))}

section Union

variable (hR : R ≤ n) (hc : ∀ d, faceNext (fingerEdge s R) d ∈ S ↔ d ∈ S)

include hR hc

theorem besideCopy_mem_iff {k : ℕ} (h : k < R) :
    ((kept R (s.copy (k + 1)), s.dir (k + 1) + 1) ∈ S ↔ besideCopy s R k ∈ S) ∧
      ((near s R (k + 1), s.dir (k + 1) + 2) ∈ S ↔ besideCopy s R k ∈ S) := by
  have h1 := hc (besideCopy s R k)
  rw [faceNext_besideCopy s R hR h] at h1
  have h2 := hc (kept R (s.copy (k + 1)), s.dir (k + 1) + 1)
  rw [faceNext_crossed s R hR (by omega) h] at h2
  exact ⟨h1, h2.trans h1⟩

theorem inFinger_mem_iff {k : ℕ} (h : k < R) :
    ((near s R (k + 1), s.dir (k + 1) + 1) ∈ S ↔ inFinger s R k ∈ S) ∧
      ((far s R (k + 1), s.dir (k + 1) + 2) ∈ S ↔ inFinger s R k ∈ S) := by
  have h1 := hc (inFinger s R k)
  rw [faceNext_inFinger s R hR h] at h1
  have h2 := hc (near s R (k + 1), s.dir (k + 1) + 1)
  rw [faceNext_near_one s R (by omega) h] at h2
  exact ⟨h1, h2.trans h1⟩

omit hR in
theorem beyondFinger_mem_iff {k : ℕ} (h : k < R) :
    (far s R (k + 1), s.dir (k + 1) + 1) ∈ S ↔ beyondFinger s R k ∈ S := by
  have h1 := hc (beyondFinger s R k)
  rwa [faceNext_beyondFinger s R h] at h1

omit hR in
theorem three_mem_iff {k : ℕ} (h : 1 ≤ k) (h' : k ≤ R) :
    ((near s R k, s.dir k + 3) ∈ S ↔ besideCopy s R k ∈ S) ∧
      ((far s R k, s.dir k + 3) ∈ S ↔ inFinger s R k ∈ S) := by
  have h1 := hc (near s R k, s.dir k + 3)
  rw [faceNext_near_three s R h h'] at h1
  have h2 := hc (far s R k, s.dir k + 3)
  rw [faceNext_far_three s R h h'] at h2
  exact ⟨h1.symm, h2.symm⟩

/-- The four corners at a crossing of the near side. -/
theorem near_corners {k : ℕ} (h : k < R) :
    multiplicity S (near s R (k + 1), s.dir (k + 1)) = multiplicity S (inFinger s R (k + 1)) ∧
      multiplicity S (near s R (k + 1), s.dir (k + 1) + 1) = multiplicity S (inFinger s R k) ∧
      multiplicity S (near s R (k + 1), s.dir (k + 1) + 2) = multiplicity S (besideCopy s R k) ∧
      multiplicity S (near s R (k + 1), s.dir (k + 1) + 3) =
        multiplicity S (besideCopy s R (k + 1)) := by
  refine ⟨by rw [inFinger, nearEnd_of_pos s (by omega)], ?_, ?_, ?_⟩ <;> unfold multiplicity
  · simp only [(inFinger_mem_iff s R hR hc h).1]
  · simp only [(besideCopy_mem_iff s R hR hc h).2]
  · simp only [(three_mem_iff s R hc (k := k + 1) (by omega) h).1]

/-- The four corners at a crossing of the far side. -/
theorem far_corners {k : ℕ} (h : k < R) :
    multiplicity S (far s R (k + 1), s.dir (k + 1)) = multiplicity S (beyondFinger s R (k + 1)) ∧
      multiplicity S (far s R (k + 1), s.dir (k + 1) + 1) = multiplicity S (beyondFinger s R k) ∧
      multiplicity S (far s R (k + 1), s.dir (k + 1) + 2) = multiplicity S (inFinger s R k) ∧
      multiplicity S (far s R (k + 1), s.dir (k + 1) + 3) =
        multiplicity S (inFinger s R (k + 1)) := by
  refine ⟨by rw [beyondFinger, farEnd_of_pos s (by omega)], ?_, ?_, ?_⟩ <;> unfold multiplicity
  · simp only [beyondFinger_mem_iff s R hc h]
  · simp only [(inFinger_mem_iff s R hR hc h).2]
  · simp only [(three_mem_iff s R hc (k := k + 1) (by omega) h).2]

end Union

theorem besideCopy_last_mem (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P) :
    besideCopy s R R ∈ fingerMarked s R :=
  (mem_fingerMarked s R).2 ⟨_, hRP, fingerSource_besideCopy_last s R hR⟩

theorem inFinger_zero_mem : inFinger s R 0 ∈ fingerMarked s R :=
  (mem_fingerMarked s R).2 ⟨_, s.zero_mem, fingerSource_inFinger_zero s R⟩

theorem beyondFinger_last_mem (hRP : (s.pt R, s.dir R) ∈ P) :
    beyondFinger s R R ∈ fingerMarked s R := by
  refine (mem_fingerMarked s R).2 ⟨_, hRP, ?_⟩
  rcases Nat.eq_zero_or_pos R with rfl | h
  · rw [beyondFinger, far_zero, farEnd_zero, s.pt_zero, s.dir_zero]
    exact (fingerSource_root s 0).1
  · rw [beyondFinger, farEnd_of_pos s h, fingerSource_far s R h le_rfl, if_pos (.inl rfl)]

theorem besideCopy_zero : besideCopy s R 0 = (kept R (old n p₀), 3) := by
  rw [besideCopy, s.copy_zero, s.fwd_zero]

section Domain

variable (hR : R ≤ n) (hRP : (s.pt R, s.dir R) ∈ P)
  (hS : IsFaceUnion (fingerEdge s R) (fingerMarked s R) S)
  (hloc : IsLocal (kept R (old n p₀)) S x y) (h3 : (kept R (old n p₀), 3) ∉ S)

include hR hRP hS hloc h3

/-- The levels between the copy and the finger and inside it. -/
theorem levels_near : (∀ k ≤ R, multiplicity S (besideCopy s R k) - multiplicity S (inFinger s R k) =
      ∑ j ∈ Finset.Icc 1 k,
        ((if near s R j ∈ y then 1 else 0) - if near s R j ∈ x then (1 : ℤ) else 0)) ∧
    multiplicity S (besideCopy s R R) = 0 ∧ multiplicity S (inFinger s R 0) = 0 := by
  have hout : ∀ {d}, d ∈ fingerMarked s R → multiplicity S d = 0 := fun hd =>
    multiplicity_eq_zero.2 fun h => hS.2 _ h hd
  refine ⟨fun k hk => ?_, hout (besideCopy_last_mem s R hR hRP), hout (inFinger_zero_mem s R)⟩
  induction k with
  | zero =>
    rw [hout (inFinger_zero_mem s R), multiplicity_eq_zero.2 (besideCopy_zero s R ▸ h3)]
    simp
  | succ k ih =>
    obtain ⟨c0, c1, c2, c3⟩ := near_corners s R hR hS.1 (k := k) hk
    have hd := (jump_form S (near s R (k + 1)) x y).2
      (hloc.domain _ fun e => kept_ne_near s R (by omega) hk _ e.symm)
    rw [alternating_eq (fun j => if (near s R (k + 1), j) ∈ S then (1 : ℤ) else 0)
      (s.dir_eq (k + 1) (by omega))] at hd
    simp only [multiplicity] at c0 c1 c2 c3
    rw [c1, c3, c0, c2] at hd
    rw [Finset.sum_Icc_succ_top (by omega), ← ih (by omega), ← hd]
    simp only [multiplicity]
    ring

omit h3 in
/-- The levels beyond the finger and inside it. -/
theorem levels_far : (∀ k ≤ R,
      multiplicity S (beyondFinger s R k) - multiplicity S (inFinger s R k) =
      multiplicity S (beyondFinger s R 0) - ∑ j ∈ Finset.Icc 1 k,
        ((if far s R j ∈ y then 1 else 0) - if far s R j ∈ x then (1 : ℤ) else 0)) ∧
    multiplicity S (beyondFinger s R R) = 0 := by
  have hout : ∀ {d}, d ∈ fingerMarked s R → multiplicity S d = 0 := fun hd =>
    multiplicity_eq_zero.2 fun h => hS.2 _ h hd
  refine ⟨fun k hk => ?_, hout (beyondFinger_last_mem s R hRP)⟩
  induction k with
  | zero => simp [hout (inFinger_zero_mem s R)]
  | succ k ih =>
    obtain ⟨c0, c1, c2, c3⟩ := far_corners s R hR hS.1 (k := k) hk
    have hd := (jump_form S (far s R (k + 1)) x y).2
      (hloc.domain _ fun e => kept_ne_far s R (by omega) hk _ e.symm)
    rw [alternating_eq (fun j => if (far s R (k + 1), j) ∈ S then (1 : ℤ) else 0)
      (s.dir_eq (k + 1) (by omega))] at hd
    simp only [multiplicity] at c0 c1 c2 c3
    rw [c1, c3, c0, c2] at hd
    rw [Finset.sum_Icc_succ_top (by omega), sub_add_eq_sub_sub, ← ih (by omega), ← hd]
    simp only [multiplicity]
    ring

end Domain

/-! ### The points of the generators on the finger -/

variable {up : Fin m → Fin (g + 1)} {side : ℕ → Fin (m + n + (R + R))}

/-- A generator through kept crossings has no point on the finger. -/
theorem sum_side_kept (hs : IsSide s R side) (z : Finset (Fin (m + n))) {k : ℕ} (hk : k ≤ R) :
    ∑ j ∈ Finset.Icc 1 k, (if side j ∈ z.image (kept R) then (1 : ℤ) else 0) = 0 := by
  refine Finset.sum_eq_zero fun j hj => if_neg fun e => ?_
  rw [Finset.mem_Icc] at hj
  obtain ⟨q, -, e⟩ := Finset.mem_image.1 e
  exact (hs j hj.1 (hj.2.trans hk)).2.2 q e

/-- A reached generator has one point on its side of the finger. -/
theorem sum_side_self (hs : IsSide s R side) (hR : R ≤ n) {z : Finset (Fin m)}
    (hz : IsBorderedGenerator p₀ low up z) {i : ℕ} (hi : 1 ≤ i) (hi' : i ≤ R) (h : s.pt i ∈ z)
    {k : ℕ} (hk : k ≤ R) :
    ∑ j ∈ Finset.Icc 1 k, (if side j ∈ z.image (sideCrossing s R side) then (1 : ℤ) else 0) =
      if i ≤ k then 1 else 0 := by
  have hiff : ∀ j ∈ Finset.Icc 1 k, side j ∈ z.image (sideCrossing s R side) ↔ i = j := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    rw [side_mem_side_iff s R hs hj.1 (hj.2.trans hk) hR]
    exact ⟨fun h' => pt_eq_of_mem s R hz hR hi hi' hj.1 (hj.2.trans hk) h h', fun e => e ▸ h⟩
  rw [Finset.sum_congr rfl fun _ hj => by rw [if_congr (hiff _ hj) rfl rfl], Finset.sum_ite_eq]
  simp [hi]

/-- A reached generator has no point on the other side. -/
theorem sum_side_other {side' : ℕ → Fin (m + n + (R + R))} (hs : IsSide s R side)
    (hne : ∀ k i, 1 ≤ k → k ≤ R → 1 ≤ i → i ≤ R → side k ≠ side' i) (z : Finset (Fin m)) {k : ℕ}
    (hk : k ≤ R) :
    ∑ j ∈ Finset.Icc 1 k, (if side j ∈ z.image (sideCrossing s R side') then (1 : ℤ) else 0) = 0 :=
  Finset.sum_eq_zero fun _ hj => if_neg (side_notMem_other s R hs hne (Finset.mem_Icc.1 hj).1
    ((Finset.mem_Icc.1 hj).2.trans hk))

end FloerTheory.BorderedUniqueness
