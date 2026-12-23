/-
The steps at a switch window that exist and their Euler characteristics.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickRelationsSwitchLowered
import Canon.Lemmas.LinkPoly.FoamEvaluation.BrickWebResidue

/-!
# The steps at a switch window

A height with jumps of at most `N` has a family, `a ↦ ⌊(H + a) / N⌋`, and at a window this family
has a mover of either kind as long as the strands allow one.  So each of the three steps of a
switch joins some pair of families; over the pairs of pigments its Euler characteristics add up to
`0` for the step of two units and to the difference of the strands less one for the single steps.

* `GlFoam.Brick.floorFamily`, `GlFoam.Brick.IsBounded.isHeightFamily_floorFamily`: this family.
* `GlFoam.Brick.sum_pairs_stepEuler`: the sum over pairs as a sum over the moved pigments.
* `GlFoam.Brick.IsSwitchWindow.exists_rightMover`, `GlFoam.Brick.IsSwitchWindow.exists_leftMover`.
* `GlFoam.Brick.IsSwitchWindow.sum_stepEuler_rightMover`, `sum_stepEuler_leftMover`,
  `sum_stepEuler_movers`: the sums.
-/

namespace GlFoam

namespace Brick

variable {N : ℕ}

/-- The heights `⌊(H + a) / N⌋` of the pigments `a`. -/
noncomputable def floorFamily (H : ℤ × ℤ →₀ ℤ) (N : ℕ) (a : Fin N) : ℤ × ℤ →₀ ℤ :=
  H.mapRange (fun z => (z + (a : ℤ)) / (N : ℤ))
    (Int.ediv_eq_zero_of_lt (by omega) (by have := a.2; omega))

/-- The values of these heights. -/
@[simp]
theorem floorFamily_apply (H : ℤ × ℤ →₀ ℤ) (a : Fin N) (q : ℤ × ℤ) :
    floorFamily H N a q = (H q + (a : ℤ)) / (N : ℤ) := rfl

/-- The parts `⌊(z + a) / N⌋` add up to `z`. -/
theorem sum_floor (hN : 0 < N) (z : ℤ) : ∑ a : Fin N, (z + (a : ℤ)) / (N : ℤ) = z := by
  have hstep : ∀ z : ℤ, ∑ a : Fin N, (z + 1 + (a : ℤ)) / (N : ℤ) =
      (∑ a : Fin N, (z + (a : ℤ)) / (N : ℤ)) + 1 := fun z => by
    rw [← sub_eq_iff_eq_add', ← Finset.sum_sub_distrib,
      Fin.sum_univ_eq_sum_range fun k => (z + 1 + (k : ℤ)) / (N : ℤ) - (z + (k : ℤ)) / (N : ℤ)]
    have key := Finset.sum_range_sub (fun k : ℕ => (z + (k : ℤ)) / (N : ℤ)) N
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero, add_zero] at key
    simp only [show ∀ k : ℤ, z + 1 + k = z + (k + 1) from fun k => by ring]
    rw [key,
      Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self (by omega)]
    ring
  induction z using Int.induction_on with
  | zero => exact Finset.sum_eq_zero fun a _ => Int.ediv_eq_zero_of_lt (by omega) (by
      have := a.2; omega)
  | succ n ih => rw [hstep, ih]
  | pred n ih =>
    have := hstep (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    linarith

/-- **A bounded height has a family.** -/
theorem IsBounded.isHeightFamily_floorFamily {H : ℤ × ℤ →₀ ℤ} (hb : IsBounded N H) (hN : 0 < N) :
    IsHeightFamily H (floorFamily H N) := by
  refine isHeightFamily_iff.2 ⟨Finsupp.ext fun q => ?_, fun a s => ?_⟩
  · rw [Finsupp.finsetSum_apply]
    simp only [floorFamily_apply]
    exact sum_floor hN _
  · have hs := hb s
    have hN' : (0 : ℤ) < N := by exact_mod_cast hN
    simp only [jump, floorFamily_apply] at hs ⊢
    constructor <;> intro h
    · have h1 := Int.ediv_le_ediv hN'
        (show H (rightBrick s) + (a : ℤ) ≤ H (leftBrick s) + a by omega)
      have h2 := Int.ediv_le_ediv hN'
        (show H (leftBrick s) + (a : ℤ) ≤ H (rightBrick s) + a + N by omega)
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hN'.ne'] at h2
      omega
    · have h1 := Int.ediv_le_ediv hN'
        (show H (leftBrick s) + (a : ℤ) ≤ H (rightBrick s) + a by omega)
      have h2 := Int.ediv_le_ediv hN'
        (show H (rightBrick s) + (a : ℤ) ≤ H (leftBrick s) + a + N by omega)
      rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hN'.ne'] at h2
      omega

/-- A symmetric function of pairs of pigments that vanishes unless exactly one is in `S`, summed
over the pairs, is summed over `S` and all pigments. -/
theorem sum_pairs_of_symm (e : Fin N → Fin N → ℤ) (S : Finset (Fin N))
    (hsymm : ∀ i j, e i j = e j i) (h0 : ∀ i j, (i ∈ S ↔ j ∈ S) → e i j = 0) :
    ∑ x ∈ pigmentPairs N, e x.1 x.2 = ∑ i ∈ S, ∑ j, e i j := by
  classical
  have h1 : ∀ i j,
      e i j = (if i ∈ S then e i j else 0) + if j ∈ S then e j i else 0 := fun i j => by
    by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp [hi, hj, hsymm j i]
    all_goals simp [h0 i j (by simp [hi, hj])]
  rw [pigmentPairs, Finset.sum_filter, Fintype.sum_prod_type]
  have h2 : ∀ i j, (if i < j then e i j else 0) =
      (if i ∈ S then (if i < j then e i j else 0) else 0) +
        if j ∈ S then (if i < j then e j i else 0) else 0 := fun i j => by
    by_cases hij : i < j
    · simpa only [hij, if_true] using h1 i j
    · simp [hij]
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => h2 i j]
  simp only [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j ∈ S then (if i < j then e j i else 0) else 0)]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_mem, Finset.univ_inter]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rcases lt_trichotomy i j with h | rfl | h
  · simp [h, h.not_gt]
  · simp [h0 i i Iff.rfl]
  · simp [h, h.not_gt]

/-- The Euler characteristics of a step, over the pairs, by its moved pigments. -/
theorem sum_pairs_stepEuler (p : ℤ × ℤ) (b a : Fin N → ℤ × ℤ →₀ ℤ) (S : Finset (Fin N))
    (hS : ∀ x, a x p = b x p ↔ x ∉ S) :
    ∑ x ∈ pigmentPairs N, stepEuler p b a x.1 x.2 = ∑ i ∈ S, ∑ j, stepEuler p b a i j := by
  refine sum_pairs_of_symm _ S (fun i j => ?_) fun i j h => ?_
  · simp only [stepEuler, legCount_sub_comm (b i) (b j), iff_comm (a := a i p = b i p)]
  · simp only [stepEuler, hS, not_congr h, if_true]

namespace IsSwitchWindow

variable {H : ℤ × ℤ →₀ ℤ} {p : ℤ × ℤ}

/-- The family of a bounded height has a right mover. -/
theorem exists_rightMover (hw : IsSwitchWindow N H p) (hb : IsBounded N H) :
    ∃ γ : HeightFamily H N, (rightMovers p γ.1).Nonempty := by
  have hN : 0 < N := by have := hw.nonneg; have := hw.lt; omega
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  have hk : H (lowerLeft p) - H p ≤ N := by
    have := hb ((p.1, p.2), 1)
    simp [jump, leftBrick, rightBrick, lowerLeft] at this ⊢
    omega
  refine ⟨⟨_, hb.isHeightFamily_floorFamily hN⟩,
    ⟨((-H p - 1) % N).toNat, by have := Int.emod_lt_of_pos (-H p - 1) hN'; omega⟩, ?_⟩
  have h0 := Int.emod_nonneg (-H p - 1) hN'.ne'
  have h1 := Int.mul_ediv_add_emod (-H p - 1) N
  set r := (-H p - 1) % (N : ℤ)
  set q := (-H p - 1) / (N : ℤ)
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  simp only [floorFamily_apply]
  rw [show (((-H p - 1) % (N : ℤ)).toNat : ℤ) = r from Int.toNat_of_nonneg h0]
  have e : ∀ (z : ℤ) k, (N : ℤ) * k ≤ z → z < N * (k + 1) → z / N = k := fun z k ha hb' =>
    (Int.ediv_eq_iff_of_pos hN').2 ⟨by linarith, by linarith⟩
  have hr := hw.nonneg
  have hl := hw.lt
  have hp := hw.pos
  rw [e (H p + r) (-q - 1) (by linarith) (by linarith),
    e (H (lowerLeft p) + r) (-q) (by linarith) (by linarith),
    e (H (lowerRight p) + r) (-q - 1) (by linarith) (by linarith)]
  omega

/-- The family of a bounded height has a left mover where the strands allow one. -/
theorem exists_leftMover (hw : IsSwitchWindow N H p) (hb : IsBounded N H)
    (hl : H (lowerRight p) < H p) (hk : H (lowerLeft p) - H p < N) :
    ∃ γ : HeightFamily H N, (leftMovers p γ.1).Nonempty := by
  have hN : 0 < N := by have := hw.nonneg; have := hw.lt; omega
  have hN' : (0 : ℤ) < N := by exact_mod_cast hN
  refine ⟨⟨_, hb.isHeightFamily_floorFamily hN⟩,
    ⟨((-H p) % N).toNat, by have := Int.emod_lt_of_pos (-H p) hN'; omega⟩, ?_⟩
  have h0 := Int.emod_nonneg (-H p) hN'.ne'
  have h1 := Int.mul_ediv_add_emod (-H p) N
  set r := (-H p) % (N : ℤ)
  set q := (-H p) / (N : ℤ)
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
  simp only [floorFamily_apply]
  rw [show (((-H p) % (N : ℤ)).toNat : ℤ) = r from Int.toNat_of_nonneg h0]
  have e : ∀ (z : ℤ) k, (N : ℤ) * k ≤ z → z < N * (k + 1) → z / N = k := fun z k ha hb' =>
    (Int.ediv_eq_iff_of_pos hN').2 ⟨by linarith, by linarith⟩
  have hlt := hw.lt
  have hp := hw.pos
  rw [e (H p + r) (-q) (by linarith) (by linarith),
    e (H (lowerLeft p) + r) (-q) (by linarith) (by linarith),
    e (H (lowerRight p) + r) (-q - 1) (by linarith) (by linarith)]
  omega

/-- A right mover and any other pigment: twice the changes along the four legs. -/
theorem legCount_rightMover (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {c : Fin N} (hc : c ∈ rightMovers p γ) (x : Fin N) :
    (legCount (γ c - γ x) p : ℤ) =
      2 * ((1 - (γ x (lowerLeft p) - γ x p)) + (γ x p - γ x (lowerRight p))) := by
  obtain ⟨⟨hu, hv⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) c
  obtain ⟨⟨hu', hv'⟩, ⟨h1, h2⟩, -, ⟨h3, h4⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) x
  obtain ⟨e₁, e₂⟩ := hw.flat hγ c
  obtain ⟨e₃, e₄⟩ := hw.flat hγ x
  obtain ⟨hcl, hcr⟩ := (Finset.mem_filter.1 hc).2
  obtain ⟨i, j⟩ := p
  simp only [below, above, lowerLeft, upperLeft, lowerRight, upperRight] at *
  simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, Finsupp.sub_apply]
  push_cast
  omega

/-- A left mover and any other pigment: twice the changes along the four legs. -/
theorem legCount_leftMover (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {q : Fin N} (hq : q ∈ leftMovers p γ) (x : Fin N) :
    (legCount (γ q - γ x) p : ℤ) =
      2 * ((γ x (lowerLeft p) - γ x p) + (1 - (γ x p - γ x (lowerRight p)))) := by
  obtain ⟨⟨hu, hv⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) q
  obtain ⟨⟨hu', hv'⟩, ⟨h1, h2⟩, -, ⟨h3, h4⟩, -⟩ := hw.around (m := 0) (by simpa using hγ) x
  obtain ⟨e₁, e₂⟩ := hw.flat hγ q
  obtain ⟨e₃, e₄⟩ := hw.flat hγ x
  obtain ⟨hql, hqr⟩ := (Finset.mem_filter.1 hq).2
  obtain ⟨i, j⟩ := p
  simp only [below, above, lowerLeft, upperLeft, lowerRight, upperRight] at *
  simp only [legCount_eq, hexNeighbour, Fin.sum_univ_six, show (0 : Fin 6) - 1 = 5 by decide,
    show (1 : Fin 6) - 1 = 0 by decide, show (2 : Fin 6) - 1 = 1 by decide,
    show (3 : Fin 6) - 1 = 2 by decide, show (4 : Fin 6) - 1 = 3 by decide,
    show (5 : Fin 6) - 1 = 4 by decide, Matrix.cons_val, Finsupp.sub_apply]
  push_cast
  omega

/-- The sum for the step that raises one right mover. -/
theorem sum_stepEuler_rightMover (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {c : Fin N} (hc : c ∈ rightMovers p γ) :
    ∑ x ∈ pigmentPairs N, stepEuler p γ (Brick.raise γ p (Pi.single c 1)) x.1 x.2 =
      (H (lowerLeft p) - H p) - (H p - H (lowerRight p)) - 1 := by
  rw [sum_pairs_stepEuler p _ _ {c} fun x => by simp [Pi.single_apply], Finset.sum_singleton]
  obtain ⟨hcl, hcr⟩ := (Finset.mem_filter.1 hc).2
  have h : ∀ j, stepEuler p γ (Brick.raise γ p (Pi.single c 1)) c j =
      ((γ j (lowerLeft p) - γ j p) - (γ j p - γ j (lowerRight p))) - if j = c then 1 else 0 := by
    intro j
    rcases eq_or_ne j c with rfl | hj
    · simp only [stepEuler, if_true, hcl, hcr]; ring
    · have := hw.legCount_rightMover hγ hc j
      simp only [stepEuler, raise_apply_self, Pi.single_apply, hj, if_false, if_true, add_zero,
        add_eq_left, one_ne_zero, iff_true]
      omega
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    hγ.sum_apply]

/-- The sum for the step that lowers one left mover. -/
theorem sum_stepEuler_leftMover (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {q : Fin N} (hq : q ∈ leftMovers p γ) :
    ∑ x ∈ pigmentPairs N, stepEuler p γ (Brick.raise γ p (Pi.single q (-1))) x.1 x.2 =
      (H p - H (lowerRight p)) - (H (lowerLeft p) - H p) - 1 := by
  rw [sum_pairs_stepEuler p _ _ {q} fun x => by simp [Pi.single_apply], Finset.sum_singleton]
  obtain ⟨hql, hqr⟩ := (Finset.mem_filter.1 hq).2
  have h : ∀ j, stepEuler p γ (Brick.raise γ p (Pi.single q (-1))) q j =
      -((γ j (lowerLeft p) - γ j p) - (γ j p - γ j (lowerRight p))) - if j = q then 1 else 0 := by
    intro j
    rcases eq_or_ne j q with rfl | hj
    · simp only [stepEuler, if_true, hql, hqr]; ring
    · have := hw.legCount_leftMover hγ hq j
      simp only [stepEuler, raise_apply_self, Pi.single_apply, hj, if_false, if_true, add_zero,
        add_eq_left, neg_eq_zero, one_ne_zero, iff_true]
      omega
  simp only [h, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    if_true, hγ.sum_apply]
  ring

/-- The sum for the step of two units between a lowered left mover and a raised right mover. -/
theorem sum_stepEuler_movers (hw : IsSwitchWindow N H p) {γ : Fin N → ℤ × ℤ →₀ ℤ}
    (hγ : IsHeightFamily H γ) {c q : Fin N} (hc : c ∈ rightMovers p γ)
    (hq : q ∈ leftMovers p γ) :
    ∑ x ∈ pigmentPairs N, stepEuler p (Brick.raise γ p (Pi.single q (-1)))
      (Brick.raise γ p (Pi.single c 1)) x.1 x.2 = 0 := by
  have hne : c ≠ q := fun e => Finset.disjoint_left.1 (disjoint_movers p γ) hc (e ▸ hq)
  have hmoved : ∀ x, Brick.raise γ p (Pi.single c 1) x p =
      Brick.raise γ p (Pi.single q (-1)) x p ↔ x ∉ ({c, q} : Finset (Fin N)) := fun x => by
    simp only [raise_apply_self, Pi.single_apply, Finset.mem_insert, Finset.mem_singleton]
    split_ifs <;> simp_all
  rw [sum_pairs_stepEuler p _ _ _ hmoved, Finset.sum_pair hne, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hleg : ∀ i, legCount (Brick.raise γ p (Pi.single q (-1)) i -
      Brick.raise γ p (Pi.single q (-1)) j) p = legCount (γ i - γ j) p := fun i =>
    legCount_congr fun r hr => by simp [raise_apply_of_ne _ _ _ hr]
  have hcj := hw.legCount_rightMover hγ hc j
  have hqj := hw.legCount_leftMover hγ hq j
  simp only [stepEuler, hleg, hmoved, Finset.mem_insert, Finset.mem_singleton, true_or, or_true,
    not_true, false_iff, not_not]
  split_ifs <;> omega

end IsSwitchWindow

end Brick

end GlFoam
