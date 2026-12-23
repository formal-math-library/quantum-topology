/-
The rows of cycles on the cusps and the gluing rows of edges and loops.
-/
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.LoopFlux
import Canon.Lemmas.KnotResurgence.OneLoopTorsion.FrameCoords
import Canon.Lemmas.ThreeDIndex.EdgeLift

/-!
# The symplectic relations of edges, loops and cycles

A cycle on the cusps has a row, minus its fluxes gathered by the pairs of opposite edges.  It is
orthogonal to the rows of the edges, and its product with the row of a loop is twice the pairing
with the loop.  The row of a loop is orthogonal to the differences of edge rows.

## Main results

* `TuraevViro.GluedTetrahedra.sum_pairWeight_mul_cycleRow`: edges and cycles.
* `TuraevViro.GluedTetrahedra.sum_cornerCount_mul_sub`: loops and edges.
* `TuraevViro.GluedTetrahedra.sum_cornerCount_mul_cycleRow`: loops and cycles.
-/

noncomputable section

open Finset Equiv

namespace TuraevViro

theorem leadingEdge_eq_join (π : Perm (Fin 4)) : leadingEdge π = TetEdge.join (π 0) (π 1) := by
  ext1
  simp [leadingEdge, TetEdge.join, TetEdge.mk']

namespace GluedTetrahedra

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The row of a flux on the cusps: at each pair of opposite edges minus the fluxes through the
sides opposite to their ends. -/
def cycleRow {R : Type*} [AddCommGroup R] (φ : T.Tet → Fin 4 → Fin 4 → R) (t : T.Tet) (j : Fin 3) :
    R :=
  -∑ a, ∑ b, if (TetEdge.join a b).parameterIndex = j then φ t a b else 0

theorem sum_mul_cycleRow {R : Type*} [CommRing R] (φ : T.Tet → Fin 4 → Fin 4 → R) (g : Fin 3 → R)
    (t : T.Tet) : ∑ j, g j * cycleRow φ t j =
      -∑ a, ∑ b, g (TetEdge.join a b).parameterIndex * φ t a b := by
  simp only [cycleRow, mul_neg, sum_neg_distrib, mul_sum, mul_ite, mul_zero]
  rw [sum_comm]
  refine congrArg Neg.neg (sum_congr rfl fun a _ => ?_)
  rw [sum_comm]
  simp

/-- The row of a cycle sums to zero on each tetrahedron. -/
theorem sum_cycleRow {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : ∀ t a, ∑ b, φ t a b = 0) (t : T.Tet) :
    ∑ j, cycleRow φ t j = 0 := by
  have h := sum_mul_cycleRow φ (fun _ => 1) t
  simp only [one_mul, hφ, sum_const_zero, neg_zero] at h
  exact h

theorem cycleRow_complexFlux (φ : T.Tet → Fin 4 → Fin 4 → ℤ) (t : T.Tet) (j : Fin 3) :
    cycleRow (T.complexFlux φ) t j = ((cycleRow φ t j : ℤ) : ℂ) := by
  simp [cycleRow, complexFlux, apply_ite (Int.cast : ℤ → ℂ)]

/-- The pair of opposite edges at the first edge of an ordering. -/
theorem pairWeight_leading {R : Type*} [CommRing R] (k : T.Edge → R) (t : T.Tet)
    (π : Perm (Fin 4)) :
    T.pairWeight k t (TetEdge.join (π 0) (π 1)).parameterIndex =
      k (T.joinEdge t (π 0) (π 1)) + k (T.joinEdge t (π 2) (π 3)) := by
  have key : ∀ π : Perm (Fin 4), let j := (TetEdge.join (π 0) (π 1)).parameterIndex
      (TetEdge.join 0 (![1, 2, 3] j) = TetEdge.join (π 0) (π 1) ∧
        TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j) = TetEdge.join (π 2) (π 3)) ∨
      (TetEdge.join 0 (![1, 2, 3] j) = TetEdge.join (π 2) (π 3) ∧
        TetEdge.join (![2, 1, 1] j) (![3, 3, 2] j) = TetEdge.join (π 0) (π 1)) := by
    decide +kernel
  simp only [pairWeight, joinEdge]
  rcases key π with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
  rw [add_comm]

theorem sum_erase_start {R : Type*} [AddCommMonoid R] (π : Perm (Fin 4)) (g : Fin 4 → R) :
    ∑ x ∈ univ.erase (π 0), g x = g (π 1) + g (π 2) + g (π 3) := by
  have : ∀ π : Perm (Fin 4), univ.erase (π 0) = {π 1, π 2, π 3} := by decide +kernel
  have h := fun i j (h : i ≠ j) => π.injective.ne (a₁ := i) (a₂ := j) h
  rw [this, sum_insert (by simp [h]), sum_pair (h _ _ (by decide)), add_assoc]

/-- **Cycles are orthogonal to the edges.** -/
theorem sum_pairWeight_mul_cycleRow (k : T.Edge → ℂ)
    {φ : T.Tet → Fin 4 → Fin 4 → ℂ} (hφ : T.IsCuspCycle φ) :
    ∑ t, ∑ j, T.pairWeight k t j * cycleRow φ t j = 0 := by
  let G : T.Tet → Fin 4 → Fin 4 → ℂ := fun t a b =>
    ∑ x ∈ univ.erase a, k (T.joinEdge t a x) -
      T.pairWeight k t (TetEdge.join a b).parameterIndex
  have hG : ∀ t (π : Perm (Fin 4)), G t (π 0) (π 1) = k (T.joinEdge t (π 0) (π 2)) +
      k (T.joinEdge t (π 0) (π 3)) - k (T.joinEdge t (π 2) (π 3)) := fun t π => by
    simp only [G]
    rw [sum_erase_start, pairWeight_leading]
    ring
  have hz := sum_eq_zero_of_glue (R := ℂ) (fun t a b => G t a b * φ t a b)
    (fun t a => by simp [hφ.apply_self]) fun t a b hab => by
      obtain ⟨π, hπ, rfl, rfl⟩ := exists_even_ordering a b hab
      have hne : ∀ {i j : Fin 4}, i ≠ j → π i ≠ π j := fun h => π.injective.ne h
      have h := hG (T.neighbourSide t (π 1)).1 (T.gluingPerm t (π 1) * π)
      simp only [Perm.mul_apply, gluingPerm_apply_self] at h
      rw [hφ.glue _ _ _ hab, h, hG,
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide)),
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide)),
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide))]
      ring
  rw [← hz]
  refine sum_congr rfl fun t _ => ?_
  rw [sum_mul_cycleRow, ← sum_neg_distrib]
  refine sum_congr rfl fun a _ => ?_
  simp only [G, sub_mul, sum_sub_distrib, ← mul_sum, hφ.sum_eq_zero, mul_zero, zero_sub]

/-- The next step of a loop in the ordering of this one. -/
theorem CuspLoop.exists_step_succ (L : T.CuspLoop) (i : Fin (L.n + 1)) :
    ∃ τ : Perm (Fin 4), (τ = swap 2 3 ∨ τ = swap 1 2 * swap 2 3) ∧
      (L.step (i + 1)).1 = (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1 ∧
      (L.step (i + 1)).2 = T.gluingPerm (L.step i).1 ((L.step i).2 3) * (L.step i).2 * τ := by
  have key : ∀ τ : Perm (Fin 4), τ 0 = 0 → τ 2 = 3 →
      τ = swap 2 3 ∨ τ = swap 1 2 * swap 2 3 := by decide +kernel
  have e := L.tet_step_succ i
  set π := (L.step i).2
  set g := T.gluingPerm (L.step i).1 (π 3)
  refine ⟨π⁻¹ * g⁻¹ * (L.step (i + 1)).2, key _ ?_ ?_, congrArg Prod.fst e, by group⟩
  · simp [Perm.mul_apply, L.vertex_step_succ i, g, π]
  · have h2 : (L.step (i + 1)).2 2 = g (π 3) :=
      (congrArg Prod.snd e).trans (T.gluingPerm_apply_self _ _).symm
    simp [Perm.mul_apply, h2]

/-- **Loops are orthogonal to the differences of edge rows.** -/
theorem sum_cornerCount_mul_sub {R : Type*} [CommRing R] (L : T.CuspLoop) (k : T.Edge → R) :
    ∑ t, ∑ j, (L.cornerCount t j : R) *
      (T.pairWeight k t (j + 1) - T.pairWeight k t (j + 2)) = 0 := by
  classical
  let K (i : Fin (L.n + 1)) (x y : Fin 4) : R :=
    k (T.joinEdge (L.step i).1 ((L.step i).2 x) ((L.step i).2 y))
  let out (i : Fin (L.n + 1)) : R := K i 0 1 + K i 0 2 - K i 1 2
  let into (i : Fin (L.n + 1)) : R := K i 0 1 + K i 0 3 - K i 1 3
  have hK : ∀ i x y, K i x y = K i y x := fun i x y => by
    simp only [K, joinEdge, TetEdge.join_comm ((L.step i).2 x)]
  have hnext : ∀ i, into (i + 1) = out i := by
    intro i
    obtain ⟨τ, hτ, ht, hπ⟩ := L.exists_step_succ i
    have hne : ∀ {x y : Fin 4}, x ≠ y → (L.step i).2 x ≠ (L.step i).2 y := fun h =>
      (L.step i).2.injective.ne h
    rcases hτ with rfl | rfl
    · simp only [into, out, K, ht, hπ, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide]
      rw [T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide)),
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide)),
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide))]
    · simp only [into, ht, hπ, K, Perm.mul_apply, show swap (2 : Fin 4) 3 0 = 0 by decide,
        show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 3 = 2 by decide,
        show swap (1 : Fin 4) 2 0 = 0 by decide, show swap (1 : Fin 4) 2 1 = 2 by decide,
        show swap (1 : Fin 4) 2 2 = 1 by decide]
      rw [T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide)),
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide)),
        T.joinEdge_neighbourSide (hne (by decide)) (hne (by decide)) (hne (by decide))]
      show K i 0 2 + K i 0 1 - K i 2 1 = out i
      rw [hK i 2 1]
      ring
  have hterm : ∀ i, -((Perm.sign (L.step i).2 : ℤ) : R) *
      (T.pairWeight k (L.step i).1 ((leadingEdge (L.step i).2).parameterIndex + 1) -
        T.pairWeight k (L.step i).1 ((leadingEdge (L.step i).2).parameterIndex + 2)) =
      into i - out i := by
    intro i
    set π := (L.step i).2 with hπ
    have idx : ∀ π : Perm (Fin 4), let j := (leadingEdge π).parameterIndex
        if Perm.sign π = 1 then j + 1 = (TetEdge.join (π 0) (π 2)).parameterIndex ∧
          j + 2 = (TetEdge.join (π 0) (π 3)).parameterIndex
        else j + 2 = (TetEdge.join (π 0) (π 2)).parameterIndex ∧
          j + 1 = (TetEdge.join (π 0) (π 3)).parameterIndex := by decide +kernel
    have e2 := pairWeight_leading k (L.step i).1 (π * swap 1 2)
    have e3 := pairWeight_leading k (L.step i).1 (π * swap 1 3)
    simp only [Perm.mul_apply, show swap (1 : Fin 4) 2 0 = 0 by decide,
      show swap (1 : Fin 4) 2 1 = 2 by decide, show swap (1 : Fin 4) 2 2 = 1 by decide,
      show swap (1 : Fin 4) 2 3 = 3 by decide, show swap (1 : Fin 4) 3 0 = 0 by decide,
      show swap (1 : Fin 4) 3 1 = 3 by decide, show swap (1 : Fin 4) 3 2 = 2 by decide,
      show swap (1 : Fin 4) 3 3 = 1 by decide] at e2 e3
    have hs := idx π
    simp only [into, out]
    rcases Int.units_eq_one_or (Perm.sign π) with h | h
    · rw [if_pos h] at hs
      rw [h, hs.1, hs.2, e2, e3, show K i 1 2 = K i 2 1 from hK i 1 2]
      simp only [K, ← hπ]
      push_cast
      ring
    · rw [if_neg (by rw [h]; decide)] at hs
      rw [h, hs.1, hs.2, e2, e3, show K i 1 2 = K i 2 1 from hK i 1 2]
      simp only [K, ← hπ]
      push_cast
      ring
  calc ∑ t, ∑ j, (L.cornerCount t j : R) *
        (T.pairWeight k t (j + 1) - T.pairWeight k t (j + 2))
      = ∑ i, (into i - out i) := by
        simp only [CuspLoop.cornerCount, Int.cast_sum, sum_mul]
        rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single (L.step i).1 (fun t _ ht => sum_eq_zero fun j _ => by
            simp [Ne.symm ht]) (by simp),
          sum_eq_single (leadingEdge (L.step i).2).parameterIndex (fun j _ hj => by
            simp [Ne.symm hj]) (by simp), ← hterm i]
        simp
    _ = ∑ i, (into (i + 1) - out i) := by
        exact (sum_sub_distrib (f := into) (g := out)).trans ((congrArg (fun x => x - ∑ i, out i)
          (Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) into).symm).trans
            (sum_sub_distrib (f := fun i => into (i + 1)) (g := out)).symm)
    _ = 0 := sum_eq_zero fun i _ => by rw [hnext, sub_self]

open Classical in
/-- The pairing with a loop reads the cycle at the corners that the loop cuts off. -/
theorem cuspPairing_loopFlux (L : T.CuspLoop) {φ : T.Tet → Fin 4 → Fin 4 → ℂ}
    (h0 : ∀ t a, φ t a a = 0) (hs : ∀ t a, ∑ b, φ t a b = 0) :
    2 * T.cuspPairing (T.complexFlux (loopFlux L)) φ =
      ∑ i, ((Perm.sign (L.step i).2 : ℤ) : ℂ) *
        φ (L.step i).1 ((L.step i).2 0) ((L.step i).2 1) := by
  let ψ (i : Fin (L.n + 1)) (π : Perm (Fin 4)) (x : Fin 4) : ℂ :=
    if (L.step i).2 0 = π 0 then
      (if (L.step i).2 3 = π x then 1 else 0) - if (L.step i).2 2 = π x then 1 else 0 else 0
  have hψ : ∀ t (π : Perm (Fin 4)) x, T.complexFlux (loopFlux L) t (π 0) (π x) =
      ∑ i, if (L.step i).1 = t then ψ i π x else 0 := fun t π x => by
    simp only [complexFlux, loopFlux, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    simp only [ψ]
    split_ifs <;> simp_all
  have hfil : ∀ u : ℤˣ, ({τ | Perm.sign τ = u ∧ τ 0 = 0} : Finset (Perm (Fin 4))) =
      if u = 1 then {1, swap 1 2 * swap 2 3, swap 2 3 * swap 1 2}
        else {swap 1 2, swap 2 3, swap 1 3} := by decide +kernel
  have hi : ∀ i, ∑ π : Perm (Fin 4) with Perm.sign π = 1,
      (ψ i π 1 * φ (L.step i).1 (π 0) (π 2) - ψ i π 2 * φ (L.step i).1 (π 0) (π 1)) =
        3 * (((Perm.sign (L.step i).2 : ℤ) : ℂ) *
          φ (L.step i).1 ((L.step i).2 0) ((L.step i).2 1)) := by
    intro i
    set σ := (L.step i).2 with hσ
    have hsum := hs (L.step i).1 (σ 0)
    rw [← Equiv.sum_comp σ, Fin.sum_univ_four, h0] at hsum
    rw [sum_filter, ← Equiv.sum_comp (Equiv.mulLeft σ)]
    have hc : ∀ τ : Perm (Fin 4), Perm.sign (σ * τ) = 1 ↔ Perm.sign τ = Perm.sign σ := fun τ => by
      rw [Perm.sign_mul]
      rcases Int.units_eq_one_or (Perm.sign σ) with h | h <;>
        rcases Int.units_eq_one_or (Perm.sign τ) with h' | h' <;> simp [h, h']
    rw [← sum_filter]
    simp only [Equiv.coe_mulLeft, hc]
    rw [← sum_subset (s₁ := ({τ | Perm.sign τ = Perm.sign σ ∧ τ 0 = 0} : Finset (Perm (Fin 4))))
      (fun τ hτ => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hτ).2.1⟩) fun τ hτ hτ' => by
        have : σ 0 ≠ σ (τ 0) := fun e =>
          hτ' (mem_filter.2 ⟨mem_univ _, (mem_filter.1 hτ).2, (σ.injective e).symm⟩)
        simp [ψ, Perm.mul_apply, ← hσ, this], hfil]
    rcases Int.units_eq_one_or (Perm.sign σ) with h | h
    · rw [h, if_pos rfl, sum_insert (by decide), sum_pair (by decide)]
      simp [ψ, Perm.mul_apply, ← hσ, swap_apply_def, σ.injective.eq_iff]
      linear_combination (-1 : ℂ) * hsum
    · rw [h, if_neg (by decide), sum_insert (by decide), sum_pair (by decide)]
      simp [ψ, Perm.mul_apply, ← hσ, swap_apply_def, σ.injective.eq_iff]
      linear_combination hsum
  rw [cuspPairing]
  simp only [hψ, sum_mul, ← sum_sub_distrib, ite_mul, zero_mul]
  rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
  rw [sum_congr rfl fun i _ => by
    rw [sum_eq_single (L.step i).1 (fun t _ ht => sum_eq_zero fun π _ => by
      simp [Ne.symm ht]) (by simp)]]
  simp only [if_true, hi, ← mul_sum]
  ring

/-- **A loop pairs with a cycle by twice the pairing.** -/
theorem sum_cornerCount_mul_cycleRow (hO : T.IsOrientedIdeal) (L : T.CuspLoop)
    {φ : T.Tet → Fin 4 → Fin 4 → ℂ} (hφ : T.IsCuspCycle φ) :
    ∑ t, ∑ j, (L.cornerCount t j : ℂ) * cycleRow φ t j =
      2 * T.cuspPairing (T.complexFlux (loopFlux L)) φ := by
  classical
  let s (i : Fin (L.n + 1)) : ℂ := ((Perm.sign (L.step i).2 : ℤ) : ℂ)
  let P (i : Fin (L.n + 1)) (x y : Fin 4) : ℂ :=
    φ (L.step i).1 ((L.step i).2 x) ((L.step i).2 y)
  let out (i : Fin (L.n + 1)) : ℂ := s i * (P i 2 3 - P i 1 3)
  let into (i : Fin (L.n + 1)) : ℂ := s i * (P i 3 2 - P i 1 2)
  have hnext : ∀ i, into (i + 1) = -out i := by
    intro i
    obtain ⟨τ, hτ, ht, hπ⟩ := L.exists_step_succ i
    have hg : ∀ x, x ≠ 3 → φ (T.neighbourSide (L.step i).1 ((L.step i).2 3)).1
        (T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 x))
        (T.gluingPerm (L.step i).1 ((L.step i).2 3) ((L.step i).2 3)) = -P i x 3 := fun x hx => by
      rw [gluingPerm_apply_self]
      exact hφ.glue _ _ _ ((L.step i).2.injective.ne hx)
    rcases hτ with rfl | rfl
    · simp only [into, out, s, P, ht, hπ, Perm.mul_apply,
        show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
        show swap (2 : Fin 4) 3 3 = 2 by decide, Perm.sign_mul, hO.sign_gluingPerm,
        Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
      rw [hg 2 (by decide), hg 1 (by decide)]
      simp only [P]
      push_cast
      ring
    · simp only [into, out, s, P, ht, hπ, Perm.mul_apply,
        show swap (2 : Fin 4) 3 1 = 1 by decide, show swap (2 : Fin 4) 3 2 = 3 by decide,
        show swap (2 : Fin 4) 3 3 = 2 by decide, show swap (1 : Fin 4) 2 1 = 2 by decide,
        show swap (1 : Fin 4) 2 2 = 1 by decide, show swap (1 : Fin 4) 2 3 = 3 by decide,
        Perm.sign_mul, hO.sign_gluingPerm, Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3),
        Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
      rw [hg 2 (by decide), hg 1 (by decide)]
      simp only [P]
      push_cast
      ring
  have hA : ∀ i, ∑ a, ∑ b, (if (TetEdge.join a b).parameterIndex =
      (leadingEdge (L.step i).2).parameterIndex then φ (L.step i).1 a b else 0) =
        P i 0 1 + P i 1 0 + P i 2 3 + P i 3 2 := by
    intro i
    have key : ∀ (π : Perm (Fin 4)) x y, x ≠ y →
        ((TetEdge.join (π x) (π y)).parameterIndex = (leadingEdge π).parameterIndex ↔
          (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)) := by
      decide +kernel
    set π := (L.step i).2 with hπ
    rw [← Equiv.sum_comp π, sum_congr rfl fun x _ => (Equiv.sum_comp π _).symm]
    have : ∀ x y, (if (TetEdge.join (π x) (π y)).parameterIndex = (leadingEdge π).parameterIndex
        then φ (L.step i).1 (π x) (π y) else 0) =
        if (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 2 ∧ y = 3) ∨ (x = 3 ∧ y = 2)
          then P i x y else 0 := fun x y => by
      by_cases hxy : x = y
      · subst hxy
        simp [P, hφ.apply_self]
      · exact if_congr (key π x y hxy) rfl rfl
    simp only [this, Fin.sum_univ_four, ↓reduceIte, or_self,
      Fin.reduceEq, and_false, and_true, false_or, or_false, add_zero, zero_add]
  have hstep : ∀ i, s i * (P i 0 1 + P i 1 0 + P i 2 3 + P i 3 2) =
      s i * P i 0 1 + (out i + into i) := by
    intro i
    have h := hφ.sum_eq_zero (L.step i).1 ((L.step i).2 1)
    rw [← Equiv.sum_comp (L.step i).2, Fin.sum_univ_four, hφ.apply_self] at h
    simp only [out, into, P]
    linear_combination s i * h
  rw [cuspPairing_loopFlux L hφ.apply_self hφ.sum_eq_zero]
  calc ∑ t, ∑ j, (L.cornerCount t j : ℂ) * cycleRow φ t j
      = ∑ i, s i * (P i 0 1 + P i 1 0 + P i 2 3 + P i 3 2) := by
        simp only [CuspLoop.cornerCount, Int.cast_sum, sum_mul]
        rw [sum_congr rfl fun t _ => sum_comm, sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_eq_single (L.step i).1 (fun t _ ht => sum_eq_zero fun j _ => by
            simp [Ne.symm ht]) (by simp),
          sum_eq_single (leadingEdge (L.step i).2).parameterIndex (fun j _ hj => by
            simp [Ne.symm hj]) (by simp)]
        simp only [and_self, if_true, Int.cast_neg, cycleRow, neg_mul, mul_neg, neg_neg, s, hA]
    _ = ∑ i, s i * P i 0 1 + (∑ i, out i + ∑ i, into (i + 1)) := by
        simp only [hstep, sum_add_distrib]
        exact congrArg (fun x => _ + (_ + x))
          (Equiv.sum_comp (Equiv.addRight (1 : Fin (L.n + 1))) into).symm
    _ = _ := by simp [hnext, s, P]

end GluedTetrahedra

end TuraevViro

end
