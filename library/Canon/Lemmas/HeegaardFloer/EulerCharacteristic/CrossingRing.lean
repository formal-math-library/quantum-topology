/-
The crossing matrix over the group ring of a finite quotient counts generators label by label.
-/
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Generators counted by their labels

Circles of two families cross in finitely many points, each with a sign, and along a circle of
the second family the labels of the crossings in a finite abelian group `H` jump by the
generators of `H` that belong to the circles of the first family.  The telescoping sum along each
circle says that the crossing matrix over the group ring kills the vector of the `[hᵢ] - 1`.  So
its determinant is a multiple of the sum of all group elements; as the integral determinant has
absolute value `#H`, that multiple is `±1`, and every label is carried by an odd number of
generators.

Turaev, *Introduction to combinatorial torsions*, II.4; Ozsváth and Szabó, *Holomorphic disks and
three-manifold invariants: properties and applications*, Proposition 5.1.

## Main results

* `FloerAnalysis.CrossingRing.sum_single_sub_one`: the telescoping sum.
* `FloerAnalysis.CrossingRing.natAbs_coeff_det_eq_one`: the coefficients of the determinant.
* `FloerAnalysis.CrossingRing.odd_ncard_generators`: the count.
-/

open Finset

namespace FloerAnalysis.CrossingRing

variable {H : Type*} [AddCommGroup H]

/-- The telescoping sum of the jumps of ordered points. -/
theorem sum_single_sub_one {P : Type*} (s : Finset P) (T : P → ℝ) (hT : Set.InjOn T s)
    (jump : P → H) :
    ∑ p ∈ s, (AddMonoidAlgebra.single ((∑ q ∈ s.filter (fun q => T q < T p), jump q) + jump p)
        (1 : ℤ) -
      AddMonoidAlgebra.single (∑ q ∈ s.filter (fun q => T q < T p), jump q) 1) =
      AddMonoidAlgebra.single (∑ p ∈ s, jump p) 1 - 1 := by
  classical
  induction s using Finset.induction_on_max_value T with
  | empty => simp [AddMonoidAlgebra.one_def]
  | @insert a s ha hmax ih =>
    have hlt : ∀ p ∈ s, T p < T a := fun p hp => lt_of_le_of_ne (hmax p hp) fun e =>
      ha (hT (by simp [hp]) (by simp) e ▸ hp)
    have h1 : ∀ p ∈ s, (insert a s).filter (fun q => T q < T p) =
        s.filter (fun q => T q < T p) := fun p hp => by
      rw [filter_insert, if_neg (not_lt.2 (hlt p hp).le)]
    have h2 : (insert a s).filter (fun q => T q < T a) = s := by
      rw [filter_insert, if_neg (lt_irrefl _), filter_true_of_mem hlt]
    rw [Finset.sum_insert ha, Finset.sum_insert ha, h2]
    refine (congrArg (_ + ·) ((Finset.sum_congr rfl fun p hp => by rw [h1 p hp]).trans
      (ih (hT.mono (by simp))))).trans ?_
    simp only [add_comm (∑ q ∈ s, jump q) (jump a)]
    abel

variable [Finite H] {g : ℕ}

/-- **The determinant is a sum of all elements up to sign.**  If a square matrix over the group
ring of a finite abelian group kills a vector of unit multiples of `[hᵢ] - 1`, with the `hᵢ`
generating the group, and the determinant of its augmentation has absolute value `#H`, then every
coefficient of its determinant is `1` or `-1`. -/
theorem natAbs_coeff_det_eq_one (M : Matrix (Fin g) (Fin g) (AddMonoidAlgebra ℤ H))
    (h a : Fin g → H) (hgen : AddSubgroup.closure (Set.range h) = ⊤)
    (hkill : ∀ j, ∑ i, M j i * (AddMonoidAlgebra.single (a i) 1 *
      (AddMonoidAlgebra.single (h i) 1 - 1)) = 0)
    (haug : (M.map (AddMonoidAlgebra.lift ℤ ℤ H 1)).det.natAbs = Nat.card H) (η : H) :
    (M.det.coeff η).natAbs = 1 := by
  classical
  have : Fintype H := Fintype.ofFinite H
  have hdet : ∀ i, M.det * AddMonoidAlgebra.single (h i) 1 = M.det := by
    intro i
    let v : Fin g → AddMonoidAlgebra ℤ H := fun i =>
      AddMonoidAlgebra.single (a i) 1 * (AddMonoidAlgebra.single (h i) 1 - 1)
    have hv : M.mulVec v = 0 := funext fun j => by simpa [Matrix.mulVec, dotProduct, v] using hkill j
    have h0 : (M.adjugate * M).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h0
    have h1 : M.det * v i = 0 := congrFun h0 i
    have h2 : M.det * v i * AddMonoidAlgebra.single (-a i) 1 = 0 := by rw [h1, zero_mul]
    have hu : AddMonoidAlgebra.single (a i) (1 : ℤ) * AddMonoidAlgebra.single (-a i) 1 = 1 := by
      rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one, AddMonoidAlgebra.one_def]
    rw [mul_assoc, show v i * AddMonoidAlgebra.single (-a i) 1 =
      AddMonoidAlgebra.single (h i) 1 - 1 by
        simp only [v]; rw [mul_right_comm, hu, one_mul], mul_sub, mul_one, sub_eq_zero] at h2
    exact h2
  let K : AddSubgroup H :=
    { carrier := {x | M.det * AddMonoidAlgebra.single x 1 = M.det}
      zero_mem' := by simp [AddMonoidAlgebra.one_def.symm]
      add_mem' := fun {x y} hx hy => by
        simp only [Set.mem_ofPred_eq] at hx hy ⊢
        rw [← mul_one (1 : ℤ), ← AddMonoidAlgebra.single_mul_single, ← mul_assoc, hx, hy]
      neg_mem' := fun {x} hx => by
        simp only [Set.mem_ofPred_eq] at hx ⊢
        conv_lhs => rw [← hx]
        rw [mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
          ← AddMonoidAlgebra.one_def, mul_one] }
  have hK : ∀ x, M.det * AddMonoidAlgebra.single x 1 = M.det := fun x =>
    (AddSubgroup.closure_le K).2 (by rintro _ ⟨i, rfl⟩; exact hdet i) (hgen ▸ AddSubgroup.mem_top x)
  have hconst : ∀ x, M.det.coeff x = M.det.coeff 0 := fun x => by
    have := congrArg (fun p : AddMonoidAlgebra ℤ H => p.coeff x) (hK x)
    rwa [AddMonoidAlgebra.coeff_mul_single_apply, mul_one, add_neg_cancel, eq_comm] at this
  rw [hconst η]
  replace haug : (AddMonoidAlgebra.lift ℤ ℤ H 1 M.det).natAbs = Nat.card H := by
    rw [← haug, AlgHom.map_det]
    rfl
  have hval : AddMonoidAlgebra.lift ℤ ℤ H 1 M.det = Nat.card H * M.det.coeff 0 := by
    rw [AddMonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ fun i => by simp]
    simp [hconst, Nat.card_eq_fintype_card]
  rw [hval, Int.natAbs_mul, Int.natAbs_natCast] at haug
  exact (Nat.mul_eq_left Nat.card_pos.ne').1 haug

variable {P : Type*} [Fintype P]

/-- **Every label has an odd number of generators.**  Let the signed crossings of two families of
`g` circles have labels that run along each circle of the second family by the jumps `σ • h`, let
the `hᵢ` generate and let the integral crossing matrix have determinant `±#H`.  Then for every
`η` the choices of one crossing on each circle of either family with labels adding up to `η` are
odd in number. -/
theorem odd_ncard_generators (r c : P → Fin g) (σ : P → ℤˣ) (T : P → ℝ)
    (hT : ∀ p q, c p = c q → T p = T q → p = q) (h : Fin g → H)
    (hgen : AddSubgroup.closure (Set.range h) = ⊤)
    (htotal : ∀ j, ∑ p ∈ univ.filter (fun p => c p = j), (σ p : ℤ) • h (r p) = 0)
    (a b : Fin g → H) (lam : P → H)
    (hlam : ∀ p, lam p = a (r p) + b (c p) +
      (∑ q ∈ (univ.filter (fun q => c q = c p)).filter (fun q => T q < T p), (σ q : ℤ) • h (r q)) +
      if σ p = 1 then 0 else -h (r p))
    (hdet : (Matrix.of fun j i =>
      ∑ p ∈ univ.filter (fun p => c p = j ∧ r p = i), (σ p : ℤ)).det.natAbs = Nat.card H) (η : H) :
    Odd {x : Fin g → P | (∀ i, r (x i) = i) ∧ (Function.Bijective fun i => c (x i)) ∧
      ∑ j, lam (x j) = η}.ncard := by
  classical
  let M : Matrix (Fin g) (Fin g) (AddMonoidAlgebra ℤ H) := Matrix.of fun j i =>
    ∑ p ∈ univ.filter (fun p => c p = j ∧ r p = i), AddMonoidAlgebra.single (lam p) (σ p : ℤ)
  have hM : (M.map (AddMonoidAlgebra.lift ℤ ℤ H 1)).det.natAbs = Nat.card H := by
    rw [← hdet]
    congr 2
    ext j i
    simp [M, AddMonoidAlgebra.lift_single]
  have key := natAbs_coeff_det_eq_one M h (fun i => -a i) hgen (fun j => ?_) hM η
  · -- reduce modulo two
    have hodd : ((M.det.coeff η : ℤ) : ZMod 2) = 1 := by
      rcases Int.natAbs_eq_iff.1 key with e | e <;> rw [e] <;> decide
    have hsgn : ∀ u : ℤˣ, ((u : ℤ) : ZMod 2) = 1 := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl <;> decide
    rw [← ZMod.natCast_eq_one_iff_odd, ← hodd, Matrix.det_apply, AddMonoidAlgebra.coeff_sum,
      Finsupp.finsetSum_apply, Int.cast_sum]
    have hterm : ∀ π : Equiv.Perm (Fin g),
        ((((Equiv.Perm.sign π) • ∏ i, M (π i) i).coeff η : ℤ) : ZMod 2) =
          ((Fintype.piFinset fun i => univ.filter fun p => c p = π i ∧ r p = i).filter
            fun x => ∑ i, lam (x i) = η).card := fun π => by
      simp only [M, Matrix.of_apply, Finset.prod_univ_sum, AddMonoidAlgebra.prod_single,
        AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Units.smul_def, smul_eq_mul]
      push_cast [Finset.natCast_card_filter]
      simp [hsgn]
    rw [Finset.sum_congr rfl fun π _ => hterm π, ← Nat.cast_sum, ← Finset.card_sigma,
      Set.ncard_eq_toFinset_card']
    refine congrArg _ (Finset.card_bij (fun x hx => ⟨Equiv.ofBijective _
      ((Set.mem_toFinset.1 hx).2.1), x⟩) (fun x hx => ?_) (fun x _ y _ e => ?_) fun y hy => ?_)
    · obtain ⟨h1, -, h3⟩ := Set.mem_toFinset.1 hx
      simp [h1, h3]
    · simp only [Sigma.mk.injEq, heq_eq_eq] at e
      exact e.2
    · obtain ⟨π, x⟩ := y
      simp only [mem_sigma, mem_univ, true_and, mem_filter, Fintype.mem_piFinset] at hy
      obtain ⟨hx, hsum⟩ := hy
      have hbij : Function.Bijective fun i => c (x i) := by
        simp only [(hx _).1]
        exact π.bijective
      exact ⟨x, Set.mem_toFinset.2 ⟨fun i => (hx i).2, hbij, hsum⟩,
        Sigma.ext (Equiv.ext fun i => (hx i).1) HEq.rfl⟩
  · have key := sum_single_sub_one (univ.filter fun p => c p = j) T
      (fun p hp q hq => hT p q (((mem_filter.1 hp).2).trans (mem_filter.1 hq).2.symm))
      fun p => (σ p : ℤ) • h (r p)
    rw [htotal, ← AddMonoidAlgebra.one_def, sub_self] at key
    have hpt : ∀ p ∈ univ.filter (fun p => c p = j), AddMonoidAlgebra.single (lam p) (σ p : ℤ) *
        (AddMonoidAlgebra.single (-a (r p)) 1 * (AddMonoidAlgebra.single (h (r p)) 1 - 1)) =
        AddMonoidAlgebra.single (b j) 1 *
          (AddMonoidAlgebra.single ((∑ q ∈ (univ.filter fun q => c q = j).filter
              (fun q => T q < T p), (σ q : ℤ) • h (r q)) + (σ p : ℤ) • h (r p)) 1 -
            AddMonoidAlgebra.single (∑ q ∈ (univ.filter fun q => c q = j).filter
              (fun q => T q < T p), (σ q : ℤ) • h (r q)) 1) := by
      intro p hp
      obtain rfl := (mem_filter.1 hp).2
      rw [hlam p]
      rcases Int.units_eq_one_or (σ p) with e | e <;>
        simp [e, mul_sub, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.one_def,
          AddMonoidAlgebra.single_neg] <;> abel_nf
    calc _ = ∑ i, ∑ p ∈ (univ.filter (fun p => c p = j)).filter (fun p => r p = i),
          AddMonoidAlgebra.single (lam p) (σ p : ℤ) * (AddMonoidAlgebra.single (-a (r p)) 1 *
            (AddMonoidAlgebra.single (h (r p)) 1 - 1)) := Finset.sum_congr rfl fun i _ => by
            simp only [M, Matrix.of_apply, Finset.sum_mul, filter_filter]
            exact Finset.sum_congr rfl fun p hp => by rw [(mem_filter.1 hp).2.2]
      _ = 0 := by
        rw [Finset.sum_fiberwise, Finset.sum_congr rfl hpt, ← Finset.mul_sum, key, mul_zero]

end FloerAnalysis.CrossingRing
