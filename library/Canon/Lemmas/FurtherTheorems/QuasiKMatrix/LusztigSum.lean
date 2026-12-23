/-
Lusztig's formulas for the elements `T_i` and `T_i⁻¹` of the completion of a quantum group.
-/
import Canon.Lemmas.FurtherTheorems.QuasiKMatrix.Factors

/-!
# Lusztig's formulas in the completion

On a vector of weight `λ` of an object of `O_int` the element `T_i` is the sum of the terms
`(-1)^b q_i^(b - a c) E_i^(a) F_i^(b) E_i^(c)` over the natural numbers with `-a + b - c = λ(h_i)`,
and its inverse that of the terms `(-1)^b q_i^(a c - b) F_i^(a) E_i^(b) F_i^(c)` with
`a - b + c = λ(h_i)`.  With products along words this determines the elements `T_w`.

* `FurtherTheorems.QuasiKMatrix.lusztigElement_singleton_apply`: the formula for `T_i`.
* `FurtherTheorems.QuasiKMatrix.lusztigElement_singleton_inv_apply`: the formula for `T_i⁻¹`.
* `FurtherTheorems.QuasiKMatrix.forall_eq_lusztigElement_iff`: what determines the elements `T_w`.
-/

universe u

/-- A sum over the natural numbers `a`, `b`, `c` with `b - a - c = n`, as a sum over `a` and `c`. -/
theorem finsum_triples_eq {V : Type*} [AddCommMonoid V] (f : ℕ → ℕ → ℕ → V) (n : ℤ) :
    ∑ᶠ p : ℕ × ℕ × ℕ, (if (p.2.1 : ℤ) - p.1 - p.2.2 = n then f p.1 p.2.1 p.2.2 else 0) =
      ∑ᶠ p : ℕ × ℕ, if 0 ≤ n + p.1 + p.2 then f p.1 (n + p.1 + p.2).toNat p.2 else 0 := by
  let φ (p : ℕ × ℕ) : ℕ × ℕ × ℕ := (p.1, (n + p.1 + p.2).toNat, p.2)
  have hφ : Function.Injective φ := fun p p' h => Prod.ext
    (congrArg (fun y : ℕ × ℕ × ℕ => y.1) h) (congrArg (fun y : ℕ × ℕ × ℕ => y.2.2) h)
  rw [← finsum_mem_univ (f := fun p : ℕ × ℕ × ℕ => _),
    finsum_mem_inter_support_eq _ Set.univ (Set.range φ), finsum_mem_range hφ]
  · refine finsum_congr fun p => if_congr ?_ rfl rfl
    simp only [φ]
    omega
  · refine Set.ext fun p => ⟨fun hp => ⟨⟨(p.1, p.2.2), ?_⟩, hp.2⟩, fun hp => ⟨trivial, hp.2⟩⟩
    have h : (p.2.1 : ℤ) - p.1 - p.2.2 = n := by
      by_contra h
      exact hp.2 (if_neg h)
    exact Prod.ext rfl (Prod.ext (by dsimp only [φ]; omega) rfl)

namespace FurtherTheorems.QuasiKMatrix

open QuantumGroup QuantumGroup.OIntRep
open RootDatum (rootLattice)

variable {I : Type*} {C : CartanDatum I}

/-- The integer of the sums on the vectors of weight `x`. -/
theorem weight_root_ediv (x : I → ℤ) (i : I) :
    C.weight x ((rootLattice C).root i) / (C.d i : ℤ) = x i := by
  rw [LatticeDatum.weight_rootLattice_root C x i]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne')

variable [Fintype I] {k : Type u} [Field k] [hfin : Fact C.IsFiniteType] {q : kˣ}
  [hq : Fact (∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)]

open Classical in
/-- The weight spaces of an object of `O_int` for all weights. -/
theorem isInternal_weightSpace (M : OIntRep C q) :
    DirectSum.IsInternal (weightSpace q (rootLattice C) (RepModule M.ρ)) :=
  DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace hq.out)
    (eq_top_iff.2 (M.iSup_weightSpace.symm.le.trans (iSup_le fun x =>
      le_iSup (weightSpace q (rootLattice C) (RepModule M.ρ)) (C.weight x))))

/-- `T_i` acts by Lusztig's operator. -/
theorem lusztigElement_singleton (i : I) (M : OIntRep C q) :
    (lusztigElement C q [i] : completion C q).1 M =
      Uq.lusztigT q (rootLattice C) (RepModule M.ρ) i := by
  rw [lusztigElement, List.map_singleton, List.prod_singleton]
  rfl

/-- **Lusztig's formula for `T_i`.** -/
theorem lusztigElement_singleton_apply (i : I) (M : OIntRep C q) {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) :
    (lusztigElement C q [i] : completion C q).1 M v = ∑ᶠ p : ℕ × ℕ × ℕ,
      if (p.2.1 : ℤ) - p.1 - p.2.2 = x i then
        ((-1) ^ p.2.1 * (((q ^ C.d i) ^ ((p.2.1 : ℤ) - p.1 * p.2.2) : kˣ) : k)) •
          M.ρ (dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) p.1 *
            dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) p.2.1 *
            dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) p.2.2) v
      else 0 := by
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  rw [lusztigElement_singleton, finsum_triples_eq (fun a b c =>
    ((-1) ^ b * (((q ^ C.d i) ^ ((b : ℤ) - a * c) : kˣ) : k)) •
      M.ρ (dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) a *
        dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) b *
        dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) c) v) (x i)]
  refine (Uq.lusztigT_apply_of_mem_weightSpace hq.out i (isInternal_weightSpace M)
    (Uq.exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) hq.out i)
    (Uq.exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) hq.out i) hv).trans
    ((Uq.braidSum_toEnd_eq_finsum (M := RepModule M.ρ) _ _ _ _ _ v).trans ?_)
  rw [weight_root_ediv]
  refine finsum_congr fun p => if_congr Iff.rfl ?_ rfl
  rw [map_mul, map_mul]
  rfl

/-- **Lusztig's formula for `T_i⁻¹`.** -/
theorem lusztigElement_singleton_inv_apply (i : I) (M : OIntRep C q) {x : I → ℤ} {v : M.V}
    (hv : v ∈ M.weightPiece x) :
    ((lusztigElement C q [i])⁻¹ : (completion C q)ˣ).1.1 M v = ∑ᶠ p : ℕ × ℕ × ℕ,
      if (p.1 : ℤ) - p.2.1 + p.2.2 = x i then
        ((-1) ^ p.2.1 * (((q ^ C.d i) ^ ((p.1 : ℤ) * p.2.2 - p.2.1) : kˣ) : k)) •
          M.ρ (dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) p.1 *
            dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) p.2.1 *
            dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) p.2.2) v
      else 0 := by
  classical
  have : FiniteDimensional k (RepModule M.ρ) := M.finiteDimensional
  have hE := Uq.exists_E_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := RepModule M.ρ)
    hq.out i
  have hF := Uq.exists_F_pow_smul_eq_zero_of_finiteDimensional (C := C) (M := RepModule M.ρ)
    hq.out i
  have hinv : ((lusztigElement C q [i])⁻¹ : (completion C q)ˣ).1.1 M =
      Uq.lusztigTInv q (rootLattice C) (RepModule M.ρ) i := by
    refine left_inv_eq_right_inv (congrFun (congrArg Subtype.val
      (lusztigElement C q [i]).inv_mul) M) ?_
    rw [lusztigElement_singleton]
    exact Uq.lusztigT_mul_lusztigTInv hq.out (isInternal_weightSpace M).submodule_iSup_eq_top i
      hE hF
  have e : ∀ p : ℕ × ℕ × ℕ, ((p.1 : ℤ) - p.2.1 + p.2.2 = x i) =
      ((p.2.1 : ℤ) - p.1 - p.2.2 = -x i) := fun p => propext (by omega)
  simp only [e]
  rw [hinv, finsum_triples_eq (fun a b c =>
    ((-1) ^ b * (((q ^ C.d i) ^ ((a : ℤ) * c - b) : kˣ) : k)) •
      M.ρ (dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) a *
        dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) b *
        dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) c) v) (-x i)]
  refine (Uq.lusztigTInv_apply_of_mem_weightSpace i (isInternal_weightSpace M) hE hF hv).trans
    ((Uq.lusztigSum_eq_finsum (M := RepModule M.ρ) i _ v).trans ?_)
  rw [weight_root_ediv]
  refine finsum_congr fun p => ?_
  rw [show -x i + p.1 + p.2 = (p.1 : ℤ) + p.2 - x i by ring]
  split_ifs with h
  · rw [Int.toNat_of_nonneg h, map_mul, map_mul]
    rfl
  · rfl

/-- **What determines Lusztig's elements**: products along words and Lusztig's formula for `T_i`. -/
theorem forall_eq_lusztigElement_iff {T : List I → completion C q} :
    (∀ w, T w = lusztigElement C q w) ↔
      (T [] = 1 ∧ ∀ i w, T (i :: w) = T [i] * T w) ∧
      ∀ i (M : OIntRep C q) (x : I → ℤ), ∀ v ∈ M.weightPiece x,
        (T [i]).1 M v = ∑ᶠ p : ℕ × ℕ × ℕ, if (p.2.1 : ℤ) - p.1 - p.2.2 = x i then
          ((-1) ^ p.2.1 * (((q ^ C.d i) ^ ((p.2.1 : ℤ) - p.1 * p.2.2) : kˣ) : k)) •
            M.ρ (dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) p.1 *
              dividedPowerB (q ^ C.d i) (Uq.F k q (rootLattice C) i) p.2.1 *
              dividedPowerB (q ^ C.d i) (Uq.E k q (rootLattice C) i) p.2.2) v
        else 0 := by
  constructor
  · intro h
    refine ⟨⟨(h []).trans rfl, fun i w => ?_⟩, fun i M x v hv => ?_⟩
    · rw [h, h, h, lusztigElement, lusztigElement, lusztigElement, List.map_cons, List.prod_cons,
        List.map_singleton, List.prod_singleton]
      rfl
    · rw [h]
      exact lusztigElement_singleton_apply i M hv
  · rintro ⟨⟨h0, h1⟩, h⟩ w
    have hi : ∀ i, T [i] = lusztigElement C q [i] := fun i => Subtype.ext <| funext fun M => by
      refine LinearMap.ext fun v => ?_
      have hv : v ∈ ⨆ x, M.weightPiece x := M.iSup_weightSpace.ge Submodule.mem_top
      induction hv using Submodule.iSup_induction' with
      | mem x v hv => rw [h i M x v hv, lusztigElement_singleton_apply i M hv]
      | zero => rw [map_zero, map_zero]
      | add v v' _ _ hv hv' => rw [map_add, map_add, hv, hv']
    induction w with
    | nil => exact h0
    | cons i w ih =>
      rw [h1, ih, hi, ← Units.val_mul]
      rfl

end FurtherTheorems.QuasiKMatrix
