/-
Combinations of shifted power series in `y = u^{-α}` evaluated at a point of the torus.
-/
import Canon.Lemmas.RootSystem.FiniteType
import Canon.QuantumGroup.QuantumAffineTransferMatrix
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# Shifted power series at a point of the torus

A finite combination `∑ u^y F_y`, the `F_y` power series in the `y_i = u^{-α_i}`, is a series in
the characters of the weight lattice.  Two such combinations with the same coefficient at every
weight take the same value in an algebra that receives the power series and has a compatible point
of the torus.  Joint eigenvectors of the coefficients of series of matrices are eigenvectors of
those of their products.

## Main declarations

* `GarsideBaxter.Transfer.sum_weight_mul_eq`.
* `GarsideBaxter.Transfer.coeff_mul_mulVec`, `coeff_list_prod_mulVec`.
-/

open QuantumGroup

namespace GarsideBaxter.Transfer

section evaluation

variable {I : Type*} [Fintype I] {C : CartanDatum I} {R Ω : Type*} [CommRing R] [CommRing Ω]

/-- **Equal coefficients give equal values.** If two finite combinations of shifted power series
have the same coefficient at every weight, their values at a compatible point are equal. -/
theorem sum_weight_mul_eq (hC : C.IsFiniteType) (φ : MvPowerSeries I R →+* Ω) (v : I → Ωˣ)
    (hv : ∀ n : I → ℕ, ((∏ i, v i ^ C.toWeight (fun i => (n i : ℤ)) i : Ωˣ) : Ω) *
      ∏ i, φ (MvPowerSeries.X i) ^ n i = 1)
    (Y : Finset (I → ℤ)) (F G : (I → ℤ) → MvPowerSeries I R)
    (h : ∀ ν : I → ℤ,
      ∑ y ∈ Y, ∑ᶠ n ∈ {n : I →₀ ℕ | C.toWeight (fun i => (n i : ℤ)) = y - ν},
          MvPowerSeries.coeff n (F y) =
        ∑ y ∈ Y, ∑ᶠ n ∈ {n : I →₀ ℕ | C.toWeight (fun i => (n i : ℤ)) = y - ν},
          MvPowerSeries.coeff n (G y)) :
    ∑ y ∈ Y, ((∏ i, v i ^ y i : Ωˣ) : Ω) * φ (F y) =
      ∑ y ∈ Y, ((∏ i, v i ^ y i : Ωˣ) : Ω) * φ (G y) := by
  classical
  let Λ : (I → ℤ) →+ (I → ℤ) :=
    { toFun := C.toWeight, map_zero' := C.toWeight_zero, map_add' := C.toWeight_add }
  let κ : (I → ℤ) → (I → ℤ) ⧸ Λ.range := QuotientAddGroup.mk
  rw [← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Y.image κ)
      fun y hy => Finset.mem_image_of_mem κ hy,
    ← Finset.sum_fiberwise_of_maps_to (g := κ) (t := Y.image κ)
      fun y hy => Finset.mem_image_of_mem κ hy]
  refine Finset.sum_congr rfl fun c hc => ?_
  obtain ⟨s, -, hsc⟩ := Finset.mem_image.1 hc
  set S := Y.filter fun y => κ y = c with hS
  have hcos : ∀ y, κ y = c → ∃ a : I → ℤ, y = s + C.toWeight a := fun y hy => by
    obtain ⟨a, ha⟩ := QuotientAddGroup.eq.1 (hsc.trans hy.symm : κ s = κ y)
    exact ⟨a, by rw [show C.toWeight a = -s + y from ha, add_neg_cancel_left]⟩
  choose a ha using hcos
  set N : I → ℤ := fun i =>
    ((S.attach.sup fun y => (a y.1 (Finset.mem_filter.1 y.2).2 i).natAbs : ℕ) : ℤ)
  have hN : ∀ y (hy : y ∈ S) i, a y (Finset.mem_filter.1 hy).2 i ≤ N i := fun y hy i =>
    Int.le_natAbs.trans (Int.ofNat_le.2
      (Finset.le_sup (f := fun y : S => (a y.1 (Finset.mem_filter.1 y.2).2 i).natAbs)
        (Finset.mem_attach S ⟨y, hy⟩)))
  set y₀ : I → ℤ := s + C.toWeight N
  -- the distance of a weight of the class to the bound
  set d : (I → ℤ) → I →₀ ℕ := fun y =>
    if hy : κ y = c then Finsupp.equivFunOnFinite.symm fun i => (N i - a y hy i).toNat else 0
  have hd : ∀ y ∈ S, y + C.toWeight (fun i => (d y i : ℤ)) = y₀ := fun y hy => by
    have hyc := (Finset.mem_filter.1 hy).2
    have : (fun i => (d y i : ℤ)) = N - a y hyc := funext fun i => by
      simp only [d, dif_pos hyc, Finsupp.coe_equivFunOnFinite_symm, Pi.sub_apply]
      exact Int.toNat_of_nonneg (sub_nonneg.2 (hN y hy i))
    conv_lhs => arg 1; rw [ha y hyc]
    rw [this, add_assoc, ← C.toWeight_add, add_sub_cancel]
  have hval : ∀ (F : (I → ℤ) → MvPowerSeries I R), ∀ y ∈ S,
      ((∏ i, v i ^ y i : Ωˣ) : Ω) * φ (F y) =
        ((∏ i, v i ^ y₀ i : Ωˣ) : Ω) * φ (MvPowerSeries.monomial (d y) 1 * F y) := fun F y hy => by
    rw [← hd y hy, map_mul, MvPowerSeries.monomial_eq', map_mul, map_one, map_one, one_mul,
      map_finsuppProd, Finsupp.prod_fintype _ _ fun i => by simp]
    simp only [map_pow, Pi.add_apply, zpow_add, Finset.prod_mul_distrib, Units.val_mul]
    linear_combination (-(((∏ i, v i ^ y i : Ωˣ) : Ω) * φ (F y))) * hv fun i => d y i
  rw [Finset.sum_congr rfl (hval F), Finset.sum_congr rfl (hval G), ← Finset.mul_sum,
    ← Finset.mul_sum, ← map_sum, ← map_sum]
  congr 2
  refine MvPowerSeries.ext fun n => ?_
  have hterm : ∀ (F : (I → ℤ) → MvPowerSeries I R),
      MvPowerSeries.coeff n (∑ y ∈ S, MvPowerSeries.monomial (d y) 1 * F y) =
        ∑ y ∈ Y, ∑ᶠ m ∈ {m : I →₀ ℕ | C.toWeight (fun i => (m i : ℤ)) =
          y - (y₀ - C.toWeight fun i => (n i : ℤ))}, MvPowerSeries.coeff m (F y) := by
    intro F
    rw [map_sum, hS, Finset.sum_filter]
    refine Finset.sum_congr rfl fun y hy => ?_
    by_cases hyc : κ y = c
    · have hyS : y ∈ S := Finset.mem_filter.2 ⟨hy, hyc⟩
      have hset : {m : I →₀ ℕ | C.toWeight (fun i => (m i : ℤ)) =
          y - (y₀ - C.toWeight fun i => (n i : ℤ))} = {m | m + d y = n} := Set.ext fun m => by
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, ← hd y hyS,
          show y - (y + C.toWeight (fun i => (d y i : ℤ)) - C.toWeight fun i => (n i : ℤ)) =
            C.toWeight (fun i => (n i : ℤ)) - C.toWeight (fun i => (d y i : ℤ)) by abel,
          eq_sub_iff_add_eq, ← C.toWeight_add, hC.toWeight_injective.eq_iff, funext_iff,
          DFunLike.ext_iff]
        refine forall_congr' fun i => ?_
        simp only [Pi.add_apply, Finsupp.add_apply]
        omega
      rw [if_pos hyc, MvPowerSeries.coeff_monomial_mul, hset]
      split_ifs with hle
      · rw [one_mul, show {m : I →₀ ℕ | m + d y = n} = {n - d y} from Set.ext fun m =>
          ⟨fun hm => by rw [Set.mem_singleton_iff, ← hm.out, add_tsub_cancel_right],
            fun hm => by rw [Set.mem_singleton_iff.1 hm]; exact tsub_add_cancel_of_le hle⟩,
          finsum_mem_singleton]
      · rw [show {m : I →₀ ℕ | m + d y = n} = ∅ from
          Set.eq_empty_of_forall_notMem fun m hm => hle (hm.out ▸ le_add_self), finsum_mem_empty]
    · rw [if_neg hyc, show {m : I →₀ ℕ | C.toWeight (fun i => (m i : ℤ)) =
          y - (y₀ - C.toWeight fun i => (n i : ℤ))} = ∅ from
        Set.eq_empty_of_forall_notMem fun m hm => hyc ?_, finsum_mem_empty]
      refine (QuotientAddGroup.eq.2 ?_ : κ y = κ s).trans hsc
      refine ⟨(fun i => (n i : ℤ)) - N - fun i => (m i : ℤ), ?_⟩
      change C.toWeight _ = _
      rw [C.toWeight_sub, C.toWeight_sub, hm.out]
      simp only [y₀]
      abel
  rw [hterm F, hterm G]
  exact h _

end evaluation

section eigen

variable {n Ω : Type*} [Fintype n] [DecidableEq n] [CommRing Ω] {w : n → Ω}

/-- An eigenvector of the coefficients of two series is one of those of the product. -/
theorem coeff_mul_mulVec {A B : PowerSeries (Matrix n n Ω)} {α β : PowerSeries Ω}
    (hA : ∀ m, (PowerSeries.coeff m A).mulVec w = PowerSeries.coeff m α • w)
    (hB : ∀ m, (PowerSeries.coeff m B).mulVec w = PowerSeries.coeff m β • w) (m : ℕ) :
    (PowerSeries.coeff m (A * B)).mulVec w = PowerSeries.coeff m (α * β) • w := by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul, Finset.sum_smul, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Matrix.mulVec_mulVec, hB, Matrix.mulVec_smul, hA, smul_smul, mul_comm]

/-- An eigenvector of the coefficients of a list of series is one of those of the product. -/
theorem coeff_list_prod_mulVec {ι : Type*} (A : ι → PowerSeries (Matrix n n Ω))
    (α : ι → PowerSeries Ω) (l : List ι)
    (h : ∀ i ∈ l, ∀ m, (PowerSeries.coeff m (A i)).mulVec w = PowerSeries.coeff m (α i) • w)
    (m : ℕ) :
    (PowerSeries.coeff m (l.map A).prod).mulVec w = PowerSeries.coeff m (l.map α).prod • w := by
  induction l generalizing m with
  | nil => rcases eq_or_ne m 0 with rfl | hm <;> simp [PowerSeries.coeff_one, *]
  | cons i l ih =>
    rw [List.map_cons, List.map_cons, List.prod_cons, List.prod_cons]
    exact coeff_mul_mulVec (h i (List.mem_cons_self ..))
      (ih fun j hj => h j (List.mem_cons_of_mem _ hj)) m

end eigen

end GarsideBaxter.Transfer
