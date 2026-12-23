import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalRootVector
import Canon.Lemmas.QuantumGroup.UhSl2Rep
import Canon.Published.QuantumGroup.HadicLusztigGenerators

/-!
# Generators of the integral form of the h-adic quantum group

The generators of Lusztig's integral form inside the h-adic quantum group are collected in two sets,
`Canon.FormalQuantumGroup.integralGenerators` and `Published.QuantumGroup.hadicLusztigGenerators`.
Both hold the divided powers of the `E i` and the `F i` and the powers of the parameter `v`. The
first also holds the elements `K γ` for all `γ` in the root lattice, the second only the `K i` and
their inverses. So the first set is larger, but both generate the same ring.

## Main results

* `Published.Links.HadicQuantumGroup.image_integralGenerators`: the first set is the second one
  together with all products of the `K i` and their inverses.
* `closure_image_integralGenerators`: the two sets generate the same subring.
* `image_integralGenerators_ne`: the two sets are different for an index set with one element.
-/

noncomputable section

open PowerSeries Set Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB)
open QuantumGroup.UhB (halfParameter)
open Published2.Links.FormalUh (equiv equiv_E equiv_F equiv_K)
open Finsupp (single)

namespace Published.Links.HadicQuantumGroup

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {C : CartanDatum I} {d : I → kˣ}
  (hd : ∀ i, (d i : k) = C.d i)

variable (k) in
/-- The parameters `q = e^{h / 2}` and `v = e^{h / 2}` are the same. -/
theorem q_halfParameter : UhB.q k (halfParameter k) = vParam k :=
  Units.ext (Published2.Links.FormalUh.exp_subst_X_mul_C _)

include hd in
/-- The inverse quantum factorials are the same. -/
theorem invFactorial_eq (i : I) (n : ℕ) : invFactorial d i n =
    Ring.inverse (QuantumGroup.qFactorial (UhB.q k (halfParameter k) ^ C.d i) n) := by
  rw [invFactorial, QuantumGroup.otherQFactorial_eq, q_halfParameter, q_eq_vParam_pow (hd i)]

/-- The isomorphism takes divided powers of `E i` to divided powers of `E i`. -/
theorem equiv_dividedE (i : I) (n : ℕ) : equiv hd (dividedE C.toOther.a d i n) =
    QuantumGroup.dividedPowerB (UhB.q k (halfParameter k) ^ C.d i)
      (UhB.E k C (halfParameter k) i) n := by
  rw [dividedE, map_smul, map_pow, equiv_E, invFactorial_eq hd, QuantumGroup.dividedPowerB]

/-- The isomorphism takes divided powers of `F i` to divided powers of `F i`. -/
theorem equiv_dividedF (i : I) (n : ℕ) : equiv hd (dividedF C.toOther.a d i n) =
    QuantumGroup.dividedPowerB (UhB.q k (halfParameter k) ^ C.d i)
      (UhB.F k C (halfParameter k) i) n := by
  rw [dividedF, map_smul, map_pow, equiv_F, invFactorial_eq hd, QuantumGroup.dividedPowerB]

/-- In rank one the square of `K i` is none of the generators in
`Published.QuantumGroup.hadicLusztigGenerators`. -/
theorem sq_K_notMem [Nontrivial k] [Subsingleton I] (i : I) :
    (UhB.K k C (halfParameter k) i : UhB k C (halfParameter k)) ^ 2 ∉
      QuantumGroup.hadicLusztigGenerators k C (halfParameter k) := by
  have : CharZero k := algebraRat.charZero k
  have hd (n : ℕ) (hn : n ≠ 0) : (n * C.d i : k) ≠ 0 :=
    mod_cast mul_ne_zero hn (C.d_pos i).ne'
  let δ : Matrix (Fin 2) (Fin 2) k⟦X⟧ → k := fun M ↦ coeff 1 (M 0 0) - coeff 1 (M 1 1)
  have hδ (m : ℤ) : δ !![((UhB.q k (halfParameter k) ^ m : k⟦X⟧ˣ) : k⟦X⟧), 0; 0,
      ((UhB.q k (halfParameter k) ^ (-m) : k⟦X⟧ˣ) : k⟦X⟧)] = m := by
    have h2 : algebraMap ℚ k (1 / 2) + algebraMap ℚ k (1 / 2) = 1 := by
      rw [← map_add]
      norm_num
    simp only [δ, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, UhB.coeff_one_q_zpow, halfParameter, constantCoeff_C]
    push_cast
    linear_combination (m : k) * h2
  have hs (c : k⟦X⟧) (n : ℕ) (a b : k⟦X⟧) (h : a * b = 0) : δ (c • !![0, a; b, 0] ^ n) = 0 := by
    match n with
    | 0 => simp [δ]
    | 1 => simp [δ]
    | n + 2 => simp [δ, pow_add, sq, h, mul_comm b, Matrix.mul_apply]
  have hK (j : I) := UhB.rankOneRep_K k C (halfParameter k) j
  have hK' (j : I) := UhB.rankOneRep_K_inv k C (halfParameter k) j
  simp only [← zpow_natCast, ← zpow_neg] at hK hK'
  have h₂ : δ (UhB.rankOneRep k C (halfParameter k)
      ((UhB.K k C (halfParameter k) i : UhB k C (halfParameter k)) ^ 2)) = 2 * C.d i := by
    have := hδ (C.d i + C.d i)
    rw [map_pow, hK, sq, Matrix.mul_fin_two]
    simp only [mul_zero, zero_mul, add_zero, zero_add, ← Units.val_mul, ← zpow_add, ← neg_add, this]
    push_cast
    ring
  rintro (((⟨j, n, h⟩ | ⟨j, n, h⟩) | ⟨j, h | h⟩) | ⟨m, h⟩) <;> rw [h] at h₂
  · rw [QuantumGroup.dividedPowerB, map_smul, map_pow, UhB.rankOneRep_E,
      hs _ _ _ _ (by simp)] at h₂
    exact hd 2 two_ne_zero h₂.symm
  · rw [QuantumGroup.dividedPowerB, map_smul, map_pow, UhB.rankOneRep_F,
      hs _ _ _ _ (by simp)] at h₂
    exact hd 2 two_ne_zero h₂.symm
  · rw [hK, hδ, Subsingleton.elim j i] at h₂
    push_cast at h₂
    exact hd 1 one_ne_zero (by push_cast; linear_combination -h₂)
  · rw [hK'] at h₂
    have := hδ (-C.d j)
    rw [neg_neg] at this
    rw [this, Subsingleton.elim j i] at h₂
    push_cast at h₂
    exact hd 3 three_ne_zero (by push_cast; linear_combination -h₂)
  · rw [AlgHom.commutes, Matrix.algebraMap_eq_diagonal] at h₂
    exact hd 2 two_ne_zero (h₂.symm.trans (sub_self _))

variable [Fintype I]

/-- The elements `K γ` of the root lattice as invertible elements of the h-adic quantum group. -/
def latticeUnits : Multiplicative (I →₀ ℤ) →* (UhB k C (halfParameter k))ˣ :=
  MonoidHom.toHomUnits
    { toFun := fun γ ↦ equiv hd (K C.toOther.a d γ.toAdd)
      map_one' := by
        classical
        exact (congrArg (equiv hd) (K_zero_eq_one _)).trans (map_one _)
      map_mul' := fun γ δ ↦ by rw [toAdd_mul, ← K_mul_K, map_mul] }

/-- The elements `K γ` form the group that the `K i` generate. -/
theorem range_latticeUnits :
    (latticeUnits hd).range = Subgroup.closure (range (UhB.K k C (halfParameter k))) := by
  classical
  have h (i : I) : latticeUnits hd (.ofAdd (single i 1)) = UhB.K k C (halfParameter k) i :=
    Units.ext ((congrArg (equiv hd) (K_single_one i)).trans (equiv_K hd i))
  refine le_antisymm ?_ ((Subgroup.closure_le _).2 (range_subset_iff.2 fun i ↦ ⟨_, h i⟩))
  rintro _ ⟨γ, rfl⟩
  induction γ using Multiplicative.rec with | _ γ
  induction γ using Finsupp.induction_linear with
  | zero => exact (map_one (latticeUnits hd)).symm ▸ one_mem _
  | add γ δ hγ hδ => exact (map_mul (latticeUnits hd) (.ofAdd γ) (.ofAdd δ)).symm ▸ mul_mem hγ hδ
  | single i n =>
    have e : Multiplicative.ofAdd (single i n) = .ofAdd (single i (1 : ℤ)) ^ n := by
      rw [← ofAdd_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [e, map_zpow, h]
    exact zpow_mem (Subgroup.subset_closure (mem_range_self i)) n

/-- **Generators of the integral form.** The isomorphism of the two h-adic quantum groups maps the
set `Canon.FormalQuantumGroup.integralGenerators` onto the set
`Published.QuantumGroup.hadicLusztigGenerators` together with all products of the `K i` and their
inverses. -/
theorem image_integralGenerators : equiv hd '' integralGenerators C.toOther.a d =
    QuantumGroup.hadicLusztigGenerators k C (halfParameter k) ∪
      Units.val '' (Subgroup.closure (range (UhB.K k C (halfParameter k))) : Set _) := by
  have hK : equiv hd '' range (fun γ : I →₀ ℤ ↦ K C.toOther.a d γ) =
      Units.val '' (Subgroup.closure (range (UhB.K k C (halfParameter k))) : Set _) := by
    rw [← range_latticeUnits hd, MonoidHom.coe_range, ← range_comp, ← range_comp]
    rfl
  have hv (m : ℤ) : equiv hd (((vParam k ^ m : k⟦X⟧ˣ) : k⟦X⟧) • 1) =
      algebraMap k⟦X⟧ (UhB k C (halfParameter k))
        ((UhB.q k (halfParameter k) ^ m : k⟦X⟧ˣ) : k⟦X⟧) := by
    rw [map_smul, map_one, q_halfParameter, Algebra.algebraMap_eq_smul_one]
  rw [integralGenerators, image_union, image_union, image_union, hK]
  ext x
  constructor
  · rintro (((⟨_, ⟨⟨i, n⟩, rfl⟩, rfl⟩ | ⟨_, ⟨⟨i, n⟩, rfl⟩, rfl⟩) | h) | ⟨_, ⟨m, rfl⟩, rfl⟩)
    · exact .inl (.inl (.inl (.inl ⟨i, n, equiv_dividedE hd i n⟩)))
    · exact .inl (.inl (.inl (.inr ⟨i, n, equiv_dividedF hd i n⟩)))
    · exact .inr h
    · exact .inl (.inr ⟨m, hv m⟩)
  · rintro ((((⟨i, n, rfl⟩ | ⟨i, n, rfl⟩) | ⟨i, rfl | rfl⟩) | ⟨m, rfl⟩) | h)
    · exact .inl (.inl (.inl ⟨_, ⟨(i, n), rfl⟩, equiv_dividedE hd i n⟩))
    · exact .inl (.inl (.inr ⟨_, ⟨(i, n), rfl⟩, equiv_dividedF hd i n⟩))
    · exact .inl (.inr ⟨_, Subgroup.subset_closure (mem_range_self i), rfl⟩)
    · exact .inl (.inr ⟨_, inv_mem (Subgroup.subset_closure (mem_range_self i)), rfl⟩)
    · exact .inr ⟨_, ⟨m, rfl⟩, hv m⟩
    · exact .inl (.inr h)

/-- The two sets generate the same subring. -/
theorem closure_image_integralGenerators :
    Subring.closure (equiv hd '' integralGenerators C.toOther.a d) =
      Subring.closure (QuantumGroup.hadicLusztigGenerators k C (halfParameter k)) := by
  rw [image_integralGenerators]
  refine le_antisymm (Subring.closure_le.2 (union_subset Subring.subset_closure ?_))
    (Subring.closure_mono subset_union_left)
  rintro _ ⟨u, hu, rfl⟩
  have hK {x : UhB k C (halfParameter k)} (i : I) (h : x = UhB.K k C (halfParameter k) i ∨
      x = ((UhB.K k C (halfParameter k) i)⁻¹ : (UhB k C (halfParameter k))ˣ)) :
      x ∈ Subring.closure (QuantumGroup.hadicLusztigGenerators k C (halfParameter k)) :=
    Subring.subset_closure (.inl (.inr ⟨i, h⟩))
  suffices (u : UhB k C (halfParameter k)) ∈
      Subring.closure (QuantumGroup.hadicLusztigGenerators k C (halfParameter k)) ∧
      ((u⁻¹ : (UhB k C (halfParameter k))ˣ) : UhB k C (halfParameter k)) ∈
        Subring.closure (QuantumGroup.hadicLusztigGenerators k C (halfParameter k)) from this.1
  induction hu using Subgroup.closure_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    exact ⟨hK i (.inl rfl), hK i (.inr rfl)⟩
  | one => simp [one_mem]
  | mul u v _ _ hu hv =>
    rw [mul_inv_rev, Units.val_mul, Units.val_mul]
    exact ⟨mul_mem hu.1 hv.1, mul_mem hv.2 hu.2⟩
  | inv u _ hu => exact ⟨hu.2, by rw [inv_inv]; exact hu.1⟩

/-- For an index set with one element the two sets are different. -/
theorem image_integralGenerators_ne [Nontrivial k] [Nonempty I] [Subsingleton I] :
    equiv hd '' integralGenerators C.toOther.a d ≠
      QuantumGroup.hadicLusztigGenerators k C (halfParameter k) := fun h ↦ by
  obtain ⟨i⟩ := ‹Nonempty I›
  refine sq_K_notMem (k := k) (C := C) i (h ▸ (image_integralGenerators hd).ge (.inr ?_))
  exact ⟨_, pow_mem (Subgroup.subset_closure (mem_range_self i)) 2, Units.val_pow_eq_pow_val _ 2⟩

end Published.Links.HadicQuantumGroup
