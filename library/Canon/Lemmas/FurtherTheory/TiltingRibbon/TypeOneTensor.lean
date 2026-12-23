/-
Tensor products, duals and the trivial module of a restricted quantum group of finite type over
any commutative ring: the weights.
-/
import Canon.Lemmas.QuantumGroup.IntegralHopfValues
import Canon.Lemmas.QuantumGroup.RestrictedDualFinite

/-!
# Type 1 modules over any commutative ring: tensor products and duals

For a Cartan datum of finite type the restricted quantum group at a unit `ζ` of any commutative
ring `B` is a Hopf algebra, `QuantumGroup.RestrictedUq.hopfAlgebraOfIsFiniteType`.  For this
structure the weights of its modules behave as over an algebra over the rational numbers: they add
under tensor products, change their sign under duals, and the trivial module has weight `0`.

## Main results

* `FurtherTheory.TiltingRibbon.comul_kBinomial_zero`, `counit_kBinomial`: the coproduct and the
  counit on Lusztig's binomial elements.
* `FurtherTheory.TiltingRibbon.tmul_mem_weightSpace`, `isTypeOne_tensorRep`: the weights of a
  tensor product; tensor products of type 1 modules are of type 1.
* `FurtherTheory.TiltingRibbon.isTypeOne_dualRep`: the dual of a finitely generated module of
  type 1 is of type 1.
* `FurtherTheory.TiltingRibbon.isTypeOne_trivialRep`: the trivial module is of type 1.
* `FurtherTheory.TiltingRibbon.tensorRep_E_tmul`, `tensorRep_F_tmul`: the divided powers on a
  tensor product.
-/

namespace FurtherTheory.TiltingRibbon

open QuantumGroup Finset
open scoped TensorProduct

section Values

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
  (R : LatticeDatum C Λ) (hC : C.IsFiniteType) (B : Type*) [CommRing B] (ζ : Bˣ)

/-- `K_μ` is group-like in the restricted quantum group over any commutative ring. -/
theorem isGroupLikeElem_K (μ : Λ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC
    IsGroupLikeElem B (RestrictedUq.K R B ζ μ) :=
  letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC
  ⟨RestrictedUq.counit_K_ofIsFiniteType R hC B ζ μ, RestrictedUq.comul_K_ofIsFiniteType R hC B ζ μ⟩

/-- The coproduct of the restricted quantum group over any commutative ring on Lusztig's binomial
elements:
`Δ [K_i; 0 choose t] = ∑ j, K_i^j [K_i; 0 choose t - j] ⊗ K_i^(-(t - j)) [K_i; 0 choose j]`. -/
theorem comul_kBinomial_zero (i : I) (t : ℕ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.comul (R := B) (RestrictedUq.kBinomial R B ζ i 0 t) =
      ∑ j ∈ range (t + 1),
        (RestrictedUq.K R B ζ (R.root i) ^ j * RestrictedUq.kBinomial R B ζ i 0 (t - j)) ⊗ₜ[B]
          (RestrictedUq.K R B ζ (-R.root i) ^ (t - j) * RestrictedUq.kBinomial R B ζ i 0 j) := by
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  let κ : Λ → Uq.lusztigForm ℤ ℚ R := fun μ =>
    ⟨Uq.K (RatFunc ℚ) (genericParameter ℚ) R μ, Uq.K_mem_lusztigForm μ⟩
  let β : ℕ → Uq.lusztigForm ℤ ℚ R := fun s =>
    ⟨kBinom ((genericParameter ℚ) ^ C.d i)
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
        (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) 0 s,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv 0 s⟩
  have h := RestrictedUq.comul_tmul_ofIsFiniteType R hC B ζ (range (t + 1))
    (fun j => κ (R.root i) ^ j * β (t - j)) (fun j => κ (-R.root i) ^ (t - j) * β j) 1 (β t) (by
      change Uq.comul (RatFunc ℚ) (genericParameter ℚ) R _ = _
      exact Uq.comul_kBinom_zero i hv t)
  refine h.trans ?_
  refine sum_congr rfl fun j _ => ?_
  have e1 : RestrictedUq.ofLusztigForm R B ζ (κ (R.root i) ^ j * β (t - j)) =
      RestrictedUq.K R B ζ (R.root i) ^ j * RestrictedUq.kBinomial R B ζ i 0 (t - j) := by
    rw [map_mul, map_pow]
    rfl
  have e2 : RestrictedUq.ofLusztigForm R B ζ (κ (-R.root i) ^ (t - j) * β j) =
      RestrictedUq.K R B ζ (-R.root i) ^ (t - j) * RestrictedUq.kBinomial R B ζ i 0 j := by
    rw [map_mul, map_pow]
    rfl
  rw [← e1, ← e2]
  rfl

/-- The counit of the restricted quantum group over any commutative ring sends Lusztig's binomial
element `[K_i; c choose t]` to the Gaussian binomial coefficient `[c choose t]` at
`ζ_i = ζ ^ d i`. -/
theorem counit_kBinomial (i : I) (c : ℤ) (t : ℕ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType R B ζ hC
    Coalgebra.counit (R := B) (RestrictedUq.kBinomial R B ζ i c t) =
      qBinomialInt (ζ ^ C.d i) c t := by
  let _ := specializationAlgebra B ζ
  have hv : ∀ n : ℕ, n ≠ 0 → (genericParameter ℚ ^ C.d i) ^ n ≠ 1 :=
    Uq.pow_pow_ne_one_of_eq_X (genericParameter ℚ) rfl (C.d_pos i).ne'
  have h := RestrictedUq.counit_tmul_ofIsFiniteType R hC B ζ 1
    ⟨kBinom ((genericParameter ℚ) ^ C.d i) (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (R.root i))
      (Uq.K (RatFunc ℚ) (genericParameter ℚ) R (-R.root i)) c t,
      Uq.kBinom_mem_lusztigForm_laurent (genericParameter ℚ) R ℤ i hv c t⟩
    (qBinomialInt (laurentUnit ℤ ℚ ^ C.d i) c t) (by
      change Uq.counit (RatFunc ℚ) (genericParameter ℚ) R _ = _
      rw [map_kBinom, Uq.counit_K, Uq.counit_K, kBinom_one_one hv]
      have h1 := map_qBinomialInt (algebraMap (laurentSubalgebra ℤ ℚ) (RatFunc ℚ))
        (laurentUnit ℤ ℚ ^ C.d i) c t
      rw [map_pow, map_laurentUnit] at h1
      exact h1.symm)
  rw [mul_one, map_qBinomialInt, map_pow, map_specialization_laurentUnit] at h
  exact h

end Values

variable {I : Type*} [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType)
  {B : Type*} [CommRing B] {ζ : Bˣ}
  {V W : Type*} [AddCommGroup V] [Module B V] [AddCommGroup W] [Module B W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B V}
  {σ : RestrictedUq (RootDatum.rootLattice C) B ζ →ₐ[B] Module.End B W}

section Tensor

/-- The tensor product of a weight vector of weight `x` and a weight vector of weight `y` is a
weight vector of weight `x + y`, over any commutative ring. -/
theorem tmul_mem_weightSpace {x y : I → ℤ} {v : V} {w : W}
    (hv : v ∈ RestrictedUq.weightSpace ρ x) (hw : w ∈ RestrictedUq.weightSpace σ y) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    v ⊗ₜ[B] w ∈ RestrictedUq.weightSpace (Hopf.tensorRep ρ σ) (x + y) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  intro i
  refine ⟨?_, fun t => ?_⟩
  · rw [Hopf.tensorRep_of_isGroupLikeElem ρ σ (isGroupLikeElem_K _ hC B ζ _),
      TensorProduct.map_tmul, (hv i).1, (hw i).1, TensorProduct.smul_tmul_smul, Pi.add_apply,
      zpow_add, Units.val_mul]
  · rw [Hopf.tensorRep_apply, comul_kBinomial_zero, map_sum, map_sum, LinearMap.sum_apply,
      Pi.add_apply, qBinomialInt_add, sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [Algebra.TensorProduct.map_tmul, Module.endTensorEndAlgHom_apply,
      TensorProduct.AlgebraTensorModule.map_tmul,
      map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, (hv i).2, (hw i).2, map_smul,
      map_smul, RestrictedUq.K_root_pow_apply_of_mem_weightSpace hv,
      RestrictedUq.K_neg_root_pow_apply_of_mem_weightSpace hw,
      smul_smul, smul_smul, TensorProduct.smul_tmul_smul]
    congr 1
    ring

/-- The tensor product of two type 1 representations of the restricted quantum group over any
commutative ring is of type 1. -/
theorem isTypeOne_tensorRep (hρ : RestrictedUq.IsTypeOne ρ) (hσ : RestrictedUq.IsTypeOne σ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    RestrictedUq.IsTypeOne (Hopf.tensorRep ρ σ) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  rw [RestrictedUq.IsTypeOne, eq_top_iff]
  rintro z -
  induction z using TensorProduct.induction_on with
  | zero => exact Submodule.zero_mem _
  | add a b ha hb => exact Submodule.add_mem _ ha hb
  | tmul v w =>
    refine hρ.induction (p := fun v => v ⊗ₜ[B] w ∈ ⨆ x, RestrictedUq.weightSpace _ x) ?_
      (fun a b ha hb => ?_) (fun x v hv => ?_) v
    · rw [TensorProduct.zero_tmul]
      exact Submodule.zero_mem _
    · rw [TensorProduct.add_tmul]
      exact Submodule.add_mem _ ha hb
    · refine hσ.induction (p := fun w => v ⊗ₜ[B] w ∈ ⨆ x, RestrictedUq.weightSpace _ x) ?_
        (fun a b ha hb => ?_) (fun y w hw => ?_) w
      · rw [TensorProduct.tmul_zero]
        exact Submodule.zero_mem _
      · rw [TensorProduct.tmul_add]
        exact Submodule.add_mem _ ha hb
      · exact Submodule.mem_iSup_of_mem (x + y) (tmul_mem_weightSpace hC hv hw)

/-- The divided power `E_i^(r)` of the restricted quantum group over any commutative ring acts on
a tensor product through its coproduct `∑ s, ζ_i^(-s (r - s)) E_i^(s) ⊗ K_i^s E_i^(r - s)`. -/
theorem tensorRep_E_tmul (i : I) (r : ℕ) (v : V) (w : W) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    Hopf.tensorRep ρ σ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i r) (v ⊗ₜ[B] w) =
      ∑ s ∈ range (r + 1), ((((ζ ^ C.d i)⁻¹ : Bˣ) : B) ^ (s * (r - s))) •
        (ρ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i s) v ⊗ₜ[B]
          σ (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) ^ s)
            (σ (RestrictedUq.E (RootDatum.rootLattice C) B ζ i (r - s)) w)) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  rw [Hopf.tensorRep_apply, RestrictedUq.comul_E_ofIsFiniteType, map_sum, map_sum,
    LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, map_mul,
    Module.End.mul_apply]

/-- The divided power `F_i^(r)` of the restricted quantum group over any commutative ring acts on
a tensor product through its coproduct `∑ s, ζ_i^(s (r - s)) F_i^(s) K_i^(-(r - s)) ⊗ F_i^(r - s)`.
-/
theorem tensorRep_F_tmul (i : I) (r : ℕ) (v : V) (w : W) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    Hopf.tensorRep ρ σ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i r) (v ⊗ₜ[B] w) =
      ∑ s ∈ range (r + 1), (((ζ ^ C.d i : Bˣ) : B) ^ (s * (r - s))) •
        (ρ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i s)
            (ρ (RestrictedUq.K (RootDatum.rootLattice C) B ζ
              (-(RootDatum.rootLattice C).root i) ^ (r - s)) v)
          ⊗ₜ[B] σ (RestrictedUq.F (RootDatum.rootLattice C) B ζ i (r - s)) w) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  rw [Hopf.tensorRep_apply, RestrictedUq.comul_F_ofIsFiniteType, map_sum, map_sum,
    LinearMap.sum_apply]
  refine sum_congr rfl fun s _ => ?_
  rw [map_smul, map_smul, LinearMap.smul_apply, Algebra.TensorProduct.map_tmul,
    Module.endTensorEndAlgHom_apply, TensorProduct.AlgebraTensorModule.map_tmul, map_mul,
    Module.End.mul_apply]

end Tensor

section Dual

/-- On a vector of weight `x` the antipode of the binomial element `[K_i; 0 choose t]` acts as
the Gaussian binomial coefficient `[-x i choose t]` at `ζ_i`, over any commutative ring. -/
theorem antipode_kBinomial_zero_apply_of_mem_weightSpace {x : I → ℤ} {v : V}
    (hv : v ∈ RestrictedUq.weightSpace ρ x) (i : I) (t : ℕ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    ρ (HopfAlgebra.antipode B (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 t)) v =
      qBinomialInt (ζ ^ C.d i) (-(x i)) t • v := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    set u' : B := ((((ζ ^ C.d i) ^ x i)⁻¹ : Bˣ) : B) with hu'
    -- the antipode axiom for the binomial element, applied to `v`
    have h1 := congrArg (fun a => ρ a v) (HopfAlgebra.mul_antipode_rTensor_comul_apply (R := B)
      (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 t))
    simp only [comul_kBinomial_zero, map_sum, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      counit_kBinomial, qBinomialInt_zero, AlgHom.commutes, LinearMap.sum_apply,
      Module.algebraMap_end_apply, map_mul, Module.End.mul_apply] at h1
    -- each term
    have hterm : ∀ j ∈ range (t + 1),
        ρ (HopfAlgebra.antipode B
            (RestrictedUq.K (RootDatum.rootLattice C) B ζ ((RootDatum.rootLattice C).root i) ^ j *
              RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 (t - j)))
          (ρ (RestrictedUq.K (RootDatum.rootLattice C) B ζ (-(RootDatum.rootLattice C).root i) ^
              (t - j))
            (ρ (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 j) v)) =
          (u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) j) •
            ρ (HopfAlgebra.antipode B
              (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 (t - j))) v := by
      intro j hj
      have hjt : j ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hj)
      rw [(hv i).2 j, map_smul, RestrictedUq.K_neg_root_pow_apply_of_mem_weightSpace hv, map_smul,
        map_smul, HopfAlgebra.antipode_mul_antidistrib, Hopf.antipode_pow,
        RestrictedUq.antipode_K_ofIsFiniteType, map_mul, Module.End.mul_apply,
        RestrictedUq.K_neg_root_pow_apply_of_mem_weightSpace hv, map_smul, smul_smul, smul_smul,
        ← hu']
      congr 1
      have hp : u' ^ t = u' ^ j * u' ^ (t - j) := by rw [← pow_add, Nat.add_sub_cancel' hjt]
      rw [hp]
      ring
    rw [sum_congr rfl hterm, sum_range_succ', Nat.sub_zero, qBinomialInt_zero_right, mul_one] at h1
    have hih : ∀ j ∈ range t,
        (u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) (j + 1)) •
          ρ (HopfAlgebra.antipode B
            (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 (t - (j + 1)))) v =
          (u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) (j + 1) *
            qBinomialInt (ζ ^ C.d i) (-(x i)) (t - (j + 1))) • v := by
      intro j hj
      rw [ih (t - (j + 1)) (by have := mem_range.mp hj; omega), smul_smul]
    rw [sum_congr rfl hih, ← sum_smul] at h1
    -- Vandermonde's identity for `-x i` and `x i`
    have h2 := qBinomialInt_add (ζ ^ C.d i) (-(x i)) (x i) t
    rw [neg_add_cancel, qBinomialInt_zero, zpow_neg, ← hu', sum_range_succ', Nat.sub_zero,
      pow_zero, one_mul, qBinomialInt_zero_right, mul_one] at h2
    have h3 : ∑ j ∈ range t, u' ^ (j + 1) * qBinomialInt (ζ ^ C.d i) (-(x i)) (t - (j + 1)) *
          (u' ^ (t - (j + 1)) * qBinomialInt (ζ ^ C.d i) (x i) (j + 1)) =
        ∑ j ∈ range t, u' ^ t * qBinomialInt (ζ ^ C.d i) (x i) (j + 1) *
          qBinomialInt (ζ ^ C.d i) (-(x i)) (t - (j + 1)) := by
      refine sum_congr rfl fun j hj => ?_
      have hp : u' ^ t = u' ^ (j + 1) * u' ^ (t - (j + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' (by have := mem_range.mp hj; omega)]
      rw [hp]
      ring
    rw [h3] at h2
    rw [h2, add_smul, add_right_inj, mul_comm, mul_smul] at h1
    have hu : (((ζ ^ C.d i) ^ x i : Bˣ) : B) ^ t * u' ^ t = 1 := by
      rw [← mul_pow, hu', Units.mul_inv, one_pow]
    have h4 := congrArg (fun w => ((((ζ ^ C.d i) ^ x i : Bˣ) : B) ^ t) • w) h1
    simp only [smul_smul, hu, one_smul, ← mul_assoc, one_mul] at h4
    exact h4

/-- In a representation of type 1 over a commutative ring, a functional composed with the
projection onto the weight space of weight `x` is a weight vector of the dual representation, of
weight `-x`. -/
theorem comp_weightProj_mem_weightSpace_dualRep (h : RestrictedUq.IsTypeOne ρ)
    (φ : Module.Dual B V) (x : I → ℤ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    φ ∘ₗ RestrictedUq.weightProj ρ x ∈ RestrictedUq.weightSpace (Hopf.dualRep ρ) (-x) := by
  classical
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  intro i
  refine ⟨LinearMap.ext fun v => ?_, fun t => LinearMap.ext fun v => ?_⟩
  · refine h.induction (p := fun v =>
      Hopf.dualRep ρ (RestrictedUq.K (RootDatum.rootLattice C) B ζ
            ((RootDatum.rootLattice C).root i)) (φ ∘ₗ RestrictedUq.weightProj ρ x) v =
        ((((ζ ^ C.d i) ^ (-x) i : Bˣ) : B) • (φ ∘ₗ RestrictedUq.weightProj ρ x)) v) ?_
      (fun a b ha hb => ?_) (fun y v hv => ?_) v
    · rw [map_zero, map_zero]
    · rw [map_add, map_add, ha, hb]
    · rw [Hopf.dualRep_apply_apply, RestrictedUq.antipode_K_ofIsFiniteType,
        RestrictedUq.K_neg_root_apply_of_mem_weightSpace hv,
        map_smul, LinearMap.smul_apply, LinearMap.comp_apply, h.weightProj_apply_eq_ite hv x,
        Pi.neg_apply, zpow_neg]
      split_ifs with hyx
      · rw [hyx]
      · rw [map_zero, smul_zero, smul_zero]
  · refine h.induction (p := fun v =>
      Hopf.dualRep ρ (RestrictedUq.kBinomial (RootDatum.rootLattice C) B ζ i 0 t)
          (φ ∘ₗ RestrictedUq.weightProj ρ x) v =
        (qBinomialInt (ζ ^ C.d i) ((-x) i) t • (φ ∘ₗ RestrictedUq.weightProj ρ x)) v) ?_
      (fun a b ha hb => ?_) (fun y v hv => ?_) v
    · rw [map_zero, map_zero]
    · rw [map_add, map_add, ha, hb]
    · rw [Hopf.dualRep_apply_apply, antipode_kBinomial_zero_apply_of_mem_weightSpace hC hv,
        map_smul, LinearMap.smul_apply, LinearMap.comp_apply, h.weightProj_apply_eq_ite hv x,
        Pi.neg_apply]
      split_ifs with hyx
      · rw [hyx]
      · rw [map_zero, smul_zero, smul_zero]

/-- The dual of a finitely generated representation of type 1 of the restricted quantum group
over any commutative ring is of type 1. -/
theorem isTypeOne_dualRep [Module.Finite B V] (h : RestrictedUq.IsTypeOne ρ) :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    RestrictedUq.IsTypeOne (Hopf.dualRep ρ) := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  obtain ⟨S, hS⟩ := h.exists_finset_sum_weightProj_eq_one
  rw [RestrictedUq.IsTypeOne, eq_top_iff]
  rintro φ -
  have hφ : φ = ∑ x ∈ S, φ ∘ₗ RestrictedUq.weightProj ρ x := by
    refine LinearMap.ext fun v => ?_
    rw [LinearMap.sum_apply]
    simp only [LinearMap.comp_apply]
    rw [← map_sum, ← LinearMap.sum_apply, hS, Module.End.one_apply]
  rw [hφ]
  exact Submodule.sum_mem _ fun x _ =>
    Submodule.mem_iSup_of_mem (-x) (comp_weightProj_mem_weightSpace_dualRep hC h φ x)

end Dual

section Trivial

variable (B ζ)

/-- Every element of the trivial representation of the restricted quantum group over any
commutative ring has weight `0`. -/
theorem weightSpace_trivialRep_zero :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    RestrictedUq.weightSpace
      (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)) 0 = ⊤ := by
  let _ := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
  refine eq_top_iff.2 fun v _ i => ⟨?_, fun t => ?_⟩
  · rw [Hopf.trivialRep_apply, RestrictedUq.counit_K_ofIsFiniteType, one_mul, Pi.zero_apply,
      zpow_zero, Units.val_one, one_smul]
  · rw [Hopf.trivialRep_apply, counit_kBinomial, Pi.zero_apply, smul_eq_mul]

/-- The trivial representation of the restricted quantum group over any commutative ring is of
type 1. -/
theorem isTypeOne_trivialRep :
    letI := RestrictedUq.hopfAlgebraOfIsFiniteType (RootDatum.rootLattice C) B ζ hC
    RestrictedUq.IsTypeOne (Hopf.trivialRep B (RestrictedUq (RootDatum.rootLattice C) B ζ)) :=
  eq_top_iff.2 ((weightSpace_trivialRep_zero hC B ζ).ge.trans (le_iSup _ 0))

end Trivial

end FurtherTheory.TiltingRibbon
