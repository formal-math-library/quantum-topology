/-
Three strands over the group of order three next to the functions on the group.
-/
import Canon.Lemmas.Hopf.CyclicThreeFactorizable
import Canon.Lemmas.QuantumGroup.QuantumDModule.CounitMoment
import Canon.Lemmas.QuantumGroup.QuantumDModule.CyclicThreeModule
import Canon.Lemmas.QuantumGroup.QuantumDModule.RestrictedOperators

/-!
# Three strands over `ℤ/3`

The group algebra of `ℤ/3` with the R-matrix of a non-degenerate bicharacter acts on the sum `V` of
its three characters `χ^c`, with basis vectors `e_c`, and its algebra `D_U` acts on the functions
`ψ` on `ℤ/3`.  The vectors `e_a ⊗ e_b ⊗ e_c ⊗ ψ` with `a + b + c = 0` are invariant
(`FurtherTheory.CyclicThreeStrands.exists_functionRep`).  Jordan's operators exchange two of the
indices and multiply by a power of `ζ` (`braidOperator_vec`), multiply `ψ` by `χ^c`
(`lastFactorOperator_matA`), or translate it by `c` (`lastFactorOperator_matB`).
-/

noncomputable section

open TensorProduct Hopf Hopf.RibbonCompletion

namespace FurtherTheory.CyclicThreeStrands

open Hopf.CyclicThree

/-- At a power of `ζ` the R-matrix of the bicharacter is the power of the group element. -/
theorem invOf_smul_poly {k B : Type*} [Field k] [Invertible (3 : k)] {ζ : k}
    (hζ : ζ ^ 2 + ζ + 1 = 0) [CommRing B] [Algebra k B] {q : B} (hq : q ^ 3 = 1) (n : ℕ) :
    (⅟3 : k) • poly k ζ (algebraMap k B ζ ^ n) q = q ^ n := by
  have hz := algebraMap_rel (B := B) hζ
  have h3 : (algebraMap k B ⅟3) * 3 = 1 := by
    rw [← map_ofNat (algebraMap k B) 3, ← map_mul, invOf_mul_self, map_one]
  induction n with
  | zero =>
    simp only [poly, Algebra.smul_def, map_pow, pow_zero]
    linear_combination h3 + algebraMap k B ⅟3 * (q + q ^ 2) * hz
  | succ n ih =>
    have h := poly_mul_poly hζ (algebraMap k B ζ ^ n) (algebraMap k B ζ) hq
    have h1 : poly k ζ (algebraMap k B ζ) q = 3 * q := by
      simp only [poly, Algebra.smul_def, map_pow]
      generalize algebraMap k B ζ = z at hz
      linear_combination (1 + 2 * q * (z - 1) + q ^ 2 * (z ^ 2 - z + 1)) * hz
    rw [h1, ← pow_succ] at h
    rw [Algebra.smul_def] at ih ⊢
    linear_combination 3 * algebraMap k B ⅟3 * q * ih + q ^ n * q * h3 -
      algebraMap k B ⅟3 * algebraMap k B ⅟3 * h -
      algebraMap k B ⅟3 * poly k ζ (algebraMap k B ζ ^ (n + 1)) q * h3

/-- A field with a primitive cube root of unity, of characteristic other than `2`. -/
theorem exists_root : ∃ (k : Type) (_ : Field k) (_ : Invertible (3 : k)) (ζ : k),
    ζ ^ 2 + ζ + 1 = 0 ∧ (2 : k) ≠ 0 := by
  have : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  exact ⟨ZMod 7, inferInstance, ⟨5, rfl, rfl⟩, 2, rfl, by change (2 : ZMod 7) ≠ 0; decide +revert⟩

variable {k : Type} [Field k] [Invertible (3 : k)] {ζ : k} (hζ : ζ ^ 2 + ζ + 1 = 0)

/-- The value of the character `χ^c` on the group algebra. -/
abbrev value (c : ZMod 3) : MonoidAlgebra k (Multiplicative (ZMod 3)) →ₐ[k] k :=
  MonoidAlgebra.lift k k _ (CyclicThree.character hζ ^ c.val)

/-- The sum of the three characters of `ℤ/3`. -/
def strand : Hopf.FDRep k (MonoidAlgebra k (Multiplicative (ZMod 3))) :=
  ⟨ZMod 3 → k, (Algebra.lmul k (ZMod 3 → k)).comp (AlgHom.pi (value hζ))⟩

/-- The basis vector of the character `χ^c`. -/
def e (c : ZMod 3) : (strand hζ).V :=
  Pi.single (M := fun _ : ZMod 3 => k) c 1

omit [Invertible (3 : k)] in
/-- The group algebra acts on `e_c` by the character `χ^c`. -/
theorem strand_apply (x : MonoidAlgebra k (Multiplicative (ZMod 3))) (c : ZMod 3) :
    (strand hζ).ρ x (e hζ c) = value hζ c x • e hζ c := by
  refine funext fun i => ?_
  change value hζ i x * Pi.single (M := fun _ : ZMod 3 => k) c 1 i =
    value hζ c x * Pi.single (M := fun _ : ZMod 3 => k) c 1 i
  obtain rfl | h := eq_or_ne i c
  · rfl
  · simp [h]

omit [Invertible (3 : k)] in
/-- The values of the characters on the generator. -/
theorem value_gen (c : ZMod 3) : value hζ c (gen k) = ζ ^ c.val :=
  (MonoidAlgebra.lift_of _ _).trans (congrArg (· ^ c.val) (pow_one ζ))

/-- The completion is carried by all modules. -/
theorem category_strand : (CyclicThree.completion hζ).category (strand hζ) :=
  trivial

/-- The braiding takes `e_a ⊗ e_b` to `ζ^(a b) e_b ⊗ e_a`. -/
theorem braiding_apply (a b : ZMod 3) :
    (CyclicThree.completion hζ).braiding (strand hζ) (strand hζ) (category_strand hζ)
        (category_strand hζ) (e hζ a ⊗ₜ[k] e hζ b) =
      ζ ^ (a.val * b.val) • (e hζ b ⊗ₜ[k] e hζ a) := by
  let φ : MonoidAlgebra k (Multiplicative (ZMod 3)) ⊗[k]
      MonoidAlgebra k (Multiplicative (ZMod 3)) →ₐ[k] k :=
    (Algebra.TensorProduct.lmul' k).comp (Algebra.TensorProduct.map (value hζ a) (value hζ b))
  have h : ∀ r, FDRep.tensorAction (strand hζ) (strand hζ) r (e hζ a ⊗ₜ[k] e hζ b) =
      φ r • (e hζ a ⊗ₜ[k] e hζ b) := fun r => by
    induction r using TensorProduct.induction_on with
    | zero => simp
    | add p q hp hq => simp only [map_add, add_smul, LinearMap.add_apply, hp, hq]
    | tmul x y =>
      change (strand hζ).ρ x (e hζ a) ⊗ₜ[k] (strand hζ).ρ y (e hζ b) = _
      rw [strand_apply, strand_apply, TensorProduct.smul_tmul_smul]
      rfl
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
  have hR : φ (Hopf.CyclicThree.rMatrix k ζ (gen k)) = ζ ^ (a.val * b.val) := by
    rw [Hopf.CyclicThree.rMatrix, map_smul, tensor, map_poly]
    have e1 : φ (gen k ⊗ₜ 1) = algebraMap k k ζ ^ a.val := by simp [φ, value_gen]
    have e2 : φ (1 ⊗ₜ gen k) = ζ ^ b.val := by simp [φ, value_gen]
    rw [e1, e2, invOf_smul_poly hζ (by rw [← pow_mul, mul_comm, pow_mul, h3, one_pow]), ← pow_mul,
      mul_comm]
  change TensorProduct.comm k _ _
    (FDRep.tensorAction (strand hζ) (strand hζ) (Hopf.CyclicThree.rMatrix k ζ (gen k)) _) = _
  rw [h, hR, map_smul, TensorProduct.comm_tmul]

/-- The vector `e_a ⊗ e_b ⊗ e_c` of `V ⊗ V ⊗ V`. -/
def triple (a b c : ZMod 3) : (tensorPower (strand hζ) (2 + 1)).V :=
  (((1 : k) ⊗ₜ[k] e hζ a) ⊗ₜ[k] e hζ b) ⊗ₜ[k] e hζ c

/-- The vector `e_a ⊗ e_b ⊗ e_c ⊗ m` of `V ⊗ V ⊗ V ⊗ M`. -/
def vec {M : Type*} [AddCommGroup M] [Module k M] (a b c : ZMod 3) (m : M) :
    (tensorPower (strand hζ) (2 + 1)).V ⊗[k] M :=
  triple hζ a b c ⊗ₜ[k] m

omit [Invertible (3 : k)] in
/-- The vectors `e_a ⊗ e_b ⊗ e_c ⊗ m` with `m ≠ 0` determine `a`, `b`, `c` and `m`. -/
theorem vec_inj {M : Type*} [AddCommGroup M] [Module k M] {a b c a' b' c' : ZMod 3} {m m' : M}
    (hm : m ≠ 0) (h : vec hζ a b c m = vec hζ a' b' c' m') :
    (a = a' ∧ b = b' ∧ c = c') ∧ m = m' := by
  let f (i : ZMod 3) : (strand hζ).V →ₗ[k] k := LinearMap.proj (φ := fun _ : ZMod 3 => k) i
  let F : (tensorPower (strand hζ) (2 + 1)).V ⊗[k] M →ₗ[k] M :=
    (TensorProduct.lid k M).toLinearMap ∘ₗ LinearMap.rTensor M
      (LinearMap.mul' k k ∘ₗ TensorProduct.map (LinearMap.mul' k k ∘ₗ TensorProduct.map
        (LinearMap.mul' k k ∘ₗ TensorProduct.map LinearMap.id (f a)) (f b)) (f c))
  have hf : ∀ i j, f i (e hζ j) = if i = j then 1 else 0 := fun i j => by
    change Pi.single (M := fun _ : ZMod 3 => k) j 1 i = _
    rw [Pi.single_apply]
  have hF : ∀ x y z (m : M), F (vec hζ x y z m) =
      (((if a = x then 1 else 0) * (if b = y then 1 else 0)) * (if c = z then 1 else 0) : k) • m :=
    fun x y z m => by
      change (((1 * f a (e hζ x)) * f b (e hζ y)) * f c (e hζ z)) • m = _
      rw [hf, hf, hf, one_mul]
  have h' := congrArg F h
  rw [hF, hF, if_pos rfl, if_pos rfl, if_pos rfl, one_mul, one_mul, one_smul] at h'
  split_ifs at h' with h1 h2 h3 <;> simp_all

omit [Invertible (3 : k)] in
/-- The vectors `e_a ⊗ e_b ⊗ e_c ⊗ m` with `m ≠ 0` are not zero. -/
theorem vec_ne_zero {M : Type*} [AddCommGroup M] [Module k M] {a b c : ZMod 3} {m : M}
    (hm : m ≠ 0) : vec hζ a b c m ≠ 0 := fun h =>
  hm (vec_inj hζ hm (h.trans (TensorProduct.tmul_zero _ (triple hζ a b c)).symm)).2

/-- The braidings of neighbours among the three strands. -/
theorem braidOperator_vec {M : Type*} [AddCommGroup M] [Module k M] (a b c : ZMod 3) (m : M) :
    (CyclicThree.completion hζ).braidOperator M (strand hζ) (category_strand hζ) (2 + 1) 1
          (vec hζ a b c m) = vec hζ a c b (ζ ^ (b.val * c.val) • m) ∧
      (CyclicThree.completion hζ).braidOperator M (strand hζ) (category_strand hζ) (2 + 1) 0
          (vec hζ a b c m) = vec hζ b a c (ζ ^ (a.val * b.val) • m) := by
  constructor
  · refine (congrArg (fun z => (TensorProduct.assoc k (k ⊗[k] (strand hζ).V) _ _).symm
      (((1 : k) ⊗ₜ[k] e hζ a) ⊗ₜ[k] z) ⊗ₜ[k] m) (braiding_apply hζ b c)).trans ?_
    rw [tmul_smul, map_smul, smul_tmul]
    rfl
  · refine (congrArg (fun z => ((TensorProduct.assoc k k _ _).symm
      ((1 : k) ⊗ₜ[k] z) ⊗ₜ[k] e hζ c) ⊗ₜ[k] m) (braiding_apply hζ a b)).trans ?_
    rw [tmul_smul, map_smul, ← smul_tmul', smul_tmul]
    rfl

variable {hζ} {α : (CyclicThree.completion hζ).DiffOp →ₐ[k]
  Module.End k (Multiplicative (ZMod 3) → k)}

/-- Where matrix coefficients multiply the functions, the operator at `A_V` multiplies by `χ^c`. -/
theorem lastFactorOperator_matA (hA : ∀ W hW ω ψ p, α (entry _ ω (DiffOp.matA _ W hW)) ψ p =
    ω (W.ρ (MonoidAlgebra.of k _ p)) * ψ p) (a b c : ZMod 3) (ψ : Multiplicative (ZMod 3) → k) :
    lastFactorOperator α (strand hζ) 2
        (DiffOp.matA (CyclicThree.completion hζ) _ (category_strand hζ)) (vec hζ a b c ψ) =
      vec hζ a b c (fun p => CyclicThree.character hζ p ^ c.val * ψ p) := by
  refine congrArg (fun z => (TensorProduct.assoc k (tensorPower (strand hζ) 2).V _ _).symm
    ((((1 : k) ⊗ₜ[k] e hζ a) ⊗ₜ[k] e hζ b) ⊗ₜ[k] z))
    (lid_rTensor_ext
      (t := actOn k (strand hζ).V _ α (DiffOp.matA _ _ (category_strand hζ)) (e hζ c ⊗ₜ[k] ψ))
      (t' := e hζ c ⊗ₜ[k] fun p => CyclicThree.character hζ p ^ c.val * ψ p)
      fun ω => funext fun p => ?_)
  have h : ∀ t : Module.End k (strand hζ).V ⊗[k] (CyclicThree.completion hζ).DiffOp,
      TensorProduct.lid k _ (ω.rTensor _ (actOn k (strand hζ).V _ α t (e hζ c ⊗ₜ[k] ψ))) =
        α (entry _ (ω ∘ₗ LinearMap.applyₗ (e hζ c)) t) ψ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, hs, ht]
    | tmul f x => simp [actOn, entry, Module.endTensorEndAlgHom_apply]
  rw [h, hA, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, strand_apply, value,
    MonoidAlgebra.lift_of]
  simp [mul_assoc, mul_left_comm]

/-- Where the group translates the functions, the operator at `R₂₁ R` translates by `c`. -/
theorem lastFactorOperator_matB
    (hU : ∀ g ψ p, α (DiffOp.ofU _ (MonoidAlgebra.of k _ g)) ψ p = ψ (g⁻¹ * p)) (a b c : ZMod 3)
    (ψ : Multiplicative (ZMod 3) → k) :
    lastFactorOperator α (strand hζ) 2
        (DiffOp.matB (CyclicThree.completion hζ) _ (category_strand hζ)) (vec hζ a b c ψ) =
      vec hζ a b c (fun p => ψ (Multiplicative.ofAdd c * p)) := by
  let Λ : MonoidAlgebra k (Multiplicative (ZMod 3)) ⊗[k]
      MonoidAlgebra k (Multiplicative (ZMod 3)) →ₐ[k] MonoidAlgebra k (Multiplicative (ZMod 3)) :=
    (Algebra.TensorProduct.lid k _).toAlgHom.comp
      (Algebra.TensorProduct.map (value hζ c) (AlgHom.id k _))
  have hΛ' : ∀ x y, Λ (x ⊗ₜ[k] y) = value hζ c x • y := fun _ _ => rfl
  have h : ∀ t, actOn k (strand hζ).V _ α (Algebra.TensorProduct.map (AlgHom.id k _)
      (DiffOp.ofU (CyclicThree.completion hζ)) (OfRibbonElement.leg (strand hζ) t))
        (e hζ c ⊗ₜ[k] ψ) = e hζ c ⊗ₜ[k] α (DiffOp.ofU _ (Λ t)) ψ := fun t => by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add s t hs ht => simp only [map_add, LinearMap.add_apply, tmul_add, hs, ht]
    | tmul x y =>
      change (strand hζ).ρ x (e hζ c) ⊗ₜ[k] α (DiffOp.ofU _ y) ψ = _
      rw [strand_apply, hΛ', map_smul, map_smul, LinearMap.smul_apply, smul_tmul]
  have hΛ : Λ (Hopf.CyclicThree.rMatrix k (ζ ^ 2) (gen k)) = gen k ^ (2 * c.val) := by
    have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hζ
    have e1 : Λ (gen k ⊗ₜ 1) = algebraMap k _ (ζ ^ 2) ^ (2 * c.val) := by
      rw [hΛ', value_gen, ← map_pow, Algebra.algebraMap_eq_smul_one, ← pow_mul,
        show 2 * (2 * c.val) = c.val + 3 * c.val by ring, pow_add, pow_mul _ 3, h3, one_pow,
        mul_one]
    have e2 : Λ (1 ⊗ₜ gen k) = gen k := by rw [hΛ', map_one, one_smul]
    rw [Hopf.CyclicThree.rMatrix, map_smul, tensor, map_poly, e1, e2]
    exact invOf_smul_poly (by linear_combination (ζ ^ 2 - ζ + 1) * hζ) (gen_pow_three k) _
  have hB : DiffOp.matB (CyclicThree.completion hζ) (strand hζ) (category_strand hζ) =
      Algebra.TensorProduct.map (AlgHom.id k _) (DiffOp.ofU (CyclicThree.completion hζ))
        (OfRibbonElement.leg (strand hζ) (Hopf.CyclicThree.rMatrix k (ζ ^ 2) (gen k))) :=
    congrArg _ ((map_mul (OfRibbonElement.leg (strand hζ)) _ _).symm.trans
      (congrArg _ (comm_rMatrix_mul_rMatrix hζ (gen_pow_three k))))
  refine congrArg (fun z => (TensorProduct.assoc k (tensorPower (strand hζ) 2).V _ _).symm
    ((((1 : k) ⊗ₜ[k] e hζ a) ⊗ₜ[k] e hζ b) ⊗ₜ[k] z))
    ((congrArg (fun t => actOn k (strand hζ).V _ α t (e hζ c ⊗ₜ[k] ψ)) hB).trans
      ((h _).trans (congrArg (e hζ c ⊗ₜ[k] ·) (funext fun p => ?_))))
  rw [hΛ, gen, ← map_pow]
  exact (hU _ ψ p).trans (congrArg (fun g => ψ (g * p)) ((by decide : ∀ c : ZMod 3,
    (Multiplicative.ofAdd (1 : ZMod 3) ^ (2 * c.val))⁻¹ = Multiplicative.ofAdd c) c))

variable (hζ)

omit [Invertible (3 : k)] in
/-- The group fixes `e_a ⊗ e_b ⊗ e_c` if `a + b + c = 0`. -/
theorem tensorPower_triple {a b c : ZMod 3} (h : a + b + c = 0)
    (x : MonoidAlgebra k (Multiplicative (ZMod 3))) :
    (tensorPower (strand hζ) (2 + 1)).ρ x (triple hζ a b c) =
      Coalgebra.counit (R := k) x • triple hζ a b c := by
  induction x using MonoidAlgebra.induction_on with
  | add x y hx hy => rw [map_add, map_add, add_smul, LinearMap.add_apply, hx, hy]
  | smul r x hx => rw [map_smul, map_smul, LinearMap.smul_apply, hx, smul_assoc]
  | of g =>
    have hg : IsGroupLikeElem k (MonoidAlgebra.of k (Multiplicative (ZMod 3)) g) :=
      MonoidAlgebra.isGroupLikeElem_of g
    have hT : ∀ (n : ℕ) (p : (tensorPower (strand hζ) n).V) (r : k) (i : ZMod 3),
        (tensorPower (strand hζ) n).ρ (MonoidAlgebra.of k _ g) p = r • p →
          (tensorPower (strand hζ) (n + 1)).ρ (MonoidAlgebra.of k _ g) (p ⊗ₜ[k] e hζ i) =
            (r * CyclicThree.character hζ g ^ i.val) • (p ⊗ₜ[k] e hζ i) := fun n p r i h => by
      refine (LinearMap.congr_fun (tensorRep_of_isGroupLikeElem _ (strand hζ).ρ hg) _).trans ?_
      rw [TensorProduct.map_tmul, h, strand_apply, value, MonoidAlgebra.lift_of, smul_tmul_smul]
      rfl
    have h3 : CyclicThree.character hζ g ^ 3 = 1 := by
      rw [← map_pow, (by decide : ∀ g : Multiplicative (ZMod 3), g ^ 3 = 1) g, map_one]
    obtain ⟨n, hn⟩ : 3 ∣ a.val + b.val + c.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      simpa using h
    refine (hT 2 _ _ c (hT 1 _ _ b (hT 0 (1 : k) 1 a ?_))).trans (congrArg (· • triple hζ a b c) ?_)
    · exact (mul_one _).trans (hg.counit_eq_one.trans (one_smul k (1 : k)).symm)
    · rw [one_mul, ← pow_add, ← pow_add, hn, pow_mul, h3, one_pow, hg.counit_eq_one]

/-- **The functions on `ℤ/3` as a quantum D-module.**  The group translates the functions and matrix
coefficients multiply them; then `e_a ⊗ e_b ⊗ e_c ⊗ ψ` is invariant if `a + b + c = 0`. -/
theorem exists_functionRep :
    ∃ α : (CyclicThree.completion hζ).DiffOp →ₐ[k] Module.End k (Multiplicative (ZMod 3) → k),
      (∀ g ψ p, α (DiffOp.ofU _ (MonoidAlgebra.of k _ g)) ψ p = ψ (g⁻¹ * p)) ∧
      (∀ W hW ω ψ p, α (entry _ ω (DiffOp.matA _ W hW)) ψ p =
        ω (W.ρ (MonoidAlgebra.of k _ p)) * ψ p) ∧
      ∀ a b c, a + b + c = 0 → ∀ ψ, vec hζ a b c ψ ∈
        momentInvariants (α.comp (DiffOp.adjoint (CyclicThree.completion hζ)))
          (tensorPower (strand hζ) (2 + 1)) := by
  have hF : (CyclicThree.completion hζ).IsFactorizable :=
    isFactorizable_ofRibbonElement _ (Hopf.CyclicThree.isFactorizable_rMatrix_gen hζ)
  obtain ⟨α, hU, hA, h⟩ := CyclicThree.exists_functionRep hζ
  refine ⟨α, hU, hA, fun a b c habc ψ => tmul_mem_momentInvariants
    (adjoint_eq_counit hF fun W hW => ?_) (tensorPower_triple hζ habc) ψ⟩
  rw [(h W hW).1, (h W hW).2]
  exact CyclicThree.commutator_functions hζ W

end FurtherTheory.CyclicThreeStrands

end
