/-
The series `U(𝔤)[[h]]` over the enveloping algebra as a topological Hopf algebra.
-/
import Canon.Hadic.Antipode
import Canon.Hadic.Quasitriangular
import Canon.Hadic.Exp
import Canon.Lemmas.Hadic.Bialgebra
import Canon.Lemmas.Hadic.Exp
import Canon.Lemmas.Hadic.FormalSeriesLift
import Canon.Lemmas.Hadic.PowerSeries
import Canon.Lemmas.Hadic.PrimitiveModH
import Canon.Lemmas.Hadic.TensorSquareBijective
import Canon.Lemmas.Hadic.TopologicalBasis
import Canon.Lemmas.Lie.Hopf.Antipode
import Canon.Lemmas.PowerSeries.EqBelow
import Canon.Lemmas.QuantumGroup.UhRelations

/-!
# The completed enveloping algebra `U(𝔤)[[h]]`

For a Lie algebra `𝔤` over `k` the algebra `U(𝔤)[[h]]` of formal series over the enveloping
algebra, an algebra over `k⟦X⟧` with `h = X`, carries the constant coproduct and counit: the
maps of algebras over `k⟦X⟧` with `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` and `ε x = 0` for `x` in `𝔤`.  They
satisfy the bialgebra axioms of the completed tensor product.

When `𝔤` is abelian, `U(𝔤)[[h]]` is commutative, the map of algebras with `S x = -x` is an
antipode, and for `x`, `y` in `𝔤` the element `exp (h (x ⊗̂ y - y ⊗̂ x))` is a universal
R-matrix that is inverse to its flip.
-/

open PowerSeries
open scoped TensorProduct

universe u

namespace Hadic

namespace FormalSeries

variable {k : Type*} [CommRing k] {S : Type*} [Ring S] [Algebra k S]

/-- The coefficients of a multiple of a constant series. -/
theorem coeff_smul_const (r : k⟦X⟧) (s : S) (n : ℕ) :
    coeff n (toPowerSeries (r • (const s : FormalSeries S))) = coeff n r • s := by
  rw [toPowerSeries_smul, toPowerSeries_const, coeff_mul_C, coeff_map, Algebra.smul_def]

/-- The constant series of the members of a basis of `S` over `k` form a topological basis of
`S[[h]]`. -/
theorem isTopologicalBasis_const {ι : Type*} (b : Module.Basis ι k S) :
    IsTopologicalBasis k fun i => (const (b i) : FormalSeries S) := by
  classical
  refine isTopologicalBasis_of_span_of_eq_zero _ inferInstance (fun x => ?_) fun a _ ha => ?_
  · obtain ⟨y, hy⟩ := exists_eq_const_add_smul (k := k) x
    refine ⟨b.repr (coeff 0 (toPowerSeries x)), y, ?_⟩
    have h : (const (coeff 0 (toPowerSeries x)) : FormalSeries S) =
        (b.repr (coeff 0 (toPowerSeries x))).sum fun i c =>
          (C c : k⟦X⟧) • (const (b i) : FormalSeries S) := by
      conv_lhs => rw [← b.linearCombination_repr (coeff 0 (toPowerSeries x)),
        Finsupp.linearCombination_apply, map_finsuppSum]
      exact Finsupp.sum_congr fun i _ => const_smul _ _
    rw [← h]
    exact hy
  · funext i
    ext n
    obtain ⟨F, hF⟩ := ha (n + 1)
    obtain ⟨y, hy⟩ := hF (insert i F) (Finset.subset_insert i F)
    have h1 := congrArg (fun z => coeff n (toPowerSeries z)) hy
    simp only [zero_sub, map_neg, map_sum, coeff_smul_const, toPowerSeries_X_pow_smul] at h1
    rw [coeff_X_pow_mul', if_neg (by omega), neg_eq_zero] at h1
    have h2 := Fintype.linearIndependent_iff.1
      (b.linearIndependent.comp (fun j : (insert i F : Finset ι) => (j : ι))
        Subtype.val_injective) (fun j => coeff n (a j))
      (by rw [← h1, ← Finset.sum_coe_sort (insert i F) fun j => coeff n (a j) • b j]; rfl)
      ⟨i, Finset.mem_insert_self i F⟩
    simpa using h2

end FormalSeries

section Generic

variable (k : Type*) [CommRing k]

/-- The completed tensor product of two commutative algebras is commutative. -/
theorem completedTensor_commute {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
    [Algebra k⟦X⟧ B] (hA : ∀ a a' : A, Commute a a') (hB : ∀ b b' : B, Commute b b')
    (x y : completedTensor k A B) : Commute x y := by
  refine completion_mul_comm k (fun x y => ?_) x y
  induction x using TensorProduct.induction_on with
  | zero => rw [zero_mul, mul_zero]
  | tmul x₁ x₂ =>
    induction y using TensorProduct.induction_on with
    | zero => rw [zero_mul, mul_zero]
    | tmul y₁ y₂ =>
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
        (hA x₁ y₁).eq, (hB x₂ y₂).eq]
    | add y y' hy hy' => rw [mul_add, add_mul, hy, hy']
  | add x x' hx hx' => rw [add_mul, mul_add, hx, hx']

/-- In a separated and complete algebra, `exp (h y)` is `1` modulo `h`. -/
theorem exists_exp_smul_eq_one_add_X_smul [Algebra ℚ k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (y : A) :
    ∃ c : A, exp k ((X : k⟦X⟧) • y) = 1 + (X : k⟦X⟧) • c := by
  have h := mk_tsum_smul_pow k
    (fun m : ℕ => (C (algebraMap ℚ k (m.factorial : ℚ)⁻¹) : k⟦X⟧)) (x := (X : k⟦X⟧) • y)
    ⟨y, rfl⟩ 1
  rw [Finset.sum_range_one, pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, map_one,
    map_one, one_smul] at h
  have h1 : Ideal.Quotient.mk (powIdeal k A 1) (exp k ((X : k⟦X⟧) • y) - 1) = 0 := by
    rw [map_sub, map_one, sub_eq_zero]
    exact h
  obtain ⟨w, hw⟩ := (mem_powIdeal k A).1 (Ideal.Quotient.eq_zero_iff_mem.1 h1)
  refine ⟨w, ?_⟩
  rw [pow_one] at hw
  rw [hw]
  abel

/-- For maps of algebras `φ`, `φ₁`, `φ₂` between separated and complete algebras with
`φ w = φ₁ w + φ₂ w`, where `φ₁ w` and `φ₂ w` commute, `φ` sends `exp (h w)` to the product of
its images under `φ₁` and `φ₂`. -/
theorem map_exp_smul_eq_mul [Algebra ℚ k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] [Ring B] [Algebra k⟦X⟧ B]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) B] (φ φ₁ φ₂ : A →ₐ[k⟦X⟧] B) (w : A)
    (h : φ w = φ₁ w + φ₂ w) (hc : Commute (φ₁ w) (φ₂ w)) :
    φ (exp k ((X : k⟦X⟧) • w)) =
      φ₁ (exp k ((X : k⟦X⟧) • w)) * φ₂ (exp k ((X : k⟦X⟧) • w)) := by
  rw [map_exp_smul, map_exp_smul, map_exp_smul, h, exp_smul_add k hc]

/-- The coefficient of `h` in the power series `exp (h c)`, for a constant `c`, is `c`. -/
theorem coeff_one_exp_X_smul_C [Algebra ℚ k] (c : k) :
    coeff 1 (exp k ((X : k⟦X⟧) • (C c : k⟦X⟧))) = c := by
  rw [smul_eq_mul, exp_eq_subst k (by rw [map_mul, constantCoeff_X, zero_mul])]
  exact (QuantumGroup.UhB.q_coeff_one k (C c)).trans (constantCoeff_C c)

/-- The constant `c` is determined by the power series `exp (h c)`. -/
theorem exp_X_smul_C_injective [Algebra ℚ k] {c c' : k}
    (h : exp k ((X : k⟦X⟧) • (C c : k⟦X⟧)) = exp k ((X : k⟦X⟧) • (C c' : k⟦X⟧))) : c = c' := by
  rw [← coeff_one_exp_X_smul_C k c, h, coeff_one_exp_X_smul_C]

section Wedge

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- The antisymmetric tensor `a ⊗̂ b - b ⊗̂ a` in the completed tensor square of `A`. -/
noncomputable def wedge (a b : A) : completedTensor k A A :=
  tmul k a b - tmul k b a

/-- The flip changes the sign of `a ⊗̂ b - b ⊗̂ a`. -/
theorem completedTensorComm_wedge (a b : A) :
    completedTensorComm k A A (wedge k a b) = -wedge k a b :=
  (map_sub (completedTensorComm k A A) _ _).trans
    ((congrArg₂ (· - ·) (completedTensorComm_tmul k a b) (completedTensorComm_tmul k b a)).trans
      (neg_sub _ _).symm)

variable [Algebra ℚ k]

/-- The element `exp (h (a ⊗̂ b - b ⊗̂ a))` of the completed tensor square of `A`. -/
noncomputable def expWedge (a b : A) : completedTensor k A A :=
  exp k ((X : k⟦X⟧) • wedge k a b)

/-- `exp (h (a ⊗̂ b - b ⊗̂ a))` is inverse to its flip. -/
theorem expWedge_mul_comm (a b : A) :
    expWedge k a b * completedTensorComm k A A (expWedge k a b) = 1 := by
  have h1 : completedTensorComm k A A (expWedge k a b) =
      exp k ((X : k⟦X⟧) • -wedge k a b) :=
    (map_exp_smul k (completedTensorComm k A A) (wedge k a b)).trans
      (congrArg (fun z => exp k ((X : k⟦X⟧) • z)) (completedTensorComm_wedge k a b))
  rw [h1, expWedge, ← exp_smul_add k (Commute.neg_right (Commute.refl (wedge k a b))),
    add_neg_cancel, smul_zero, exp_zero]

/-- `exp (h (a ⊗̂ b - b ⊗̂ a))` is `1` modulo `h`. -/
theorem exists_expWedge_eq_one_add_X_smul (a b : A) :
    ∃ c : completedTensor k A A, expWedge k a b = 1 + (X : k⟦X⟧) • c :=
  exists_exp_smul_eq_one_add_X_smul k (wedge k a b)

end Wedge

section Primitive

variable {A : Type*} [Ring A] [Algebra k⟦X⟧ A] (Δ : A →ₐ[k⟦X⟧] completedTensor k A A)

/-- In a commutative, separated and complete algebra with a cocommutative coproduct, the
element `exp (h (a ⊗̂ b - b ⊗̂ a))` is a universal R-matrix when `a` and `b` are primitive:
`(Δ ⊗̂ id)(w) = w₁₃ + w₂₃` and `(id ⊗̂ Δ)(w) = w₁₃ + w₁₂` for `w = a ⊗̂ b - b ⊗̂ a`. -/
theorem isUniversalRMatrix_expWedge_of_primitive [Algebra ℚ k]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (hA : ∀ a b : A, Commute a b)
    (hΔ : ∀ a : A, completedTensorComm k A A (Δ a) = Δ a) {a b : A}
    (ha : Δ a = tmul k a 1 + tmul k 1 a) (hb : Δ b = tmul k b 1 + tmul k 1 b) :
    IsUniversalRMatrix k Δ (expWedge k a b) := by
  have fst : ∀ {a : A}, Δ a = tmul k a 1 + tmul k 1 a → ∀ b : A,
      completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (tmul k a b) =
        completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (tmul k a b) +
          completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (tmul k a b) :=
    fun {a} ha b => (completedTensorMap_tmul k Δ (AlgHom.id k⟦X⟧ A) a b).trans
      ((congrArg (fun z => tmul k z b) ha).trans
        ((add_tmul k (tmul k a (1 : A)) (tmul k (1 : A) a) b).trans
          (congrArg₂ (· + ·)
            ((congrArg (fun z => tmul k z b) (inl_apply k a).symm).trans
              (completedTensorMap_tmul k (inl k A A) (AlgHom.id k⟦X⟧ A) a b).symm)
            ((congrArg (fun z => tmul k z b) (inr_apply k a).symm).trans
              (completedTensorMap_tmul k (inr k A A) (AlgHom.id k⟦X⟧ A) a b).symm))))
  have snd : ∀ (a : A) {b : A}, Δ b = tmul k b 1 + tmul k 1 b →
      completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (tmul k a b) =
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (tmul k a b) +
          completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (tmul k a b) :=
    fun a {b} hb => (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) Δ a b).trans
      ((congrArg (fun z => tmul k a z) (hb.trans (add_comm _ _))).trans
        ((tmul_add k a (tmul k (1 : A) b) (tmul k b (1 : A))).trans
          (congrArg₂ (· + ·)
            ((congrArg (fun z => tmul k a z) (inr_apply k b).symm).trans
              (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) (inr k A A) a b).symm)
            ((congrArg (fun z => tmul k a z) (inl_apply k b).symm).trans
              (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ A) (inl k A A) a b).symm))))
  have fstW : completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (wedge k a b) =
      completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (wedge k a b) +
        completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (wedge k a b) :=
    (map_sub (completedTensorMap k Δ (AlgHom.id k⟦X⟧ A)) _ _).trans
      ((congrArg₂ (· - ·) (fst ha b) (fst hb a)).trans
        ((add_sub_add_comm _ _ _ _).trans
          (congrArg₂ (· + ·)
            (map_sub (completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A)) _ _).symm
            (map_sub (completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A)) _ _).symm)))
  have sndW : completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (wedge k a b) =
      completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (wedge k a b) +
        completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (wedge k a b) :=
    (map_sub (completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ) _ _).trans
      ((congrArg₂ (· - ·) (snd a hb) (snd b ha)).trans
        ((add_sub_add_comm _ _ _ _).trans
          (congrArg₂ (· + ·)
            (map_sub (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A)) _ _).symm
            (map_sub (completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A)) _ _).symm)))
  exact ⟨isUnit_exp_smul k _,
    fun c => (completedTensor_commute k hA hA _ _).eq.trans
      (congrArg (fun z => z * expWedge k a b) (hΔ c).symm),
    map_exp_smul_eq_mul k _ _ _ _ fstW
      (completedTensor_commute k (completedTensor_commute k hA hA) hA _ _),
    map_exp_smul_eq_mul k _ _ _ _ sndW
      (completedTensor_commute k hA (completedTensor_commute k hA hA) _ _)⟩

end Primitive

end Generic

/-- The algebra `U(𝔤)[[h]]` of formal series over the enveloping algebra of a Lie algebra `𝔤`
over `k`, an algebra over `k⟦X⟧`. -/
abbrev EnvelopingSeries (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g] :
    Type u :=
  FormalSeries (UniversalEnvelopingAlgebra k g)

namespace EnvelopingSeries

attribute [local instance] LieRing.ofAssociativeRing

variable (k : Type u) [CommRing k] (g : Type u) [LieRing g] [LieAlgebra k g]

/-- The constant series `x` of `U(𝔤)[[h]]`, for `x` in `𝔤`. -/
noncomputable def gen (x : g) : FormalSeries (UniversalEnvelopingAlgebra k g) :=
  FormalSeries.const (UniversalEnvelopingAlgebra.ι k x)

/-- The constant coproduct of `U(𝔤)[[h]]`: the map of algebras over `k⟦X⟧` into the completed
tensor square that applies the coproduct of `U(𝔤)` to every coefficient, through the
identification of `U(𝔤)[[h]] ⊗̂ U(𝔤)[[h]]` with `(U(𝔤) ⊗ U(𝔤))[[h]]`. -/
noncomputable def comul :
    FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧]
      completedTensor k (FormalSeries (UniversalEnvelopingAlgebra k g))
        (FormalSeries (UniversalEnvelopingAlgebra k g)) :=
  ((AlgEquiv.ofBijective (FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g))
      (FormalSeries.tensorSquare_bijective k (UniversalEnvelopingAlgebra k g))).symm :
      FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] _).comp
    (FormalSeries.map (UniversalEnvelopingAlgebra.comul k g))

/-- The constant counit of `U(𝔤)[[h]]`: the map of algebras over `k⟦X⟧` that extends the
counit of `U(𝔤)`. -/
noncomputable def counit : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] k⟦X⟧ :=
  FormalSeries.liftHom ((C : k →+* k⟦X⟧).comp (UniversalEnvelopingAlgebra.counit k g).toRingHom)
    fun c => by
      change C (UniversalEnvelopingAlgebra.counit k g (algebraMap k _ c)) = _
      rw [AlgHom.commutes]
      rfl

/-- `Δ x = x ⊗̂ 1 + 1 ⊗̂ x` for `x` in `𝔤`. -/
theorem comul_gen (x : g) :
    comul k g (gen k g x) = tmul k (gen k g x) 1 + tmul k 1 (gen k g x) := by
  have h : FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
      (tmul k (gen k g x) 1 + tmul k 1 (gen k g x)) =
      FormalSeries.map (UniversalEnvelopingAlgebra.comul k g) (gen k g x) := by
    rw [map_add, FormalSeries.tensorSquare, FormalSeries.tensorLift_tmul,
      FormalSeries.tensorLift_tmul, map_one, map_one, mul_one, one_mul, gen,
      FormalSeries.map_const, FormalSeries.map_const, FormalSeries.map_const,
      UniversalEnvelopingAlgebra.comul_apply_ι, map_add]
    rfl
  rw [comul, AlgHom.comp_apply, ← h]
  exact (AlgEquiv.ofBijective _ _).symm_apply_apply _

/-- `ε x = 0` for `x` in `𝔤`. -/
theorem counit_gen (x : g) : counit k g (gen k g x) = 0 := by
  rw [counit, gen, FormalSeries.liftHom_const]
  change C (UniversalEnvelopingAlgebra.counit k g (UniversalEnvelopingAlgebra.ι k x)) = 0
  rw [UniversalEnvelopingAlgebra.counit_apply_ι, map_zero]

variable {k g}

/-- Two maps of algebras over `k⟦X⟧` from `U(𝔤)[[h]]` to a separated algebra that agree on `𝔤`
are equal. -/
theorem algHom_ext_gen {B : Type*} [Ring B] [Algebra k⟦X⟧ B]
    [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]
    {φ ψ : FormalSeries (UniversalEnvelopingAlgebra k g) →ₐ[k⟦X⟧] B}
    (h : ∀ x : g, φ (gen k g x) = ψ (gen k g x)) : φ = ψ := by
  refine FormalSeries.algHom_ext fun s => ?_
  induction s using UniversalEnvelopingAlgebra.induction_on with
  | algebraMap c =>
    have e : (FormalSeries.const (algebraMap k (UniversalEnvelopingAlgebra k g) c) :
        FormalSeries (UniversalEnvelopingAlgebra k g)) = algebraMap k⟦X⟧ _ (C c) := by
      apply FormalSeries.toPowerSeries.injective
      rw [FormalSeries.toPowerSeries_const, FormalSeries.algebraMap_apply, PowerSeries.map_C]
    rw [e, AlgHom.commutes, AlgHom.commutes]
  | ι x => exact h x
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, ha, hb]

variable (k g)

/-- The constant coproduct of `U(𝔤)[[h]]` is coassociative. -/
theorem comul_isCoassociative : IsCoassociative k (EnvelopingSeries k g) (comul k g) :=
  show (completedTensorAssoc k (EnvelopingSeries k g)).comp
      ((completedTensorMap k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g))).comp
        (comul k g)) =
    (completedTensorMap k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g)).comp (comul k g) from
  algHom_ext_gen fun x =>
    have e1 : completedTensorMap k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g))
        (tmul k (gen k g x) (1 : EnvelopingSeries k g)) =
        tmul k (tmul k (gen k g x) (1 : EnvelopingSeries k g)) (1 : EnvelopingSeries k g) +
          tmul k (tmul k (1 : EnvelopingSeries k g) (gen k g x)) (1 : EnvelopingSeries k g) :=
      (completedTensorMap_tmul k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (gen k g x)
        (1 : EnvelopingSeries k g)).trans
        ((congrArg (fun z => tmul k z (1 : EnvelopingSeries k g)) (comul_gen k g x)).trans
          (add_tmul k (tmul k (gen k g x) (1 : EnvelopingSeries k g))
            (tmul k (1 : EnvelopingSeries k g) (gen k g x)) (1 : EnvelopingSeries k g)))
    have e2 : completedTensorMap k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g))
        (tmul k (1 : EnvelopingSeries k g) (gen k g x)) =
        tmul k (tmul k (1 : EnvelopingSeries k g) (1 : EnvelopingSeries k g)) (gen k g x) :=
      (completedTensorMap_tmul k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g))
        (1 : EnvelopingSeries k g) (gen k g x)).trans
        (congrArg (fun z => tmul k z (gen k g x))
          ((map_one (comul k g)).trans
            (tmul_one_one k (A := EnvelopingSeries k g) (B := EnvelopingSeries k g)).symm))
    have e3 : completedTensorMap k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g)
        (tmul k (gen k g x) (1 : EnvelopingSeries k g)) =
        tmul k (gen k g x) (tmul k (1 : EnvelopingSeries k g) (1 : EnvelopingSeries k g)) :=
      (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g) (gen k g x)
        (1 : EnvelopingSeries k g)).trans
        (congrArg (fun z => tmul k (gen k g x) z)
          ((map_one (comul k g)).trans
            (tmul_one_one k (A := EnvelopingSeries k g) (B := EnvelopingSeries k g)).symm))
    have e4 : completedTensorMap k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g)
        (tmul k (1 : EnvelopingSeries k g) (gen k g x)) =
        tmul k (1 : EnvelopingSeries k g) (tmul k (gen k g x) (1 : EnvelopingSeries k g)) +
          tmul k (1 : EnvelopingSeries k g) (tmul k (1 : EnvelopingSeries k g) (gen k g x)) :=
      (completedTensorMap_tmul k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g)
        (1 : EnvelopingSeries k g) (gen k g x)).trans
        ((congrArg (fun z => tmul k (1 : EnvelopingSeries k g) z) (comul_gen k g x)).trans
          (tmul_add k (1 : EnvelopingSeries k g) (tmul k (gen k g x) (1 : EnvelopingSeries k g))
            (tmul k (1 : EnvelopingSeries k g) (gen k g x))))
    have hL : completedTensorMap k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g))
        (comul k g (gen k g x)) =
        tmul k (tmul k (gen k g x) (1 : EnvelopingSeries k g)) (1 : EnvelopingSeries k g) +
          tmul k (tmul k (1 : EnvelopingSeries k g) (gen k g x)) (1 : EnvelopingSeries k g) +
          tmul k (tmul k (1 : EnvelopingSeries k g) (1 : EnvelopingSeries k g)) (gen k g x) :=
      (congrArg (completedTensorMap k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)))
        (comul_gen k g x)).trans
        ((map_add
          (completedTensorMap k (comul k g) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g))) _ _).trans
          (congrArg₂ (· + ·) e1 e2))
    have hR : completedTensorMap k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g)
        (comul k g (gen k g x)) =
        tmul k (gen k g x) (tmul k (1 : EnvelopingSeries k g) (1 : EnvelopingSeries k g)) +
          (tmul k (1 : EnvelopingSeries k g) (tmul k (gen k g x) (1 : EnvelopingSeries k g)) +
            tmul k (1 : EnvelopingSeries k g) (tmul k (1 : EnvelopingSeries k g) (gen k g x))) :=
      (congrArg (completedTensorMap k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g))
        (comul_gen k g x)).trans
        ((map_add
          (completedTensorMap k (AlgHom.id k⟦X⟧ (EnvelopingSeries k g)) (comul k g)) _ _).trans
          (congrArg₂ (· + ·) e3 e4))
    (congrArg (completedTensorAssoc k (EnvelopingSeries k g)) hL).trans
      (((map_add (completedTensorAssoc k (EnvelopingSeries k g)) _ _).trans
        (congrArg₂ (· + ·)
          ((map_add (completedTensorAssoc k (EnvelopingSeries k g)) _ _).trans
            (congrArg₂ (· + ·) (completedTensorAssoc_tmul k (EnvelopingSeries k g) (gen k g x) 1 1)
              (completedTensorAssoc_tmul k (EnvelopingSeries k g) 1 (gen k g x) 1)))
          (completedTensorAssoc_tmul k (EnvelopingSeries k g) 1 1 (gen k g x)))).trans
        ((add_assoc _ _ _).trans hR.symm))

/-- The constant coproduct and counit of `U(𝔤)[[h]]` satisfy the bialgebra axioms of the
completed tensor product. -/
theorem isBialgebra : IsBialgebra k (comul k g) (counit k g) where
  coassoc := comul_isCoassociative k g
  counit_comul x :=
    have h : (completedTensorMap k (counit k g) (AlgHom.id k⟦X⟧ _)).comp (comul k g) =
        inr k k⟦X⟧ (EnvelopingSeries k g) :=
      algHom_ext_gen fun y => by
        rw [AlgHom.comp_apply, comul_gen, map_add, completedTensorMap_tmul,
          completedTensorMap_tmul, counit_gen, map_one (counit k g), zero_tmul, zero_add,
          inr_apply, AlgHom.id_apply]
    AlgHom.congr_fun h x
  comul_counit x :=
    have h : (completedTensorMap k (AlgHom.id k⟦X⟧ _) (counit k g)).comp (comul k g) =
        inl k (EnvelopingSeries k g) k⟦X⟧ :=
      algHom_ext_gen fun y => by
        rw [AlgHom.comp_apply, comul_gen, map_add, completedTensorMap_tmul,
          completedTensorMap_tmul, counit_gen, map_one (counit k g), tmul_zero, add_zero,
          inl_apply, AlgHom.id_apply]
    AlgHom.congr_fun h x

/-- The constant coproduct of `U(𝔤)[[h]]` is cocommutative. -/
theorem completedTensorComm_comul (a : EnvelopingSeries k g) :
    completedTensorComm k _ _ (comul k g a) = comul k g a :=
  have h : (completedTensorComm k _ _).comp (comul k g) = comul k g :=
    algHom_ext_gen fun y => by
      rw [AlgHom.comp_apply, comul_gen, map_add, completedTensorComm_tmul,
        completedTensorComm_tmul, add_comm]
  AlgHom.congr_fun h a

section Abelian

variable {k g}

/-- In the enveloping algebra of an abelian Lie algebra the elements of `𝔤` commute. -/
theorem ι_mul_comm (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g) :
    UniversalEnvelopingAlgebra.ι k x * UniversalEnvelopingAlgebra.ι k y =
      UniversalEnvelopingAlgebra.ι k y * UniversalEnvelopingAlgebra.ι k x := by
  have h := (UniversalEnvelopingAlgebra.ι k).map_lie x y
  rw [hg, map_zero, LieRing.of_associative_ring_bracket] at h
  exact sub_eq_zero.1 h.symm

/-- The enveloping algebra of an abelian Lie algebra is commutative. -/
theorem enveloping_mul_comm (hg : ∀ x y : g, ⁅x, y⁆ = 0)
    (a b : UniversalEnvelopingAlgebra k g) : a * b = b * a := by
  have hι : ∀ (x : g) (b : UniversalEnvelopingAlgebra k g),
      UniversalEnvelopingAlgebra.ι k x * b = b * UniversalEnvelopingAlgebra.ι k x := by
    intro x b
    induction b using UniversalEnvelopingAlgebra.induction_on with
    | algebraMap c => exact (Algebra.commutes c _).symm
    | ι y => exact ι_mul_comm hg x y
    | mul b c hb hc => rw [← mul_assoc, hb, mul_assoc, hc, mul_assoc]
    | add b c hb hc => rw [mul_add, add_mul, hb, hc]
  induction a using UniversalEnvelopingAlgebra.induction_on generalizing b with
  | algebraMap c => exact Algebra.commutes c b
  | ι x => exact hι x b
  | mul a a' ha ha' => rw [mul_assoc, ha' b, ← mul_assoc, ha b, mul_assoc]
  | add a a' ha ha' => rw [add_mul, mul_add, ha b, ha' b]

/-- The series over the enveloping algebra of an abelian Lie algebra commute. -/
theorem series_commute (hg : ∀ x y : g, ⁅x, y⁆ = 0) (a b : EnvelopingSeries k g) : Commute a b := by
  apply FormalSeries.toPowerSeries.injective
  rw [map_mul, map_mul]
  exact (PowerSeries.commute_of_forall_commute_coeff fun i j =>
    enveloping_mul_comm hg _ _).eq

/-- The completed tensor square of the series over the enveloping algebra of an abelian Lie
algebra is commutative. -/
theorem tensorSquare_commute (hg : ∀ x y : g, ⁅x, y⁆ = 0)
    (a b : completedTensor k (EnvelopingSeries k g) (EnvelopingSeries k g)) :
    Commute a b :=
  completedTensor_commute k (series_commute hg) (series_commute hg) a b

/-- For an abelian Lie algebra, the map of algebras `U(𝔤) → U(𝔤)` with `x ↦ -x` on `𝔤`. -/
noncomputable def negHom (hg : ∀ x y : g, ⁅x, y⁆ = 0) :
    UniversalEnvelopingAlgebra k g →ₐ[k] UniversalEnvelopingAlgebra k g :=
  UniversalEnvelopingAlgebra.lift k
    { toLinearMap := -(UniversalEnvelopingAlgebra.ι k : g →ₗ⁅k⁆ _).toLinearMap
      map_lie' := fun {x y} => by
        change -(UniversalEnvelopingAlgebra.ι k ⁅x, y⁆) =
          ⁅-(UniversalEnvelopingAlgebra.ι k x), -(UniversalEnvelopingAlgebra.ι k y)⁆
        rw [hg, map_zero, neg_zero, LieRing.of_associative_ring_bracket, neg_mul_neg,
          neg_mul_neg, ι_mul_comm hg x y, sub_self] }

theorem negHom_ι (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x : g) :
    negHom hg (UniversalEnvelopingAlgebra.ι k x) = -UniversalEnvelopingAlgebra.ι k x :=
  UniversalEnvelopingAlgebra.lift_ι_apply k _ x

/-- The constant antipode of `U(𝔤)[[h]]` for an abelian Lie algebra `𝔤`: the map of algebras
over `k⟦X⟧` with `S x = -x` for `x` in `𝔤`. -/
noncomputable def antipodeHom (hg : ∀ x y : g, ⁅x, y⁆ = 0) : EnvelopingSeries k g →ₐ[k⟦X⟧]
    EnvelopingSeries k g :=
  FormalSeries.map (negHom hg)

/-- `S x = -x` for `x` in `𝔤`. -/
theorem antipodeHom_gen (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x : g) :
    antipodeHom hg (gen k g x) = -gen k g x := by
  rw [antipodeHom, gen, FormalSeries.map_const, negHom_ι, map_neg]

/-- The antipode is an involution. -/
theorem antipodeHom_antipodeHom (hg : ∀ x y : g, ⁅x, y⁆ = 0) (a : EnvelopingSeries k g) :
    antipodeHom hg (antipodeHom hg a) = a := by
  have h : (antipodeHom hg).comp (antipodeHom hg) = AlgHom.id k⟦X⟧ (EnvelopingSeries k g) :=
    algHom_ext_gen fun x => by
      rw [AlgHom.comp_apply, antipodeHom_gen, map_neg, antipodeHom_gen, neg_neg,
        AlgHom.id_apply]
  exact AlgHom.congr_fun h a

/-- For maps of algebras `f`, `f'` of a complete algebra with commuting values, the linear map
`a ⊗̂ b ↦ f(a) f'(b)` is the map of algebras that they induce on the completed tensor
square. -/
theorem mulMap_eq_completedTensorLift {A : Type*} [Ring A] [Algebra k⟦X⟧ A]
    [IsAdicComplete (Ideal.span {(X : k⟦X⟧)}) A] (f f' : A →ₐ[k⟦X⟧] A)
    (hff : ∀ a b, Commute (f a) (f' b)) (z : completedTensor k A A) :
    mulMap k f.toLinearMap f'.toLinearMap z = completedTensorLift k f f' hff z := by
  have h : mulMap k f.toLinearMap f'.toLinearMap =
      (completedTensorLift k f f' hff).toLinearMap :=
    completedTensor_linearMap_ext k fun a b =>
      (mulMap_tmul _ _ a b).trans (completedTensorLift_tmul k f f' hff a b).symm
  exact LinearMap.congr_fun h z

/-- For an abelian Lie algebra `𝔤`, the constant coproduct, counit and antipode make
`U(𝔤)[[h]]` a topological Hopf algebra. -/
theorem isAntipode (hg : ∀ x y : g, ⁅x, y⁆ = 0) :
    IsAntipode k (comul k g) (counit k g) (antipodeHom hg).toLinearMap where
  isBialgebra := isBialgebra k g
  mul_comul x := by
    have hc1 : ∀ a b : EnvelopingSeries k g,
        Commute (antipodeHom hg a) (AlgHom.id k⟦X⟧ (EnvelopingSeries k g) b) :=
      fun a b => series_commute hg _ _
    have hc2 : ∀ a b : EnvelopingSeries k g,
        Commute (AlgHom.id k⟦X⟧ (EnvelopingSeries k g) a) (antipodeHom hg b) :=
      fun a b => series_commute hg _ _
    have h1 : (completedTensorLift k (antipodeHom hg) (AlgHom.id k⟦X⟧ _) hc1).comp (comul k g) =
        (Algebra.ofId k⟦X⟧ (EnvelopingSeries k g)).comp (counit k g) :=
      algHom_ext_gen fun y => by
        rw [AlgHom.comp_apply, comul_gen, map_add, completedTensorLift_tmul,
          completedTensorLift_tmul, antipodeHom_gen, map_one, map_one, AlgHom.id_apply, mul_one,
          one_mul, neg_add_cancel, AlgHom.comp_apply, counit_gen, map_zero]
    have h2 : (completedTensorLift k (AlgHom.id k⟦X⟧ _) (antipodeHom hg) hc2).comp (comul k g) =
        (Algebra.ofId k⟦X⟧ (EnvelopingSeries k g)).comp (counit k g) :=
      algHom_ext_gen fun y => by
        rw [AlgHom.comp_apply, comul_gen, map_add, completedTensorLift_tmul,
          completedTensorLift_tmul, antipodeHom_gen, map_one, map_one, AlgHom.id_apply, mul_one,
          one_mul, add_neg_cancel, AlgHom.comp_apply, counit_gen, map_zero]
    exact ⟨(mulMap_eq_completedTensorLift (antipodeHom hg) (AlgHom.id k⟦X⟧ _) hc1 _).trans
        (AlgHom.congr_fun h1 x),
      (mulMap_eq_completedTensorLift (AlgHom.id k⟦X⟧ _) (antipodeHom hg) hc2 _).trans
        (AlgHom.congr_fun h2 x)⟩
  bijective := (show Function.Involutive (antipodeHom hg).toLinearMap from
    antipodeHom_antipodeHom hg).bijective

variable (k g) in
/-- The constant coefficient of a series, as a ring homomorphism `U(𝔤)[[h]] → U(𝔤)`. -/
noncomputable def constantCoeffHom : EnvelopingSeries k g →+* UniversalEnvelopingAlgebra k g :=
  (constantCoeff : PowerSeries (UniversalEnvelopingAlgebra k g) →+* _).comp
    (FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).toRingHom

variable (k g) in
theorem constantCoeffHom_C_smul (c : k) (a : EnvelopingSeries k g) :
    constantCoeffHom k g ((C c : k⟦X⟧) • a) = c • constantCoeffHom k g a := by
  change constantCoeff (FormalSeries.toPowerSeries ((C c : k⟦X⟧) • a)) =
    c • constantCoeff (FormalSeries.toPowerSeries a)
  rw [FormalSeries.toPowerSeries_smul, PowerSeries.map_C, map_mul, constantCoeff_C,
    Algebra.smul_def]

variable (k g) in
theorem constantCoeffHom_surjective : Function.Surjective (constantCoeffHom k g) :=
  fun s => ⟨FormalSeries.const s, constantCoeff_C s⟩

variable (k g) in
/-- The series without constant coefficient are the multiples of `h`. -/
theorem constantCoeffHom_eq_zero_iff (a : EnvelopingSeries k g) :
    constantCoeffHom k g a = 0 ↔ ∃ b : EnvelopingSeries k g, a = (X : k⟦X⟧) • b := by
  refine ⟨fun h => FormalSeries.exists_eq_smul_of_constantCoeff_eq_zero (k := k) h, ?_⟩
  rintro ⟨b, rfl⟩
  change constantCoeff (FormalSeries.toPowerSeries ((X : k⟦X⟧) • b)) = 0
  rw [FormalSeries.toPowerSeries_smul, PowerSeries.map_X, map_mul, constantCoeff_X, zero_mul]

/-- For an abelian Lie algebra `𝔤`, a series whose constant coefficient lies in `𝔤` is
primitive modulo `h` for the constant Hopf algebra structure of `U(𝔤)[[h]]`. -/
theorem isPrimitiveModH_of_constantCoeffHom (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x : g)
    (a : EnvelopingSeries k g)
    (ha : constantCoeffHom k g a = UniversalEnvelopingAlgebra.ι k x) :
    IsPrimitiveModH k (comul k g) (counit k g) (antipodeHom hg).toLinearMap a := by
  obtain ⟨a', ha'⟩ := FormalSeries.exists_eq_const_add_smul (k := k) a
  have h0 : coeff 0 (FormalSeries.toPowerSeries a) = UniversalEnvelopingAlgebra.ι k x := by
    rw [coeff_zero_eq_constantCoeff_apply]
    exact ha
  rw [h0] at ha'
  rw [ha']
  refine IsPrimitiveModH.add_X_smul ⟨⟨0, ?_⟩, ⟨0, ?_⟩, ⟨0, ?_⟩⟩ a'
  · rw [smul_zero, add_zero]
    exact comul_gen k g x
  · rw [mul_zero]
    exact counit_gen k g x
  · rw [smul_zero, add_zero]
    exact antipodeHom_gen hg x

/-- For an abelian Lie algebra `𝔤`, the reduction of `U(𝔤)[[h]]` modulo `h` is `U(𝔤)` with its
standard structure: the constant coefficient is a surjective homomorphism of `k`-algebras onto
`U(𝔤)` whose kernel is `h U(𝔤)[[h]]`, and the series that it sends into `𝔤` are primitive
modulo `h`. -/
theorem exists_classicalLimit (hg : ∀ x y : g, ⁅x, y⁆ = 0) :
    ∃ (𝔤 : Type u) (_ : LieRing 𝔤) (_ : LieAlgebra k 𝔤)
      (π : EnvelopingSeries k g →+* UniversalEnvelopingAlgebra k 𝔤),
      (∀ (c : k) (a : EnvelopingSeries k g), π ((C c : k⟦X⟧) • a) = c • π a) ∧ Function.Surjective π
        ∧
      (∀ a : EnvelopingSeries k g, π a = 0 ↔ ∃ b : EnvelopingSeries k g, a = (X : k⟦X⟧) • b) ∧
      ∀ (x : 𝔤) (a : EnvelopingSeries k g), π a = UniversalEnvelopingAlgebra.ι k x →
        IsPrimitiveModH k (comul k g) (counit k g) (antipodeHom hg).toLinearMap a :=
  ⟨g, inferInstance, inferInstance, constantCoeffHom k g, constantCoeffHom_C_smul k g,
    constantCoeffHom_surjective k g, constantCoeffHom_eq_zero_iff k g,
    fun x a ha => isPrimitiveModH_of_constantCoeffHom hg x a ha⟩

/-- For an abelian Lie algebra `𝔤` over a field, `U(𝔤)[[h]]` has a topological basis: the
constant series of a basis of `U(𝔤)`. -/
theorem exists_isTopologicalBasis {K : Type u} [Field K] {𝔤 : Type u} [LieRing 𝔤]
    [LieAlgebra K 𝔤] :
    ∃ (ι : Type u) (e : ι → FormalSeries (UniversalEnvelopingAlgebra K 𝔤)),
      IsTopologicalBasis K e :=
  ⟨_, _, FormalSeries.isTopologicalBasis_const
    (Module.Basis.ofVectorSpace K (UniversalEnvelopingAlgebra K 𝔤))⟩

section RMatrix

/-- For an abelian Lie algebra `𝔤`, every element `R` of the completed tensor square of
`U(𝔤)[[h]]` satisfies `R Δ(a) = Δᵒᵖ(a) R`: the algebra is commutative and cocommutative. -/
theorem mul_comul_eq (hg : ∀ x y : g, ⁅x, y⁆ = 0)
    (R : completedTensor k (EnvelopingSeries k g) (EnvelopingSeries k g)) (a : EnvelopingSeries k g)
      :
    R * comul k g a = completedTensorComm k (EnvelopingSeries k g) (EnvelopingSeries k g)
      (comul k g a) * R :=
  (tensorSquare_commute hg R (comul k g a)).eq.trans
    (congrArg (fun z => z * R) (completedTensorComm_comul k g a).symm)

/-- For an abelian Lie algebra `𝔤` and `x`, `y` in `𝔤`, the element `exp (h (x ⊗̂ y - y ⊗̂ x))`
is a universal R-matrix for the constant coproduct of `U(𝔤)[[h]]`. -/
theorem isUniversalRMatrix_expWedge [Algebra ℚ k] (hg : ∀ x y : g, ⁅x, y⁆ = 0) (x y : g) :
    IsUniversalRMatrix k (comul k g) (expWedge k (gen k g x) (gen k g y)) :=
  isUniversalRMatrix_expWedge_of_primitive k (comul k g) (series_commute hg)
    (completedTensorComm_comul k g) (comul_gen k g x) (comul_gen k g y)

end RMatrix

end Abelian

end EnvelopingSeries

end Hadic
