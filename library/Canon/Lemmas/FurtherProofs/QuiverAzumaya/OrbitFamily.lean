/-
Semi-invariant polynomials with given values at a stable representation of a quiver.
-/
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.StableOrbit
import Canon.Lemmas.ShortProofs.QuiverFinite.InvariantCoefficients
import Canon.Lemmas.ShortProofs.QuiverStability.LieSemiInvariant

/-!
# Semi-invariant polynomials with given values at a stable point

Polynomials in the entries of a representation of the doubled quiver and in those of a matrix `k`
with rows at the vertices are acted on by `𝔤𝔩_d`.  At a `θ`-stable representation every homogeneous
polynomial in `k` of degree `∑ N v * d v` is a sum of values of semi-invariants of the characters
`∏ det ^ (j θ + N)`.

## Main definitions

* `FurtherProofs.QuiverAzumaya.jointDerivation`: the action.

## Main results

* `FurtherProofs.QuiverAzumaya.exists_semiInvariant_family`.
-/

noncomputable section

namespace FurtherProofs.QuiverAzumaya

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver Matrix MvPolynomial
  ShortProofs.QuiverStability ShortProofs.QuiverFinite

/-- The values of a polynomial in functions. -/
theorem aeval_apply_eq_eval {σ G : Type*} (f : σ → G → ℂ) (P : MvPolynomial σ ℂ) (h : G) :
    aeval f P h = eval (fun e => f e h) P := by
  rw [← coe_aeval_eq_eval]
  exact comp_aeval_apply (f := f) (Pi.evalAlgHom ℂ (fun _ : G => ℂ) h) P

/-- A homogeneous polynomial takes values in a power of the span of its arguments. -/
theorem aeval_mem_span_pow {A σ : Type*} [CommRing A] [Algebra ℂ A] (a : σ → A)
    {p : MvPolynomial σ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) :
    aeval a p ∈ Submodule.span ℂ (Set.range a) ^ n := by
  have h : p ∈ homogeneousSubmodule σ ℂ 1 ^ n := by rwa [homogeneousSubmodule_one_pow]
  have h' := Submodule.mem_map_of_mem (f := (aeval a : MvPolynomial σ ℂ →ₐ[ℂ] A).toLinearMap) h
  rw [Submodule.map_pow, homogeneousSubmodule_one_eq_span_X, Submodule.map_span,
    ← Set.range_comp] at h'
  have e : (aeval a : MvPolynomial σ ℂ →ₐ[ℂ] A).toLinearMap ∘ X = a := funext fun i => aeval_X a i
  rwa [e] at h'

/-- The product of two homogeneous polynomials of one degree lies in a subalgebra that contains the
products of their arguments. -/
theorem aeval_mul_aeval_mem {A σ τ : Type*} [CommRing A] [Algebra ℂ A] (S : Subalgebra ℂ A)
    {a : σ → A} {b : τ → A} (hab : ∀ i j, a i * b j ∈ S) {p : MvPolynomial σ ℂ}
    {r : MvPolynomial τ ℂ} {n : ℕ} (hp : p.IsHomogeneous n) (hr : r.IsHomogeneous n) :
    aeval a p * aeval b r ∈ S := by
  have hle : Submodule.span ℂ (Set.range a) * Submodule.span ℂ (Set.range b) ≤
      Subalgebra.toSubmodule S := by
    rw [Submodule.span_mul_span]
    exact Submodule.span_le.2 (by rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩; exact hab i j)
  have hS : ∀ k : ℕ, (Submodule.span ℂ (Set.range a) * Submodule.span ℂ (Set.range b)) ^ k ≤
      Subalgebra.toSubmodule S := fun k => by
    induction k with
    | zero => exact Submodule.one_le.2 S.one_mem
    | succ k ih =>
      rw [pow_succ]
      exact Submodule.mul_le.2 fun x hx y hy => S.mul_mem (ih hx) (hle hy)
  refine hS n ?_
  rw [mul_pow]
  exact Submodule.mul_mem_mul (aeval_mem_span_pow a hp) (aeval_mem_span_pow b hr)

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {κ : Type}

/-- The derivation of matrices at the vertices on the polynomials in the entries of a representation
and those of a matrix with rows at the vertices and columns `κ`. -/
def jointDerivation (A : VertexMatrices Q d ℂ) :
    Derivation ℂ (MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ)
      (MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ) :=
  mkDerivation ℂ (Sum.elim (fun e => rename Sum.inl (familyDerivation A (X e)))
    fun p => ∑ i, A p.1.1 i p.1.2 • X (Sum.inr (⟨p.1.1, i⟩, p.2)))

/-- Its values on the entries of the representation. -/
theorem jointDerivation_inl (A : VertexMatrices Q d ℂ) (e : Q.Entry d) :
    jointDerivation (κ := κ) A (X (Sum.inl e)) = rename Sum.inl (familyDerivation A (X e)) :=
  mkDerivation_X _ _ _

/-- Its values on the entries of the matrix. -/
theorem jointDerivation_inr (A : VertexMatrices Q d ℂ) (p : (Σ v, Fin (d v)) × κ) :
    jointDerivation A (X (Sum.inr p)) = ∑ i, A p.1.1 i p.1.2 • X (Sum.inr (⟨p.1.1, i⟩, p.2)) :=
  mkDerivation_X _ _ _

/-- The values on the variables are linear. -/
theorem jointDerivation_X_mem (A : VertexMatrices Q d ℂ) (b : Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) :
    jointDerivation A (X b) ∈ Submodule.span ℂ (Set.range X) := by
  classical
  rcases b with ⟨x, i, j⟩ | p
  · rw [jointDerivation_inl, familyDerivation_X]
    simp only [map_sub, map_sum, map_smul, rename_X]
    exact sub_mem (sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
      (sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  · rw [jointDerivation_inr]
    exact sum_mem fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

variable [Fintype Q.I₀] [Fintype Q.I₁] [Fintype κ]

open scoped ComplexConjugate in
/-- **The joint derivation is adjoint to that of the conjugate transposes.** -/
theorem fischerInner_jointDerivation (A : VertexMatrices Q d ℂ)
    (p r : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ) :
    fischerInner (jointDerivation A p) r =
      fischerInner p (jointDerivation (fun v => (A v)ᴴ) r) := by
  classical
  refine fischerInner_derivation _ _ (jointDerivation_X_mem _) (jointDerivation_X_mem _) ?_ p r
  rintro (⟨x', k, l⟩ | ⟨⟨v', k⟩, c'⟩) (⟨x, i, j⟩ | ⟨⟨v, i⟩, c⟩) <;>
    simp only [jointDerivation_inl, jointDerivation_inr, familyDerivation_X, map_sub, map_sum,
      map_smul, rename_X, coeff_sub, coeff_sum, coeff_smul, coeff_X, smul_eq_mul, map_mul]
  · by_cases h : x = x'
    · subst h
      congr 1 <;>
        simp [Finsupp.single_left_inj, Prod.ext_iff, Finset.sum_ite_eq',
          apply_ite conj, ite_and, eq_comm (a := i), eq_comm (a := j)]
    · simp [Finsupp.single_left_inj, h, Ne.symm h]
  · simp [Finsupp.single_left_inj]
  · simp [Finsupp.single_left_inj]
  · by_cases h : v = v'
    · subst h
      simp [Finsupp.single_left_inj, Prod.ext_iff, Finset.sum_ite_eq',
          apply_ite conj, ite_and, eq_comm (a := c)]
    · simp [Finsupp.single_left_inj, h, Ne.symm h]

/-- The rows of a matrix with columns `κ`, changed by bases at the vertices. -/
def rowMul {R : Type*} [CommRing R] {κ : Type*} (g : VertexMatrices Q d R)
    (k : (Σ v, Fin (d v)) × κ → R) (p : (Σ v, Fin (d v)) × κ) : R :=
  ∑ i, g p.1.1 p.1.2 i * k (⟨p.1.1, i⟩, p.2)

/-- A curve of invertible matrices through `1` with a given velocity. -/
theorem exists_curve {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) :
    ∃ c : ℝ → (Matrix (Fin N) (Fin N) ℂ)ˣ, c 0 = 1 ∧
      (∀ i j, HasDerivAt (fun t => (c t).val i j) (B i j) 0) ∧
      ∀ i j, HasDerivAt (fun t => (c t)⁻¹.val i j) (-B i j) 0 := by
  open scoped Matrix.Norms.L2Operator in
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  have h : ∀ (B : Matrix (Fin N) (Fin N) ℂ) i j,
      HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B) i j) (B i j) 0 := fun B i j => by
    have h : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • B)) B 0 := by
      simpa using hasDerivAt_exp_smul_const B (0 : ℝ)
    exact (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).hasFDerivAt
      |>.comp_hasDerivAt (0 : ℝ) h
  refine ⟨fun t => ⟨NormedSpace.exp (t • B), NormedSpace.exp (t • -B), ?_, ?_⟩,
    Units.ext (by simp), fun i j => h B i j, fun i j => h (-B) i j⟩
  · rw [← NormedSpace.exp_add_of_commute (by simp), smul_neg, add_neg_cancel, NormedSpace.exp_zero]
  · rw [← NormedSpace.exp_add_of_commute (by simp), smul_neg, neg_add_cancel, NormedSpace.exp_zero]

omit [Fintype Q.I₁] in
/-- The derivative of the weight along a curve through `1`. -/
theorem hasDerivAt_weightUnit (χ : Q.I₀ → ℤ) {A : VertexMatrices Q d ℂ}
    {c : ℝ → ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ} (hc₀ : ∀ v, c 0 v = 1)
    (hc : ∀ v i j, HasDerivAt (fun t => (c t v).val i j) (A v j i) 0) :
    HasDerivAt (fun t => (weightUnit χ (c t) : ℂ)) (-∑ v, (χ v : ℂ) * (A v).trace) 0 := by
  classical
  have hdet : ∀ v, HasDerivAt (fun t => (c t v).val.det ^ (-χ v)) (-((χ v : ℂ) * (A v).trace)) 0 :=
    fun v => by
    have h₁ : (c 0 v).val.det = 1 := by simp [hc₀]
    have h := (hasDerivAt_zpow (-χ v) (c 0 v).val.det (Or.inl (by simp [h₁]))).comp
      (0 : ℝ) (QuantumRep.SUn.Velocity.hasDerivAt_det (D := (A v)ᵀ) (hc v) (by simp [hc₀]))
    simpa [h₁, Function.comp_def] using h
  have hW : (fun t => (weightUnit χ (c t) : ℂ)) = fun t => ∏ v, (c t v).val.det ^ (-χ v) := by
    funext t
    simp only [weightUnit, Units.coe_prod, Units.val_zpow_eq_zpow_val]
    rfl
  rw [hW]
  refine (HasDerivAt.fun_finsetProd fun v _ => hdet v).congr_deriv ?_
  simp [hc₀]

omit [Fintype Q.I₀] [Fintype Q.I₁] [Fintype κ] in
/-- The derivative of a polynomial along a curve of bases through `1`. -/
theorem hasDerivAt_eval_joint {A : VertexMatrices Q d ℂ}
    {c : ℝ → ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ} (hc₀ : ∀ v, c 0 v = 1)
    (hc : ∀ v i j, HasDerivAt (fun t => (c t v).val i j) (A v j i) 0)
    (hc' : ∀ v i j, HasDerivAt (fun t => (c t v)⁻¹.val i j) (-A v j i) 0) (y : Q.Entry d → ℂ)
    (k : (Σ v, Fin (d v)) × κ → ℂ) (P : MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ) :
    HasDerivAt (fun t => eval (Sum.elim (changeBasis (c t) y) (rowMul (fun v => (c t v).val) k)) P)
      (eval (Sum.elim y k) (jointDerivation A P)) 0 := by
  have h0 : Sum.elim (changeBasis (c 0) y) (rowMul (fun v => (c 0 v).val) k) = Sum.elim y k := by
    refine congrArg₂ Sum.elim ?_ (funext fun p => ?_)
    · rw [show c 0 = fun _ => 1 from funext hc₀]
      simp [changeBasis, conjugate_one]
    · simp [rowMul, hc₀, Matrix.one_apply]
  have h := hasDerivAt_eval (jointDerivation A) (fun t =>
    Sum.elim (changeBasis (c t) y) (rowMul (fun v => (c t v).val) k)) (fun e => ?_) P
  · simpa only [h0] using h
  · rw [h0]
    rcases e with e | p
    · refine (hasDerivAt_mul_mul (P' := (A (Q.doubledSource e.1))ᵀ)
        (R' := -(A (Q.doubledTarget e.1))ᵀ) (arrowMatrix y e.1) (hc _) (by simp [hc₀]) (hc' _)
        (by simp [hc₀]) e.2.1 e.2.2).congr_deriv ?_
      rw [jointDerivation_inl, eval_rename, familyDerivation, mkDerivation_X, bracketWith_apply,
        map_sub]
      simp [Matrix.mul_apply, arrowMatrix, coordMatrix, constMatrix, sub_eq_add_neg]
    · rw [jointDerivation_inr]
      refine HasDerivAt.congr_deriv
        (f := fun t => ∑ i, (c t p.1.1).val p.1.2 i * k (⟨p.1.1, i⟩, p.2))
        (HasDerivAt.fun_sum fun i _ => (hc p.1.1 p.1.2 i).mul_const _) ?_
      simp

omit [Fintype Q.I₀] [Fintype Q.I₁] [Fintype κ] in
/-- Changes of rows compose. -/
theorem rowMul_mul (g h : VertexMatrices Q d ℂ) (k : (Σ v, Fin (d v)) × κ → ℂ) :
    rowMul (fun v => g v * h v) k = rowMul g (rowMul h k) := funext fun p => by
  simp only [rowMul, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- The joint derivation, twisted on each coordinate by a character. -/
def twistedJoint {ι : Type} (χ : ι → Q.I₀ → ℤ) (A : VertexMatrices Q d ℂ) :
    Module.End ℂ (ι → MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ) :=
  LinearMap.pi fun j => (jointDerivation A).toLinearMap ∘ₗ LinearMap.proj j -
    (∑ v, (χ j v : ℂ) * (A v).trace) • LinearMap.proj j

/-- **Semi-invariant polynomials with given values.** -/
theorem exists_killed_family {ι : Type} [Fintype ι] (χ : ι → Q.I₀ → ℤ) (y : Q.Entry d → ℂ)
    (b : ι → MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ)
    (F : ((Σ v, Fin (d v)) × κ → ℂ) → ℂ)
    (hb : ∀ (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) k,
      ∑ j, (weightUnit (χ j) g : ℂ) * eval (Sum.elim (changeBasis g y) k) (b j) =
        F (rowMul (fun v => (g v)⁻¹.val) k)) :
    ∃ H : ι → MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ,
      (∀ k, ∑ j, eval (Sum.elim y k) (H j) = F k) ∧
      ∀ j A, jointDerivation A (H j) = (∑ v, (χ j v : ℂ) * (A v).trace) • H j := by
  let G : Type := (∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) × ((Σ v, Fin (d v)) × κ → ℂ)
  let L : (ι → MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ) →ₗ[ℂ] G → ℂ :=
    LinearMap.pi fun h => ∑ j, (weightUnit (χ j) h.1 : ℂ) •
      (aeval (R := ℂ) (Sum.elim (changeBasis h.1 y) h.2)).toLinearMap ∘ₗ LinearMap.proj j
  have hL : ∀ H h, L H h = ∑ j, (weightUnit (χ j) h.1 : ℂ) *
      eval (Sum.elim (changeBasis h.1 y) h.2) (H j) := fun H h => by
    simp [L]
  let S := Set.range (twistedJoint (d := d) (κ := κ) χ)
  have hS : ∀ D ∈ S, ∃ D' ∈ S, ∀ x y,
      (fischerCore _ ι).inner (D x) y = (fischerCore _ ι).inner x (D' y) := by
    rintro _ ⟨A, rfl⟩
    refine ⟨_, ⟨fun v => (A v)ᴴ, rfl⟩, fun x y => Finset.sum_congr rfl fun j _ => ?_⟩
    change fischerInner (jointDerivation A (x j) - (∑ v, (χ j v : ℂ) * (A v).trace) • x j) (y j) =
      fischerInner (x j) (jointDerivation (fun v => (A v)ᴴ) (y j) -
        (∑ v, (χ j v : ℂ) * (A v)ᴴ.trace) • y j)
    have e := fischerInner_jointDerivation A (x j) (y j)
    simp only [fischerInner, map_sub, LinearMap.sub_apply, map_conj_smul, map_smul,
      LinearMap.smul_apply, smul_eq_mul] at e ⊢
    rw [e]
    simp [Matrix.trace_conjTranspose]
  have hfin : ∃ V : Submodule ℂ (ι → MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ),
      FiniteDimensional ℂ V ∧ b ∈ V ∧ ∀ D ∈ S, ∀ x ∈ V, D x ∈ V := by
    obtain ⟨V, hV, hbV, hstab⟩ := exists_finite_stable b
    refine ⟨V, hV, hbV, ?_⟩
    rintro _ ⟨A, rfl⟩ x hx
    exact hstab (jointDerivation A) (jointDerivation_X_mem A) _ x hx
  have hkill : ∀ D ∈ S, ∀ x (t : ℂ), L x = t • L b → L (D x) = 0 := by
    rintro _ ⟨A, rfl⟩ x t hxt
    refine funext fun ⟨g, k⟩ => ?_
    choose c hc₀ hc hc' using fun v => exists_curve (A v)ᵀ
    have hone : (fun v => c v 0) = fun _ => 1 := funext hc₀
    have hconst : ∀ s, ∑ j, (weightUnit (χ j) (fun v => c v s) : ℂ) * weightUnit (χ j) g *
        eval (Sum.elim (changeBasis (fun v => c v s) (changeBasis g y))
          (rowMul (fun v => (c v s).val) k)) (x j) =
        t * F (rowMul (fun v => (g v)⁻¹.val) k) := fun s => by
      have h := congrFun hxt (fun v => c v s * g v, rowMul (fun v => (c v s).val) k)
      rw [Pi.smul_apply, hL, hL, hb, smul_eq_mul] at h
      simp only [weightUnit_mul, Units.val_mul, changeBasis_mul] at h
      rw [h, ← rowMul_mul]
      congr 3
      funext v
      rw [← Units.val_mul, _root_.mul_inv_rev, inv_mul_cancel_right]
    have hder := HasDerivAt.fun_sum (u := Finset.univ) fun j _ =>
      ((hasDerivAt_weightUnit (A := A) (c := fun s v => c v s) (χ j) hc₀ hc).mul_const
        (weightUnit (χ j) g : ℂ)).mul
        (hasDerivAt_eval_joint (A := A) (c := fun s v => c v s) hc₀ hc hc' (changeBasis g y) k
          (x j))
    have hzero := hder.unique ((hasDerivAt_const (0 : ℝ)
      (t * F (rowMul (fun v => (g v)⁻¹.val) k))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hconst))
    rw [hL, Pi.zero_apply, ← hzero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have e₁ : eval (Sum.elim (changeBasis g y) k) (twistedJoint χ A x j) =
        eval (Sum.elim (changeBasis g y) k) (jointDerivation A (x j)) -
          (∑ v, (χ j v : ℂ) * (A v).trace) * eval (Sum.elim (changeBasis g y) k) (x j) := by
      rw [← smul_eval, ← map_sub]
      rfl
    have e₂ : changeBasis (fun v => c v 0) (changeBasis g y) = changeBasis g y := by
      rw [hone]
      simp [changeBasis, conjugate_one]
    have e₃ : rowMul (fun v => (c v 0).val) k = k := funext fun p => by
      simp [rowMul, hc₀, Matrix.one_apply]
    have e₄ : (weightUnit (χ j) (fun v => c v 0) : ℂ) = 1 := by simp [weightUnit, hc₀]
    simp only [e₁, e₂, e₃, e₄]
    ring
  obtain ⟨H, hH, hHS⟩ := exists_killed_preimage (fischerCore _ ι) S hS L b hfin hkill
  refine ⟨H, fun k => ?_, fun j A => sub_eq_zero.1 (congrFun (hHS _ ⟨A, rfl⟩) j)⟩
  have h1 := congrFun hH (fun _ => 1, k)
  have h2 := hb (fun _ => 1) k
  have h3 : rowMul (fun v => ((1 : (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ)⁻¹).val) k = k :=
    funext fun p => by simp [rowMul, Matrix.one_apply]
  have h4 : ∀ χ : Q.I₀ → ℤ, weightUnit (d := d) (R := ℂ) χ (fun _ => 1) = 1 := fun χ => by
    simp [weightUnit]
  have h5 : changeBasis (fun _ => 1) y = y := by simp [changeBasis, conjugate_one]
  rw [hL, hL, h2, h3] at h1
  simpa [h4, h5] using h1

omit [Fintype Q.I₁] [Fintype κ] in
/-- A product of powers of determinants as a homogeneous polynomial. -/
theorem exists_isHomogeneous_det (N : Q.I₀ → ℕ) :
    ∃ p : MvPolynomial (BasisEntry Q d) ℂ, p.IsHomogeneous (∑ v, N v * d v) ∧
      ∀ g : VertexMatrices Q d ℂ,
        eval (fun e => g e.1 e.2.1 e.2.2) p = ∏ v, (g v).det ^ N v := by
  refine ⟨∏ v, (Matrix.of fun i j : Fin (d v) => (X ⟨v, i, j⟩ :
    MvPolynomial (BasisEntry Q d) ℂ)).det ^ N v, IsHomogeneous.prod _ _ _ fun v _ => ?_,
    fun g => ?_⟩
  · rw [mul_comm]
    refine IsHomogeneous.pow ?_ _
    rw [Matrix.det_apply']
    refine IsHomogeneous.sum _ _ _ fun σ _ => ?_
    have h₁ := isHomogeneous_C (BasisEntry Q d) (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
    have h₂ : (∏ i, X ⟨v, σ i, i⟩ : MvPolynomial (BasisEntry Q d) ℂ).IsHomogeneous
        (∑ _i : Fin (d v), 1) := IsHomogeneous.prod _ _ _ fun i _ => isHomogeneous_X ℂ _
    have h := h₁.mul h₂
    rw [map_intCast] at h
    simpa using h
  · rw [map_prod]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [map_pow, RingHom.map_det]
    congr 2
    ext i j
    simp

variable [DecidableEq Q.I₀] {θ : Q.I₀ → ℤ} {x : FramedCoordinateRing ℂ Q d →ₐ[ℂ] ℂ}

omit [Fintype κ] in
/-- A homogeneous polynomial in `g⁻¹ k`, times as many determinants of `g`, is a polynomial in `k`,
the weight of `g` and the entries of `g x g⁻¹`. -/
theorem exists_orbit_coefficients (hx : FramedCoordinateRing.IsStablePoint θ x) (N : Q.I₀ → ℕ)
    {ψ : MvPolynomial ((Σ v, Fin (d v)) × κ) ℂ}
    (hψ : ψ.IsHomogeneous (∑ v, N v * d v)) :
    ∃ b : MvPolynomial (Option (Q.Entry d) ⊕ (Σ v, Fin (d v)) × κ) ℂ,
      ∀ (g : ∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) k,
        eval (Sum.elim (orbitPoint θ (coordinates x) g) k) b =
          (∏ v, (g v).val.det ^ N v) * eval (rowMul (fun v => (g v)⁻¹.val) k) ψ := by
  let G : Type := (∀ v, (Matrix (Fin (d v)) (Fin (d v)) ℂ)ˣ) × ((Σ v, Fin (d v)) × κ → ℂ)
  let f : Option (Q.Entry d) ⊕ (Σ v, Fin (d v)) × κ → G → ℂ := fun e h =>
    Sum.elim (orbitPoint θ (coordinates x) h.1) h.2 e
  let S : Subalgebra ℂ (G → ℂ) := (aeval f : _ →ₐ[ℂ] G → ℂ).range
  have hS : ∀ (P : MvPolynomial (Option (Q.Entry d) ⊕ (Σ v, Fin (d v)) × κ) ℂ) {F : G → ℂ},
      (∀ h : G, F h = eval (fun e => f e h) P) → F ∈ S :=
    fun P F hF => by
      have h1 : aeval f P = F := funext fun h => by
        rw [hF]
        exact aeval_apply_eq_eval f P h
      exact h1 ▸ AlgHom.mem_range_self _ P
  obtain ⟨p, hp, hpdet⟩ := exists_isHomogeneous_det (d := d) N
  let a : BasisEntry Q d → G → ℂ := fun e h => (h.1 e.1).val e.2.1 e.2.2
  let b : (Σ v, Fin (d v)) × κ → G → ℂ := fun e h => rowMul (fun v => (h.1 v)⁻¹.val) h.2 e
  have hab : ∀ e e', a e * b e' ∈ S := fun e e' => by
    have e₁ : a e * b e' = ∑ i, (fun h : G => (h.1 e.1).val e.2.1 e.2.2 *
        (h.1 e'.1.1)⁻¹.val e'.1.2 i) * fun h => h.2 (⟨e'.1.1, i⟩, e'.2) := funext fun h => by
      simp only [a, b, rowMul, Pi.mul_apply, Finset.mul_sum, Finset.sum_apply, mul_assoc]
    rw [e₁]
    refine S.sum_mem fun i _ => S.mul_mem ?_ ?_
    · obtain ⟨P, hP⟩ := exists_orbit_polynomial hx e.1 e'.1.1 e.2.1 e.2.2 e'.1.2 i
      refine hS (rename Sum.inl P) fun h => ?_
      rw [eval_rename]
      exact (hP h.1).symm
    · exact hS (X (Sum.inr (⟨e'.1.1, i⟩, e'.2))) fun h => by rw [eval_X]; rfl
  obtain ⟨P, hP⟩ := (AlgHom.mem_range _).1 (aeval_mul_aeval_mem S hab hp hψ)
  refine ⟨P, fun g k => ?_⟩
  have h := congrFun hP (g, k)
  rw [Pi.mul_apply, aeval_apply_eq_eval, aeval_apply_eq_eval, aeval_apply_eq_eval] at h
  exact h.trans (congrArg (· * _) (hpdet fun v => (g v).val))

/-- **Semi-invariant polynomials with given values at a stable point.** -/
theorem exists_semiInvariant_family (hx : FramedCoordinateRing.IsStablePoint θ x) (N : Q.I₀ → ℕ)
    {ψ : MvPolynomial ((Σ v, Fin (d v)) × κ) ℂ} (hψ : ψ.IsHomogeneous (∑ v, N v * d v)) :
    ∃ (J : ℕ) (H : Fin J → MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ),
      (∀ k, ∑ j, eval (Sum.elim (coordinates x) k) (H j) = eval k ψ) ∧
      ∀ j A, jointDerivation A (H j) =
        (∑ v, ((j * θ v + N v : ℤ) : ℂ) * (A v).trace) • H j := by
  obtain ⟨b, hb⟩ := exists_orbit_coefficients hx N hψ
  -- the powers of the weight as the powers of a variable
  let φ : MvPolynomial (Option (Q.Entry d) ⊕ (Σ v, Fin (d v)) × κ) ℂ →ₐ[ℂ]
      Polynomial (MvPolynomial (Q.Entry d ⊕ (Σ v, Fin (d v)) × κ) ℂ) :=
    aeval (Sum.elim (fun o => o.elim Polynomial.X fun e => Polynomial.C (X (Sum.inl e)))
      fun p => Polynomial.C (X (Sum.inr p)))
  have hφ : ∀ (w : ℂ) (y : Q.Entry d → ℂ) k, eval (Sum.elim (fun o : Option _ => o.elim w y) k) b =
      ∑ j : Fin ((φ b).natDegree + 1), w ^ (j : ℕ) * eval (Sum.elim y k) ((φ b).coeff j) :=
    fun w y k => by
    have h : Polynomial.eval₂ (eval (Sum.elim y k)) w (φ b) =
        eval (Sum.elim (fun o : Option _ => o.elim w y) k) b := by
      have e : (Polynomial.eval₂RingHom (eval (Sum.elim y k)) w).comp φ.toRingHom =
          eval (Sum.elim (fun o : Option _ => o.elim w y) k) := MvPolynomial.ringHom_ext
        (fun c => by simp [φ]) (by rintro ((_ | e) | p) <;> simp [φ])
      exact DFunLike.congr_fun e b
    rw [← h, Polynomial.eval₂_eq_sum_range, Finset.sum_range]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  obtain ⟨H, hH, hH'⟩ := exists_killed_family
    (fun (j : Fin ((φ b).natDegree + 1)) v => j * θ v + N v) (coordinates x)
    (fun j => (φ b).coeff j) (fun k => eval k ψ) (fun g k => by
      have hdet : ∏ v, (g v).val.det ^ N v ≠ 0 := Finset.prod_ne_zero_iff.2 fun v _ =>
        pow_ne_zero _ ((Matrix.isUnit_iff_isUnit_det _).1 (g v).isUnit).ne_zero
      have hweight : ∀ j : ℕ, (weightUnit (fun v => j * θ v + N v) g : ℂ) *
          ∏ v, (g v).val.det ^ N v = (weightUnit θ g : ℂ) ^ j := fun j => by
        rw [← Units.val_pow_eq_pow_val, weightUnit, weightUnit, ← Finset.prod_pow, Units.coe_prod,
          Units.coe_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun v _ => ?_
        have e : (g v).val.det ^ N v =
            ((Units.map Matrix.detMonoidHom (g v) ^ (N v : ℤ) : ℂˣ) : ℂ) := by simp
        rw [e, ← Units.val_mul, ← _root_.zpow_add, ← zpow_natCast, ← _root_.zpow_mul]
        congr 2
        ring
      refine mul_left_cancel₀ hdet ?_
      rw [← hb g k, show orbitPoint θ (coordinates x) g = fun o =>
        o.elim (weightUnit θ g : ℂ) (changeBasis g (coordinates x)) from rfl, hφ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← hweight]
      ring)
  exact ⟨_, H, hH, hH'⟩

end FurtherProofs.QuiverAzumaya

end
