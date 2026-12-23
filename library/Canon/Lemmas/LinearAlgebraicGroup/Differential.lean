/-
The differential of a rational representation of a complex linear algebraic group: existence,
uniqueness, linearity and compatibility with brackets.
-/
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Canon.Lemmas.LinearAlgebraicGroup.ClosedSubgroup
import Canon.Lemmas.LinearAlgebraicGroup.OneParameter
import Canon.LinearAlgebraicGroup.Representation

/-!
# The differential of a rational representation

Let `G` be a subgroup of `GL n ℂ` and `R` a rational representation of `G` on a complex vector
space `V`.  A matrix coefficient of `R` is a regular function, hence complex differentiable, and
its derivative along a one-parameter group `t ↦ exp (t X)` is a complex linear form in `X`.

* `LinearAlgebraicGroup.IsRational.exists_linearMap_isDifferential`: when `V` has finite
  dimension, `R` has a differential that is the restriction of a complex linear map from all
  matrices to the endomorphisms of `V`.
* `LinearAlgebraicGroup.IsDifferential.apply_conj`: a differential `r` satisfies
  `r (g B g⁻¹) = R g ∘ r B ∘ R g⁻¹` for `g` in `G`.
* `LinearAlgebraicGroup.IsDifferential.eq_of_isClosed_zariski`: a representation of a Zariski
  closed subgroup has at most one differential.
* `LinearAlgebraicGroup.IsDifferential.map_add_of_isClosed_zariski`,
  `IsDifferential.map_smul_of_isClosed_zariski`, `IsDifferential.map_lie_of_isClosed_zariski`: for
  a Zariski closed subgroup `G` and `V` of finite dimension, the differential of a rational
  representation is complex linear and sends the commutator of matrices to the commutator of
  endomorphisms.
* `LinearAlgebraicGroup.IsRational.exists_lieHom_isDifferential`: in that case the differential
  exists and is a homomorphism of complex Lie algebras.
-/

open scoped Matrix.Norms.L2Operator Topology

attribute [local instance] LieRing.ofAssociativeRing

namespace LinearAlgebraicGroup

variable {n : Type*} [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)}
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- For a regular function `f` on `GL n ℂ` there is a complex linear form `L` on the matrices
such that, along every one-parameter group `γ t = exp (t X)`, the function `t ↦ f (γ t)` has
derivative `L X` at `0`. -/
theorem exists_linear_hasDerivAt_of_mem_regularFunctions {f : GL n ℂ → ℂ}
    (hf : f ∈ regularFunctions n ℂ) :
    ∃ L : Matrix n n ℂ →L[ℂ] ℂ, ∀ (X : Matrix n n ℂ) (γ : ℝ → GL n ℂ),
      (∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • X)) →
        HasDerivAt (fun t : ℝ => f (γ t)) (L X) 0 := by
  obtain ⟨F, hF, hfF⟩ := exists_differentiableAt_isUnit_of_mem_regularFunctions hf
  refine ⟨fderiv ℂ F 1, fun X γ hγ => ?_⟩
  have hexp : HasDerivAt (fun t : ℝ => NormedSpace.exp (t • X)) X 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) X (0 : ℝ)
  have h1 : HasFDerivAt F ((fderiv ℂ F 1).restrictScalars ℝ) (NormedSpace.exp ((0 : ℝ) • X)) := by
    rw [zero_smul, NormedSpace.exp_zero]
    exact ((hF 1 isUnit_one).hasFDerivAt).restrictScalars ℝ
  have h2 := h1.comp_hasDerivAt (0 : ℝ) hexp
  refine h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
  change f (γ t) = F (NormedSpace.exp (t • X))
  rw [hfF, hγ t]

/-- For a rational representation `R` of `G`, a vector `v` and a linear form `φ`, there is a
complex linear form `L` on the matrices such that, along every one-parameter group
`γ t = exp (t X)` in `G`, the matrix coefficient `t ↦ φ (R (γ t) v)` has derivative `L X` at
`0`. -/
theorem IsRational.exists_linear_hasDerivAt {R : Representation ℂ G V} (hR : IsRational G R)
    (v : V) (φ : Module.Dual ℂ V) :
    ∃ L : Matrix n n ℂ →L[ℂ] ℂ, ∀ (X : Matrix n n ℂ) (γ : ℝ → G),
      (∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • X)) →
        HasDerivAt (fun t : ℝ => φ (R (γ t) v)) (L X) 0 := by
  obtain ⟨f, hf, hfg⟩ := hR v φ
  obtain ⟨L, hL⟩ := exists_linear_hasDerivAt_of_mem_regularFunctions hf
  refine ⟨L, fun X γ hγ => ?_⟩
  refine (hL X (fun t => (γ t : GL n ℂ)) hγ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t => ?_)
  exact hfg (γ t)

/-- A linear form on a space with a finite basis, evaluated through the coordinates. -/
theorem dual_apply_eq_sum_coord_mul {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ V)
    (φ : Module.Dual ℂ V) (w : V) : φ w = ∑ i, b.coord i w * φ (b i) := by
  conv_lhs => rw [← b.sum_repr w]
  simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]

/-- Two differentials of one representation agree at every element of the Lie algebra whose
one-parameter group lies in the group. -/
theorem IsDifferential.apply_eq_of_oneParameter {R : Representation ℂ G V}
    {r r' : lieAlgebra G → Module.End ℂ V} (h : IsDifferential G R r)
    (h' : IsDifferential G R r') (A : lieAlgebra G) (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (A : Matrix n n ℂ))) :
    r A = r' A := by
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  exact (h A γ hγ v φ).unique (h' A γ hγ v φ)

/-- A rational representation of `G` on a space of finite dimension has a differential that is
the restriction to the Lie algebra of `G` of a complex linear map from all matrices to the
endomorphisms of the space. -/
theorem IsRational.exists_linearMap_isDifferential [Module.Finite ℂ V]
    {R : Representation ℂ G V} (hR : IsRational G R) :
    ∃ ρ : Matrix n n ℂ →ₗ[ℂ] Module.End ℂ V,
      IsDifferential G R fun A => ρ (A : Matrix n n ℂ) := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  choose L hL using fun p : Module.Free.ChooseBasisIndex ℂ V × Module.Free.ChooseBasisIndex ℂ V =>
    hR.exists_linear_hasDerivAt (b p.2) (b.coord p.1)
  refine ⟨∑ i, ∑ j, (L (i, j) : Matrix n n ℂ →ₗ[ℂ] ℂ).smulRight
    ((b.coord j).smulRight (b i) : Module.End ℂ V), fun A γ hγ v φ => ?_⟩
  have hval : φ ((∑ i, ∑ j, (L (i, j) : Matrix n n ℂ →ₗ[ℂ] ℂ).smulRight
      ((b.coord j).smulRight (b i) : Module.End ℂ V)) (A : Matrix n n ℂ) v) =
      ∑ i, ∑ j, L (i, j) (A : Matrix n n ℂ) * b.coord j v * φ (b i) := by
    simp only [LinearMap.sum_apply, LinearMap.smulRight_apply, ContinuousLinearMap.coe_coe,
      LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hfun : (fun t : ℝ => φ (R (γ t) v)) = fun t : ℝ =>
      ∑ i, ∑ j, b.coord i (R (γ t) (b j)) * b.coord j v * φ (b i) := by
    funext t
    rw [dual_apply_eq_sum_coord_mul b φ (R (γ t) v)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    conv_lhs => rw [← b.sum_repr v]
    simp only [map_sum, map_smul, smul_eq_mul, Module.Basis.coord_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hval, hfun]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((hL (i, j) (A : Matrix n n ℂ) γ hγ).mul_const (b.coord j v)).mul_const (φ (b i))

/-- The curve `s ↦ exp (s A) X exp (-s A)` of conjugates of a matrix `X` has derivative the
commutator `A X - X A` at `s = 0`. -/
theorem hasDerivAt_exp_mul_mul_exp_neg (A X : Matrix n n ℂ) :
    HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A) * X * NormedSpace.exp (s • (-A)))
      (A * X - X * A) 0 := by
  have h1 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • A)) A 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) A (0 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => NormedSpace.exp (s • (-A))) (-A) 0 := by
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (-A) (0 : ℝ)
  have h3 := (h1.mul_const X).mul h2
  simp only [zero_smul, NormedSpace.exp_zero, mul_one, one_mul] at h3
  have e : A * X + X * -A = A * X - X * A := by noncomm_ring
  rw [e] at h3
  exact h3

/-- The inverse of the element `γ s` of a one-parameter group `γ t = exp (t A)` in `G` is
`γ (-s)`, with matrix `exp (s (-A))`. -/
theorem oneParameter_inv (A : Matrix n n ℂ) (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • A)) (s : ℝ) :
    (γ s)⁻¹ = γ (-s) ∧
      (((γ s : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (s • (-A)) := by
  have hinv : (γ s)⁻¹ = γ (-s) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← oneParameter_add A γ hγ, add_neg_cancel, oneParameter_zero A γ hγ]
  refine ⟨hinv, ?_⟩
  have e1 : ((γ s : GL n ℂ)⁻¹ : GL n ℂ) = ((γ (-s) : G) : GL n ℂ) := by
    rw [← hinv]
    rfl
  rw [e1, hγ (-s), smul_neg, neg_smul]

/-- The conjugate by an element `g` of `G` of a one-parameter group `γ t = exp (t B)` in `G` is
the one-parameter group of the matrix `g B g⁻¹`. -/
theorem oneParameter_conj (g : G) (B : Matrix n n ℂ) (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • B)) (t : ℝ) :
    (((g * γ t * g⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t •
      (((g : GL n ℂ) : Matrix n n ℂ) * B * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ))) := by
  have e : t • (((g : GL n ℂ) : Matrix n n ℂ) * B * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ)) =
      ((g : GL n ℂ) : Matrix n n ℂ) * (t • B) * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) := by
    rw [Matrix.mul_smul, Matrix.smul_mul]
  rw [e, Matrix.exp_units_conj, ← hγ t]
  rfl

/-- The conjugate by an element of `G` of a matrix whose one-parameter group lies in `G` belongs
to the Lie algebra of `G`. -/
theorem conj_mem_lieAlgebra (g : G) (B : Matrix n n ℂ) (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • B)) :
    ((g : GL n ℂ) : Matrix n n ℂ) * B * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) ∈
      lieAlgebra G :=
  LieSubalgebra.subset_lieSpan fun t =>
    ⟨((g * γ t * g⁻¹ : G) : GL n ℂ), (g * γ t * g⁻¹ : G).2, oneParameter_conj g B γ hγ t⟩

/-- A differential `r` of a representation `R` of `G` is compatible with conjugation: for `g` in
`G` and `B` in the Lie algebra with one-parameter group in `G`, the conjugate `C = g B g⁻¹`
satisfies `r C = R g ∘ r B ∘ R g⁻¹`. -/
theorem IsDifferential.apply_conj {R : Representation ℂ G V}
    {r : lieAlgebra G → Module.End ℂ V} (h : IsDifferential G R r) (g : G) (B C : lieAlgebra G)
    (hC : (C : Matrix n n ℂ) =
      ((g : GL n ℂ) : Matrix n n ℂ) * (B : Matrix n n ℂ) * (((g : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ))
    (γ : ℝ → G)
    (hγ : ∀ t : ℝ, ((γ t : GL n ℂ) : Matrix n n ℂ) = NormedSpace.exp (t • (B : Matrix n n ℂ))) :
    r C = R g * r B * R g⁻¹ := by
  have hγ' : ∀ t : ℝ, (((g * γ t * g⁻¹ : G) : GL n ℂ) : Matrix n n ℂ) =
      NormedSpace.exp (t • (C : Matrix n n ℂ)) := by
    intro t
    rw [hC]
    exact oneParameter_conj g (B : Matrix n n ℂ) γ hγ t
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  have h1 := h C (fun t => g * γ t * g⁻¹) hγ' v φ
  have h2 := h B γ hγ (R g⁻¹ v) (φ ∘ₗ R g)
  have h3 : (fun t : ℝ => (φ ∘ₗ R g) (R (γ t) (R g⁻¹ v))) =
      fun t : ℝ => φ (R (g * γ t * g⁻¹) v) := by
    funext t
    rw [map_mul, map_mul]
    rfl
  rw [h3] at h2
  exact h1.unique h2

section Closed

variable (hG : IsClosed[zariskiTopology n ℂ] (G : Set (GL n ℂ)))

include hG

/-- A representation of a Zariski closed subgroup of `GL n ℂ` has at most one differential:
every matrix of its Lie algebra has its one-parameter group in the subgroup. -/
theorem IsDifferential.eq_of_isClosed_zariski {R : Representation ℂ G V}
    {r r' : lieAlgebra G → Module.End ℂ V} (h : IsDifferential G R r)
    (h' : IsDifferential G R r') : r = r' := by
  funext A
  obtain ⟨γ, hγ⟩ := exists_oneParameter_of_isClosed_zariski hG A
  exact h.apply_eq_of_oneParameter h' A γ hγ

/-- The differential of a rational representation of a Zariski closed subgroup of `GL n ℂ` on a
space of finite dimension is additive. -/
theorem IsDifferential.map_add_of_isClosed_zariski [Module.Finite ℂ V]
    {R : Representation ℂ G V} {r : lieAlgebra G → Module.End ℂ V} (hR : IsRational G R)
    (h : IsDifferential G R r) (A B : lieAlgebra G) : r (A + B) = r A + r B := by
  obtain ⟨ρ, hρ⟩ := hR.exists_linearMap_isDifferential
  rw [h.eq_of_isClosed_zariski hG hρ]
  simp

/-- The differential of a rational representation of a Zariski closed subgroup of `GL n ℂ` on a
space of finite dimension commutes with multiplication by complex numbers. -/
theorem IsDifferential.map_smul_of_isClosed_zariski [Module.Finite ℂ V]
    {R : Representation ℂ G V} {r : lieAlgebra G → Module.End ℂ V} (hR : IsRational G R)
    (h : IsDifferential G R r) (c : ℂ) (A : lieAlgebra G) : r (c • A) = c • r A := by
  obtain ⟨ρ, hρ⟩ := hR.exists_linearMap_isDifferential
  rw [h.eq_of_isClosed_zariski hG hρ]
  simp

/-- The differential of a rational representation of a Zariski closed subgroup of `GL n ℂ` on a
space of finite dimension sends the commutator of two matrices to the commutator of their images:
both sides are the derivative at `s = 0` of `r (exp (s A) B exp (-s A))`, which equals
`R (exp (s A)) ∘ r B ∘ R (exp (-s A))`. -/
theorem IsDifferential.map_lie_of_isClosed_zariski [Module.Finite ℂ V]
    {R : Representation ℂ G V} {r : lieAlgebra G → Module.End ℂ V} (hR : IsRational G R)
    (h : IsDifferential G R r) (A B : lieAlgebra G) : r ⁅A, B⁆ = r A * r B - r B * r A := by
  classical
  let b := Module.Free.chooseBasis ℂ V
  obtain ⟨γA, hγA⟩ := exists_oneParameter_of_isClosed_zariski hG A
  obtain ⟨γB, hγB⟩ := exists_oneParameter_of_isClosed_zariski hG B
  obtain ⟨γAB, hγAB⟩ := exists_oneParameter_of_isClosed_zariski hG ⁅A, B⁆
  refine LinearMap.ext fun v => ?_
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  rw [map_sub, sub_eq_zero]
  obtain ⟨L, hL⟩ := hR.exists_linear_hasDerivAt v φ
  have hinv : ∀ s : ℝ, (γA s)⁻¹ = γA (-s) := fun s =>
    (oneParameter_inv (A : Matrix n n ℂ) γA hγA s).1
  -- the curve of conjugates of `B`
  let c : ℝ → Matrix n n ℂ := fun s => ((γA s : GL n ℂ) : Matrix n n ℂ) * (B : Matrix n n ℂ) *
    (((γA s : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ)
  have hcexp : ∀ s : ℝ, c s = NormedSpace.exp (s • (A : Matrix n n ℂ)) * (B : Matrix n n ℂ) *
      NormedSpace.exp (s • (-(A : Matrix n n ℂ))) := fun s => by
    change ((γA s : GL n ℂ) : Matrix n n ℂ) * (B : Matrix n n ℂ) *
      (((γA s : GL n ℂ)⁻¹ : GL n ℂ) : Matrix n n ℂ) = _
    rw [(oneParameter_inv (A : Matrix n n ℂ) γA hγA s).2, hγA s]
  have hc : HasDerivAt c ((A : Matrix n n ℂ) * (B : Matrix n n ℂ) -
      (B : Matrix n n ℂ) * (A : Matrix n n ℂ)) 0 :=
    (hasDerivAt_exp_mul_mul_exp_neg (A : Matrix n n ℂ) (B : Matrix n n ℂ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s => hcexp s)
  have hcmem : ∀ s : ℝ, c s ∈ lieAlgebra G := fun s =>
    conj_mem_lieAlgebra (γA s) (B : Matrix n n ℂ) γB hγB
  -- the linear form on the conjugates, computed with the representation
  have hkey : ∀ s : ℝ, L (c s) = φ (R (γA s) (r B (R (γA (-s)) v))) := by
    intro s
    have hconj := h.apply_conj (γA s) B ⟨c s, hcmem s⟩ rfl γB hγB
    have h1 := hL (c s) (fun t => γA s * γB t * (γA s)⁻¹)
      (oneParameter_conj (γA s) (B : Matrix n n ℂ) γB hγB)
    have h2 := h ⟨c s, hcmem s⟩ (fun t => γA s * γB t * (γA s)⁻¹)
      (oneParameter_conj (γA s) (B : Matrix n n ℂ) γB hγB) v φ
    rw [h1.unique h2, hconj, hinv s]
    rfl
  have hLc : HasDerivAt (fun s : ℝ => L (c s)) (L ((A : Matrix n n ℂ) * (B : Matrix n n ℂ) -
      (B : Matrix n n ℂ) * (A : Matrix n n ℂ))) 0 :=
    ((L.restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt (0 : ℝ) hc
  have hLAB : L ((A : Matrix n n ℂ) * (B : Matrix n n ℂ) -
      (B : Matrix n n ℂ) * (A : Matrix n n ℂ)) = φ (r ⁅A, B⁆ v) :=
    (hL _ γAB hγAB).unique (h ⁅A, B⁆ γAB hγAB v φ)
  -- the same curve, expanded in a basis
  have hfun : (fun s : ℝ => L (c s)) = fun s : ℝ =>
      ∑ j, b.coord j (R (γA (-s)) v) * φ (R (γA s) (r B (b j))) := by
    funext s
    rw [hkey s]
    exact dual_apply_eq_sum_coord_mul b (φ ∘ₗ R (γA s) ∘ₗ r B) (R (γA (-s)) v)
  have hneg : ∀ j, HasDerivAt (fun s : ℝ => b.coord j (R (γA (-s)) v))
      (-(b.coord j (r A v))) 0 := by
    intro j
    have h1 := h A γA hγA v (b.coord j)
    have h2 := HasDerivAt.comp_const_sub (0 : ℝ) (0 : ℝ) (by rwa [sub_self])
    simpa using h2
  have hder : HasDerivAt (fun s : ℝ => ∑ j, b.coord j (R (γA (-s)) v) *
      φ (R (γA s) (r B (b j))))
      (∑ j, (-(b.coord j (r A v)) * φ (R (γA 0) (r B (b j))) +
        b.coord j (R (γA (-0)) v) * φ (r A (r B (b j))))) 0 :=
    HasDerivAt.fun_sum fun j _ => (hneg j).mul (h A γA hγA (r B (b j)) φ)
  rw [← hfun] at hder
  have hsum := hLc.unique hder
  rw [hLAB] at hsum
  rw [hsum, neg_zero, oneParameter_zero (A : Matrix n n ℂ) γA hγA, map_one,
    Finset.sum_add_distrib]
  have e1 : ∑ j, -(b.coord j (r A v)) * φ ((1 : Module.End ℂ V) (r B (b j))) =
      -φ (r B (r A v)) := by
    have e := dual_apply_eq_sum_coord_mul b (φ ∘ₗ r B) (r A v)
    change φ (r B (r A v)) = ∑ j, b.coord j (r A v) * φ (r B (b j)) at e
    rw [e, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Module.End.one_apply]
      ring
  have e2 : ∑ j, b.coord j ((1 : Module.End ℂ V) v) * φ (r A (r B (b j))) =
      φ (r A (r B v)) := by
    have e := dual_apply_eq_sum_coord_mul b (φ ∘ₗ r A ∘ₗ r B) v
    change φ (r A (r B v)) = ∑ j, b.coord j v * φ (r A (r B (b j))) at e
    rw [e]
    rfl
  rw [e1, e2]
  change -φ (r B (r A v)) + φ (r A (r B v)) = φ (r A (r B v) - r B (r A v))
  rw [map_sub]
  ring

/-- A rational representation of a Zariski closed subgroup of `GL n ℂ` on a space of finite
dimension has a differential that is a homomorphism of complex Lie algebras from the Lie algebra
of the subgroup to the endomorphisms of the space with the commutator bracket. -/
theorem IsRational.exists_lieHom_isDifferential [Module.Finite ℂ V]
    {R : Representation ℂ G V} (hR : IsRational G R) :
    ∃ ρ : lieAlgebra G →ₗ⁅ℂ⁆ Module.End ℂ V, IsDifferential G R ρ := by
  obtain ⟨ρ, hρ⟩ := hR.exists_linearMap_isDifferential
  refine ⟨{ toLinearMap := ρ ∘ₗ (lieAlgebra G).subtype
            map_lie' := fun {A B} => ?_ }, hρ⟩
  exact IsDifferential.map_lie_of_isClosed_zariski hG hR hρ A B

end Closed

end LinearAlgebraicGroup
