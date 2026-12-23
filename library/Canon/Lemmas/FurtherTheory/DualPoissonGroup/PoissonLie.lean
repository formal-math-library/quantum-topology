/-
The standard Poisson structures on the dual group as the Poisson-Lie structures with a linear part.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.Differential
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Poisson–Lie structures on the dual group and the r-matrix formula

A Poisson–Lie structure on the dual group `G*` is determined by its linear part at the identity: the
difference of two structures with one linear part is multiplicative and has no derivative at the
identity, so that along a one-parameter subgroup it solves a linear differential equation with
initial value zero, and such subgroups generate `G*`.  Hence the standard Poisson–Lie structure of
an invariant element `r + r₂₁` has the values of the r-matrix formula, and conversely.

* `FurtherTheory.DualPoissonFiniteType.IsMultiplicative`: multiplicative families of forms.
* `FurtherTheory.DualPoissonFiniteType.IsMultiplicative.eq_zero`: the uniqueness.
* `FurtherTheory.DualPoissonFiniteType.isStandardDualPoisson_iff`: the comparison.
-/

noncomputable section

open TensorProduct CartanMatrix CartanMatrix.DualPoissonUnique QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.DualPoissonFiniteType

variable {I : Type*} [DecidableEq I]

section Multiplicative

variable {A : Matrix I I ℤ} {e : dualGroup A} {γ : ℂ → dualGroup A}
  {ξ : Fin 2 → Matrix.ToLieAlgebra ℂ A} {s s' : Fin 2}

/-- The derivative of a regular function along a one-parameter subgroup. -/
theorem IsTangent.hasDerivAt {D : dualGroupFunctions A →ₗ[ℂ] ℂ} (h : IsTangent e ξ D)
    (he : e.1 = 1) (hγ : IsOneParameter γ ξ) (f : dualGroupFunctions A) :
    HasDerivAt (fun t => (f : dualGroup A → ℂ) (γ t)) (D f) 0 := by
  have h0 : γ 0 = e := Subtype.ext (hγ.map_zero.trans he.symm)
  induction f using function_induction with
  | hc s φ x => rw [h.map_coefficient]; exact hγ.hasDerivAt s φ x
  | hr r => rw [h.map_algebraMap]; exact hasDerivAt_const 0 r
  | hadd f g hf hg => rw [map_add]; exact hf.add hg
  | hmul f g hf hg =>
    refine (hf.mul hg).congr_deriv ?_
    rw [h.map_mul, h0]
    ring

/-- The values of a linear form in a basis. -/
theorem apply_eq_sum {L ι : Type*} [AddCommGroup L] [Module ℂ L] [Fintype ι]
    (B : Module.Basis ι ℂ L) (b : L →ₗ[ℂ] ℂ) (x : L) : b x = ∑ i, B.coord i x * b (B i) := by
  conv_lhs => rw [← B.sum_repr x, map_sum]
  exact Finset.sum_congr rfl fun i _ => map_smul b _ _

/-- The derivative of a bilinear form of two curves. -/
theorem hasDerivAt_bilinear {L : Type*} [AddCommGroup L] [Module ℂ L] [Module.Finite ℂ L]
    (b : L →ₗ[ℂ] L →ₗ[ℂ] ℂ) {v w : ℂ → L} {v' w' : L} {t : ℂ}
    (hv : ∀ φ : Module.Dual ℂ L, HasDerivAt (fun t => φ (v t)) (φ v') t)
    (hw : ∀ φ : Module.Dual ℂ L, HasDerivAt (fun t => φ (w t)) (φ w') t) :
    HasDerivAt (fun t => b (v t) (w t)) (b v' (w t) + b (v t) w') t := by
  let B := Module.finBasis ℂ L
  have e : ∀ x y, b x y = ∑ i, B.coord i x * b (B i) y := fun x y => apply_eq_sum B (b.flip y) x
  rw [funext fun t => e (v t) (w t), e, e, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => (hv (B.coord i)).mul (hw (b (B i)))

/-- A family of bilinear forms on `𝔤`, one for a point of the dual group and two linear forms, that
is multiplicative as the brackets of coefficients of a Poisson–Lie structure are. -/
def IsMultiplicative (s s' : Fin 2)
    (β : dualGroup A → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A) →
      Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A) →
        Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ) : Prop :=
  ∀ p q u : dualGroup A, u.1 = p.1 * q.1 → ∀ φ ψ x y, β u φ ψ x y =
    β p φ ψ (dualGroupComponent A q s x) (dualGroupComponent A q s' y) +
      β q (φ ∘ₗ dualGroupComponent A p s) (ψ ∘ₗ dualGroupComponent A p s') x y

variable {β : dualGroup A → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A) →
  Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A) →
    Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ}

/-- It vanishes at the identity. -/
theorem IsMultiplicative.map_one (h : IsMultiplicative s s' β) (he : e.1 = 1)
    (φ ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) : β e φ ψ = 0 := by
  have hc : ∀ s, dualGroupComponent A e s = 1 := fun s => by
    rw [dualGroupComponent, he]
    split <;> rfl
  refine LinearMap.ext fun x => LinearMap.ext fun y => ?_
  have h1 := h e e e (by rw [he, one_mul]) φ ψ x y
  rw [hc, hc] at h1
  exact left_eq_add.1 h1

/-- It vanishes along a one-parameter subgroup when its derivative at the identity does. -/
theorem IsMultiplicative.eq_zero_of_oneParameter [Module.Finite ℂ (Matrix.ToLieAlgebra ℂ A)]
    (h : IsMultiplicative s s' β) (hγ : IsOneParameter γ ξ)
    (hd : ∀ φ ψ x y, HasDerivAt (fun t => β (γ t) φ ψ x y) 0 0)
    (φ ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) : β (γ 1) φ ψ = 0 := by
  have hderiv : ∀ t x y, HasDerivAt (fun t => β (γ t) φ ψ x y)
      (β (γ t) φ ψ ⁅ξ s, x⁆ y + β (γ t) φ ψ x ⁅ξ s', y⁆) t := fun t x y => by
    have hz : ∀ s, dualGroupComponent A (γ 0) s = 1 := fun s => by
      rw [dualGroupComponent, hγ.map_zero]
      split <;> rfl
    have h1 := (hasDerivAt_bilinear (β (γ t) φ ψ) (fun φ => hγ.hasDerivAt s φ x)
      fun φ => hγ.hasDerivAt s' φ y).add (hd (φ ∘ₗ dualGroupComponent A (γ t) s)
        (ψ ∘ₗ dualGroupComponent A (γ t) s') x y)
    rw [add_zero, hz, hz, ← sub_self t] at h1
    have h2 := h1.congr_of_eventuallyEq (f₁ := fun u => β (γ (t + u)) φ ψ x y)
      (.of_forall fun u => h _ _ _ (hγ.map_add t u) φ ψ x y)
    simpa using h2.comp_sub_const t t
  let B := Module.finBasis ℂ (Matrix.ToLieAlgebra ℂ A)
  let J := Fin (Module.finrank ℂ (Matrix.ToLieAlgebra ℂ A))
  let M : (J × J → ℂ) →ₗ[ℂ] J × J → ℂ := LinearMap.pi fun i =>
    ∑ k, (B.coord k ⁅ξ s, B i.1⁆ • LinearMap.proj (k, i.2) +
      B.coord k ⁅ξ s', B i.2⁆ • LinearMap.proj (i.1, k))
  let N := (M.restrictScalars ℝ).toContinuousLinearMap
  have hN : ∀ f : J × J → ℂ, N f = M f := fun _ => rfl
  have key := ODE_solution_unique_univ (v := fun _ => N) (s := fun _ => Set.univ) (K := ‖N‖₊)
    (f := fun t : ℝ => fun i : J × J => β (γ t) φ ψ (B i.1) (B i.2)) (g := 0) (t₀ := 0)
    (fun _ => N.lipschitz.lipschitzOnWith) (fun t => ⟨hasDerivAt_pi.2 fun i => ?_, trivial⟩)
    (fun t => ⟨by rw [Pi.zero_apply, map_zero]; exact hasDerivAt_const t 0, trivial⟩) ?_
  · refine B.ext fun i => B.ext fun j => ?_
    simpa using congrFun (congrFun key 1) (i, j)
  · refine (hderiv t (B i.1) (B i.2)).comp_ofReal.congr_deriv ?_
    rw [hN, ← LinearMap.flip_apply, apply_eq_sum B ((β (γ t) φ ψ).flip (B i.2)),
      apply_eq_sum B (β (γ t) φ ψ (B i.1)), ← Finset.sum_add_distrib]
    simp [M]
  · ext i
    simp [h.map_one hγ.map_zero]

end Multiplicative

variable [Fintype I] {C : CartanDatum I}

/-- **Uniqueness.**  A multiplicative family of regular functions without derivatives at the
identity is zero. -/
theorem IsMultiplicative.eq_zero [Module.Finite ℂ (Matrix.ToLieAlgebra ℂ C.cartan)]
    (hC : C.IsFiniteType) {s s' : Fin 2}
    {β : dualGroup C.cartan → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) →
      Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) → Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ]
        Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] ℂ}
    (h : IsMultiplicative s s' β) {e : dualGroup C.cartan} (he : e.1 = 1)
    (hβ : ∀ φ ψ x y, ∃ F : dualGroupFunctions C.cartan,
      (∀ p, (F : dualGroup C.cartan → ℂ) p = β p φ ψ x y) ∧
        ∀ a ∈ dualLieAlgebra C.cartan, ∀ D, IsTangent e ![a.1, a.2] D → D F = 0)
    (p : dualGroup C.cartan) (φ ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :
    β p φ ψ = 0 := by
  have hone : ∀ {γ : ℂ → dualGroup C.cartan} {a}, a ∈ dualLieAlgebra C.cartan →
      IsOneParameter γ ![a.1, a.2] → ∀ φ ψ, β (γ 1) φ ψ = 0 := fun {γ a} ha hγ =>
    h.eq_zero_of_oneParameter hγ fun φ ψ x y => by
      obtain ⟨F, hF, hD⟩ := hβ φ ψ x y
      obtain ⟨D, hD'⟩ := exists_isTangent_of_curve γ (Subtype.ext (hγ.map_zero.trans he.symm))
        hγ.hasDerivAt
      simpa only [hF, hD a ha D hD'] using hD'.hasDerivAt he hγ F
  obtain ⟨_, c, u, t, v, t', ⟨x, hx, -, rfl⟩, ht, ⟨y, hy, -, rfl⟩, ht', rfl⟩ := p
  obtain ⟨γ, hγ, hγ1⟩ := exists_unipotent_subgroup hC hx hy
  obtain ⟨a, ha⟩ : ∃ a : I → ℂ, (C.cartan.transpose.map (Int.cast : ℤ → ℂ)).mulVec a =
      fun i => Complex.log (c i) := by
    refine Matrix.mulVec_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 ?_) _
    rw [show (C.cartan.transpose.map (Int.cast : ℤ → ℂ)).det = ((C.cartan.transpose.det : ℤ) : ℂ)
      from (RingHom.map_det (Int.castRingHom ℂ) C.cartan.transpose).symm]
    exact (Int.cast_ne_zero.2
      (Matrix.nondegenerate_iff_det_ne_zero.1 hC.nondegenerate_transpose)).isUnit
  obtain ⟨τ, hτ, hτ1⟩ := exists_torus_subgroup (C := C) (fun i => (lie_sum_serreH a i).1)
    fun i => (lie_sum_serreH a i).2
  have hη : ∑ j, a j • serreH C.cartan j ∈ cartanSpan C.cartan :=
    sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have h1 := hone (a := (x, y)) ⟨x, hx, y, hy, 0, zero_mem _, by simp⟩ hγ
  generalize ∑ j, a j • serreH C.cartan j = η at hτ hη
  have h2 := hone (a := (η, -η))
    ⟨0, zero_mem _, 0, zero_mem _, η, hη, by rw [zero_add, zero_sub]⟩ hτ
  refine LinearMap.ext fun z => LinearMap.ext fun w => ?_
  rw [h (γ 1) (τ 1) _ (by
    rw [hγ1, hτ1 c t t' (fun i => by rw [ha, Complex.exp_log (c i).ne_zero]) ht ht']; rfl), h1, h2]
  simp

omit [Fintype I] in
/-- The Lie algebra is finite-dimensional when an element of its square inverts a form. -/
theorem finite_of_contract {c : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    {B : Matrix.ToLieAlgebra ℂ C.cartan → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hc : ∀ z, contract (B z) c = z) : Module.Finite ℂ (Matrix.ToLieAlgebra ℂ C.cartan) := by
  obtain ⟨M, N, -, hN, h⟩ :=
    TensorProduct.exists_finite_submodule_of_setFinite {c} (Set.finite_singleton c)
  obtain ⟨t, rfl⟩ := h rfl
  refine Module.finite_def.2 ((top_unique fun z _ => ?_ : N = ⊤) ▸ Module.Finite.iff_fg.1 hN)
  rw [← hc z]
  generalize B z = ξ
  clear hc h
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simpa [contract, mapIncl] using N.smul_mem _ b.2
  | add a b ha hb => rw [map_add, map_add]; exact add_mem ha hb

omit [Fintype I] in
/-- The r-matrix formula is multiplicative. -/
theorem standardBracketValue_mul {A : Matrix I I ℤ}
    (r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A) (s s' : Fin 2)
    (φ ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) (x y : Matrix.ToLieAlgebra ℂ A)
    (p q w : dualGroup A) (hw : w.1 = p.1 * q.1) :
    standardBracketValue A r s φ x s' ψ y w =
      standardBracketValue A r s φ (dualGroupComponent A q s x) s' ψ
          (dualGroupComponent A q s' y) p +
        standardBracketValue A r s (φ ∘ₗ dualGroupComponent A p s) x s'
          (ψ ∘ₗ dualGroupComponent A p s') y q := by
  have hc : ∀ t, dualGroupComponent A w t =
      dualGroupComponent A p t * dualGroupComponent A q t := fun t => by
    fin_cases t <;> simp [dualGroupComponent, hw]
  simp only [standardBracketValue, hc]
  generalize (if s = 0 ∧ s' = 1 then -TensorProduct.comm ℂ _ _ r else r) = z
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [invariantFieldPairing]
  | add u v hu hv => simp only [map_add, hu, hv]; abel

omit [Fintype I] in
/-- The difference of a Poisson bracket of coefficients and the r-matrix formula, at one point, is a
bilinear form. -/
theorem exists_difference_form {A : Matrix I I ℤ} (P : PoissonAlgebra ℂ (dualGroupFunctions A))
    (r : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A) (s s' : Fin 2) (p : dualGroup A)
    (φ ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) :
    ∃ b : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ, ∀ x y, b x y =
      (P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩ ⟨_, dualGroupCoefficient_mem A s' ψ y⟩ :
        dualGroup A → ℂ) p - standardBracketValue A r s φ x s' ψ y p := by
  let κ : Fin 2 → Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A) →
      Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] dualGroupFunctions A := fun s φ =>
    { toFun := fun x => ⟨_, dualGroupCoefficient_mem A s φ x⟩
      map_add' := fun x y => Subtype.ext (funext fun p => by simp [dualGroupCoefficient])
      map_smul' := fun c x => Subtype.ext (funext fun p => by simp [dualGroupCoefficient]) }
  obtain ⟨b, hb⟩ : ∃ b : Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A →ₗ[ℂ] ℂ, ∀ x y,
      b x y = standardBracketValue A r s φ x s' ψ y p := by
    simp only [standardBracketValue]
    generalize (if s = 0 ∧ s' = 1 then -TensorProduct.comm ℂ _ _ r else r) = t
    induction t using TensorProduct.induction_on with
    | zero => exact ⟨0, by simp⟩
    | tmul a b =>
      exact ⟨(LinearMap.mul ℂ ℂ).compl₁₂
          (φ ∘ₗ LieAlgebra.ad ℂ _ a ∘ₗ dualGroupComponent A p s)
          (ψ ∘ₗ LieAlgebra.ad ℂ _ b ∘ₗ dualGroupComponent A p s') -
        (LinearMap.mul ℂ ℂ).compl₁₂ (φ ∘ₗ dualGroupComponent A p s ∘ₗ LieAlgebra.ad ℂ _ a)
          (ψ ∘ₗ dualGroupComponent A p s' ∘ₗ LieAlgebra.ad ℂ _ b),
        fun x y => by simp [invariantFieldPairing]⟩
    | add t t' ht ht' =>
      obtain ⟨b, hb⟩ := ht
      obtain ⟨b', hb'⟩ := ht'
      exact ⟨b + b', fun x y => by rw [map_add, ← hb, ← hb']; rfl⟩
  exact ⟨(P.bracket.compl₁₂ (κ s φ) (κ s' ψ)).compr₂
    (LinearMap.proj p ∘ₗ (dualGroupFunctions A).val.toLinearMap) - b, fun x y => by
      rw [← hb]; rfl⟩

/-- **The standard Poisson–Lie structures have the values of the r-matrix formula**, and conversely:
`r` is half of the invariant element. -/
theorem isStandardDualPoisson_iff (hC : C.IsFiniteType)
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    (P : PoissonAlgebra ℂ (dualGroupFunctions C.cartan)) :
    IsStandardDualPoisson C hC (r + TensorProduct.comm ℂ _ _ r) P ↔ ∀ s φ x s' ψ y,
      (P.bracket ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩
        ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩ : dualGroup C.cartan → ℂ) =
          standardBracketValue C.cartan r s φ x s' ψ y := by
  obtain ⟨B, hs, hi, hB, hc⟩ := exists_inverse_form hr
  have := finite_of_contract hc
  let e : dualGroup C.cartan := ⟨1, one_mem_dualGroup C.cartan⟩
  obtain ⟨δ, h1, h2, -, h3⟩ := exists_differential_value hC hr hs hi hB hc (e := e) rfl
  have hext : ∀ {z z'}, (∀ d, B d z = B d z') → z = z' := fun {z z'} h => by
    rw [← hc z, ← hc z', show B z = B z' from LinearMap.ext fun d => by rw [hs, h, hs]]
  have hpair : ∀ ξ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan), ∀ a : _ × _, a.1 - a.2 =
      TensorProduct.lid ℂ _ (ξ.rTensor _ (r + TensorProduct.comm ℂ _ _ r)) → ξ = B (a.1 - a.2) :=
    fun ξ a h => by
      obtain ⟨d, rfl⟩ := hB ξ
      rw [h]
      exact congrArg B (hc d).symm
  have hδ : IsDifferentialAtOne C.cartan (r + TensorProduct.comm ℂ _ _ r) δ := by
    refine ⟨h1, fun ξ a ha hξ φ x => ?_⟩
    obtain ⟨p, hp, m, hm, η, hη, rfl⟩ := ha
    rw [hpair ξ _ hξ, show p + η - (m - η) = p - m + (2 : ℂ) • η by module]
    exact ⟨h2 0 φ x p hp η hη m hm, h2 1 φ x p hp η hη m hm⟩
  have hK := hr.1
  rw [comm_comm, add_comm] at hK
  refine ⟨fun ⟨_, hm, δ', hδ', hP⟩ s φ x s' ψ y => ?_, fun h => ⟨hK,
    fun p q u hu s φ x s' ψ y => ?_, δ, hδ,
    map_bracket_of_coefficients h1 fun s φ x s' ψ y => ?_⟩⟩
  · have htan : ∀ {δ}, IsDifferentialAtOne C.cartan (r + TensorProduct.comm ℂ _ _ r) δ →
        ∀ a ∈ dualLieAlgebra C.cartan, IsTangent e ![a.1, a.2] (B (a.1 - a.2) ∘ₗ δ) :=
      fun {δ} hδ a ha => ⟨fun f g => by
        rw [LinearMap.comp_apply, hδ.1, map_add, map_smul, map_smul]; rfl, fun s φ x => by
        have h := hδ.2 (B (a.1 - a.2)) a ha (hc _).symm φ x
        fin_cases s
        · exact h.1
        · exact h.2⟩
    have heq : δ' = δ := LinearMap.ext fun f => hext fun d => by
      obtain ⟨p, hp, η, hη, m, hm, rfl⟩ := exists_decomposition d
      have ha : (p + (2 : ℂ)⁻¹ • η, -m - (2 : ℂ)⁻¹ • η) ∈ dualLieAlgebra C.cartan :=
        ⟨p, hp, -m, neg_mem hm, _, Submodule.smul_mem _ _ hη, rfl⟩
      have h := LinearMap.congr_fun ((htan hδ' _ ha).unique (htan hδ _ ha)) f
      rwa [show p + (2 : ℂ)⁻¹ • η - (-m - (2 : ℂ)⁻¹ • η) = p + η + m by module] at h
    subst heq
    choose β hβ using exists_difference_form P r s s'
    have hmul : IsMultiplicative s s' β := fun p q u hu φ ψ x y => by
      rw [hβ, hβ, hβ, hm p q u hu, standardBracketValue_mul r s s' φ ψ x y p q u hu]
      ring
    refine funext fun p => sub_eq_zero.1 ?_
    rw [← hβ, hmul.eq_zero hC (e := e) rfl (fun φ ψ x y => ?_) p φ ψ]
    · rfl
    · obtain ⟨F, hF, -, h⟩ := h3 s φ x s' ψ y
      refine ⟨P.bracket ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩
        ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩ - F, fun p => by rw [hβ, ← hF]; rfl,
        fun a ha D hD => ?_⟩
      rw [hD.unique (htan hδ a ha), map_sub, LinearMap.comp_apply, LinearMap.comp_apply, hP, h,
        sub_self]
  · rw [h, h, h]
    exact standardBracketValue_mul r s s' φ ψ x y p q u hu
  · obtain ⟨F, hF, h0, h'⟩ := h3 s φ x s' ψ y
    rw [show P.bracket _ _ = F from Subtype.ext ((h s φ x s' ψ y).trans hF.symm)]
    exact ⟨h0, h'⟩

end FurtherTheory.DualPoissonFiniteType

end
