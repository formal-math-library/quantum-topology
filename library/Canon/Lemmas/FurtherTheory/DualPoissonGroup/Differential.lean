/-
Derivatives at the identity of the dual Poisson group of an adjoint group.
-/
import Canon.Lemmas.FurtherTheory.DualPoissonGroup.OneParameter

/-!
# The Lie algebra of differentials of the standard Poisson structure

The pairs `(p + η, m - η)` with `p`, `η`, `m` in `𝔫₊`, `𝔥`, `𝔫₋` are tangent vectors at the identity
of the dual group `G*` of a Cartan datum of finite type: the regular functions have a derivative
along each of them.  The form `B` that `r + r₂₁` inverts pairs them with `𝔤`, so that a regular
function has a differential in `𝔤`, and the differential of a standard bracket is the bracket of the
differentials.

* `FurtherTheory.DualPoissonFiniteType.IsTangent`: the derivatives at a point.
* `FurtherTheory.DualPoissonFiniteType.exists_isTangent`: the tangent vectors at the identity.
* `FurtherTheory.DualPoissonFiniteType.exists_differential`: the differentials and their bracket.
-/

noncomputable section

open TensorProduct CartanMatrix CartanMatrix.DualPoissonUnique QuantumGroup
open FurtherTheory.DualPoissonClosure FurtherTheory.DualPoissonExp FurtherTheory.DualPoissonTorus

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherTheory.DualPoissonFiniteType

variable {I : Type*} [DecidableEq I]

/-- A functional on the regular functions is the derivative at the point `e` along the pair `ξ` of
elements of the Lie algebra. -/
structure IsTangent {A : Matrix I I ℤ} (e : dualGroup A) (ξ : Fin 2 → Matrix.ToLieAlgebra ℂ A)
    (D : dualGroupFunctions A →ₗ[ℂ] ℂ) : Prop where
  map_mul : ∀ f g, D (f * g) = (f : dualGroup A → ℂ) e * D g + (g : dualGroup A → ℂ) e * D f
  map_coefficient : ∀ s φ x, D ⟨_, dualGroupCoefficient_mem A s φ x⟩ = φ ⁅ξ s, x⁆

/-- Induction over the regular functions. -/
theorem function_induction {A : Matrix I I ℤ} {Q : dualGroupFunctions A → Prop}
    (hc : ∀ s φ x, Q ⟨_, dualGroupCoefficient_mem A s φ x⟩) (hr : ∀ r, Q (algebraMap ℂ _ r))
    (hadd : ∀ f h, Q f → Q h → Q (f + h)) (hmul : ∀ f h, Q f → Q h → Q (f * h))
    (f : dualGroupFunctions A) : Q f := by
  obtain ⟨f, hf⟩ := f
  induction hf using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨s, φ, x, rfl⟩ := hx; exact hc s φ x
  | algebraMap r => exact hr r
  | add a b _ _ ha hb => exact hadd _ _ ha hb
  | mul a b _ _ ha hb => exact hmul _ _ ha hb

section Tangent

variable {A : Matrix I I ℤ} {e : dualGroup A} {ξ ξ' : Fin 2 → Matrix.ToLieAlgebra ℂ A}
  {D D' : dualGroupFunctions A →ₗ[ℂ] ℂ}

/-- Derivatives vanish on constants. -/
theorem IsTangent.map_algebraMap (h : IsTangent e ξ D) (r : ℂ) :
    D (algebraMap ℂ _ r) = 0 := by
  have h1 := h.map_mul 1 1
  simp only [mul_one, OneMemClass.coe_one, Pi.one_apply, one_mul] at h1
  rw [Algebra.algebraMap_eq_smul_one, map_smul, add_eq_right.1 h1.symm, smul_zero]

/-- The derivative along a pair is unique. -/
theorem IsTangent.unique (h : IsTangent e ξ D) (h' : IsTangent e ξ D') : D = D' := by
  refine LinearMap.ext fun f => ?_
  induction f using function_induction with
  | hc s φ x => rw [h.map_coefficient, h'.map_coefficient]
  | hr r => rw [h.map_algebraMap, h'.map_algebraMap]
  | hadd f g hf hg => rw [map_add, map_add, hf, hg]
  | hmul f g hf hg => rw [h.map_mul, h'.map_mul, hf, hg]

/-- Derivatives add. -/
theorem IsTangent.add (h : IsTangent e ξ D) (h' : IsTangent e ξ' D') :
    IsTangent e (ξ + ξ') (D + D') :=
  ⟨fun f g => by rw [LinearMap.add_apply, h.map_mul, h'.map_mul]; simp; ring,
    fun s φ x => by
      rw [LinearMap.add_apply, h.map_coefficient, h'.map_coefficient, Pi.add_apply, add_lie,
        map_add]⟩

/-- A derivative may be multiplied by a number. -/
theorem IsTangent.smul (h : IsTangent e ξ D) (c : ℂ) : IsTangent e (c • ξ) (c • D) :=
  ⟨fun f g => by rw [LinearMap.smul_apply, h.map_mul]; simp; ring,
    fun s φ x => by
      rw [LinearMap.smul_apply, h.map_coefficient, Pi.smul_apply, smul_lie, map_smul]⟩

/-- The derivative along a curve. -/
theorem exists_isTangent_of_curve (γ : ℂ → dualGroup A) (h0 : γ 0 = e)
    (h : ∀ s (φ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A)) x,
      HasDerivAt (fun t => φ (dualGroupComponent A (γ t) s x)) (φ ⁅ξ s, x⁆) 0) :
    ∃ D, IsTangent e ξ D := by
  have key : ∀ f ∈ dualGroupFunctions A, ∃ d, HasDerivAt (fun t => f (γ t)) d 0 := by
    intro f hf
    induction hf using Algebra.adjoin_induction with
    | mem f hf => obtain ⟨s, φ, x, rfl⟩ := hf; exact ⟨_, h s φ x⟩
    | algebraMap r => exact ⟨0, hasDerivAt_const 0 r⟩
    | add a b _ _ ha hb => exact ⟨_, ha.choose_spec.add hb.choose_spec⟩
    | mul a b _ _ ha hb => exact ⟨_, ha.choose_spec.mul hb.choose_spec⟩
  choose D hD using fun f : dualGroupFunctions A => key f.1 f.2
  refine ⟨{ toFun := D
            map_add' := fun f g => (hD (f + g)).unique ((hD f).add (hD g))
            map_smul' := fun c f => (hD (c • f)).unique ((hD f).const_smul c) },
    fun f g => (hD (f * g)).unique (((hD f).mul (hD g)).congr_deriv ?_),
    fun s φ x => (hD _).unique (h s φ x)⟩
  simp only [h0, LinearMap.coe_mk, AddHom.coe_mk]
  ring

end Tangent

variable [Fintype I] {C : CartanDatum I}

/-- The pairs `(p + η, m - η)` are tangent to the dual group at the identity. -/
theorem exists_isTangent (hC : C.IsFiniteType) {e : dualGroup C.cartan} (he : e.1 = 1)
    {p η m : Matrix.ToLieAlgebra ℂ C.cartan} (hp : p ∈ posNilradical C.cartan)
    (hη : η ∈ cartanSpan C.cartan) (hm : m ∈ negNilradical C.cartan) :
    ∃ D, IsTangent e ![p + η, m - η] D := by
  have hcurve : ∀ {γ ξ}, IsOneParameter (A := C.cartan) γ ξ → ∃ D, IsTangent e ξ D := fun h =>
    exists_isTangent_of_curve _ (Subtype.ext (h.map_zero.trans he.symm)) h.hasDerivAt
  obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 hη
  obtain ⟨γ, hγ, -⟩ := exists_unipotent_subgroup hC hp hm
  obtain ⟨τ, hτ, -⟩ := exists_torus_subgroup (fun i => (lie_sum_serreH a i).1)
    fun i => (lie_sum_serreH a i).2
  obtain ⟨D, hD⟩ := hcurve hγ
  obtain ⟨D', hD'⟩ := hcurve hτ
  exact ⟨_, by simpa [sub_eq_add_neg] using hD.add hD'⟩

omit [Fintype I] in
/-- The derivative of the standard formula at the identity. -/
theorem IsTangent.exists_standard_value {A : Matrix I I ℤ} {e : dualGroup A} (he : e.1 = 1)
    {ξ : Fin 2 → Matrix.ToLieAlgebra ℂ A} {D : dualGroupFunctions A →ₗ[ℂ] ℂ}
    (h : IsTangent e ξ D) (s s' : Fin 2) (φ ψ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ A))
    (x y : Matrix.ToLieAlgebra ℂ A)
    (t : Matrix.ToLieAlgebra ℂ A ⊗[ℂ] Matrix.ToLieAlgebra ℂ A) :
    ∃ F : dualGroupFunctions A, ((F : dualGroup A → ℂ) = fun q =>
        TensorProduct.lift (invariantFieldPairing A (dualGroupComponent A q s)
          (dualGroupComponent A q s') φ ψ x y) t) ∧ (F : dualGroup A → ℂ) e = 0 ∧
      D F = TensorProduct.lift
          (invariantFieldPairing A (1 + LieAlgebra.ad ℂ _ (ξ s)) 1 φ ψ x y) t +
        TensorProduct.lift
          (invariantFieldPairing A 1 (1 + LieAlgebra.ad ℂ _ (ξ s')) φ ψ x y) t := by
  have hc : ∀ s, dualGroupComponent A e s = 1 := fun s => by
    rw [dualGroupComponent, he]
    split <;> rfl
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨0, funext fun q => by simp, by simp, by simp⟩
  | tmul a b =>
    refine ⟨⟨_, dualGroupCoefficient_mem A s (φ ∘ₗ LieAlgebra.ad ℂ _ a) x⟩ *
        ⟨_, dualGroupCoefficient_mem A s' (ψ ∘ₗ LieAlgebra.ad ℂ _ b) y⟩ -
      ⟨_, dualGroupCoefficient_mem A s φ ⁅a, x⁆⟩ * ⟨_, dualGroupCoefficient_mem A s' ψ ⁅b, y⁆⟩,
      funext fun q => ?_, ?_, ?_⟩
    · simp [invariantFieldPairing, dualGroupCoefficient]
    · simp [dualGroupCoefficient, hc]
    · simp only [map_sub, h.map_mul, h.map_coefficient, dualGroupCoefficient, hc]
      simp [invariantFieldPairing]
      ring
  | add t t' ht ht' =>
    obtain ⟨F, h1, h2, h3⟩ := ht
    obtain ⟨F', h1', h2', h3'⟩ := ht'
    refine ⟨F + F', funext fun q => ?_, ?_, ?_⟩
    · simp [h1, h1']
    · simp [h2, h2']
    · rw [map_add, h3, h3', map_add, map_add]
      ring

omit [Fintype I] in
/-- A linear map with the product rule at `e` takes the Poisson bracket to the Lie bracket when it
does so on the coefficients and the brackets of these vanish at `e`. -/
theorem map_bracket_of_coefficients {A : Matrix I I ℤ} {e : dualGroup A}
    {P : PoissonAlgebra ℂ (dualGroupFunctions A)}
    {δ : dualGroupFunctions A →ₗ[ℂ] Matrix.ToLieAlgebra ℂ A}
    (hm : ∀ f g, δ (f * g) =
      (f : dualGroup A → ℂ) e • δ g + (g : dualGroup A → ℂ) e • δ f)
    (h : ∀ s φ x s' ψ y, (P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩
          ⟨_, dualGroupCoefficient_mem A s' ψ y⟩ : dualGroup A → ℂ) e = 0 ∧
        δ (P.bracket ⟨_, dualGroupCoefficient_mem A s φ x⟩
          ⟨_, dualGroupCoefficient_mem A s' ψ y⟩) =
          ⁅δ ⟨_, dualGroupCoefficient_mem A s φ x⟩, δ ⟨_, dualGroupCoefficient_mem A s' ψ y⟩⁆)
    (f g : dualGroupFunctions A) : δ (P.bracket f g) = ⁅δ f, δ g⁆ := by
  have hskew : ∀ a b, P.bracket a b = -P.bracket b a := fun a b => by
    have h := P.bracket_self (a + b)
    simp only [map_add, LinearMap.add_apply, P.bracket_self, zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_right h
  have hconst : ∀ a c, P.bracket a (algebraMap ℂ _ c) = 0 := fun a c => by
    have h := P.leibniz a 1 1
    simp only [mul_one, one_mul] at h
    rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.1 h, smul_zero]
  have hδconst : ∀ c, δ (algebraMap ℂ _ c) = 0 := fun c => by
    have h := hm 1 1
    simp only [mul_one, OneMemClass.coe_one, Pi.one_apply, one_smul] at h
    rw [Algebra.algebraMap_eq_smul_one, map_smul, left_eq_add.1 h, smul_zero]
  let Q : dualGroupFunctions A → dualGroupFunctions A → Prop := fun f g =>
    (P.bracket f g : dualGroup A → ℂ) e = 0 ∧ δ (P.bracket f g) = ⁅δ f, δ g⁆
  have hright : ∀ f, (∀ s φ x, Q f ⟨_, dualGroupCoefficient_mem A s φ x⟩) → ∀ g, Q f g :=
    fun f hf g => by
      induction g using function_induction with
      | hc s φ x => exact hf s φ x
      | hr c => exact ⟨by rw [hconst]; rfl, by rw [hconst, hδconst, map_zero, lie_zero]⟩
      | hadd g h hg hh =>
        exact ⟨by rw [map_add]; exact (congrArg₂ (· + ·) hg.1 hh.1).trans (add_zero 0),
          by rw [map_add, map_add, map_add, lie_add, hg.2, hh.2]⟩
      | hmul g h hg hh =>
        refine ⟨?_, ?_⟩
        · rw [P.leibniz]
          simp [hg.1, hh.1]
        · rw [P.leibniz, map_add, hm, hm, hm, hg.1, hh.1, hg.2, hh.2, lie_add, lie_smul, lie_smul]
          module
  refine (hright f (fun s φ x => ?_) g).2
  have h' := hright _ (h s φ x) f
  refine ⟨by rw [hskew]; exact neg_eq_zero.2 h'.1, by rw [hskew, map_neg, h'.2, lie_skew]⟩

/-- **The differentials of the regular functions.**  The form `B` that `r + r₂₁` inverts pairs the
tangent vector `(p + η, m - η)` with `z` as `B (p - m + 2 η) z`, so that the regular functions have
differentials in `𝔤`; these fill `𝔤`, and the standard value of the bracket of two coefficients is a
regular function that vanishes at the identity and has the bracket of their differentials as its
differential. -/
theorem exists_differential_value (hC : C.IsFiniteType)
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hs : ∀ x y, B x y = B y x) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hB : Function.Surjective B)
    (hc : ∀ z, contract (B z) (r + TensorProduct.comm ℂ _ _ r) = z)
    {e : dualGroup C.cartan} (he : e.1 = 1) :
    ∃ δ : dualGroupFunctions C.cartan →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan,
      (∀ f g, δ (f * g) =
        (f : dualGroup C.cartan → ℂ) e • δ g + (g : dualGroup C.cartan → ℂ) e • δ f) ∧
      (∀ s φ x, ∀ p ∈ posNilradical C.cartan, ∀ η ∈ cartanSpan C.cartan,
        ∀ m ∈ negNilradical C.cartan,
          B (p - m + (2 : ℂ) • η) (δ ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩) =
            φ ⁅(![p + η, m - η] : Fin 2 → _) s, x⁆) ∧
      Function.Surjective δ ∧
      ∀ s φ x s' ψ y, ∃ F : dualGroupFunctions C.cartan,
        (F : dualGroup C.cartan → ℂ) = standardBracketValue C.cartan r s φ x s' ψ y ∧
          (F : dualGroup C.cartan → ℂ) e = 0 ∧
          δ F = ⁅δ ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩,
            δ ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩⁆ := by
  have V := halfMap_values hC hr hi hc
  let T : Fin 2 → Module.End ℂ (Matrix.ToLieAlgebra ℂ C.cartan) :=
    ![1 - halfMap r B, -halfMap r B]
  have hT : ∀ {p η m}, p ∈ posNilradical C.cartan → η ∈ cartanSpan C.cartan →
      m ∈ negNilradical C.cartan →
      (fun s => T s (p - m + (2 : ℂ) • η)) = ![p + η, m - η] := fun {p η m} hp hη hm => by
    have h : halfMap r B (p - m + (2 : ℂ) • η) = -m + η := by
      rw [map_add, map_sub, map_smul, (V p).1 hp, (V m).2.2 hm, (V η).2.1 hη]
      module
    ext s
    fin_cases s
    · change p - m + (2 : ℂ) • η - halfMap r B _ = p + η
      rw [h]
      module
    · change -halfMap r B _ = m - η
      rw [h]
      abel
  have hdec : ∀ d, ∃ p ∈ posNilradical C.cartan, ∃ η ∈ cartanSpan C.cartan,
      ∃ m ∈ negNilradical C.cartan, d = p - m + (2 : ℂ) • η := fun d => by
    obtain ⟨p, hp, η, hη, m, hm, rfl⟩ := exists_decomposition d
    exact ⟨p, hp, (2 : ℂ)⁻¹ • η, Submodule.smul_mem _ _ hη, -m, neg_mem hm, by module⟩
  choose D hD using fun d => show ∃ D, IsTangent e (fun s => T s d) D by
    obtain ⟨p, hp, η, hη, m, hm, rfl⟩ := hdec d
    rw [hT hp hη hm]
    exact exists_isTangent hC he hp hη hm
  let L : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] dualGroupFunctions C.cartan →ₗ[ℂ] ℂ :=
    { toFun := D
      map_add' := fun d d' => (hD (d + d')).unique <| by
        rw [show (fun s => T s (d + d')) = (fun s => T s d) + fun s => T s d' from
          funext fun s => map_add _ _ _]
        exact (hD d).add (hD d')
      map_smul' := fun c d => (hD (c • d)).unique <| by
        rw [show (fun s => T s (c • d)) = c • fun s => T s d from funext fun s => map_smul _ _ _]
        exact (hD d).smul c }
  have hinj : Function.Injective B := fun z z' h => by rw [← hc z, h, hc z']
  let E := LinearEquiv.ofBijective B ⟨hinj, hB⟩
  let δ : dualGroupFunctions C.cartan →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan :=
    E.symm.toLinearMap ∘ₗ L.flip
  have key : ∀ d f, B d (δ f) = D d f := fun d f => by
    rw [hs]
    change E (E.symm (L.flip f)) d = _
    rw [E.apply_symm_apply]
    rfl
  have hext : ∀ {z z'}, (∀ d, B d z = B d z') → z = z' := fun h => hinj <| LinearMap.ext fun d => by
    rw [hs, h, hs]
  refine ⟨δ, fun f g => hext fun d => ?_, fun s φ x p hp η hη m hm => ?_, ?_,
    fun s φ x s' ψ y => ?_⟩
  · rw [key, (hD d).map_mul, map_add, map_smul, map_smul, key, key, smul_eq_mul, smul_eq_mul]
  · rw [key, (hD _).map_coefficient, ← hT hp hη hm]
  · refine LinearMap.range_eq_top.1 (by_contra fun h => ?_)
    obtain ⟨φ, hφ, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
    obtain ⟨d, rfl⟩ := hB φ
    have hzero : ∀ s, T s d = 0 := fun s => hinj <| by
      have hlie : ∀ x : Matrix.ToLieAlgebra ℂ C.cartan, ⁅T s d, x⁆ = 0 := fun x =>
        (Module.forall_dual_apply_eq_zero_iff ℂ _).1 fun φ => by
          rw [← (hD d).map_coefficient s, ← key]
          exact hker ⟨_, rfl⟩
      have hW : ∀ x y, ⁅x, y⁆ ∈ LinearMap.ker (B (T s d)) := fun x y => by
        rw [LinearMap.mem_ker, ← hi, hlie, map_zero, LinearMap.zero_apply]
      have htwo : ∀ i, (C.cartan i i : ℂ) = 2 := fun i => by
        rw [C.cartan_diag]
        norm_num
      have htop := serre_eq_top C.cartan (LinearMap.ker (B (T s d)))
        (fun i => by
          have h := hW (serreE C.cartan i) (serreF C.cartan i)
          rwa [serre_lie_E_F, if_pos rfl] at h)
        (fun i => by
          have h := hW (serreH C.cartan i) (serreE C.cartan i)
          rw [serre_lie_H_E, ← Int.cast_smul_eq_zsmul ℂ, htwo] at h
          exact (Submodule.smul_mem_iff _ two_ne_zero).1 h)
        (fun i => by
          have h := hW (serreH C.cartan i) (serreF C.cartan i)
          rw [serre_lie_H_F, ← Int.cast_smul_eq_zsmul ℂ, htwo, neg_mem_iff] at h
          exact (Submodule.smul_mem_iff _ two_ne_zero).1 h)
        fun x _ y _ => hW x y
      rw [map_zero]
      exact LinearMap.ker_eq_top.1 htop
    refine hφ ?_
    have e : d = T 0 d - T 1 d := by
      change d = d - halfMap r B d - -halfMap r B d
      abel
    rw [e, hzero, hzero, sub_zero, map_zero]
  · have hF := fun d => (hD d).exists_standard_value he s s' φ ψ x y
      (if s = 0 ∧ s' = 1 then -TensorProduct.comm ℂ _ _ r else r)
    obtain ⟨F, h1, h2, -⟩ := hF 0
    refine ⟨F, h1, h2, hext fun d => ?_⟩
    obtain ⟨F', h1', -, h3⟩ := hF d
    obtain ⟨z, z', hz⟩ := linear_part hC hr hs hi hB hc s φ x s' ψ y
    have hz1 : δ ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩ = z := hext fun d => by
      obtain ⟨p, hp, η, hη, m, hm, rfl⟩ := hdec d
      rw [key, (hD _).map_coefficient, ← (hz p hp η hη m hm).1, ← hT hp hη hm]
    have hz2 : δ ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩ = z' := hext fun d => by
      obtain ⟨p, hp, η, hη, m, hm, rfl⟩ := hdec d
      rw [key, (hD _).map_coefficient, ← (hz p hp η hη m hm).2.1, ← hT hp hη hm]
    rw [key, show F = F' from Subtype.ext (h1.trans h1'.symm), h3, hz1, hz2]
    obtain ⟨p, hp, η, hη, m, hm, rfl⟩ := hdec d
    rw [← (hz p hp η hη m hm).2.2, ← hT hp hη hm]

/-- The differentials of the regular functions fill `𝔤`, and that of the standard bracket by `-r₂₁`
is the bracket of the differentials. -/
theorem exists_differential (hC : C.IsFiniteType)
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan (TensorProduct.comm ℂ _ _ r))
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hs : ∀ x y, B x y = B y x) (hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hB : Function.Surjective B)
    (hc : ∀ z, contract (B z) (r + TensorProduct.comm ℂ _ _ r) = z)
    {e : dualGroup C.cartan} (he : e.1 = 1) :
    ∃ δ : dualGroupFunctions C.cartan →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan,
      (∀ f g, δ (f * g) =
        (f : dualGroup C.cartan → ℂ) e • δ g + (g : dualGroup C.cartan → ℂ) e • δ f) ∧
      (∀ s φ x, ∀ p ∈ posNilradical C.cartan, ∀ η ∈ cartanSpan C.cartan,
        ∀ m ∈ negNilradical C.cartan,
          B (p - m + (2 : ℂ) • η) (δ ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩) =
            φ ⁅(![p + η, m - η] : Fin 2 → _) s, x⁆) ∧
      Function.Surjective δ ∧
      ∀ P : PoissonAlgebra ℂ (dualGroupFunctions C.cartan),
        (∀ s φ x s' ψ y, (P.bracket ⟨_, dualGroupCoefficient_mem C.cartan s φ x⟩
            ⟨_, dualGroupCoefficient_mem C.cartan s' ψ y⟩ : dualGroup C.cartan → ℂ) =
          standardBracketValue C.cartan r s φ x s' ψ y) →
        ∀ f g, δ (P.bracket f g) = ⁅δ f, δ g⁆ := by
  obtain ⟨δ, h1, h2, h3, h4⟩ := exists_differential_value hC hr hs hi hB hc he
  refine ⟨δ, h1, h2, h3, fun P hP => map_bracket_of_coefficients h1 fun s φ x s' ψ y => ?_⟩
  obtain ⟨F, hF, h0, h⟩ := h4 s φ x s' ψ y
  rw [show P.bracket _ _ = F from Subtype.ext ((hP s φ x s' ψ y).trans hF.symm)]
  exact ⟨h0, h⟩

end FurtherTheory.DualPoissonFiniteType

end
