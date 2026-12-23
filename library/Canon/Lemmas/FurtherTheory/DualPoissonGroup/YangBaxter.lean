/-
The standard classical r-matrices of a Cartan datum of finite type solve the classical
Yang–Baxter equation.
-/
import Canon.Lemmas.QuantumGroup.DualPoissonGroupUnique

/-!
# The classical Yang–Baxter equation for standard r-matrices

Let `r` be a standard r-matrix with invariant part `c = r + r₂₁`, and `B` the form inverse to `c`.
Contracting the Yang–Baxter element of `r` by three linear forms gives a sum of two terms
`B(x, [y, z])`, one with `x`, `y`, `z` in `𝔫₊ + 𝔥`, one with all of them in `𝔫₋ + 𝔥`, and both
vanish since `B` pairs opposite heights only.

* `CartanMatrix.IsStandardRMatrix.isClassicalYangBaxter`: a standard r-matrix of a datum of finite
  type solves the classical Yang–Baxter equation.
-/

noncomputable section

open TensorProduct

namespace CartanMatrix

namespace DualPoissonUnique

variable {I : Type*} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I}

omit [Fintype I] in
/-- The form inverse to an invariant nondegenerate tensor is symmetric and invariant. -/
theorem exists_inverse_form
    {c : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hc : LieAlgebra.IsInvariantPairing ℂ c) :
    ∃ B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ x y, B x y = B y x) ∧
        (∀ x y z : Matrix.ToLieAlgebra ℂ C.cartan, B ⁅x, y⁆ z = -B y ⁅x, z⁆) ∧
          ∀ ξ, B (contract ξ c) = ξ := by
  let f : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan) →ₗ[ℂ] Matrix.ToLieAlgebra ℂ C.cartan :=
    { toFun := fun ξ => contract ξ c
      map_add' := fun ξ η => by simp [contract, LinearMap.rTensor_add]
      map_smul' := fun r ξ => by simp [contract, LinearMap.rTensor_smul] }
  let e := LinearEquiv.ofBijective f hc.2.2
  have hf : ∀ x, contract (e.symm x) c = x := e.apply_symm_apply
  have hswap : ∀ ξ η : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan),
      η (contract ξ c) = ξ (contract η c) := fun ξ η => by
    have key : ∀ t, η (contract ξ t) = ξ (contract η (TensorProduct.comm ℂ _ _ t)) := fun t => by
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul u v => simp [contract_tmul, mul_comm]
      | add p q hp hq => simp only [map_add, hp, hq]
    rw [key, hc.1]
  refine ⟨e.symm, fun x y => ?_, fun x y z => ?_, e.symm_apply_apply⟩
  · change e.symm x y = e.symm y x
    conv_lhs => rw [← hf y]
    rw [hswap, hf]
  · have h : e.symm ⁅x, y⁆ = -(e.symm y ∘ₗ LieAlgebra.ad ℂ _ x) := by
      rw [LinearEquiv.symm_apply_eq]
      change _ = f _
      rw [map_neg]
      change _ = -contract _ c
      rw [contract_comp_ad hc.2.1, neg_neg, hf]
    exact DFunLike.congr_fun h z

/-- The inverse form pairs no element of a sum of heights and `𝔥` with a bracket of two such
elements, if the heights are closed under addition and none is zero. -/
theorem form_lie_eq_zero (hC : C.IsFiniteType)
    {B : Matrix.ToLieAlgebra ℂ C.cartan →ₗ[ℂ] Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)}
    (hB : ∀ x y z : Matrix.ToLieAlgebra ℂ C.cartan, B ⁅x, y⁆ z = -B y ⁅x, z⁆) {S : Set ℤ}
    (hS : ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S) (h0 : (0 : ℤ) ∉ S) {x y z : Matrix.ToLieAlgebra ℂ C.cartan}
    (hx : x ∈ heightSum C S ⊔ cartanSpan C.cartan) (hy : y ∈ heightSum C S ⊔ cartanSpan C.cartan)
    (hz : z ∈ heightSum C S ⊔ cartanSpan C.cartan) : B x ⁅y, z⁆ = 0 := by
  have hH : cartanSpan C.cartan ≤ heightSum C {0} := fun h hh =>
    Submodule.mem_iSup_of_mem ⟨0, rfl⟩ (cartanSpan_le C hh)
  have hHH : ∀ h ∈ cartanSpan C.cartan, ∀ h' ∈ cartanSpan C.cartan, ⁅h, h'⁆ = 0 := by
    intro h hh h' hh'
    induction hh using Submodule.span_induction with
    | mem _ hi =>
      obtain ⟨i, rfl⟩ := hi
      induction hh' using Submodule.span_induction with
      | mem _ hj => obtain ⟨j, rfl⟩ := hj; exact serre_lie_H_H C.cartan i j
      | zero => simp
      | add u v _ _ hu hv => rw [lie_add, hu, hv, add_zero]
      | smul c u _ hu => rw [lie_smul, hu, smul_zero]
    | zero => simp
    | add u v _ _ hu hv => rw [add_lie, hu, hv, add_zero]
    | smul c u _ hu => rw [smul_lie, hu, smul_zero]
  -- the bracket has heights in `S`
  have hyz : ⁅y, z⁆ ∈ heightSum C S := by
    obtain ⟨y₁, hy₁, h, hh, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨z₁, hz₁, h', hh', rfl⟩ := Submodule.mem_sup.1 hz
    rw [add_lie, lie_add, lie_add, hHH h hh h' hh', add_zero]
    refine add_mem (add_mem (lie_mem_heightSum C hS hy₁ hz₁)
      (lie_mem_heightSum C (fun a ha b (hb : b = 0) => ?_) hy₁ (hH hh')))
      (lie_mem_heightSum C (fun a (ha : a = 0) b hb => ?_) (hH hh) hz₁)
    · rwa [hb, add_zero]
    · rwa [ha, zero_add]
  have key : ∀ T : Set ℤ, (∀ a ∈ T, ∀ b ∈ S, a + b ≠ 0) → ∀ w ∈ heightSum C T, B w ⁅y, z⁆ = 0 := by
    intro T hT w hw
    induction hw using Submodule.iSup_induction' with
    | mem a w hw => exact form_eq_zero_heightSum hC hB hw hyz (hT a a.2)
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, LinearMap.add_apply, hu, hv, add_zero]
  obtain ⟨x₁, hx₁, h, hh, rfl⟩ := Submodule.mem_sup.1 hx
  rw [map_add, LinearMap.add_apply, key S (fun a ha b hb e => h0 (e ▸ hS a ha b hb)) x₁ hx₁,
    key {0} (fun a (ha : a = 0) b hb e => h0 (by rw [ha, zero_add] at e; exact e ▸ hb)) h (hH hh),
    add_zero]

variable (C) in
/-- The value of three linear forms on a tensor with three factors. -/
def contract₃ (ξ η θ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan)) :
    Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ]
      (Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) →ₗ[ℂ] ℂ :=
  LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map ξ (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map η θ)

omit [Fintype I] in
/-- A tensor with three factors on which all triples of linear forms vanish is zero. -/
theorem eq_zero_of_contract₃
    {z : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ]
      (Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan)}
    (h : ∀ ξ η θ, contract₃ C ξ η θ z = 0) : z = 0 := by
  let b := Module.Basis.ofVectorSpace ℂ (Matrix.ToLieAlgebra ℂ C.cartan)
  refine (b.tensorProduct (b.tensorProduct b)).ext_elem fun ⟨i, j, k⟩ => ?_
  have key : ((b.tensorProduct (b.tensorProduct b)).coord (i, j, k)) =
      contract₃ C (b.coord i) (b.coord j) (b.coord k) := by
    ext u v w
    simp [contract₃, Module.Basis.coord_apply]
    ring
  rw [map_zero, Finsupp.zero_apply, ← Module.Basis.coord_apply, key, h]

omit [Fintype I] in
/-- The Yang–Baxter element of a tensor `r`, in terms of the contractions of `r` and `r₂₁`. -/
theorem contract₃_classicalYangBaxter (ξ η θ : Module.Dual ℂ (Matrix.ToLieAlgebra ℂ C.cartan))
    (r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) :
    contract₃ C ξ η θ (LieAlgebra.classicalYangBaxter ℂ r) =
      ξ ⁅contract η (TensorProduct.comm ℂ _ _ r), contract θ (TensorProduct.comm ℂ _ _ r)⁆ +
        η ⁅contract ξ r, contract θ (TensorProduct.comm ℂ _ _ r)⁆ +
          θ ⁅contract ξ r, contract η r⁆ := by
  have key : ∀ G : (Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) ⊗[ℂ]
      (Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan) →ₗ[ℂ]
        Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ]
          (Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan),
      (∀ a b a' b', contract₃ C ξ η θ (G ((a ⊗ₜ b) ⊗ₜ (a' ⊗ₜ b'))) =
        ξ ⁅a, a'⁆ * (η b * θ b') + ξ a * (η ⁅b, a'⁆ * θ b') + ξ a * (η a' * θ ⁅b, b'⁆)) →
      ∀ r r', contract₃ C ξ η θ (G (r ⊗ₜ r')) =
        ξ ⁅contract η (TensorProduct.comm ℂ _ _ r), contract θ (TensorProduct.comm ℂ _ _ r')⁆ +
          η ⁅contract ξ r, contract θ (TensorProduct.comm ℂ _ _ r')⁆ +
            θ ⁅contract ξ r, contract η r'⁆ := by
    intro G hG r r'
    induction r using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      induction r' using TensorProduct.induction_on with
      | zero => simp
      | tmul a' b' =>
        rw [hG]
        simp only [TensorProduct.comm_tmul, contract_tmul, smul_lie, lie_smul, map_smul,
          smul_eq_mul]
        ring
      | add u v hu hv =>
        rw [TensorProduct.tmul_add, map_add, map_add, hu, hv]
        simp only [map_add, lie_add]
        ring
    | add u v hu hv =>
      rw [TensorProduct.add_tmul, map_add, map_add, hu, hv]
      simp only [map_add, add_lie]
      ring
  exact key _ (fun a b a' b' => by simp [contract₃]) r r

end DualPoissonUnique

open DualPoissonUnique

variable {I : Type*} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I}

/-- A standard r-matrix of a Cartan datum of finite type solves the classical Yang–Baxter
equation. -/
theorem IsStandardRMatrix.isClassicalYangBaxter (hC : C.IsFiniteType)
    {r : Matrix.ToLieAlgebra ℂ C.cartan ⊗[ℂ] Matrix.ToLieAlgebra ℂ C.cartan}
    (hr : IsStandardRMatrix C.cartan r) : LieAlgebra.IsClassicalYangBaxter ℂ r := by
  obtain ⟨B, hsymm, hB, hinv⟩ := exists_inverse_form hr.1
  have hp : ∀ ξ, contract ξ r ∈ heightSum C {k | k ≤ -1} ⊔ cartanSpan C.cartan := fun ξ => by
    have h := Submodule.mem_map_of_mem (f := contract ξ) hr.2
    refine (Submodule.map_le_iff_le_comap.2 (sup_le (Submodule.span_le.2 ?_)
      (Submodule.span_le.2 ?_))) h
    · rintro _ ⟨x, -, y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, contract_tmul]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (neg_mem_heightSum C hy))
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, map_add, contract_tmul, contract_tmul]
      exact Submodule.mem_sup_right
        (add_mem (Submodule.smul_mem _ _ hy) (Submodule.smul_mem _ _ hx))
  have hq : ∀ ξ, contract ξ (TensorProduct.comm ℂ _ _ r) ∈
      heightSum C {k | 1 ≤ k} ⊔ cartanSpan C.cartan := fun ξ => by
    have h := Submodule.mem_map_of_mem
      (f := contract ξ ∘ₗ (TensorProduct.comm ℂ _ _).toLinearMap) hr.2
    refine (Submodule.map_le_iff_le_comap.2 (sup_le (Submodule.span_le.2 ?_)
      (Submodule.span_le.2 ?_))) h
    · rintro _ ⟨x, hx, y, -, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe,
        TensorProduct.comm_tmul, contract_tmul]
      exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (pos_mem C hx))
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap, LinearMap.comp_apply, LinearEquiv.coe_coe, map_add,
        TensorProduct.comm_tmul, TensorProduct.comm_tmul, map_add, contract_tmul, contract_tmul]
      exact Submodule.mem_sup_right
        (add_mem (Submodule.smul_mem _ _ hx) (Submodule.smul_mem _ _ hy))
  refine eq_zero_of_contract₃ fun ξ η θ => ?_
  rw [contract₃_classicalYangBaxter]
  set p := fun ζ => contract ζ r
  set q := fun ζ => contract ζ (TensorProduct.comm ℂ _ _ r)
  have hpq : ∀ ζ w, ζ w = B (p ζ) w + B (q ζ) w := fun ζ w => by
    conv_lhs => rw [← hinv ζ]
    rw [map_add, map_add, LinearMap.add_apply]
  have h1 : B (p θ) ⁅p ξ, p η⁆ = 0 :=
    form_lie_eq_zero (S := {k | k ≤ -1}) hC hB
      (fun a (ha : a ≤ -1) b (hb : b ≤ -1) => show a + b ≤ -1 by omega) (by simp) (hp θ) (hp ξ)
      (hp η)
  have h2 : B (q ξ) ⁅q η, q θ⁆ = 0 :=
    form_lie_eq_zero (S := {k | 1 ≤ k}) hC hB
      (fun a (ha : 1 ≤ a) b (hb : 1 ≤ b) => show 1 ≤ a + b by omega) (by simp) (hq ξ) (hq η) (hq θ)
  have h3 := hB (q η) (p ξ) (q θ)
  have h4 := hB (p ξ) (q η) (q θ)
  have h5 := hB (p ξ) (p η) (q θ)
  have h6 := hsymm (q θ) ⁅p ξ, p η⁆
  rw [← lie_skew, map_neg, LinearMap.neg_apply] at h3
  change ξ ⁅q η, q θ⁆ + η ⁅p ξ, q θ⁆ + θ ⁅p ξ, p η⁆ = 0
  rw [hpq ξ, hpq η, hpq θ, h1, h2]
  linear_combination h3 + h4 + h5 + h6

end CartanMatrix

end
