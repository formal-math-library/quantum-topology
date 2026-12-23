/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Lie/Basis/Base.lean
  Copyright (c) 2026 Oliver Nash. Authors: Oliver Nash
-/
import Mathlib.Algebra.Lie.Basis.Basic
import Mathlib.Algebra.Lie.InvariantForm
import Canon.Lie.RootLength

/-!
# Chevalley generators: the base of simple roots and the form on the dual

Let `b` be Chevalley generators `h i`, `e i`, `f i` (a `LieAlgebra.Basis` of Mathlib) of a Lie
algebra `L` over a field `K` of characteristic zero, with Cartan subalgebra `H` and simple roots
`α_i = b.baseSupp i`.

* `LieAlgebra.Basis.isRootBase`: for `L` of finite dimension the simple roots are a base of the
  roots with respect to `H`, `LieSubalgebra.IsRootBase`.
* `LieAlgebra.Basis.apply_h_of_lieInvariant`: an invariant form `B` has
  `B (h j) x = α_j x * B (f j) (e j)` for `x` in `H`.
* `LieAlgebra.Basis.apply_eq_baseSupp_of_forall_apply_h`: an element `t` represents the simple
  root `α_j`, `B t x = α_j x` for `x` in `H`, as soon as `B t (h k) = α_j (h k)` for all `k`.
* `LieAlgebra.Basis.dualForm_baseSupp_of_apply_eq`: if elements `t j` of `H` represent the
  simple roots, `B (t j) x = α_j x`, then `B` identifies `H` with its dual and in the form on
  the dual, `LieSubalgebra.dualForm`, the simple roots have the products `B (t i) (t j)`.
* `LieAlgebra.Basis.dualForm_baseSupp_of_lieInvariant`: for an invariant form with
  `B (f j) (e j) ≠ 0` these are `(α_i, α_j) = α_i (h j) / B (f j) (e j)`.
-/

open Module

namespace LieSubalgebra

variable {K : Type*} [Field K] {L : Type*} [LieRing L] [LieAlgebra K L] (H : LieSubalgebra K L)

/-- The form on the dual of `H` is not zero only if the form identifies `H` with its dual. -/
theorem bijective_of_dualForm_ne_zero {B : LinearMap.BilinForm K L} (h : H.dualForm B ≠ 0) :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) := by
  by_contra hB
  refine h ?_
  unfold dualForm LinearMap.BilinForm.dualForm
  rw [dif_neg hB]

/-- The form on the dual of `H`, on the linear forms that two elements of `H` represent. -/
theorem dualForm_eq_apply_of_forall_apply_eq {B : LinearMap.BilinForm K L}
    (hB : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)))
    {l m : Module.Dual K H} {x y : H} (hx : ∀ z : H, B x z = l z) (hy : ∀ z : H, B y z = m z) :
    H.dualForm B l m = B x y := by
  have e1 : B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) x = l :=
    LinearMap.ext fun z => hx z
  have e2 : B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) y = m :=
    LinearMap.ext fun z => hy z
  have h : ∀ z : H, (LinearEquiv.ofBijective _ hB).symm
      (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L) z) = z :=
    fun z => (LinearEquiv.ofBijective _ hB).symm_apply_apply z
  rw [← e1, ← e2]
  unfold dualForm LinearMap.BilinForm.dualForm
  rw [dif_pos hB]
  simp only [LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, h]
  rfl

end LieSubalgebra

namespace LieAlgebra.Basis

open LieModule LieSubalgebra

variable {ι K L : Type*} [Fintype ι] [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  {H : LieSubalgebra K L} (b : LieAlgebra.Basis ι H) {B : LinearMap.BilinForm K L}

/-- **The simple roots of Chevalley generators are a base.** For a Lie algebra of finite
dimension over a field of characteristic zero with Chevalley generators `b`, the subalgebra `H`
is a Cartan subalgebra and the linear forms `α_i = b.baseSupp i`, the weights of the `e i`, are
a base of the roots with respect to `H`. -/
theorem isRootBase [FiniteDimensional K L] : H.IsRootBase b.baseSupp := by
  classical
  have hC : H.IsCartanSubalgebra := b.isCartanSubalgebra
  refine ⟨hC, fun i => ⟨b.linearIndependent_baseSupp.ne_zero i, b.e i, LieSubmodule.mem_top _,
    (b.sl2 i).e_ne_zero, fun x => (b.baseSupp_apply_smul_e i x).symm⟩,
    b.linearIndependent_baseSupp, fun β hβ => ?_⟩
  obtain ⟨hβ0, x, -, hx0, hx⟩ := hβ
  let s : Set (H → K) := {0} ∪
    {f | ∃ n : ι → ℕ, n ≠ 0 ∧ f = -∑ i, n i • b.baseSupp i} ∪
    {f | ∃ n : ι → ℕ, n ≠ 0 ∧ f = ∑ i, n i • b.baseSupp i}
  have hs : ⨆ α ∈ s, rootSpace H α = ⊤ := by
    have h1 := b.iSup_cartan_borelLower_borelUpper_eq_top
    rw [borelLower_eq, borelUpper_eq, b.cartan_eq] at h1
    rw [iSup_union, iSup_union]
    simpa [iSup_and, iSup_comm (ι := H → K)] using h1
  have hw : x ∈ LieModule.weightSpace L (β : H → K) := by
    rw [LieModule.mem_weightSpace]
    exact hx
  have hg : LieModule.genWeightSpace L (β : H → K) ≠ ⊥ := fun e =>
    hx0 ((LieSubmodule.mem_bot x).1
      (e ▸ LieModule.weightSpace_le_genWeightSpace L (β : H → K) hw))
  have hmem : (β : H → K) ∈ s :=
    (iSupIndep_genWeightSpace K H L).mem_of_biSup_eq_top hs hg
  rcases hmem with (h0 | ⟨n, -, hn⟩) | ⟨n, -, hn⟩
  · exact absurd (LinearMap.ext fun y => congrFun h0 y) hβ0
  · refine ⟨fun i => -(n i : ℤ), Or.inr fun i => by simp, LinearMap.ext fun y => ?_⟩
    simpa using congrFun hn y
  · refine ⟨fun i => (n i : ℤ), Or.inl fun i => by simp, LinearMap.ext fun y => ?_⟩
    simpa using congrFun hn y

omit [CharZero K] in
/-- The coroots `h i` are not zero in the Cartan subalgebra. -/
theorem h'_ne_zero (j : ι) : b.h' j ≠ 0 := fun e =>
  (b.sl2 j).h_ne_zero (congrArg Subtype.val e)

omit [CharZero K] in
/-- For an invariant form, `B (h j) x = α_j x * B (f j) (e j)` for `x` in the Cartan
subalgebra. -/
theorem apply_h_of_lieInvariant (hB : B.lieInvariant L) (j : ι) (x : H) :
    B (b.h j) x = b.baseSupp j x * B (b.f j) (b.e j) := by
  have h1 := hB (b.e j) (b.f j) x
  have h2 : ⁅b.e j, (x : L)⁆ = -(b.baseSupp j x • b.e j) := by
    rw [b.baseSupp_apply_smul_e j x, ← lie_skew]
    rfl
  rw [(b.sl2 j).lie_e_f, h2, map_neg, neg_neg, map_smul, smul_eq_mul] at h1
  exact h1

/-- The coroots `h i` as a basis of the Cartan subalgebra. -/
noncomputable def corootBasis : Module.Basis ι K H :=
  (Module.Basis.span b.linInd).map (LinearEquiv.ofEq _ _ b.coe_cartan_eq_span).symm

omit [CharZero K] in
/-- The members of that basis are the coroots. -/
theorem corootBasis_apply (j : ι) : b.corootBasis j = b.h' j := by
  apply Subtype.ext
  rw [corootBasis, Module.Basis.map_apply, Module.Basis.span_apply]
  rfl

omit [CharZero K] in
/-- An element `t` represents the simple root `α_j` in the form `B`, that is `B t x = α_j x` for
`x` in the Cartan subalgebra, as soon as `B t (h k) = α_j (h k)` for the coroots `h k`. -/
theorem apply_eq_baseSupp_of_forall_apply_h (t : L) (j : ι)
    (ht : ∀ k, B t (b.h k) = b.A j k) (x : H) : B t x = b.baseSupp j x := by
  have e : (B t) ∘ₗ (H.incl : H →ₗ[K] L) = b.baseSupp j := by
    refine b.corootBasis.ext fun k => ?_
    rw [corootBasis_apply, baseSupp_apply_h', LinearMap.comp_apply]
    exact ht k
  exact LinearMap.congr_fun e x

/-- If elements `t j` of the Cartan subalgebra represent the simple roots in the form `B`, that
is `B (t j) x = α_j x` for `x` in the Cartan subalgebra, then `B` identifies the Cartan
subalgebra with its dual. -/
theorem bijective_compl₁₂_incl_of_apply_eq (t : ι → H)
    (ht : ∀ j (x : H), B (t j) x = b.baseSupp j x) :
    Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) := by
  have hfin : Module.Finite K H := Module.Finite.of_basis b.corootBasis
  have hsurj : Function.Surjective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L)) := by
    rw [← LinearMap.range_eq_top, eq_top_iff,
      ← b.linearIndependent_baseSupp.span_eq_top_of_card_eq_finrank'
        (by rw [Subspace.dual_finrank_eq, Module.finrank_eq_card_basis b.corootBasis]),
      Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact ⟨t j, LinearMap.ext fun x => ht j x⟩
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).2 hsurj, hsurj⟩

/-- If elements `t j` of the Cartan subalgebra represent the simple roots in the form `B`, then
in the form that `B` induces on the dual of the Cartan subalgebra the simple roots have the
products `(α_i, α_j) = B (t i) (t j)`. -/
theorem dualForm_baseSupp_of_apply_eq (t : ι → H)
    (ht : ∀ j (x : H), B (t j) x = b.baseSupp j x) (i j : ι) :
    H.dualForm B (b.baseSupp i) (b.baseSupp j) = B (t i) (t j) :=
  H.dualForm_eq_apply_of_forall_apply_eq (b.bijective_compl₁₂_incl_of_apply_eq t ht)
    (ht i) (ht j)

/-- For an invariant form `B` with `B (f j) (e j) ≠ 0`, the simple roots have the products
`(α_i, α_j) = α_i (h j) / B (f j) (e j)` in the form that `B` induces on the dual of the Cartan
subalgebra. -/
theorem dualForm_baseSupp_of_lieInvariant (hB : B.lieInvariant L)
    (hc : ∀ j, B (b.f j) (b.e j) ≠ 0) (i j : ι) :
    H.dualForm B (b.baseSupp i) (b.baseSupp j) = b.A i j / B (b.f j) (b.e j) := by
  have ht : ∀ j (x : H), B (((B (b.f j) (b.e j))⁻¹ • b.h' j : H) : L) x = b.baseSupp j x := by
    intro j x
    change B ((B (b.f j) (b.e j))⁻¹ • b.h j) x = _
    rw [map_smul, LinearMap.smul_apply, b.apply_h_of_lieInvariant hB j x, smul_eq_mul,
      mul_comm (b.baseSupp j x), inv_mul_cancel_left₀ (hc j)]
  rw [b.dualForm_baseSupp_of_apply_eq (fun j => (B (b.f j) (b.e j))⁻¹ • b.h' j) ht i j]
  change B ((B (b.f i) (b.e i))⁻¹ • b.h i) (((B (b.f j) (b.e j))⁻¹ • b.h' j : H) : L) = _
  rw [map_smul, LinearMap.smul_apply, b.apply_h_of_lieInvariant hB i, map_smul,
    b.baseSupp_apply_h', smul_eq_mul, smul_eq_mul]
  field_simp [hc i, hc j]

omit [CharZero K] in
/-- If an invariant form identifies the Cartan subalgebra with its dual, then
`B (f j) (e j) ≠ 0`. -/
theorem apply_f_e_ne_zero_of_bijective (hB : B.lieInvariant L)
    (hbij : Function.Bijective (B.compl₁₂ (H.incl : H →ₗ[K] L) (H.incl : H →ₗ[K] L))) (j : ι) :
    B (b.f j) (b.e j) ≠ 0 := by
  intro h0
  refine b.h'_ne_zero j (hbij.1 ?_)
  rw [map_zero]
  refine LinearMap.ext fun x => ?_
  change B (b.h j) x = 0
  rw [b.apply_h_of_lieInvariant hB j x, h0, mul_zero]

end LieAlgebra.Basis
