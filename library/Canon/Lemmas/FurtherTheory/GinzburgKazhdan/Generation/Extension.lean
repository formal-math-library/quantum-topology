/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.Exact
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.ExtensionStep
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.KoszulModule
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Generation.LeviForm

/-!
# Extension of semi-invariant polynomial maps from a subspace

Let a polynomial map from the span of the positive root vectors of a semisimple Lie algebra, or
from a parabolic subalgebra, to a finite-dimensional module be equivariant for the parabolic
subalgebra up to a dominant weight.  Then it extends to such a polynomial map on the Lie algebra.
The proof lifts such maps along surjections of locally finite modules, by induction on the degree
through the Koszul complex: the Casimir operator has different eigenvalues on the images of
polynomials of positive degree and on those of the exterior algebra.

## Main definitions

* `IsSeparated`: a subspace for which these eigenvalues are different.

## Main results

* `IsSeparated.lifts`: the lifting theorem.
* `exists_multilinearMap_of_isTwisted_pos`: extension from the positive root vectors.
* `exists_multilinearMap_of_isTwisted`: extension from a parabolic subalgebra.
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

open LieModule Module LieAlgebra LieAlgebra.IsKilling MvPolynomial TensorProduct

universe u

namespace FurtherTheory.GinzburgKazhdan.Generation

attribute [local instance] addCommGroupPoly

section ExtendZero

variable {K L J A : Type*} [Field K] [LieRing L] [LieAlgebra K L] [Fintype J] [AddCommGroup A]
  [Module K A] {n : ℕ}

/-- A linear map on the polynomials, extended by zero to the products with vectors. -/
def extendZero (φ : Poly K J n →ₗ[K] A) : Poly K J n ⊗[K] ExteriorAlgebra K L →ₗ[K] A :=
  φ ∘ₗ (TensorProduct.rid K (Poly K J n)).toLinearMap ∘ₗ
    ExteriorAlgebra.algebraMapInv.toLinearMap.lTensor (Poly K J n)

omit [Fintype J] in
theorem extendZero_tmul (φ : Poly K J n →ₗ[K] A) (p : Poly K J n) (w : ExteriorAlgebra K L) :
    extendZero φ (p ⊗ₜ w) = ExteriorAlgebra.algebraMapInv w • φ p :=
  map_smul φ _ p

theorem algebraMapInv_ι_mul (y : L) (w : ExteriorAlgebra K L) :
    ExteriorAlgebra.algebraMapInv (ExteriorAlgebra.ι K y * w) = 0 := by
  rw [map_mul, ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.lift_ι_apply, LinearMap.zero_apply,
    zero_mul]

theorem algebraMapInv_exteriorAction (z : L) (w : ExteriorAlgebra K L) :
    ExteriorAlgebra.algebraMapInv (exteriorAction z w) = 0 := by
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    have h : exteriorAction z (algebraMap K (ExteriorAlgebra K L) r) = 0 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, exteriorAction_one, smul_zero]
    exact (congrArg _ h).trans (map_zero _)
  | add w w' hw hw' => rw [map_add, map_add, hw, hw', add_zero]
  | ι_mul w a _ =>
    refine (congrArg _ (exteriorAction_ι_mul z a w)).trans ?_
    rw [map_add, algebraMapInv_ι_mul, algebraMapInv_ι_mul, add_zero]

theorem extendZero_koszul (φ : Poly K J n →ₗ[K] A) (x : J → L) :
    extendZero φ ∘ₗ koszul x n = 0 := by
  refine TensorProduct.ext' fun p w => ?_
  simp only [koszul, LinearMap.comp_apply, LinearMap.sum_apply, TensorProduct.map_tmul, map_sum,
    extendZero_tmul, LinearMap.mulLeft_apply, algebraMapInv_ι_mul, zero_smul, Finset.sum_const_zero,
    LinearMap.zero_apply]

theorem polyAction_zero (x : J → L) (ξ : J → Dual K L) (z : L) (p : Poly K J 0) :
    polyAction x ξ 0 z p = 0 := by
  refine Subtype.ext ?_
  change polyDerivation x ξ z (p : MvPolynomial J K) = 0
  rw [totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous J).2 p.2),
    ← algebraMap_eq, Derivation.map_algebraMap]

/-- The unit, as a homogeneous polynomial. -/
def onePoly : Poly K J 0 := ⟨1, isHomogeneous_one J K⟩

omit [Fintype J] in
/-- A constant polynomial is a multiple of the unit. -/
theorem exists_eq_smul_onePoly (p : Poly K J 0) : ∃ c : K, p = c • onePoly := by
  refine ⟨coeff 0 (p : MvPolynomial J K), Subtype.ext ?_⟩
  change (p : MvPolynomial J K) = coeff 0 (p : MvPolynomial J K) • 1
  rw [smul_eq_C_mul, mul_one]
  exact totalDegree_eq_zero_iff_eq_C.1 ((totalDegree_zero_iff_isHomogeneous J).2 p.2)

/-- The Koszul differential on a variable. -/
theorem koszul_X_tmul [DecidableEq J] (x : J → L) (j : J) (w : ExteriorAlgebra K L) :
    koszul x 0 ((⟨X j, isHomogeneous_X K j⟩ : Poly K J (0 + 1)) ⊗ₜ w) =
      onePoly ⊗ₜ (ExteriorAlgebra.ι K (x j) * w) := by
  have h1 (k : J) : derivPoly 0 k (⟨X j, isHomogeneous_X K j⟩ : Poly K J (0 + 1)) =
      if k = j then onePoly else 0 := by
    refine Subtype.ext ((pderiv_X (R := K) k j).trans ?_)
    rw [Pi.single_apply, apply_ite Subtype.val]
    exact if_congr eq_comm rfl rfl
  rw [koszul, LinearMap.sum_apply, Finset.sum_eq_single j]
  · rw [TensorProduct.map_tmul, h1, if_pos rfl, LinearMap.mulLeft_apply]
  · intro k _ hk
    rw [TensorProduct.map_tmul, h1, if_neg hk, zero_tmul]
  · exact fun h => absurd (Finset.mem_univ j) h

end ExtendZero

variable {K L : Type u} [Field K] [CharZero K] [IsAlgClosed K] [LieRing L] [LieAlgebra K L]
  [IsKilling K L] [FiniteDimensional K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L]

/-- A subspace with basis `x` whose polynomials and whose exterior algebra have twisted maps with
different eigenvalues of the Casimir operator. -/
structure IsSeparated (b : (rootSystem H).Base) (θ : H) (κ : Dual K H) {J : Type u} [Fintype J]
    [DecidableEq J] (x : J → L) (ξ : J → Dual K L) (S : Set K) : Prop where
  /-- The forms are dual to the basis. -/
  dual : ∀ j k, ξ k (x j) = if k = j then 1 else 0
  /-- The simple roots have natural values at `θ`. -/
  root_apply : ∀ i ∈ b.support, ∃ n : ℕ, (rootSystem H).root i θ = n
  /-- The weight is orthogonal to the roots that vanish at `θ`. -/
  coroot_apply : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 → κ (coroot i.1) = 0
  dominant : IsDominantWeight H b κ
  /-- The basis consists of weight vectors. -/
  weight : ∃ β : J → Dual K H, ∀ j (h : H), ⁅(h : L), x j⁆ = β j h • x j
  /-- The parabolic subalgebra preserves the subspace. -/
  stable : ∀ z ∈ parabolic (K := K) (θ : L), ∀ j, ⁅z, x j⁆ ∈ Submodule.span K (Set.range x)
  /-- The eigenvalues on the images of polynomials lie in the set. -/
  poly : ∀ (A : Type u) [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A],
    IsLocallyFinite b θ A → ∀ (n : ℕ) (φ : Poly K J (n + 1) →ₗ[K] A),
    IsTwisted θ κ (polyAction x ξ (n + 1)) φ → ∀ c ∉ S,
    LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c → φ = 0
  /-- The eigenvalues on the images of the exterior algebra do not lie in the set. -/
  exterior : ∀ (A : Type u) [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A],
    IsLocallyFinite b θ A → ∀ φ : ExteriorAlgebra K L →ₗ[K] A,
    IsTwisted θ κ (fun z => exteriorAction z) φ →
    (∀ j w, φ (ExteriorAlgebra.ι K (x j) * w) = 0) → ∀ c ∈ S,
    LinearMap.range φ ≤ (casimirEnd H A).maxGenEigenspace c →
    ∀ y w, φ (ExteriorAlgebra.ι K y * w) = 0

variable {b : (rootSystem H).Base} {θ : H} {κ : Dual K H} {J : Type u} [Fintype J]
  [DecidableEq J] {x : J → L} {ξ : J → Dual K L} {S : Set K}

namespace IsSeparated

variable (h : IsSeparated b θ κ x ξ S) {n : ℕ}

include h in
omit [IsAlgClosed K] in
theorem linearIndependent : LinearIndependent K x :=
  LinearIndependent.of_pairwise_dual_eq_zero_one x ξ
    (fun i j hij => (h.dual j i).trans (if_neg hij)) fun i => (h.dual i i).trans (if_pos rfl)

/-- The terms of the Koszul complex, as representations of the parabolic subalgebra. -/
def rep (n : ℕ) :
    parabolic (K := K) (θ : L) →ₗ⁅K⁆ Module.End K (Poly K J n ⊗[K] ExteriorAlgebra K L) :=
  koszulRep h.dual h.stable
    (fun _ hy _ hz => cartanForm_lie_eq_zero h.root_apply h.coroot_apply hy hz) n

omit [IsAlgClosed K] in
theorem rep_tmul (z : parabolic (K := K) (θ : L)) (p : Poly K J n) (w : ExteriorAlgebra K L) :
    h.rep n z (p ⊗ₜ w) = polyAction x ξ n (z : L) p ⊗ₜ w + p ⊗ₜ exteriorAction (z : L) w +
      cartanForm κ (z : L) • p ⊗ₜ w := rfl

omit [IsAlgClosed K] in
theorem koszul_rep (z : parabolic (K := K) (θ : L))
    (t : Poly K J (n + 1) ⊗[K] ExteriorAlgebra K L) :
    koszul x n (h.rep (n + 1) z t) = h.rep n z (koszul x n t) := by
  refine LinearMap.congr_fun (f := koszul x n ∘ₗ h.rep (n + 1) z) (g := h.rep n z ∘ₗ koszul x n)
    (TensorProduct.ext' fun p w => ?_) t
  rw [LinearMap.comp_apply, LinearMap.comp_apply, rep_tmul, map_add, map_smul,
    koszul_polyAction h.dual n (h.stable z z.2)]
  rfl

variable {A : Type u} [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]

omit [IsAlgClosed K] in
theorem isEquivariant_iff {φ : Poly K J n ⊗[K] ExteriorAlgebra K L →ₗ[K] A} :
    IsEquivariant (h.rep n) φ ↔ ∀ z ∈ parabolic (K := K) (θ : L), ∀ p w,
      ⁅z, φ (p ⊗ₜ w)⁆ = φ (polyAction x ξ n z p ⊗ₜ w) + φ (p ⊗ₜ exteriorAction z w) +
        cartanForm κ z • φ (p ⊗ₜ w) := by
  refine ⟨fun hφ z hz p w => ?_, fun hφ z t => ?_⟩
  · rw [hφ ⟨z, hz⟩, rep_tmul, map_add, map_add, map_smul]
  · refine LinearMap.congr_fun (f := toEnd K L A z ∘ₗ φ) (g := φ ∘ₗ h.rep n z)
      (TensorProduct.ext' fun p w => ?_) t
    rw [LinearMap.comp_apply, LinearMap.comp_apply, rep_tmul, map_add, map_add, map_smul]
    exact hφ z z.2 p w

omit [IsAlgClosed K] in
theorem isEquivariant_extendZero {φ : Poly K J n →ₗ[K] A}
    (hφ : IsTwisted θ κ (polyAction x ξ n) φ) : IsEquivariant (h.rep n) (extendZero φ) := by
  refine h.isEquivariant_iff.2 fun z hz p w => ?_
  simp only [extendZero_tmul, algebraMapInv_exteriorAction, zero_smul, add_zero, lie_smul, hφ z hz,
    smul_add, smul_comm (cartanForm κ z)]

/-- A twisted map on the polynomials of positive degree factors through the Koszul differential. -/
theorem exists_eq_koszul (hn : ∀ c ∈ S, LiftsFrom b θ c (h.rep n) (koszul x n))
    (hA : IsLocallyFinite b θ A) {φ : Poly K J (n + 1) →ₗ[K] A}
    (hφ : IsTwisted θ κ (polyAction x ξ (n + 1)) φ) :
    ∃ f : Poly K J n ⊗[K] ExteriorAlgebra K L →ₗ[K] A, IsEquivariant (h.rep n) f ∧
      ∀ p, f (koszul x n (p ⊗ₜ 1)) = φ p := by
  obtain ⟨β, hβ⟩ := h.weight
  obtain ⟨T, hT⟩ := exists_finset_sum_component_comp
    (Module.End.independent_maxGenEigenspace (casimirEnd H A))
    (iSup_maxGenEigenspace_casimirEnd hA) φ
  have key : ∀ c, ∃ f : Poly K J n ⊗[K] ExteriorAlgebra K L →ₗ[K] A, IsEquivariant (h.rep n) f ∧
      ∀ p, f (koszul x n (p ⊗ₜ 1)) = casimirComponent hA c (φ p) := fun c => by
    have hφc : IsTwisted θ κ (polyAction x ξ (n + 1)) (casimirComponent hA c ∘ₗ φ) :=
      fun z hz p => by
        rw [LinearMap.comp_apply, lie_casimirComponent, hφ z hz, map_add, map_smul]
        rfl
    by_cases hc : c ∈ S
    · obtain ⟨f, hf, hfφ⟩ := exists_comp_eq_of_liftsFrom h.root_apply
        (span_weight_koszulRep _ _ _ n hβ) h.koszul_rep h.koszul_rep
        (exact_koszul h.linearIndependent n) (hn c hc) hA
        (h.isEquivariant_extendZero hφc) (extendZero_koszul _ x)
        fun t => casimirComponent_mem hA c _
      refine ⟨f, hf, fun p => ?_⟩
      have := LinearMap.congr_fun hfφ (p ⊗ₜ 1)
      rw [LinearMap.comp_apply, extendZero_tmul, map_one, one_smul] at this
      exact this
    · refine ⟨0, fun z y => by simp, fun p => ?_⟩
      have h0 := h.poly A hA n _ hφc c hc (by
        rintro _ ⟨p, rfl⟩
        exact casimirComponent_mem hA c _)
      exact (LinearMap.congr_fun h0 p).symm
  choose f hf hfφ using key
  refine ⟨∑ c ∈ T, f c, fun z y => ?_, fun p => ?_⟩
  · rw [LinearMap.sum_apply, LinearMap.sum_apply, lie_sum]
    exact Finset.sum_congr rfl fun c _ => hf c z y
  · rw [LinearMap.sum_apply]
    refine (Finset.sum_congr rfl fun c _ => hfφ c p).trans ?_
    conv_rhs => rw [← hT, LinearMap.sum_apply]
    rfl

variable (b θ κ x ξ) in
/-- The twisted maps on the polynomials of degree `n` lift along surjections of locally finite
modules. -/
def Lifts (n : ℕ) : Prop :=
  ∀ (A A' : Type u) [AddCommGroup A] [Module K A] [LieRingModule L A] [LieModule K L A]
    [AddCommGroup A'] [Module K A'] [LieRingModule L A'] [LieModule K L A'],
    IsLocallyFinite b θ A → ∀ π : A →ₗ[K] A', (∀ (y : L) a, π ⁅y, a⁆ = ⁅y, π a⁆) →
    Function.Surjective π → ∀ φ : Poly K J n →ₗ[K] A', IsTwisted θ κ (polyAction x ξ n) φ →
    ∃ ψ : Poly K J n →ₗ[K] A, IsTwisted θ κ (polyAction x ξ n) ψ ∧ π ∘ₗ ψ = φ

variable {A' : Type u} [AddCommGroup A'] [Module K A'] [LieRingModule L A'] [LieModule K L A']
  {π : A →ₗ[K] A'}

/-- Then so do those on the terms of the Koszul complex. -/
theorem exists_lift_tensor (hn : Lifts b θ κ x ξ n) (hA : IsLocallyFinite b θ A)
    (hπ : ∀ (y : L) a, π ⁅y, a⁆ = ⁅y, π a⁆) (hs : Function.Surjective π)
    {φ : Poly K J n ⊗[K] ExteriorAlgebra K L →ₗ[K] A'} (hφ : IsEquivariant (h.rep n) φ) :
    ∃ ψ : Poly K J n ⊗[K] ExteriorAlgebra K L →ₗ[K] A, IsEquivariant (h.rep n) ψ ∧
      π ∘ₗ ψ = φ := by
  let ε := toOfRep (exteriorAction (K := K) (L := L))
  have := FiniteDimensional.of_surjective ε.toLinearMap ε.surjective
  obtain ⟨ψ, hψ, hπψ⟩ := hn (OfRep (exteriorAction (K := K) (L := L)) →ₗ[K] A)
    (OfRep (exteriorAction (K := K) (L := L)) →ₗ[K] A') hA.linearMap (π.compRight K)
    (fun y f => LinearMap.ext fun w => by simp [hπ]) (fun f => by
      obtain ⟨r, hr⟩ := π.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hs)
      exact ⟨r ∘ₗ f, LinearMap.ext fun w => LinearMap.congr_fun hr (f w)⟩)
    (LinearMap.lcomp K A' ε.symm.toLinearMap ∘ₗ TensorProduct.curry φ) fun z hz p => by
      refine LinearMap.ext fun w => ?_
      obtain ⟨w, rfl⟩ := ε.surjective w
      rw [LieHom.lie_apply, lie_toOfRep]
      change ⁅z, φ (p ⊗ₜ w)⁆ - φ (p ⊗ₜ exteriorAction z w) =
        φ (polyAction x ξ n z p ⊗ₜ w) + cartanForm κ z • φ (p ⊗ₜ w)
      rw [h.isEquivariant_iff.1 hφ z hz]
      abel
  refine ⟨TensorProduct.lift (LinearMap.lcomp K A ε.toLinearMap ∘ₗ ψ),
    h.isEquivariant_iff.2 fun z hz p w => ?_, TensorProduct.ext' fun p w => ?_⟩
  · have h1 := LinearMap.congr_fun (hψ z hz p) (ε w)
    rw [LieHom.lie_apply, lie_toOfRep, sub_eq_iff_eq_add] at h1
    refine h1.trans ?_
    rw [add_right_comm]
    rfl
  · exact LinearMap.congr_fun (LinearMap.congr_fun hπψ p) (ε w)

include h in
/-- A semi-invariant vector lifts to a twisted map on the constant polynomials. -/
theorem exists_lift_onePoly (hA : IsLocallyFinite b θ A) (hπ : ∀ (y : L) a, π ⁅y, a⁆ = ⁅y, π a⁆)
    (hs : Function.Surjective π) {a' : A'}
    (ha' : ∀ z ∈ parabolic (K := K) (θ : L), ⁅z, a'⁆ = cartanForm κ z • a') :
    ∃ ψ : Poly K J 0 →ₗ[K] A, IsTwisted θ κ (polyAction x ξ 0) ψ ∧ π (ψ onePoly) = a' := by
  obtain ⟨a, ha, haκ⟩ :=
    exists_semiinvariant_lift h.dominant h.root_apply h.coroot_apply hA hπ hs ha'
  refine ⟨(lcoeff K 0 ∘ₗ Submodule.subtype _).smulRight a, fun z hz p => ?_, ?_⟩
  · rw [polyAction_zero, map_zero, zero_add, LinearMap.smulRight_apply, lie_smul, haκ z hz,
      smul_comm]
  · rw [LinearMap.smulRight_apply, map_smul, ha]
    refine (congrArg (· • a') ?_).trans (one_smul K a')
    exact coeff_zero_one

include h in
theorem lifts_zero : Lifts b θ κ x ξ 0 := fun A A' _ _ _ _ _ _ _ _ hA π hπ hs φ hφ => by
  obtain ⟨ψ, hψ, h1⟩ := h.exists_lift_onePoly hA hπ hs (a' := φ onePoly) fun z hz => by
    rw [hφ z hz, polyAction_zero, map_zero, zero_add]
  refine ⟨ψ, hψ, LinearMap.ext fun p => ?_⟩
  obtain ⟨c, rfl⟩ := exists_eq_smul_onePoly p
  rw [LinearMap.comp_apply, map_smul, map_smul, map_smul, h1]

theorem liftsFrom_zero {c : K} (hc : c ∈ S) : LiftsFrom b θ c (h.rep 0) (koszul x 0) :=
  fun A A' _ _ _ _ _ _ _ _ hA π hπ hs φ hφ hφ0 hφc => by
  let χ : ExteriorAlgebra K L →ₗ[K] A' := φ ∘ₗ TensorProduct.mk K _ _ onePoly
  have hχ : IsTwisted θ κ (fun z => exteriorAction z) χ := fun z hz w => by
    refine (h.isEquivariant_iff.1 hφ z hz onePoly w).trans ?_
    rw [polyAction_zero, zero_tmul, map_zero, zero_add]
    rfl
  have hχ0 : ∀ y w, χ (ExteriorAlgebra.ι K y * w) = 0 :=
    h.exterior A' (hA.of_surjective hπ hs) χ hχ (fun j w => by
      have h1 := LinearMap.congr_fun hφ0 ((⟨X j, isHomogeneous_X K j⟩ : Poly K J (0 + 1)) ⊗ₜ w)
      rwa [LinearMap.comp_apply, koszul_X_tmul] at h1) c hc (by
      rintro _ ⟨w, rfl⟩
      exact hφc _)
  obtain ⟨ψ, hψ, h1⟩ := h.exists_lift_onePoly hA hπ hs (a' := χ 1) fun z hz => by
    rw [hχ z hz, exteriorAction_one, map_zero, zero_add]
  refine ⟨extendZero ψ, h.isEquivariant_extendZero hψ, TensorProduct.ext' fun p w => ?_,
    extendZero_koszul ψ x⟩
  obtain ⟨r, rfl⟩ := exists_eq_smul_onePoly p
  rw [LinearMap.comp_apply, ← smul_tmul', map_smul, map_smul, map_smul, extendZero_tmul, map_smul,
    h1]
  congr 1
  change _ = χ w
  induction w using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_one, smul_eq_mul, mul_one]
  | add w w' hw hw' => rw [map_add, map_add, add_smul, hw, hw']
  | ι_mul w a _ =>
    exact (congrArg (· • χ 1) (algebraMapInv_ι_mul a w)).trans
      ((zero_smul K _).trans (hχ0 a w).symm)

/-- **The lifting theorem.** -/
theorem lifts (n : ℕ) :
    (∀ c ∈ S, LiftsFrom b θ c (h.rep n) (koszul x n)) ∧ Lifts b θ κ x ξ n := by
  induction n with
  | zero => exact ⟨fun c hc => h.liftsFrom_zero hc, h.lifts_zero⟩
  | succ n ih =>
    obtain ⟨hn, hn'⟩ := ih
    obtain ⟨β, hβ⟩ := h.weight
    refine ⟨fun c hc A A' _ _ _ _ _ _ _ _ hA π hπ hs φ hφ hφ0 hφc => ?_,
      fun A A' _ _ _ _ _ _ _ _ hA π hπ hs φ hφ => ?_⟩
    · obtain ⟨f, hf, hfφ⟩ := exists_comp_eq_of_liftsFrom h.root_apply
        (span_weight_koszulRep _ _ _ n hβ) h.koszul_rep h.koszul_rep
        (exact_koszul h.linearIndependent n) (hn c hc) (hA.of_surjective hπ hs) hφ hφ0 hφc
      obtain ⟨g, hg, hgf⟩ := h.exists_lift_tensor hn' hA hπ hs hf
      refine ⟨g ∘ₗ koszul x n, fun z t => ?_, ?_, ?_⟩
      · rw [LinearMap.comp_apply, LinearMap.comp_apply, h.koszul_rep, hg]
      · rw [← LinearMap.comp_assoc, hgf, hfφ]
      · rw [LinearMap.comp_assoc, (exact_koszul h.linearIndependent n).linearMap_comp_eq_zero,
          LinearMap.comp_zero]
    · obtain ⟨f, hf, hfφ⟩ := h.exists_eq_koszul hn (hA.of_surjective hπ hs) hφ
      obtain ⟨g, hg, hgf⟩ := h.exists_lift_tensor hn' hA hπ hs hf
      refine ⟨g ∘ₗ koszul x n ∘ₗ (TensorProduct.mk K _ _).flip 1, fun z hz p => ?_,
        LinearMap.ext fun p => ?_⟩
      · have h1 := hg ⟨z, hz⟩ (koszul x n (p ⊗ₜ 1))
        rw [← h.koszul_rep, rep_tmul, exteriorAction_one, tmul_zero, add_zero, map_add, map_add,
          map_smul, map_smul] at h1
        exact h1
      · exact (LinearMap.congr_fun hgf _).trans (hfφ p)

include h in
/-- **The extension theorem.**  A twisted map on the polynomials of the subspace comes from a
semi-invariant multilinear map on the Lie algebra. -/
theorem exists_multilinearMap {V : Type u} [AddCommGroup V] [Module K V] [LieRingModule L V]
    [LieModule K L V] [FiniteDimensional K V] {φ : Poly K J n →ₗ[K] V}
    (hφ : IsTwisted θ κ (polyAction x ξ n) φ) :
    ∃ Φ : MultilinearMap K (fun _ : Fin n => L) V,
      (∀ z ∈ parabolic (K := K) (θ : L), ∀ y : Fin n → L,
        ⁅z, Φ y⁆ = ∑ i, Φ (Function.update y i ⁅z, y i⁆) + cartanForm κ z • Φ y) ∧
      ∀ y ∈ Submodule.span K (Set.range x), (Φ fun _ => y) =
        φ ⟨linearForm ξ y ^ n, by simpa using (isHomogeneous_linearForm ξ y).pow n⟩ := by
  induction n generalizing V with
  | zero =>
    refine ⟨MultilinearMap.constOfIsEmpty K _ (φ onePoly), fun z hz y => ?_, fun y _ => ?_⟩
    · simp [hφ z hz, polyAction_zero]
    · exact congrArg φ (Subtype.ext (pow_zero _).symm)
  | succ n ih =>
    obtain ⟨f, hf, hfφ⟩ := h.exists_eq_koszul (h.lifts n).1
      (isLocallyFinite_of_finiteDimensional b θ V) hφ
    let ψ : Poly K J n →ₗ[K] L →ₗ[K] V :=
      LinearMap.lcomp K V (ExteriorAlgebra.ι K) ∘ₗ TensorProduct.curry f
    have hψ (q : Poly K J n) (y : L) : ψ q y = f (q ⊗ₜ ExteriorAlgebra.ι K y) := rfl
    obtain ⟨Ψ, hΨ, hΨy⟩ := ih (φ := ψ) fun z hz q => LinearMap.ext fun y => by
      have h1 := exteriorAction_ι_mul z y (1 : ExteriorAlgebra K L)
      rw [exteriorAction_one, mul_zero, add_zero, mul_one, mul_one] at h1
      rw [LieHom.lie_apply, hψ, hψ, h.isEquivariant_iff.1 hf z hz, h1, LinearMap.add_apply, hψ,
        LinearMap.smul_apply, hψ]
      abel
    refine ⟨((n + 1 : ℕ) : K) • Ψ.uncurryRight, fun z hz y => ?_, fun y hy => ?_⟩
    · have h1 := LinearMap.congr_fun (hΨ z hz (Fin.init y)) (y (Fin.last n))
      rw [LieHom.lie_apply, sub_eq_iff_eq_add, LinearMap.add_apply, LinearMap.sum_apply,
        LinearMap.smul_apply] at h1
      have hΦ (y : Fin (n + 1) → L) : Ψ.uncurryRight y = Ψ (Fin.init y) (y (Fin.last n)) := rfl
      simp only [smul_apply, hΦ, lie_smul, Fin.sum_univ_castSucc, Fin.init_update_castSucc,
        Fin.init_update_last, Function.update_self, h1, smul_add, Finset.smul_sum,
        Function.update_of_ne (Fin.castSucc_lt_last _).ne', smul_comm (cartanForm κ z)]
      exact add_right_comm _ _ _
    · let r : Poly K J n :=
        ⟨linearForm ξ y ^ n, by simpa using (isHomogeneous_linearForm ξ y).pow n⟩
      have h1 (j : J) : derivPoly n j ⟨linearForm ξ y ^ (n + 1), by
          simpa using (isHomogeneous_linearForm ξ y).pow (n + 1)⟩ =
          ((n + 1 : ℕ) : K) • ξ j y • r := by
        refine Subtype.ext ?_
        change pderiv j (linearForm ξ y ^ (n + 1)) = ((n + 1 : ℕ) : K) • ξ j y • linearForm ξ y ^ n
        rw [Derivation.leibniz_pow, pderiv_linearForm, Nat.add_sub_cancel, smul_eq_mul,
          mul_comm, ← smul_eq_C_mul, Nat.cast_smul_eq_nsmul]
      have h2 : ∑ j, ξ j y • r ⊗ₜ[K] ExteriorAlgebra.ι K (x j) = r ⊗ₜ ExteriorAlgebra.ι K y := by
        conv_rhs => rw [← sum_smul_eq_of_mem_span h.dual hy, map_sum, tmul_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [map_smul, tmul_smul]
      rw [← hfφ, koszul, LinearMap.sum_apply]
      simp only [TensorProduct.map_tmul, h1, LinearMap.mulLeft_apply, mul_one, ← smul_tmul',
        ← Finset.smul_sum, map_smul, h2]
      exact congrArg _ (LinearMap.congr_fun (hΨy y hy) y)

end IsSeparated

omit [CharZero K] [IsAlgClosed K] [IsKilling K L] [FiniteDimensional K L] [Fintype J]
  [DecidableEq J] in
/-- A linear map that kills the products with a basis kills those with the subspace. -/
theorem apply_ι_mul_eq_zero {A : Type*} [AddCommGroup A] [Module K A]
    {φ : ExteriorAlgebra K L →ₗ[K] A} (hφ : ∀ j w, φ (ExteriorAlgebra.ι K (x j) * w) = 0) {y : L}
    (hy : y ∈ Submodule.span K (Set.range x)) (w : ExteriorAlgebra K L) :
    φ (ExteriorAlgebra.ι K y * w) = 0 := by
  refine Submodule.span_le (p := LinearMap.ker (φ ∘ₗ LinearMap.mulRight K w ∘ₗ ExteriorAlgebra.ι K))
    |>.2 ?_ hy
  rintro _ ⟨j, rfl⟩
  exact hφ j w

variable {V : Type u} [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [FiniteDimensional K V]

/-- **Extension from the positive root vectors.** -/
theorem exists_multilinearMap_of_isTwisted_pos
    (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hxJ : Submodule.span K (Set.range x) = gradedPart (principalElement b : L) {n | 0 < n})
    (hx : ∀ j, ∃ α : H.root, b.IsPos α ∧ x j ∈ rootSpace H (α.1 : H → K))
    (hκ : IsDominantWeight H b κ) {n : ℕ} {φ : Poly K J n →ₗ[K] V}
    (hφ : IsTwisted (principalElement b) κ (polyAction x ξ n) φ) :
    ∃ Φ : MultilinearMap K (fun _ : Fin n => L) V,
      (∀ z ∈ parabolic (K := K) (principalElement b : L), ∀ y : Fin n → L,
        ⁅z, Φ y⁆ = ∑ i, Φ (Function.update y i ⁅z, y i⁆) + cartanForm κ z • Φ y) ∧
      ∀ y ∈ Submodule.span K (Set.range x), (Φ fun _ => y) =
        φ ⟨linearForm ξ y ^ n, by simpa using (isHomogeneous_linearForm ξ y).pow n⟩ := by
  have hpos : ∀ α : H.root, b.IsPos α → ∃ n : ℕ, 0 < n ∧
      (rootSystem H).root α (principalElement b) = n := fun α hα => by
    have h0 : 0 < b.height α := b.isPos_iff.1 hα
    exact ⟨(b.height α).toNat, by omega, by
      rw [root_principalElement, ← Int.cast_natCast, Int.toNat_of_nonneg h0.le]⟩
  refine IsSeparated.exists_multilinearMap
    (S := {c | ∃ q : ℚ, 0 < q ∧ c = casimirValue b κ + q}) ⟨hξ, fun i hi => ?_, fun i hi h0 => ?_,
      hκ, ?_, fun z hz j => ?_, fun A _ _ _ _ hA n φ hφ c hc hφc => ?_,
      fun A _ _ _ _ hA φ hφ hφx c hc hφc y w => ?_⟩ hφ
  · obtain ⟨n, -, hn⟩ := hpos i (RootPairing.Base.isPos_of_mem_support hi)
    exact ⟨n, hn⟩
  · obtain ⟨n, hn0, hn⟩ := hpos i (RootPairing.Base.isPos_of_mem_support hi)
    exact absurd (Nat.cast_eq_zero.1 (hn.symm.trans h0)) hn0.ne'
  · choose α _ hα using hx
    exact ⟨fun j => (rootSystem H).root (α j), fun j h => lie_eq_smul_of_mem_rootSpace (hα j) h⟩
  · rw [hxJ]
    exact lie_mem_gradedPart (fun m hm n hn => add_pos_of_nonneg_of_pos hm hn) hz
      (hxJ ▸ Submodule.subset_span ⟨j, rfl⟩)
  · by_contra h0
    exact hc (exists_pos_of_isTwisted_poly hξ hx hκ hA hφ hφc h0)
  · obtain ⟨q, hq, hcq⟩ := hc
    by_contra h0
    obtain ⟨r, hr, hcr⟩ := exists_nonneg_of_isTwisted_exterior hκ hA hφ (fun α hα x hxα =>
      apply_ι_mul_eq_zero hφx (by
        obtain ⟨n, hn, hαn⟩ := hpos α hα
        rw [hxJ]
        refine Submodule.mem_iSup_of_mem (n : ℤ) (Submodule.mem_iSup_of_mem (Int.natCast_pos.2 hn)
          (End.mem_eigenspace_iff.2 ((lie_eq_smul_of_mem_rootSpace hxα _).trans ?_)))
        rw [Int.cast_natCast, ← hαn]
        rfl)) hφc fun h => h0 (by rw [h, LinearMap.zero_apply])
    have h1 : ((q + r : ℚ) : K) = 0 := by
      push_cast
      linear_combination hcr - hcq
    exact (add_pos_of_pos_of_nonneg hq hr).ne' (Rat.cast_eq_zero.1 h1)

/-- **Extension from a parabolic subalgebra.** -/
theorem exists_multilinearMap_of_isTwisted
    (hξ : ∀ j k, ξ k (x j) = if k = j then 1 else 0)
    (hxJ : Submodule.span K (Set.range x) = (parabolic (K := K) (θ : L)).toSubmodule)
    (hx : ∀ j, (∃ h : H, x j = h) ∨
      ∃ α : H.root, (∃ m : ℕ, (rootSystem H).root α θ = m) ∧ x j ∈ rootSpace H (α.1 : H → K))
    (hθ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 ∨ (rootSystem H).root i θ = 1)
    (hθκ : ∀ i ∈ b.support, (rootSystem H).root i θ = 0 ↔ κ (coroot i.1) = 0)
    (hκ : IsDominantWeight H b κ) {n : ℕ} {φ : Poly K J n →ₗ[K] V}
    (hφ : IsTwisted θ κ (polyAction x ξ n) φ) :
    ∃ Φ : MultilinearMap K (fun _ : Fin n => L) V,
      (∀ z ∈ parabolic (K := K) (θ : L), ∀ y : Fin n → L,
        ⁅z, Φ y⁆ = ∑ i, Φ (Function.update y i ⁅z, y i⁆) + cartanForm κ z • Φ y) ∧
      ∀ y ∈ Submodule.span K (Set.range x), (Φ fun _ => y) =
        φ ⟨linearForm ξ y ^ n, by simpa using (isHomogeneous_linearForm ξ y).pow n⟩ := by
  refine IsSeparated.exists_multilinearMap
    (S := {c | ∃ q : ℚ, 0 ≤ q ∧ c = casimirValue b κ + q}) ⟨hξ, fun i hi => ?_,
      fun i hi => (hθκ i hi).1, hκ, ?_, fun z hz j => ?_, fun A _ _ _ _ hA n φ hφ c hc hφc => ?_,
      fun A _ _ _ _ hA φ hφ hφx c hc hφc y w => ?_⟩ hφ
  · exact (hθ i hi).elim (fun h => ⟨0, h.trans Nat.cast_zero.symm⟩)
      fun h => ⟨1, h.trans Nat.cast_one.symm⟩
  · have hβ : ∀ j, ∃ β : Dual K H, ∀ h : H, ⁅(h : L), x j⁆ = β h • x j := fun j => by
      obtain ⟨y, hy⟩ | ⟨α, -, hα⟩ := hx j
      · exact ⟨0, fun h => by simpa [hy] using congrArg Subtype.val (trivial_lie_zero H H h y)⟩
      · exact ⟨(rootSystem H).root α, fun h => lie_eq_smul_of_mem_rootSpace hα h⟩
    choose β hβ using hβ
    exact ⟨β, hβ⟩
  · have hj : x j ∈ parabolic (K := K) (θ : L) := by
      rw [← LieSubalgebra.mem_toSubmodule, ← hxJ]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [hxJ]
    exact (parabolic (K := K) (θ : L)).lie_mem hz hj
  · by_contra h0
    exact hc (exists_nonneg_of_isTwisted_poly hξ hθ (fun i hi => (hθκ i hi).1) hx hκ hA hφ hφc h0)
  · obtain ⟨q, hq, hcq⟩ := hc
    by_contra h0
    obtain ⟨r, hr, hcr⟩ := exists_pos_of_isTwisted_exterior hθ hθκ hκ hA hφ
      (fun z hz => apply_ι_mul_eq_zero hφx (hxJ ▸ hz)) hφc h0
    have h1 : ((q + r : ℚ) : K) = 0 := by
      push_cast
      linear_combination hcr - hcq
    exact (add_pos_of_nonneg_of_pos hq hr).ne' (Rat.cast_eq_zero.1 h1)

end FurtherTheory.GinzburgKazhdan.Generation
