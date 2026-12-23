/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AdaptedDecomposition
import Canon.Lemmas.Lie.CompactStrata.Exists
import Canon.Lemmas.Lie.CompactStrata.RootForms
import Canon.Lemmas.RootSystem.Components
import Canon.Lemmas.RootSystem.HighestExists

/-!
# The simple factors of a simply connected compact form

Every simply connected compact group of unitary matrices has a decomposition into simple
factors.  Every such decomposition is that of a frame: Chevalley generators with the simple
coroots as their `h`, in whose coordinates the roots are those of the factors and the alcove is
the product of the alcoves of the factors.

## Main results

* `KTheory.ConjugationTwisting.exists_isFactorDecomposition`: the existence.
* `KTheory.ConjugationTwisting.IsAdaptedDecomposition.exists_isCompactFrame`: the frame.
* `KTheory.ConjugationTwisting.mem_alcove_iff_of_cartan`: the walls of the alcove.
-/

noncomputable section

open Module LieAlgebra LieAlgebra.IsKilling QuantumGroup
open scoped Matrix.Norms.L2Operator

namespace KTheory.ConjugationTwisting

variable {n : Type*} [Fintype n] [DecidableEq n] {L : Type*} [LieRing L] [LieAlgebra ℂ L]
  [IsKilling ℂ L] [FiniteDimensional ℂ L] {G : Subgroup (Matrix.unitaryGroup n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]
  [LieModule.IsTriangularizable ℂ H L]

/-- **The simple factors exist.** -/
theorem exists_isFactorDecomposition (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    ∃ (H : LieSubalgebra ℂ L) (_ : H.IsCartanSubalgebra)
      (_ : LieModule.IsTriangularizable ℂ H L) (b : (rootSystem H).Base) (r : ℕ) (N : Fin r → ℕ)
      (C : ∀ j, CartanDatum (Fin (N j))) (e : (Σ j, Fin (N j)) ≃ ↥b.support),
      IsAdaptedDecomposition G φ H b C e := by
  classical
  obtain ⟨H, hH, b₀, B, τ, hA, hBh, hF⟩ := LieStrata.exists_isCompactFrame hG
  obtain ⟨C, hC, hfin⟩ := B.exists_cartanDatum
  obtain ⟨r, N, e, hind, hzero⟩ := C.exists_sigma_isIndecomposable
  have hpair : ∀ x y : b₀.support,
      (rootSystem H).pairing (x : H.root) (y : H.root) = (C.cartan y x : ℂ) :=
    fun x y => by
      rw [← hC x y, hA]
      simpa using (b₀.algebraMap_cartanMatrixIn_apply ℤ x y).symm
  refine ⟨H, hH, inferInstance, b₀, r, N,
    fun j => C.comap (fun i => e ⟨j, i⟩) (e.injective.comp sigma_mk_injective), e,
    ⟨fun j => hfin.comap _ _, hind, fun j i i' => hpair _ _, fun j j' i i' hne => ?_⟩,
    fun x => ?_⟩
  · rw [hpair, hzero j j' i i' hne, Int.cast_zero]
  · have h := hF.torusDir_mem (Pi.single (e x) 1)
    rw [LieStrata.torusDir, map_smul] at h
    convert h using 2
    congr 1
    simp [LieStrata.cartanVec, Pi.single_apply, hBh]

variable {b : (rootSystem H).Base} {J : Type*} [Fintype J] {I : J → Type*} [∀ j, Fintype (I j)]
  {C : ∀ j, CartanDatum (I j)} {e : (Σ j, I j) ≃ ↥b.support}

/-- **The frame of a decomposition**: Chevalley generators with the simple coroots as their `h`
and the orthogonal sum of the Cartan matrices of the factors. -/
theorem IsAdaptedDecomposition.exists_isCompactFrame (h : IsAdaptedDecomposition G φ H b C e)
    (hG : IsSimplyConnectedCompactForm (matrixSubmonoid G) φ) :
    ∃ (B : LieAlgebra.Basis (Σ j, I j) H) (τ : L →ₛₗ[starRingEnd ℂ] L),
      LieStrata.IsCompactFrame (matrixSubmonoid G) φ B τ ∧
        (∀ x, B.h x = (((rootSystem H).coroot (e x : H.root) : H) : L)) ∧
        (∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i) ∧
        ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0 := by
  classical
  obtain ⟨τ, hlie, hinv, hmem, hdef⟩ := LieStrata.exists_conjugation hG
  obtain ⟨B₀, hA, hBh⟩ := exists_basis_cartanMatrix_coroot b
  have hh : ∀ i, τ (B₀.h i) = -B₀.h i := fun i => by
    obtain ⟨x, rfl⟩ := e.surjective i
    obtain ⟨v, hv, hvφ⟩ := (hmem _).1 (h.coroot_mem x)
    rw [← map_smul] at hvφ
    rw [hG.injective hvφ, LinearMap.map_smulₛₗ, ← eq_inv_smul_iff₀ (by simp)] at hv
    rw [hBh]
    refine hv.trans ?_
    rw [smul_smul, ← neg_one_smul ℂ]
    congr 1
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg, inv_neg]
    rw [neg_mul, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  obtain ⟨B, hBA, hBBh, hF⟩ := LieStrata.exists_isCompactFrame_of_conj_h hG B₀ τ hlie hinv hmem hdef hh
  have hpair : ∀ x y, (B.A (e x) (e y) : ℂ) =
      (rootSystem H).pairing (e x : H.root) (e y : H.root) := fun x y => by
    rw [hBA, hA]
    simpa using b.algebraMap_cartanMatrixIn_apply ℤ (e x) (e y)
  let B' : LieAlgebra.Basis (Σ j, I j) H :=
    { A := B.A.submatrix e e
      h := B.h ∘ e
      e := B.e ∘ e
      f := B.f ∘ e
      cartan_eq_lieSpan := by
        rw [Set.range_comp, e.range_eq_univ, Set.image_univ]
        exact B.cartan_eq_lieSpan
      span_ef := by
        rw [Set.range_comp, Set.range_comp, e.range_eq_univ, Set.image_univ, Set.image_univ]
        exact B.span_ef
      linInd := B.linInd.comp _ e.injective
      nondegen := Matrix.nondegenerate_iff_det_ne_zero.2 (by
        rw [Matrix.det_submatrix_equiv_self]
        exact Matrix.nondegenerate_iff_det_ne_zero.1 B.nondegen)
      sl2 := fun i => B.sl2 (e i)
      lie_h_h := fun i j => B.lie_h_h (e i) (e j)
      lie_h_e := fun i j => B.lie_h_e (e i) (e j)
      lie_h_f := fun i j => B.lie_h_f (e i) (e j)
      lie_e_f_ne := fun i j hij => B.lie_e_f_ne (e i) (e j) (e.injective.ne hij) }
  refine ⟨B', τ, ⟨hF.isCompactForm, hlie, hinv, fun i => hF.conj_h (e i),
    fun i => hF.conj_e (e i), fun i => hF.conj_f (e i), hmem⟩, fun x => ?_, fun j i i' => ?_,
    fun j j' i i' hne => ?_⟩
  · show B.h (e x) = _
    rw [congrFun hBBh, hBh]
    rfl
  · have h1 := hpair ⟨j, i⟩ ⟨j, i'⟩
    rw [h.pairing_eq] at h1
    exact_mod_cast h1
  · have h1 := hpair ⟨j, i⟩ ⟨j', i'⟩
    rw [h.pairing_eq_zero j' j i' i hne.symm] at h1
    exact_mod_cast h1

omit [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] in
/-- The roots in the coordinates of a frame whose matrix is the orthogonal sum of those of the
factors. -/
theorem mem_rootForms_iff_of_cartan {B : LieAlgebra.Basis (Σ j, I j) H}
    {S : Submonoid (Matrix n n ℂ)} {τ : L →ₛₗ[starRingEnd ℂ] L}
    (hF : LieStrata.IsCompactFrame S φ B τ)
    (hsame : ∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i)
    (hother : ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0) {α : Dual ℝ ((Σ j, I j) → ℝ)} :
    α ∈ LieStrata.rootForms B ↔ ∃ j, ∃ β ∈ (C j).roots,
      ∀ x, α x = ∑ i, x ⟨j, i⟩ * ((C j).toWeight β i : ℝ) := by
  classical
  obtain ⟨D, hD, -⟩ := B.exists_cartanDatum
  have hs : ∀ j i i', D.cartan ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i i' := fun j i i' => by
    rw [← hD, hsame]
  have ho : ∀ j j' i i', j ≠ j' → D.cartan ⟨j, i⟩ ⟨j', i'⟩ = 0 := fun j j' i i' hne => by
    rw [← hD, hother _ _ _ _ hne.symm]
  have hval : ∀ j β x, LieStrata.rootForm B (Function.extend (Sigma.mk j) β 0) x =
      ∑ i, x ⟨j, i⟩ * ((C j).toWeight β i : ℝ) := fun j β x => by
    rw [LieStrata.rootForm_apply_toWeight hD, CartanDatum.toWeight_extend_sigmaMk D C hs ho]
    refine (Fintype.sum_of_injective (Sigma.mk j) sigma_mk_injective _ _ (fun y hy => ?_)
      fun i => ?_).symm
    · simp [Function.extend_apply' _ _ _ fun ⟨i', h'⟩ => hy ⟨i', h'⟩]
    · rw [sigma_mk_injective.extend_apply]
  rw [hF.mem_rootForms_iff hD, CartanDatum.roots_sigma D C hs ho]
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨j, β, hβ, rfl⟩, rfl⟩
    exact ⟨j, β, hβ, hval j β⟩
  · rintro ⟨j, β, hβ, hα⟩
    exact ⟨_, ⟨j, β, hβ, rfl⟩, LinearMap.ext fun x => by rw [hval, hα]⟩

omit [H.IsCartanSubalgebra] [LieModule.IsTriangularizable ℂ H L] in
/-- **The walls of the alcove**: the simple roots of the factors are not negative and the highest
root of each factor is at most one. -/
theorem mem_alcove_iff_of_cartan [∀ j, DecidableEq (I j)] [DecidableEq J]
    {B : LieAlgebra.Basis (Σ j, I j) H} {S : Submonoid (Matrix n n ℂ)}
    {τ : L →ₛₗ[starRingEnd ℂ] L} (hF : LieStrata.IsCompactFrame S φ B τ)
    (hfin : ∀ j, (C j).IsFiniteType) (hind : ∀ j, (C j).IsIndecomposable)
    (hsame : ∀ j i i', B.A ⟨j, i⟩ ⟨j, i'⟩ = (C j).cartan i' i)
    (hother : ∀ j j' i i', j ≠ j' → B.A ⟨j, i⟩ ⟨j', i'⟩ = 0) {x : (Σ j, I j) → ℝ} :
    x ∈ hF.alcoveSystem.alcove ↔
      (∀ j i, 0 ≤ ∑ i', x ⟨j, i'⟩ * ((C j).cartan i' i : ℝ)) ∧
        ∀ j, ∑ i, x ⟨j, i⟩ * ((C j).toWeight (C j).highestRoot i : ℝ) ≤ 1 := by
  have hsimple : ∀ j i, hF.alcoveSystem.simple ⟨j, i⟩ x =
      ∑ i', x ⟨j, i'⟩ * ((C j).cartan i' i : ℝ) := fun j i => by
    show LieStrata.rootForm B (Pi.single ⟨j, i⟩ 1) x = _
    rw [LieStrata.rootForm_apply]
    refine (Fintype.sum_of_injective (Sigma.mk j) sigma_mk_injective _ _ (fun y hy => ?_)
      fun i' => ?_).symm
    · obtain ⟨j', i'⟩ := y
      have hne : j ≠ j' := fun h' => hy ⟨h'.symm ▸ i', by subst h'; rfl⟩
      simp [Pi.single_apply, hother _ _ _ _ hne]
    · simp [Pi.single_apply, hsame]
  show (∀ y, 0 ≤ hF.alcoveSystem.simple y x) ∧ (∀ α ∈ LieStrata.rootForms B, α x ≤ 1) ↔ _
  simp only [Sigma.forall, hsimple]
  refine and_congr_right fun hdom => ⟨fun hle j => ?_, fun hle α hα => ?_⟩
  · classical
    have hmem := ((hfin j).isGreatest_highestRoot (hind j)).1
    let α : Dual ℝ ((Σ j, I j) → ℝ) :=
      ∑ i, ((C j).toWeight (C j).highestRoot i : ℝ) • LinearMap.proj ⟨j, i⟩
    have hα : ∀ y, α y = ∑ i, y ⟨j, i⟩ * ((C j).toWeight (C j).highestRoot i : ℝ) := fun y => by
      simp [α, mul_comm]
    exact hα x ▸ hle α ((mem_rootForms_iff_of_cartan hF hsame hother).2 ⟨j, _, hmem, hα⟩)
  · obtain ⟨j, β, hβ, hαx⟩ := (mem_rootForms_iff_of_cartan hF hsame hother).1 hα
    have key : ∀ γ : I j → ℤ, ∑ i, x ⟨j, i⟩ * ((C j).toWeight γ i : ℝ) =
        ∑ i', (γ i' : ℝ) * ∑ i, x ⟨j, i⟩ * ((C j).cartan i i' : ℝ) := fun γ => by
      simp only [CartanDatum.toWeight_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i' _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hαx]
    refine le_trans ?_ (hle j)
    rw [key, key]
    exact Finset.sum_le_sum fun i' _ => mul_le_mul_of_nonneg_right
      (Int.cast_le.2 (((hfin j).isGreatest_highestRoot (hind j)).2 hβ i')) (hdom j i')

end KTheory.ConjugationTwisting
