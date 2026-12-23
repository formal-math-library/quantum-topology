/-
The largest slope of a vector bundle on the curve of a finite extension.
-/
import Canon.Lemmas.AlgebraicSet.FunctionField
import Canon.Lemmas.FurtherProofs.SemistableCriterion.CoverDegree
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.RingTheory.Trace.Basic
import Mathlib.Tactic.Qify

/-!
# Slopes on a finite extension

The largest slope of the subbundles of a vector bundle on a curve does not grow on the curve of a
finite extension.  On a Galois extension the subbundle of largest slope is unique, so it is stable
under the Galois group and comes from the curve below.

## Main results

* `CurveField.chi_comp_equiv`: the Euler characteristic after a permutation of the places.
* `CurveField.span_image_comap`: Galois descent of subspaces.
* `CurveField.bundleDegree_restrict_pull_le`: the largest slope.
-/

open AlgebraicSet Module

universe u

namespace CurveField

section Euler

variable {k K K' V : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [AddCommGroup V] [Module k V]

/-- The sums of a bounded and a constant function. -/
theorem mem_principalPart {L : Place k K → Submodule k V} {a : Place k K → V} :
    a ∈ principalPart L ↔ ∃ v, ∀ x, a x - v ∈ L x := by
  rw [principalPart, Submodule.mem_sup]
  constructor
  · rintro ⟨b, hb, _, ⟨v, rfl⟩, rfl⟩
    exact ⟨v, fun x => by simpa using mem_boundedAdeles.1 hb x⟩
  · rintro ⟨v, hv⟩
    exact ⟨fun x => a x - v, mem_boundedAdeles.2 hv, _, ⟨v, rfl⟩, funext fun x => by simp⟩

/-- **The Euler characteristic after a permutation of the places.** -/
theorem chi_comp_equiv (L : Place k K' → Submodule k V) (τ : Place k K ≃ Place k K') :
    chi (fun x => L (τ x)) = chi L := by
  let E : (Place k K' → V) ≃ₗ[k] Place k K → V := LinearEquiv.funCongrLeft k V τ
  have hA : (adeles L).map E.toLinearMap = adeles fun x => L (τ x) := by
    ext a
    rw [Submodule.mem_map_equiv, mem_adeles, mem_adeles]
    refine ⟨fun h => (h.preimage τ.injective.injOn).subset fun x hx => ?_, fun h =>
      (h.preimage τ.symm.injective.injOn).subset fun x hx => ?_⟩
    · simpa [E] using hx
    · simpa [E] using hx
  have h1 : finrank k (H1 L) = finrank k (H1 fun x => L (τ x)) :=
    (Submodule.Quotient.equiv _ _ (E.ofSubmodules _ _ hA) (by
      ext a
      rw [Submodule.mem_map_equiv, Submodule.mem_comap, Submodule.mem_comap, mem_principalPart,
        mem_principalPart]
      refine exists_congr fun v => τ.surjective.forall.trans (forall_congr' fun x => ?_)
      have hx : E.symm a (τ x) = (a : Place k K → V) x := congrArg a.1 (τ.symm_apply_apply x)
      rw [Submodule.subtype_apply, E.ofSubmodules_symm_apply, hx]
      rfl)).finrank_eq
  rw [chi, chi, h1, H0, H0, τ.iInf_comp]

end Euler

section Coordinates

variable {K V n : Type*} (K' : Type*) [Field K] [Field K'] [Algebra K K'] [AddCommGroup V]
  [Module K V] [Fintype n]

/-- The coordinates in a basis, in an extension of the field. -/
noncomputable def coordMap (b : Basis n K V) : V →ₗ[K] n → K' :=
  (Algebra.linearMap K K').compLeft n ∘ₗ b.equivFun.toLinearMap

/-- The coordinates. -/
@[simp]
theorem coordMap_apply (b : Basis n K V) (v : V) (i : n) :
    coordMap K' b v i = algebraMap K K' (b.repr v i) :=
  rfl

/-- The coordinates are an extension of scalars. -/
theorem isBaseChange_coordMap (b : Basis n K V) : IsBaseChange K' (coordMap K' b) := by
  classical
  exact .of_basis_apply b (Pi.basisFun K' n) fun i => funext fun j => by
    simp [Finsupp.single_apply, Pi.single_apply, eq_comm]

variable {K'}

/-- The conjugate of a subspace under an automorphism of the field. -/
def conjugate (σ : K' ≃ₐ[K] K') (U : Submodule K' (n → K')) : Submodule K' (n → K') where
  carrier := {v | σ ∘ v ∈ U}
  add_mem' {v w} hv hw := by
    have h : σ ∘ (v + w) = σ ∘ v + σ ∘ w := funext fun i => map_add σ _ _
    rw [Set.mem_ofPred_eq, h]
    exact U.add_mem hv hw
  zero_mem' := by
    have h : σ ∘ (0 : n → K') = 0 := funext fun i => map_zero σ
    rw [Set.mem_ofPred_eq, h]
    exact U.zero_mem
  smul_mem' c v hv := by
    have h : σ ∘ (c • v) = σ c • (σ ∘ v) := funext fun i => map_mul σ _ _
    rw [Set.mem_ofPred_eq, h]
    exact U.smul_mem _ hv

omit [Fintype n] in
/-- Membership in the conjugate. -/
theorem mem_conjugate {σ : K' ≃ₐ[K] K'} {U : Submodule K' (n → K')} {v : n → K'} :
    v ∈ conjugate σ U ↔ σ ∘ v ∈ U :=
  Iff.rfl

/-- **Galois descent**: a subspace that contains its conjugates comes from below. -/
theorem span_image_comap [FiniteDimensional K K'] [IsGalois K K'] (b : Basis n K V)
    {U : Submodule K' (n → K')} (hU : ∀ σ : K' ≃ₐ[K] K', ∀ u ∈ U, σ ∘ u ∈ U) :
    Submodule.span K' (coordMap K' b '' ((U.restrictScalars K).comap (coordMap K' b))) = U := by
  refine le_antisymm (Submodule.span_le.2 ?_) fun u hu => ?_
  · rintro _ ⟨v, hv, rfl⟩
    exact hv
  let c := finBasis K K'
  let d := (Algebra.traceForm K K').dualBasis (traceForm_nondegenerate K K') c
  let t (j) : V := b.equivFun.symm fun i => Algebra.trace K K' (u i * c j)
  have ht (j i) : coordMap K' b (t j) i = algebraMap K K' (Algebra.trace K K' (u i * c j)) :=
    congrArg (fun f : n → K => algebraMap K K' (f i)) (b.equivFun.apply_symm_apply _)
  have hsum : u = ∑ j, d j • coordMap K' b (t j) := funext fun i => by
    rw [← d.sum_repr (u i), Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [LinearMap.BilinForm.dualBasis_repr_apply, Algebra.traceForm_apply, Pi.smul_apply, ht,
      Algebra.smul_def, smul_eq_mul, mul_comm]
  rw [hsum]
  refine sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t j, ?_, rfl⟩)
  have h : coordMap K' b (t j) = ∑ σ : K' ≃ₐ[K] K', σ ∘ (c j • u) := funext fun i => by
    simp [ht, trace_eq_sum_automorphisms, mul_comm]
  rw [SetLike.mem_coe, Submodule.mem_comap, Submodule.restrictScalars_mem, h]
  exact sum_mem fun σ _ => hU σ _ (U.smul_mem _ hu)

omit [Fintype n] in
/-- A subspace is isomorphic to its conjugates over the smaller field. -/
def conjugateEquiv (σ : K' ≃ₐ[K] K') (U : Submodule K' (n → K')) : U ≃ₗ[K] conjugate σ U where
  toFun u := ⟨σ.symm ∘ u, by
    rw [mem_conjugate, show σ ∘ σ.symm ∘ (u : n → K') = u from
      funext fun i => σ.apply_symm_apply _]
    exact u.2⟩
  invFun v := ⟨σ ∘ v, v.2⟩
  left_inv u := Subtype.ext (funext fun i => σ.apply_symm_apply _)
  right_inv v := Subtype.ext (funext fun i => σ.symm_apply_apply _)
  map_add' u v := Subtype.ext (funext fun i => map_add σ.symm _ _)
  map_smul' c u := Subtype.ext (funext fun i => map_smul σ.symm _ _)

end Coordinates

section Lattice

variable {k K K' V n : Type*} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [IsCurveField k K] [FiniteDimensional K K'] [IsAlgClosed k]
  [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V] [Fintype n]
  {L : Place k K → Submodule k V}

omit [IsScalarTower k K V] in
/-- The automorphisms permute the lattices of an inverse image. -/
theorem comp_mem_pull (b : Basis n K V) (σ : K' ≃ₐ[K] K') {y : Place k K'} {v : n → K'}
    (hv : v ∈ pull (coordMap K' b) L (y.comap (σ.restrictScalars k))) :
    σ ∘ v ∈ pull (coordMap K' b) L y := by
  have hy : below K (y.comap (σ.restrictScalars k)) = below K y :=
    Place.ext_ring (SetLike.ext fun f => by
      rw [mem_ring_below, mem_ring_below, Place.mem_comap_ring_iff, AlgEquiv.restrictScalars_apply,
        σ.commutes])
  induction hv using Submodule.span_induction with
  | zero =>
    rw [show σ ∘ (0 : n → K') = 0 from funext fun i => map_zero σ]
    exact zero_mem _
  | add v w _ _ hv hw =>
    rw [show σ ∘ (v + w) = σ ∘ v + σ ∘ w from funext fun i => map_add σ _ _]
    exact add_mem hv hw
  | smul c v _ hv =>
    rw [show σ ∘ (c • v) = c • (σ ∘ v) from funext fun i => map_smul (σ.restrictScalars k) c _]
    exact Submodule.smul_mem _ c hv
  | mem v hv =>
    obtain ⟨f, hf, v, hv, rfl⟩ := hv
    rw [hy] at hv
    rw [show σ ∘ (f • coordMap K' b v) = σ f • coordMap K' b v from funext fun i => by simp]
    exact smul_mem_pull ((Place.mem_comap_ring_iff _ _ _).1 hf) hv

/-- Conjugate subbundles of an inverse image have the same degree. -/
theorem bundleDegree_restrict_conjugate [FiniteDimensional K V] (hL : IsLatticeFamily L)
    (b : Basis n K V) (σ : K' ≃ₐ[K] K') (U : Submodule K' (n → K')) :
    finrank K' (conjugate σ U) = finrank K' U ∧
      bundleDegree (restrict (pull (coordMap K' b) L) (conjugate σ U)) =
        bundleDegree (restrict (pull (coordMap K' b) L) U) := by
  have := isCurveField_of_finiteDimensional k K K'
  have h : finrank K' (conjugate σ U) = finrank K' U := by
    have h := (conjugateEquiv σ U).finrank_eq
    rw [← finrank_mul_finrank K K' U, ← finrank_mul_finrank K K' (conjugate σ U)] at h
    exact (Nat.eq_of_mul_eq_mul_left finrank_pos h).symm
  let τ : Place k K' ≃ Place k K' :=
    { toFun := Place.comap (σ.restrictScalars k)
      invFun := Place.comap (σ.symm.restrictScalars k)
      left_inv y := Place.ext_ring (SetLike.ext fun f => by
        simp [Place.mem_comap_ring_iff])
      right_inv y := Place.ext_ring (SetLike.ext fun f => by
        simp [Place.mem_comap_ring_iff]) }
  have hL' := hL.pull (isBaseChange_coordMap K' b)
  refine ⟨h, ?_⟩
  rw [bundleDegree, bundleDegree, h, ← chi_comp_equiv _ τ,
    ← chi_congr (L' := fun y => restrict (pull (coordMap K' b) L) (conjugate σ U) (τ y))
      (hL'.restrict U).isFiniteFamily ((conjugateEquiv σ U).restrictScalars k)
      fun y u => ⟨fun hu => ?_, fun hu => ?_⟩]
  · have h1 : σ ∘ σ.symm ∘ (u : n → K') ∈ pull (coordMap K' b) L y := comp_mem_pull b σ hu
    rwa [show σ ∘ σ.symm ∘ (u : n → K') = u from funext fun i => σ.apply_symm_apply _] at h1
  · refine comp_mem_pull b σ.symm (y := τ y) ?_
    rw [show Place.comap (σ.symm.restrictScalars k) (τ y) = y from τ.symm_apply_apply y]
    exact hu

/-- The largest slope on a Galois extension. -/
theorem bundleDegree_restrict_pull_coordMap_le [CharZero k] [FiniteDimensional K V] [IsGalois K K']
    (hL : IsLatticeFamily L) (b : Basis n K V) {μ : ℚ}
    (h : ∀ W : Submodule K V, (bundleDegree (restrict L W) : ℚ) ≤ μ * finrank K W)
    (U : Submodule K' (n → K')) :
    (bundleDegree (restrict (pull (coordMap K' b) L) U) : ℚ) ≤
      finrank K K' * μ * finrank K' U := by
  have := isCurveField_of_finiteDimensional k K K'
  have hι := isBaseChange_coordMap K' b
  rcases subsingleton_or_nontrivial (n → K') with hn | hn
  · rw [Subsingleton.elim U ⊥, bundleDegree_restrict_bot, finrank_bot]
    simp
  obtain ⟨X, hX0, hX⟩ := exists_maximal_slope (hL.pull hι)
  have hX' (σ : K' ≃ₐ[K] K') (u) (hu : u ∈ X) : σ ∘ u ∈ X := by
    obtain ⟨h1, h2⟩ := bundleDegree_restrict_conjugate hL b σ.symm X
    refine (hX _).2 (by rw [h1, h2]) (mem_conjugate.2 ?_)
    rwa [show σ.symm ∘ σ ∘ u = u from funext fun i => σ.symm_apply_apply _]
  have hr : 0 < finrank K' X := Nat.pos_of_ne_zero fun h => hX0 (Submodule.finrank_eq_zero.1 h)
  set W := (X.restrictScalars K).comap (coordMap K' b)
  have h1 := bundleDegree_restrict_pull hL hι W
  have h2 : finrank K' (Submodule.span K' (coordMap K' b '' W)) = finrank K W := by
    simpa using finrank_eq_card_basis ((isBaseChange_subspaceMap hι W).basis (finBasis K W))
  rw [span_image_comap b hX'] at h1 h2
  have h3 := (hX U).1
  have h4 := mul_le_mul_of_nonneg_left (h W) (Nat.cast_nonneg (finrank K K') : (0 : ℚ) ≤ _)
  rw [h1] at h3
  refine le_of_mul_le_mul_right ?_ (Nat.cast_pos.2 hr : (0 : ℚ) < _)
  have h5 := mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (finrank K' U) : (0 : ℚ) ≤ _)
  rw [← h2] at h5
  qify at h3
  linarith

end Lattice

section Cover

variable {k K : Type*} {K' : Type u} [Field k] [Field K] [Field K'] [Algebra k K] [Algebra k K']
  [Algebra K K'] [IsScalarTower k K K'] [FiniteDimensional K K']

variable (k K K') in
/-- A finite extension lies in a Galois extension. -/
theorem exists_isGalois [CharZero K] : ∃ (K'' : Type u) (_ : Field K'') (_ : Algebra k K'')
    (_ : Algebra K K'') (_ : Algebra K' K''), IsScalarTower k K K'' ∧ IsScalarTower k K' K'' ∧
      IsScalarTower K K' K'' ∧ FiniteDimensional K K'' ∧ IsGalois K K'' := by
  let A := AlgebraicClosure K'
  have : Algebra.IsAlgebraic K A := Algebra.IsAlgebraic.trans K K' A
  have : IsAlgClosure K A := ⟨inferInstance, inferInstance⟩
  have : Normal K A := IsAlgClosure.normal K A
  let N := IntermediateField.normalClosure K K' A
  let _ : Algebra k N := ((algebraMap K N).comp (algebraMap k K)).toAlgebra
  have h : IsScalarTower k K N := .of_algebraMap_eq fun _ => rfl
  refine ⟨N, inferInstance, inferInstance, inferInstance, inferInstance, h, ?_, inferInstance,
    inferInstance, ⟨⟩⟩
  refine .of_algebraMap_eq fun c => ?_
  rw [IsScalarTower.algebraMap_apply k K N, IsScalarTower.algebraMap_apply k K K',
    ← IsScalarTower.algebraMap_apply K K' N]

variable [IsCurveField k K] [IsAlgClosed k] {V V' : Type*} [AddCommGroup V] [Module k V]
  [Module K V] [IsScalarTower k K V] [AddCommGroup V'] [Module k V'] [Module K V'] [Module K' V']
  [IsScalarTower k K' V'] [IsScalarTower K K' V'] [FiniteDimensional K V]
  {L : Place k K → Submodule k V} {ι : V →ₗ[K] V'}

/-- **The largest slope does not grow on a finite extension.** -/
theorem bundleDegree_restrict_pull_le [CharZero k] (hL : IsLatticeFamily L)
    (hι : IsBaseChange K' ι) {μ : ℚ}
    (h : ∀ W : Submodule K V, (bundleDegree (restrict L W) : ℚ) ≤ μ * finrank K W)
    (U : Submodule K' V') :
    (bundleDegree (restrict (pull ι L : Place k K' → Submodule k V') U) : ℚ) ≤
      finrank K K' * μ * finrank K' U := by
  have := isCurveField_of_finiteDimensional k K K'
  have : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  obtain ⟨K'', _, _, _, _, _, _, _, _, _⟩ := exists_isGalois k K K'
  have : FiniteDimensional K' K'' := .right K K' K''
  let b := finBasis K V
  have hι' := isBaseChange_coordMap K'' (hι.basis b)
  have h1 : (pull (coordMap K'' (hι.basis b)) (pull ι L) : Place k K'' → Submodule k _) =
      pull (coordMap K'' b) L := by
    rw [pull_pull]
    congr 1
    refine LinearMap.ext fun v => funext fun i => ?_
    rw [LinearMap.comp_apply, LinearMap.restrictScalars_apply, coordMap_apply,
      hι.basis_repr_comp_apply, ← IsScalarTower.algebraMap_apply, coordMap_apply]
  have : FiniteDimensional K' V' := Module.Finite.equiv hι.equiv
  have h2 := bundleDegree_restrict_pull (hL.pull hι) hι' U
  have h3 := bundleDegree_restrict_pull_coordMap_le (K' := K'') hL b h
    (Submodule.span K'' (coordMap K'' (hι.basis b) '' U))
  have h4 : finrank K'' (Submodule.span K'' (coordMap K'' (hι.basis b) '' U)) = finrank K' U := by
    simpa using finrank_eq_card_basis ((isBaseChange_subspaceMap hι' U).basis (finBasis K' U))
  rw [← h1, h2, h4, ← finrank_mul_finrank K K' K''] at h3
  refine le_of_mul_le_mul_left ?_ (Nat.cast_pos.2 finrank_pos : (0 : ℚ) < finrank K' K'')
  push_cast at h3
  linarith

end Cover

end CurveField
