/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Action
import Canon.Lemmas.KTheory.Banach.ZeroAtInftyLift
import Mathlib.Topology.CompactOpen

/-!
# Maps between algebras of functions vanishing at infinity

The algebra maps that change the values, evaluate at a point, extend by zero from an open
subspace, or precompose with a continuous map of compact spaces, together with their
compatibility with the actions by values.

## Main results

* `ZeroAtInftyContinuousMap.mapValues`: the map induced by a continuous map of algebras.
* `ZeroAtInftyContinuousMap.extendByZero`: the extension by zero from an open subspace.
* `ZeroAtInftyContinuousMap.exists_extendByZero_eq`: the functions that vanish off the open
  subspace are the extensions.
* `ZeroAtInftyContinuousMap.continuous_of_uncurry`: families over a compact space.
-/

open scoped ZeroAtInfty Topology
open Filter Function Set

namespace ZeroAtInftyContinuousMap

variable {X Y U A B : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace U]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]

section MapValues

variable (X) (f : A →ₙₐ[ℂ] B) (hf : Continuous f)

/-- The map on functions induced by a continuous map of algebras, by the values. -/
noncomputable def mapValues : C₀(X, A) →ₙₐ[ℂ] C₀(X, B) where
  toFun φ := ⟨⟨fun x => f (φ x), hf.comp (map_continuous φ)⟩,
    (hf.tendsto' 0 0 (map_zero f)).comp (zero_at_infty φ)⟩
  map_smul' c φ := by ext x; simp
  map_zero' := by ext x; simp
  map_add' φ ψ := by ext x; simp
  map_mul' φ ψ := by ext x; simp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The values of the induced map. -/
@[simp]
theorem mapValues_apply (φ : C₀(X, A)) (x : X) : mapValues X f hf φ x = f (φ x) := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The induced map is continuous. -/
theorem continuous_mapValues : Continuous (mapValues X f hf) := by
  let f' : A →L[ℂ] B :=
    { toFun := f
      map_add' := map_add f
      map_smul' := map_smul f
      cont := hf }
  refine AddMonoidHomClass.continuous_of_bound (mapValues X f hf) ‖f'‖ fun φ => ?_
  exact norm_le_of_forall (by positivity) fun x => (f'.le_opNorm (φ x)).trans <|
    mul_le_mul_of_nonneg_left (φ.norm_apply_le_norm x) (norm_nonneg _)

end MapValues

/-- The evaluation at a point, as a map of algebras. -/
noncomputable def evalHom (x : X) : C₀(X, A) →ₙₐ[ℂ] A where
  toFun φ := φ x
  map_smul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The value of the evaluation. -/
@[simp]
theorem evalHom_apply (x : X) (φ : C₀(X, A)) : evalHom x φ = φ x := rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The evaluation is continuous. -/
theorem continuous_evalHom (x : X) : Continuous (evalHom (A := A) x) :=
  AddMonoidHomClass.continuous_of_bound (evalHom x) 1 fun φ => by
    simpa using φ.norm_apply_le_norm x

section Compact

variable [CompactSpace X]

/-- The precomposition with a continuous map from a compact space. -/
noncomputable def precomp (φ : C(X, Y)) : C₀(Y, A) →ₙₐ[ℂ] C₀(X, A) where
  toFun f := ⟨⟨fun x => f (φ x), (map_continuous f).comp φ.continuous⟩, by
    rw [cocompact_eq_bot]
    exact tendsto_bot⟩
  map_smul' c f := by ext x; simp
  map_zero' := by ext x; simp
  map_add' f g := by ext x; simp
  map_mul' f g := by ext x; simp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of the precomposition. -/
@[simp]
theorem precomp_apply (φ : C(X, Y)) (f : C₀(Y, A)) (x : X) : precomp φ f x = f (φ x) := rfl

variable (X)

/-- The constant functions on a compact space. -/
noncomputable def constHom : A →ₙₐ[ℂ] C₀(X, A) where
  toFun a := ⟨⟨fun _ => a, continuous_const⟩, by
    rw [cocompact_eq_bot]
    exact tendsto_bot⟩
  map_smul' c a := by ext x; simp
  map_zero' := by ext x; simp
  map_add' a b := by ext x; simp
  map_mul' a b := by ext x; simp

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The values of a constant function. -/
@[simp]
theorem constHom_apply (a : A) (x : X) : constHom X a x = a := rfl

variable {X}

omit [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A family of functions on a compact space that is jointly continuous is continuous for the
norm of the supremum. -/
theorem continuous_of_uncurry (F : Y → C₀(X, A))
    (hF : Continuous fun q : Y × X => F q.1 q.2) : Continuous F := by
  let F' : Y → C(X, A) := fun y => (F y).toContinuousMap
  have hF' : Continuous F' := ContinuousMap.continuous_of_continuous_uncurry _ hF
  refine continuous_iff_continuousAt.2 fun y => ?_
  rw [ContinuousAt, tendsto_iff_tendstoUniformly]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.1 (hF'.tendsto y)

end Compact

section Extend

variable [T2Space X] {e : U → X}

omit [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [T2Space X] in
/-- A function that vanishes at infinity is small outside a compact set. -/
theorem exists_isCompact_forall_norm_lt (φ : C₀(X, A)) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : Set X, IsCompact K ∧ ∀ x ∉ K, ‖φ x‖ < ε := by
  obtain ⟨K, hK, h⟩ := mem_cocompact.1 ((zero_at_infty φ) (Metric.ball_mem_nhds 0 hε))
  exact ⟨K, hK, fun x hx => by simpa using h hx⟩

omit [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The extension by zero of a function vanishing at infinity on an open subspace is
continuous. -/
theorem continuous_extend (he : Topology.IsOpenEmbedding e) (φ : C₀(U, A)) :
    Continuous (extend e φ 0) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : x ∈ range e
  · obtain ⟨u, rfl⟩ := hx
    rw [← he.continuousAt_iff]
    have h : extend e φ 0 ∘ e = φ := funext fun v => he.injective.extend_apply _ _ v
    rw [h]
    exact (map_continuous φ).continuousAt
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK, hKφ⟩ := exists_isCompact_forall_norm_lt φ hε
    have hx0 : extend e φ 0 x = 0 := extend_apply' _ _ _ hx
    filter_upwards [((hK.image he.continuous).isClosed.isOpen_compl).mem_nhds
      (fun h => hx (image_subset_range e K h))] with y hy
    rw [hx0, dist_zero_right]
    by_cases hy' : y ∈ range e
    · obtain ⟨v, rfl⟩ := hy'
      rw [he.injective.extend_apply]
      exact hKφ v fun hv => hy ⟨v, hv, rfl⟩
    · rw [extend_apply' _ _ _ hy']
      simpa using hε

omit [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [T2Space X] in
/-- The extension by zero vanishes at infinity. -/
theorem tendsto_extend_cocompact (he : Topology.IsOpenEmbedding e) (φ : C₀(U, A)) :
    Tendsto (extend e φ 0) (cocompact X) (𝓝 0) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨K, hK, hKφ⟩ := exists_isCompact_forall_norm_lt φ hε
  refine mem_cocompact.2 ⟨e '' K, hK.image he.continuous, fun y hy => ?_⟩
  simp only [mem_ofPred_eq, dist_zero_right]
  by_cases hy' : y ∈ range e
  · obtain ⟨v, rfl⟩ := hy'
    rw [he.injective.extend_apply]
    exact hKφ v fun hv => hy ⟨v, hv, rfl⟩
  · rw [extend_apply' _ _ _ hy']
    simpa using hε

/-- The extension by zero from an open subspace, as a map of algebras. -/
noncomputable def extendByZero (he : Topology.IsOpenEmbedding e) : C₀(U, A) →ₙₐ[ℂ] C₀(X, A) where
  toFun φ := ⟨⟨extend e φ 0, continuous_extend he φ⟩, tendsto_extend_cocompact he φ⟩
  map_smul' c φ := by
    ext x
    by_cases hx : x ∈ range e
    · obtain ⟨u, rfl⟩ := hx
      simp [he.injective.extend_apply]
    · simp [extend_apply' _ _ _ hx]
  map_zero' := by
    ext x
    by_cases hx : x ∈ range e
    · obtain ⟨u, rfl⟩ := hx
      simp [he.injective.extend_apply]
    · simp [extend_apply' _ _ _ hx]
  map_add' φ ψ := by
    ext x
    by_cases hx : x ∈ range e
    · obtain ⟨u, rfl⟩ := hx
      simp [he.injective.extend_apply]
    · simp [extend_apply' _ _ _ hx]
  map_mul' φ ψ := by
    ext x
    by_cases hx : x ∈ range e
    · obtain ⟨u, rfl⟩ := hx
      simp [he.injective.extend_apply]
    · simp [extend_apply' _ _ _ hx]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The extension by zero on the open subspace. -/
@[simp]
theorem extendByZero_apply (he : Topology.IsOpenEmbedding e) (φ : C₀(U, A)) (u : U) :
    extendByZero he φ (e u) = φ u :=
  he.injective.extend_apply _ _ u

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The extension by zero outside the open subspace. -/
theorem extendByZero_eq_zero (he : Topology.IsOpenEmbedding e) (φ : C₀(U, A)) {x : X}
    (hx : x ∉ range e) : extendByZero he φ x = 0 :=
  extend_apply' _ _ _ hx

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The extension by zero is injective. -/
theorem extendByZero_injective (he : Topology.IsOpenEmbedding e) :
    Injective (extendByZero (A := A) he) := fun φ ψ h =>
  ext fun u => by rw [← extendByZero_apply he φ u, h, extendByZero_apply]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The extension by zero is continuous. -/
theorem continuous_extendByZero (he : Topology.IsOpenEmbedding e) :
    Continuous (extendByZero (A := A) he) := by
  refine AddMonoidHomClass.continuous_of_bound (extendByZero he) 1 fun φ =>
    norm_le_of_forall (by positivity) fun x => ?_
  rw [one_mul]
  by_cases hx : x ∈ range e
  · obtain ⟨u, rfl⟩ := hx
    rw [extendByZero_apply]
    exact φ.norm_apply_le_norm u
  · simp [extendByZero_eq_zero he φ hx]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- A function that vanishes outside the open subspace is an extension by zero. -/
theorem exists_extendByZero_eq (he : Topology.IsOpenEmbedding e) {f : C₀(X, A)}
    (hf : ∀ x ∉ range e, f x = 0) : ∃ φ, extendByZero he φ = f := by
  refine ⟨⟨⟨f ∘ e, (map_continuous f).comp he.continuous⟩, ?_⟩, ext fun x => ?_⟩
  · refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨K, hK, hKf⟩ := exists_isCompact_forall_norm_lt f hε
    have hsub : K ∩ {x | ε ≤ ‖f x‖} ⊆ range e := fun x hx => by
      by_contra h
      have := hx.2
      simp [hf x h] at this
      linarith
    have hL : IsCompact (K ∩ {x | ε ≤ ‖f x‖}) :=
      hK.inter_right (isClosed_le continuous_const (map_continuous f).norm)
    refine mem_cocompact.2 ⟨_, he.isInducing.isCompact_preimage' hL hsub, fun u hu => ?_⟩
    simp only [mem_ofPred_eq, dist_zero_right]
    by_contra h
    exact hu ⟨by_contra fun hK' => h (hKf _ hK'), not_lt.1 h⟩
  · by_cases hx : x ∈ range e
    · obtain ⟨u, rfl⟩ := hx
      rw [extendByZero_apply]
      rfl
    · rw [extendByZero_eq_zero he _ hx, hf x hx]

end Extend

end ZeroAtInftyContinuousMap

namespace KTheory.AlgAction

open ZeroAtInftyContinuousMap

variable {G : Type*} [Group G] [TopologicalSpace G] {X Y U A B : Type*} [TopologicalSpace X]
  [TopologicalSpace Y] [TopologicalSpace U]
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  [NonUnitalNormedRing B] [NormedSpace ℂ B] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B]
  {α : AlgAction G A} {β : AlgAction G B}

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] [IsScalarTower ℂ B B] [SMulCommClass ℂ B B] in
/-- The map by the values of an equivariant map is equivariant. -/
theorem IsEquivariant.mapValues {f : A →ₙₐ[ℂ] B} (hf : α.IsEquivariant β f) (hc : Continuous f) :
    (α.zeroAtInfty X).IsEquivariant (β.zeroAtInfty X)
      (ZeroAtInftyContinuousMap.mapValues X f hc) := fun g φ => by
  ext x
  simp [zeroAtInfty, hf g]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The evaluation is equivariant. -/
theorem isEquivariant_evalHom (x : X) :
    (α.zeroAtInfty X).IsEquivariant α (evalHom x) := fun _ _ => rfl

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The precomposition is equivariant. -/
theorem isEquivariant_precomp [CompactSpace X] (φ : C(X, Y)) :
    (α.zeroAtInfty Y).IsEquivariant (α.zeroAtInfty X) (precomp φ) := fun g f => by
  ext x
  simp [zeroAtInfty]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The inclusion of the constant functions is equivariant. -/
theorem isEquivariant_constHom [CompactSpace X] :
    α.IsEquivariant (α.zeroAtInfty X) (constHom X) := fun g a => by
  ext x
  simp [zeroAtInfty]

omit [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] in
/-- The extension by zero is equivariant. -/
theorem isEquivariant_extendByZero [T2Space X] {e : U → X} (he : Topology.IsOpenEmbedding e) :
    (α.zeroAtInfty U).IsEquivariant (α.zeroAtInfty X) (extendByZero he) := fun g φ => by
  ext x
  simp only [zeroAtInfty, mapZeroAtInfty_apply]
  by_cases hx : x ∈ Set.range e
  · obtain ⟨u, rfl⟩ := hx
    simp
  · simp [extendByZero_eq_zero he _ hx]

end KTheory.AlgAction
