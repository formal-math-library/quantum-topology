/-
Existence, uniqueness and purity of product states.
-/
import Canon.Analysis.CStarAlgebra.Representation
import Canon.Lemmas.Analysis.CStarAlgebra.States
import Canon.Lemmas.Quantum.Lattice.LimitStates
import Canon.Lemmas.Quantum.Lattice.LocalUnits
import Canon.Published.QuantumLattice.ProductState

/-!
# Pure product states

For every family of unit vectors, one at every site, there is exactly one product state. It is the
state of value one on the products of the projections onto these vectors, and it is pure.

## Main results

* `Published.QuantumLattice.isPureProductState_iff`: the characterisation by the projections.
* `Published.QuantumLattice.existsUnique_isPureProductState`: existence and uniqueness.
* `Published.QuantumLattice.IsPureProductState.isPureState`: purity.
* `Published.QuantumLattice.IsPureProductState.apply_mul`: values at products over disjoint regions.
* `Published.QuantumLattice.IsPureProductState.apply_onSite`: invariance under on-site symmetries.
-/

open Quantum.Lattice Matrix
open scoped ComplexOrder

namespace Published.QuantumLattice

universe u

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {Λ : Finset V}

section ProductOp

/-- Scalars come out of a product operator. -/
theorem productOp_smul (c : Λ → ℂ) (u : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productOp (fun x => c x • u x) = (∏ x, c x) • productOp u := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, show opMatrix ((∏ x, c x) • productOp u) =
    (∏ x, c x) • opMatrix (productOp u) from map_smul _ _ _, Matrix.smul_apply, opMatrix_productOp]
  simp [Finset.prod_mul_distrib]

/-- The single-entry operators are product operators. -/
theorem matrixUnit_eq_productOp (u v : ∀ x : Λ, Fin (d x)) :
    matrixUnit Λ u v = productOp fun x => Matrix.single (u x) (v x) 1 := by
  refine opMatrix_injective (Matrix.ext fun a b => ?_)
  rw [opMatrix_productOp, opMatrix_matrixUnit]
  simp only [Matrix.single_apply, Fintype.prod_boole, funext_iff, ← forall_and]

end ProductOp

/-- The projection onto the product of the vectors `ξ x` over the sites of a volume. -/
noncomputable def productProj (ξ : ∀ x, EuclideanSpace ℂ (Fin (d x))) (Λ : Finset V) :
    VolumeOp d Λ :=
  productOp fun x : Λ => vecMulVec (ξ x) (star (ξ x : Fin (d x) → ℂ))

variable {ξ : ∀ x, EuclideanSpace ℂ (Fin (d x))}

/-- The matrix of the projection onto the line of a unit vector. -/
theorem toEuclideanCLM_vecMulVec {n : ℕ} (v w : EuclideanSpace ℂ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℂ) (vecMulVec v (star (v : Fin n → ℂ))) w = inner ℂ v w • v := by
  refine WithLp.ofLp_injective 2 ?_
  rw [ofLp_toEuclideanCLM, vecMulVec_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm]
  simp

/-- The projection onto a unit vector turns an operator of one site into its value. -/
theorem vecMulVec_mul_mul_vecMulVec {n : ℕ} (v : EuclideanSpace ℂ (Fin n))
    (a : Matrix (Fin n) (Fin n) ℂ) :
    vecMulVec v (star (v : Fin n → ℂ)) * a * vecMulVec v (star (v : Fin n → ℂ)) =
      inner ℂ v (Matrix.toEuclideanCLM (𝕜 := ℂ) a v) • vecMulVec v (star (v : Fin n → ℂ)) := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, EuclideanSpace.inner_eq_star_dotProduct,
    ofLp_toEuclideanCLM, vecMulVec_smul, ← dotProduct_mulVec, dotProduct_comm]

/-- A product projection turns a product operator into the product of its values. -/
theorem productProj_mul_mul_productProj (a : ∀ x : Λ, Matrix (Fin (d x)) (Fin (d x)) ℂ) :
    productProj ξ Λ * productOp a * productProj ξ Λ =
      (∏ x : Λ, inner ℂ (ξ x) (Matrix.toEuclideanCLM (𝕜 := ℂ) (a x) (ξ x))) • productProj ξ Λ := by
  rw [productProj, productOp_mul, productOp_mul, ← productOp_smul]
  exact congrArg productOp (funext fun x => vecMulVec_mul_mul_vecMulVec _ _)

/-- The products of the projections onto unit vectors are projections. -/
theorem isStarProjection_productProj (h : ∀ x, ‖ξ x‖ = 1) (Λ : Finset V) :
    IsStarProjection (productProj ξ Λ) := by
  refine ⟨?_, ?_⟩
  · have := productProj_mul_mul_productProj (ξ := ξ) (Λ := Λ) fun _ => 1
    rw [productOp_one, mul_one] at this
    simpa [IsIdempotentElem, h] using this
  · rw [IsSelfAdjoint, productProj, star_productOp]
    refine congrArg productOp (funext fun x => ?_)
    rw [star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]

/-- The product projections are not zero. -/
theorem productProj_ne_zero (h : ∀ x, ‖ξ x‖ = 1) (Λ : Finset V) : productProj ξ Λ ≠ 0 := by
  intro h0
  have h1 : ∀ x, ∃ i, ξ x i ≠ 0 := fun x => by
    by_contra hx
    push Not at hx
    have : ξ x = 0 := by ext i; exact hx i
    simpa [this] using h x
  choose i hi using h1
  have h2 := congrFun₂ (congrArg opMatrix h0) (fun x : Λ => i x) (fun x : Λ => i x)
  rw [productProj, opMatrix_productOp] at h2
  simp [opMatrix, vecMulVec_apply, Finset.prod_eq_zero_iff, hi] at h2

/-- A product projection of a larger volume is below that of a smaller one. -/
theorem includeOp_productProj_mul (h : ∀ x, ‖ξ x‖ = 1) {X : Finset V} (hX : X ⊆ Λ) :
    includeOp hX (productProj ξ X) * productProj ξ Λ = productProj ξ Λ := by
  have h1 := productOp_eq_mul hX Finset.sdiff_subset Finset.disjoint_sdiff
    (Finset.union_sdiff_of_subset hX) fun x : Λ => vecMulVec (ξ x) (star (ξ x : Fin (d x) → ℂ))
  have h2 : includeOp hX (productProj ξ X) * includeOp hX (productProj ξ X) =
      includeOp hX (productProj ξ X) := by
    rw [← includeHom_apply, ← map_mul, (isStarProjection_productProj h X).isIdempotentElem.eq]
  rw [show productProj ξ Λ = includeOp hX (productProj ξ X) * _ from h1, ← mul_assoc, h2]

variable {A : Type u} [CStarAlgebra A] {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra d ι} {ω ω' : A →ₗ[ℂ] ℂ}

/-- The vectors of a product state are unit vectors. -/
theorem IsPureProductState.norm_eq_one (h : IsPureProductState hι ξ ω) (x : V) : ‖ξ x‖ = 1 := by
  have h1 := h.apply_productOp {x} fun _ => 1
  have h2 : ∏ y : ({x} : Finset V), inner ℂ (ξ y) (Matrix.toEuclideanCLM (𝕜 := ℂ) 1 (ξ y)) =
      ((‖ξ x‖ ^ 2 : ℝ) : ℂ) :=
    (Finset.prod_coe_sort {x} fun y => inner ℂ (ξ y) (Matrix.toEuclideanCLM (𝕜 := ℂ) 1 (ξ y))).trans
      (by simp)
  rw [productOp_one, map_one, h.isState.apply_one, h2] at h1
  have h3 : ‖ξ x‖ ^ 2 = 1 := by exact_mod_cast h1.symm
  exact (sq_eq_one_iff.1 h3).resolve_right (by linarith [norm_nonneg (ξ x)])

/-- A pure product state is a state that has value one on the products of the projections onto
the unit vectors. -/
theorem isPureProductState_iff : IsPureProductState hι ξ ω ↔
    (∀ x, ‖ξ x‖ = 1) ∧ CStarAlgebra.IsState ω ∧ ∀ X, ω (ι X (productProj ξ X)) = 1 := by
  refine ⟨fun h => ⟨h.norm_eq_one, h.isState, fun X => ?_⟩, fun ⟨h, hω, h1⟩ => ⟨hω, fun X a => ?_⟩⟩
  · rw [productProj, h.apply_productOp]
    refine Finset.prod_eq_one fun x _ => ?_
    rw [toEuclideanCLM_vecMulVec, inner_smul_right, inner_self_eq_norm_sq_to_K, h.norm_eq_one]
    simp
  · rw [hω.apply_corner ((isStarProjection_productProj h X).map (ι X)) (h1 X), ← map_mul, ← map_mul,
      productProj_mul_mul_productProj, map_smul, map_smul, h1, smul_eq_mul, mul_one]

/-- There is at most one product state of a family of unit vectors. -/
theorem IsPureProductState.eq (h : IsPureProductState hι ξ ω) (h' : IsPureProductState hι ξ ω') :
    ω = ω' := by
  have hc : ∀ {φ : A →ₗ[ℂ] ℂ}, CStarAlgebra.IsState φ → Continuous φ := fun hφ =>
    AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using hφ.norm_apply_le a
  refine LinearMap.coe_injective (Continuous.ext_on hι.dense (hc h.isState) (hc h'.isState) ?_)
  intro a ha
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 ha
  rw [eq_sum_opMatrix_smul_matrixUnit a]
  simp only [map_sum, map_smul, matrixUnit_eq_productOp, h.apply_productOp, h'.apply_productOp]

/-- A product projection turns every operator of the volume into a multiple of itself. -/
theorem exists_productProj_mul_mul_eq (a : VolumeOp d Λ) :
    ∃ z : ℂ, productProj ξ Λ * a * productProj ξ Λ = z • productProj ξ Λ := by
  have h : a ∈ (ℂ ∙ productProj ξ Λ).comap
      (LinearMap.mulLeftRight ℂ (productProj ξ Λ, productProj ξ Λ)) := by
    rw [eq_sum_opMatrix_smul_matrixUnit a]
    refine Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ ?_
    rw [Submodule.mem_comap, LinearMap.mulLeftRight_apply, matrixUnit_eq_productOp,
      productProj_mul_mul_productProj]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _)
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.1 (Submodule.mem_comap.1 h)
  exact ⟨z, hz.symm⟩

/-- A product state is multiplicative on an operator of a volume and anything commuting with the
product projection of the volume. -/
theorem IsPureProductState.apply_mul_of_commute (h : IsPureProductState hι ξ ω) (a : VolumeOp d Λ)
    {b : A} (hb : Commute (ι Λ (productProj ξ Λ)) b) : ω (ι Λ a * b) = ω (ι Λ a) * ω b := by
  obtain ⟨h0, hω, h1⟩ := isPureProductState_iff.1 h
  have hp := (isStarProjection_productProj h0 Λ).map (ι Λ)
  obtain ⟨z, hz⟩ := exists_productProj_mul_mul_eq (ξ := ξ) a
  have hza : ω (ι Λ a) = z := by
    rw [hω.apply_corner hp (h1 Λ), ← map_mul, ← map_mul, hz, map_smul, map_smul, h1, smul_eq_mul,
      mul_one]
  have e : ι Λ (productProj ξ Λ) * (ι Λ a * b) * ι Λ (productProj ξ Λ) =
      z • (ι Λ (productProj ξ Λ) * b * ι Λ (productProj ξ Λ)) :=
    calc _ = ι Λ (productProj ξ Λ * a * productProj ξ Λ) * b := by
          rw [mul_assoc, mul_assoc, ← hb.eq, map_mul, map_mul]; simp only [mul_assoc]
      _ = _ := by
          rw [hz, map_smul, smul_mul_assoc, mul_assoc, ← hb.eq, ← mul_assoc, ← map_mul,
            (isStarProjection_productProj h0 Λ).isIdempotentElem.eq]
  rw [hω.apply_corner hp (h1 Λ), e, map_smul, ← hω.apply_corner hp (h1 Λ), hza, smul_eq_mul]

/-- **A product state is multiplicative on the algebras of a set of sites and of the other sites.** -/
theorem IsPureProductState.apply_mul (h : IsPureProductState hι ξ ω) {Γ : Set V} {a b : A}
    (ha : a ∈ hι.regionAlgebra Γ) (hb : b ∈ hι.regionAlgebra Γᶜ) : ω (a * b) = ω a * ω b := by
  have hc : Continuous ω :=
    AddMonoidHomClass.continuous_of_bound _ 1 fun a => by simpa using h.isState.norm_apply_le a
  have hS : IsClosed {x | ω (x * b) = ω x * ω b} :=
    isClosed_eq (hc.comp (continuous_id.mul continuous_const)) (hc.mul continuous_const)
  refine hS.closure_subset_iff.2 (?_ : {x | ∃ (X : Finset V) (y : VolumeOp d X),
    (X : Set V) ⊆ Γ ∧ ι X y = x} ⊆ _) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  · rintro _ ⟨X, x, hX, rfl⟩
    exact h.apply_mul_of_commute x (hι.commute_of_mem_regionAlgebra disjoint_compl_right
      (hι.apply_mem_regionAlgebra hX _) hb)
  · obtain ⟨X, x, hX, hx⟩ := hι.exists_norm_sub_apply_lt ha hε
    exact ⟨ι X x, ⟨X, x, hX, rfl⟩, by rwa [dist_eq_norm]⟩

/-- **Every family of unit vectors has exactly one product state.** -/
theorem existsUnique_isPureProductState (hι : IsQuasiLocalAlgebra d ι) (h : ∀ x, ‖ξ x‖ = 1) :
    ∃! ω, IsPureProductState hι ξ ω := by
  have hp := isStarProjection_productProj h
  let K : Finset V → Set (WeakDual ℂ A) := fun X =>
    {φ | CStarAlgebra.IsState (WeakDual.toStrongDual φ).toLinearMap ∧ φ (ι X (productProj ξ X)) = 1}
  have hcl : ∀ X, IsClosed {φ : WeakDual ℂ A | φ (ι X (productProj ξ X)) = 1} := fun X =>
    isClosed_eq (WeakDual.eval_continuous _) continuous_const
  have hK : ∀ X, IsCompact (K X) := fun X => CStarAlgebra.isCompact_states.inter_right (hcl X)
  have hne : ∀ X, (K X).Nonempty := fun X => by
    have h0 : ι X (productProj ξ X) ≠ 0 := fun h0 =>
      productProj_ne_zero h X (hι.injective X (h0.trans (map_zero _).symm))
    have : Nontrivial A := ⟨_, _, h0⟩
    obtain ⟨φ, hφ, h1⟩ := CStarAlgebra.exists_state_apply_star_mul_self (ι X (productProj ξ X))
    refine ⟨StrongDual.toWeakDual φ, hφ, ?_⟩
    have hP := (hp X).map (ι X)
    have hn : ‖ι X (productProj ξ X)‖ = 1 := by
      have := CStarRing.norm_star_mul_self (x := ι X (productProj ξ X))
      rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq] at this
      exact (mul_eq_left₀ (norm_ne_zero_iff.2 h0)).1 this.symm
    rw [hP.isSelfAdjoint.star_eq, hP.isIdempotentElem.eq, hn] at h1
    simpa using h1
  have hanti : ∀ X Y, X ⊆ Y → K Y ⊆ K X := fun X Y hXY φ ⟨hφ, h1⟩ => by
    refine ⟨hφ, ?_⟩
    have h2 := hφ.apply_corner ((hp Y).map (ι Y)) h1 (ι X (productProj ξ X))
    rw [← hι.apply_includeOp hXY, mul_assoc, ← map_mul, includeOp_productProj_mul h, ← map_mul,
      (hp Y).isIdempotentElem.eq] at h2
    exact (congrArg φ (hι.apply_includeOp hXY _)).symm.trans (h2.trans h1)
  obtain ⟨φ, hφ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed K
    (fun X Y => ⟨X ∪ Y, hanti _ _ Finset.subset_union_left, hanti _ _ Finset.subset_union_right⟩)
    hne hK fun X => (hK X).isClosed
  rw [Set.mem_iInter] at hφ
  have h1 := isPureProductState_iff (hι := hι).2 ⟨h, (hφ ∅).1, fun X => (hφ X).2⟩
  exact ⟨_, h1, fun ω hω => hω.eq h1⟩

/-- **Product states of unit vectors are pure.** -/
theorem IsPureProductState.isPureState (h : IsPureProductState hι ξ ω) :
    CStarAlgebra.IsPureState ω := by
  refine ⟨h.isState, fun φ hφ ψ hψ hω => ?_⟩
  obtain ⟨h0, -, h1⟩ := isPureProductState_iff.1 h
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hω
  refine IsPureProductState.eq (isPureProductState_iff (hι := hι).2 ⟨h0, hφ, fun X => ?_⟩) h
  have hle : ∀ {χ : A →ₗ[ℂ] ℂ}, CStarAlgebra.IsState χ → (χ (ι X (productProj ξ X))).re ≤ 1 ∧
      (χ (ι X (productProj ξ X))).im = 0 := fun hχ => by
    have hp := ((isStarProjection_productProj h0 X).map (ι X)).one_sub
    have := Complex.nonneg_iff.1 (hχ.apply_star_mul_self_nonneg (1 - ι X (productProj ξ X)))
    rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq, map_sub, hχ.apply_one] at this
    simpa using this
  have h2 := congrArg Complex.re (h1 X)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, Complex.add_re, Complex.real_smul,
    Complex.re_ofReal_mul, Complex.one_re] at h2
  refine Complex.ext (le_antisymm (hle hφ).1 ?_) (hle hφ).2
  rw [Complex.one_re]
  nlinarith [(hle hψ).1]

section Invariant

variable {V : Type*} [DecidableEq V] {n : ℕ} {A : Type u} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp (fun _ => n) X →⋆ₐ[ℂ] A}
  {hι : IsQuasiLocalAlgebra (fun _ => n) ι} {ω : A →ₗ[ℂ] ℂ}
  {ξ : V → EuclideanSpace ℂ (Fin n)} {G : Type*} [Group G] {U : G →* Matrix.unitaryGroup (Fin n) ℂ}
  {β : G → A ≃⋆ₐ[ℂ] A} {Γ : Set V}

/-- A product state of common eigenvectors of the unitaries `U g` is invariant under their on-site
action on every set of sites. -/
theorem IsPureProductState.apply_onSite (h : IsPureProductState hι ξ ω)
    (hβ : hι.IsOnSiteAction U Γ β)
    (hU : ∀ g x, ∃ z : Circle, Matrix.toEuclideanCLM (𝕜 := ℂ) (U g : Matrix (Fin n) (Fin n) ℂ) (ξ x) =
      (z : ℂ) • ξ x) (g : G) (a : A) : ω (β g a) = ω a := by
  classical
  suffices h' : IsPureProductState hι ξ (ω.comp (β g).toAlgEquiv.toLinearMap) from
    LinearMap.congr_fun (h'.eq h) a
  refine ⟨⟨fun b => ?_, ?_⟩, fun X b => ?_⟩
  · show 0 ≤ ω (β g (star b * b))
    rw [map_mul, map_star]
    exact h.isState.apply_star_mul_self_nonneg _
  · show ω (β g 1) = 1
    rw [map_one, h.isState.apply_one]
  · show ω (β g (ι X (productOp b))) = _
    rw [hβ, star_productOp, productOp_mul, productOp_mul, h.apply_productOp]
    refine Finset.prod_congr rfl fun x _ => ?_
    split_ifs with hx
    · obtain ⟨z, hz⟩ := hU g⁻¹ x
      have hg : star (U g : Matrix (Fin n) (Fin n) ℂ) = (U g⁻¹ : Matrix (Fin n) (Fin n) ℂ) := by
        rw [map_inv]; rfl
      rw [map_mul, map_mul, hg, mul_apply_eq_comp, mul_apply_eq_comp, hz, map_smul, map_smul,
        inner_smul_right, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.star_eq_adjoint, ← map_star, hg, hz, inner_smul_left, ← mul_assoc,
        Complex.mul_conj]
      simp
    · simp

end Invariant

end Published.QuantumLattice
