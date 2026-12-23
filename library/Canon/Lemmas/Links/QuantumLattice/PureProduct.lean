/-
Pure states that are multiplicative across every region are product states of unit vectors.
-/
import Canon.Lemmas.Links.QuantumLattice.ProductState
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Pure states with the product property

A pure state of a quasi-local algebra that is multiplicative on the algebras of every region and of
its complement is the product state of a family of unit vectors. For the density matrix of a site
has an eigenvector, and the projection onto it can be moved from the left to the right of every
element inside the state. In a pure state such a projection has value zero or one.

## Main results

* `CStarAlgebra.IsPureState.apply_eq_one`: the values of such projections.
* `Published.QuantumLattice.exists_isPureProductState_iff`: the product states of unit vectors are
  the pure states with the product property.
-/

open scoped ComplexOrder

namespace CStarAlgebra

variable {A : Type*} [CStarAlgebra A]

/-- A projection that can be moved from the left to the right of every element inside a pure state
has value zero or one in it. -/
theorem IsPureState.apply_eq_one {ω : A →ₗ[ℂ] ℂ} (hω : IsPureState ω) {p : A}
    (hp : IsStarProjection p) (hc : ∀ a, ω (p * a) = ω (a * p)) (h0 : ω p ≠ 0) : ω p = 1 := by
  by_contra h1
  have key : ∀ {q : A}, IsStarProjection q → (∀ a, ω (q * a) = ω (a * q)) → ω q ≠ 0 →
      0 < ω q ∧ IsState ((ω q)⁻¹ • ω.comp (LinearMap.mulLeft ℂ q)) := fun {q} hq hc h0 => by
    have h : 0 < ω q := lt_of_le_of_ne (by
      have := hω.1.apply_star_mul_self_nonneg q
      rwa [hq.isSelfAdjoint.star_eq, hq.isIdempotentElem.eq] at this) h0.symm
    refine ⟨h, fun a => mul_nonneg (inv_nonneg.2 h.le) ?_, ?_⟩
    · have := hω.1.apply_star_mul_self_nonneg (a * q)
      rwa [star_mul, hq.isSelfAdjoint.star_eq, ← mul_assoc, ← hc, ← mul_assoc, ← mul_assoc,
        hq.isIdempotentElem.eq, mul_assoc] at this
    · simp [inv_mul_cancel₀ h0]
  obtain ⟨hpos, hφ⟩ := key hp hc h0
  have h1' : ω (1 - p) = 1 - ω p := by rw [map_sub, hω.1.apply_one]
  obtain ⟨hpos', hψ⟩ := key hp.one_sub (fun a => by simp [sub_mul, mul_sub, hc])
    (by rw [h1']; exact sub_ne_zero.2 (Ne.symm h1))
  have h2 := hω.2 hφ hψ ⟨(ω p).re, (ω (1 - p)).re, (Complex.pos_iff.1 hpos).1,
    (Complex.pos_iff.1 hpos').1, by rw [h1']; simp, LinearMap.ext fun a => ?_⟩
  · have := LinearMap.congr_fun h2 p
    simp [hp.isIdempotentElem.eq, inv_mul_cancel₀ h0] at this
    exact h1 this.symm
  · have e : ∀ z : ℂ, 0 < z → ∀ w : ℂ, (z.re : ℝ) • (z⁻¹ * w) = w := fun z hz w => by
      rw [Complex.real_smul, ← Complex.eq_re_of_ofReal_le (r := 0) (by simpa using hz.le),
        mul_inv_cancel_left₀ hz.ne']
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, smul_eq_mul, e _ hpos, e _ hpos', ← map_add]
    rw [← add_mul, add_sub_cancel, one_mul]

end CStarAlgebra

namespace Published.QuantumLattice

open Quantum.Lattice Matrix CStarAlgebra

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {hι : IsQuasiLocalAlgebra d ι} {ω : A →ₗ[ℂ] ℂ}

/-- Continuous functionals that agree on the products of an operator of a volume in a region with
one of a volume outside it are equal. -/
theorem eq_of_apply_mul_eq (hι : IsQuasiLocalAlgebra d ι) {f g : A →ₗ[ℂ] ℂ} (hf : Continuous f)
    (hg : Continuous g) (Γ : Set V) (h : ∀ X Y : Finset V, (X : Set V) ⊆ Γ → (Y : Set V) ⊆ Γᶜ →
      ∀ a b, f (ι X a * ι Y b) = g (ι X a * ι Y b)) : f = g := by
  classical
  refine LinearMap.coe_injective (hf.ext_on hι.dense hg fun x hx => ?_)
  obtain ⟨X, a, rfl⟩ := Set.mem_iUnion.1 hx
  rw [eq_sum_opMatrix_smul_matrixUnit a]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => congrArg _ ?_
  have hm : ({x ∈ X | x ∈ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  have hn : ({x ∈ X | x ∉ Γ} : Finset V) ⊆ X := Finset.filter_subset _ _
  rw [matrixUnit_eq_productOp, productOp_eq_mul hm hn (Finset.disjoint_filter_filter_not _ _ _)
    (Finset.filter_union_filter_not_eq _ _), map_mul, hι.apply_includeOp, hι.apply_includeOp]
  exact h _ _ (fun y hy => (Finset.mem_filter.1 hy).2) (fun y hy => (Finset.mem_filter.1 hy).2) _ _

/-- A pure state that is multiplicative on the algebras of a finite volume and of its complement has
value one on the projection onto some unit vector. -/
theorem exists_apply_eq_one (hω : IsPureState ω) {X : Finset V}
    (h : ∀ a ∈ hι.regionAlgebra X, ∀ b ∈ hι.regionAlgebra (X : Set V)ᶜ, ω (a * b) = ω a * ω b) :
    ∃ v : EuclideanSpace ℂ (∀ x : X, Fin (d x)), ‖v‖ = 1 ∧
      ω (ι X (toEuclideanCLM (𝕜 := ℂ) (vecMulVec v (star v.ofLp)))) = 1 := by
  set D : Matrix (∀ x : X, Fin (d x)) (∀ x : X, Fin (d x)) ℂ :=
    Matrix.of fun u v => ω (ι X (matrixUnit X v u)) with hD
  have hval : ∀ M : Matrix (∀ x : X, Fin (d x)) (∀ x : X, Fin (d x)) ℂ,
      ω (ι X (toEuclideanCLM (𝕜 := ℂ) M)) = (M * D).trace := fun M => by
    rw [eq_sum_opMatrix_smul_matrixUnit (toEuclideanCLM (𝕜 := ℂ) M)]
    simp [opMatrix, Matrix.trace, Matrix.mul_apply, hD]
  have hDh : D.IsHermitian := Matrix.IsHermitian.ext fun u v => by
    show star (ω (ι X (matrixUnit X u v))) = ω (ι X (matrixUnit X v u))
    rw [← star_matrixUnit u v, map_star, hω.1.apply_star]
    rfl
  obtain ⟨j, hj⟩ : ∃ j, hDh.eigenvalues j ≠ 0 := by
    by_contra! h0
    have h1 := hval 1
    rw [map_one, map_one, hω.1.apply_one, one_mul, hDh.trace_eq_sum_eigenvalues] at h1
    simp [h0] at h1
  set v := hDh.eigenvectorBasis j
  have hv : ‖v‖ = 1 := hDh.eigenvectorBasis.orthonormal.1 j
  have hDv : D * vecMulVec v (star v.ofLp) = hDh.eigenvalues j • vecMulVec v (star v.ofLp) := by
    rw [mul_vecMulVec, hDh.mulVec_eigenvectorBasis, smul_vecMulVec]
  have hvD : vecMulVec v (star v.ofLp) * D = hDh.eigenvalues j • vecMulVec v (star v.ofLp) := by
    have := congrArg conjTranspose hDv
    rwa [conjTranspose_mul, conjTranspose_smul, hDh.eq, conjTranspose_vecMulVec, star_star,
      star_trivial (hDh.eigenvalues j)] at this
  have hv1 : v.ofLp ⬝ᵥ star v.ofLp = 1 := by
    rw [← EuclideanSpace.inner_eq_star_dotProduct, inner_self_eq_norm_sq_to_K, hv]
    simp
  set p : VolumeOp d X := toEuclideanCLM (𝕜 := ℂ) (vecMulVec v (star v.ofLp)) with hp
  have hpp : IsStarProjection p := by
    refine IsStarProjection.map (f := toEuclideanCLM (𝕜 := ℂ)) ⟨?_, ?_⟩
    · rw [IsIdempotentElem, vecMulVec_mul_vecMulVec, dotProduct_comm, hv1, one_smul]
    · rw [IsSelfAdjoint, star_eq_conjTranspose, conjTranspose_vecMulVec, star_star]
  have hcomm : ∀ m : VolumeOp d X, ω (ι X (p * m)) = ω (ι X (m * p)) := fun m => by
    obtain ⟨M, rfl⟩ := EquivLike.surjective (toEuclideanCLM (𝕜 := ℂ)) m
    rw [hp, ← map_mul, ← map_mul, hval, hval, Matrix.mul_assoc M, hvD, Matrix.mul_smul,
      Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, hDv, Matrix.mul_smul]
  have hc : Continuous ω := AddMonoidHomClass.continuous_of_bound _ 1 fun a => by
    simpa using hω.1.norm_apply_le a
  refine ⟨v, hv, hω.apply_eq_one (hpp.map (ι X)) (fun a => ?_) ?_⟩
  · refine LinearMap.congr_fun (eq_of_apply_mul_eq hι (f := ω.comp (LinearMap.mulLeft ℂ (ι X p)))
      (g := ω.comp (LinearMap.mulRight ℂ (ι X p))) (hc.comp (continuous_const.mul continuous_id))
      (hc.comp (continuous_id.mul continuous_const)) X fun X' Y hX' hY b c => ?_) a
    have hm := hι.apply_includeOp (Finset.coe_subset.1 hX') b
    have hY' := hι.commute_apply (Finset.disjoint_left.2 fun y hy hy' => hY hy hy') c p
    set m := includeOp (Finset.coe_subset.1 hX') b
    show ω (ι X p * (ι X' b * ι Y c)) = ω (ι X' b * ι Y c * ι X p)
    rw [← hm, mul_assoc, hY'.eq, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul,
      h _ (hι.apply_mem_regionAlgebra subset_rfl _) _ (hι.apply_mem_regionAlgebra hY _),
      h _ (hι.apply_mem_regionAlgebra subset_rfl _) _ (hι.apply_mem_regionAlgebra hY _), hcomm]
  · rw [hval, hvD, trace_smul, trace_vecMulVec, hv1]
    simpa using hj

/-- **The pure product states are the pure states with the product property.** -/
theorem exists_isPureProductState_iff : (∃ ξ, IsPureProductState hι ξ ω) ↔ IsPureState ω ∧
    ∀ Γ : Set V, ∀ a ∈ hι.regionAlgebra Γ, ∀ b ∈ hι.regionAlgebra Γᶜ, ω (a * b) = ω a * ω b := by
  refine ⟨fun ⟨ξ, h⟩ => ⟨h.isPureState, fun Γ a ha b hb => h.apply_mul ha hb⟩, fun ⟨hω, h⟩ => ?_⟩
  choose v hv hv1 using fun x => exists_apply_eq_one hω (X := {x}) (h _)
  let ξ : ∀ x, EuclideanSpace ℂ (Fin (d x)) := fun x => LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.piUnique fun y : ({x} : Finset V) => Fin (d y)) (v x)
  have hξ : ∀ x, productProj ξ {x} =
      toEuclideanCLM (𝕜 := ℂ) (vecMulVec (v x) (star (v x).ofLp)) := fun x => by
    refine opMatrix_injective (Matrix.ext fun u w => ?_)
    rw [productProj, opMatrix_productOp, Fintype.prod_unique]
    have he := (Equiv.piUnique fun y : ({x} : Finset V) => Fin (d y)).symm_apply_apply
    show v x ((Equiv.piUnique _).symm (Equiv.piUnique _ u)) *
      star (v x ((Equiv.piUnique _).symm (Equiv.piUnique _ w))) = _
    rw [he, he, opMatrix, StarAlgEquiv.symm_apply_apply]
    rfl
  refine ⟨ξ, isPureProductState_iff.2 ⟨fun x => (LinearIsometryEquiv.norm_map _ _).trans (hv x),
    hω.1, fun X => ?_⟩⟩
  induction X using Finset.induction with
  | empty =>
    rw [show productProj ξ ∅ = 1 from (congrArg productOp (funext fun x => isEmptyElim x)).trans
      productOp_one, map_one, hω.1.apply_one]
  | insert x X hx ih =>
    have h1 := productOp_eq_mul (Finset.singleton_subset_iff.2 (Finset.mem_insert_self x X))
      (Finset.subset_insert x X) (Finset.disjoint_singleton_left.2 hx) (Finset.insert_eq x X).symm
      fun y => vecMulVec (ξ y) (star (ξ y : Fin (d y) → ℂ))
    rw [productProj, h1, map_mul, hι.apply_includeOp, hι.apply_includeOp,
      h {x} _ (hι.apply_mem_regionAlgebra (by simp) _) _
        (hι.apply_mem_regionAlgebra (by simp [hx]) _)]
    exact (congrArg₂ _ ((congrArg (ω ∘ ι {x}) (hξ x)).trans (hv1 x)) ih).trans (mul_one 1)

end Published.QuantumLattice
