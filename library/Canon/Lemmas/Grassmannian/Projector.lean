/-
Orthogonal projectors attached to the points of a complex Grassmannian.
-/
import Canon.Lemmas.Grassmannian.Coframe
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Trace

/-!
# Orthogonal projectors of subspaces

In a basis of a complex vector space, a subspace of codimension `c` is the kernel of exactly one
Hermitian idempotent matrix; its trace is `c`, and some `c` of its rows form a coframe.

## Main results

* `Module.Grassmannian.IsProjector.unique`, `Module.Grassmannian.exists_isProjector`.
* `Module.Grassmannian.exists_isProjector_of_trace_eq`.
* `Module.Grassmannian.exists_isCoframe_rowForms`.
* `Module.Grassmannian.IsProjector.exists_rows`.
-/

open Module Matrix
open scoped ComplexOrder

namespace Module.Grassmannian

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {D c : ℕ} (B : Basis (Fin D) ℂ V)

/-- The linear forms with the rows of a matrix as coordinates. -/
noncomputable abbrev rowForms (A : Matrix (Fin c) (Fin D) ℂ) : Fin c → Dual ℂ V :=
  fun i => B.constr ℂ (A i)

/-- The matrix of a family of linear forms in a basis. -/
noncomputable abbrev formsMatrix (φ : Fin c → Dual ℂ V) : Matrix (Fin c) (Fin D) ℂ :=
  Matrix.of fun i k => φ i (B k)

theorem rowForms_apply (A : Matrix (Fin c) (Fin D) ℂ) (i : Fin c) (x : V) :
    rowForms B A i x = (A *ᵥ B.equivFun x) i := by
  simp only [Basis.constr_apply_fintype, Matrix.mulVec, dotProduct, smul_eq_mul]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem rowForms_formsMatrix (φ : Fin c → Dual ℂ V) : rowForms B (formsMatrix B φ) = φ :=
  funext fun _ => B.ext fun k => B.constr_basis ℂ _ k

/-- The matrix `p` is the orthogonal projector, in the basis `B`, with kernel `W`. -/
def IsProjector (W : Grassmannian ℂ V c) (p : Matrix (Fin D) (Fin D) ℂ) : Prop :=
  p * p = p ∧ pᴴ = p ∧ ∀ x, x ∈ W.toSubmodule ↔ p *ᵥ B.equivFun x = 0

variable {B}

/-- Forms vanishing on `W` with a non-zero Plücker coordinate are a coframe of `W`. -/
theorem isCoframe_of_pluckerCoord_ne_zero {K U : Type*} [Field K] [AddCommGroup U] [Module K U]
    {l : ℕ} {W : Grassmannian K U l} {φ : Fin l → Dual K U}
    (h : ∀ i, ∀ x ∈ W.toSubmodule, φ i x = 0) {v : Fin l → U} (hv : pluckerCoord φ v ≠ 0) :
    W.IsCoframe φ := by
  obtain ⟨ψ, hψ⟩ := exists_isCoframe W
  obtain ⟨w, hw⟩ := hψ.exists_dual
  have key : ∀ i x, φ i x = ∑ k, φ i (w k) * ψ k x := by
    intro i x
    have hx : x - ∑ k, ψ k x • w k ∈ W.toSubmodule := by
      rw [hψ.mem_iff]
      intro j
      simp [hw]
    have := h i _ hx
    simp only [map_sub, map_sum, map_smul, smul_eq_mul, sub_eq_zero] at this
    rw [this]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  set G : Matrix (Fin l) (Fin l) K := Matrix.of fun i k => φ i (w k) with hG
  have hdet : G.det ≠ 0 := fun h0 => hv (by
    rw [pluckerCoord, show (Matrix.of fun i j => φ i (v j)) = G * Matrix.of fun k j => ψ k (v j)
      from Matrix.ext fun i j => by rw [Matrix.mul_apply, Matrix.of_apply, key]; rfl,
      Matrix.det_mul, h0, zero_mul])
  ext x
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  refine ⟨fun hx => hψ.mem_iff.2 (congrFun ?_), fun hx i => h i x hx⟩
  by_contra hne
  refine hdet (Matrix.exists_mulVec_eq_zero_iff.1 ⟨fun k => ψ k x, hne, funext fun i => ?_⟩)
  exact (key i x).symm.trans (hx i)

/-- The matrix of a coframe has an invertible Gram matrix. -/
theorem det_mul_conjTranspose_ne_zero {W : Grassmannian ℂ V c} {A : Matrix (Fin c) (Fin D) ℂ}
    (h : W.IsCoframe (rowForms B A)) : (A * Aᴴ).det ≠ 0 := by
  obtain ⟨v, hv⟩ := h.exists_dual
  have hAR : A * Matrix.of (fun k j => B.equivFun (v j) k) = 1 := by
    ext i j
    rw [Matrix.one_apply, ← hv, rowForms_apply]
    rfl
  intro h0
  obtain ⟨y, hy, hAy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
  rw [Matrix.self_mul_conjTranspose_mulVec_eq_zero] at hAy
  refine hy ?_
  have h1 := congrArg Matrix.conjTranspose hAR
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_one] at h1
  rw [← Matrix.one_mulVec y, ← h1, ← Matrix.mulVec_mulVec, hAy, Matrix.mulVec_zero]

/-- The orthogonal projector with the same kernel as the matrix `A`. -/
noncomputable abbrev projector (A : Matrix (Fin c) (Fin D) ℂ) : Matrix (Fin D) (Fin D) ℂ :=
  Aᴴ * (A * Aᴴ)⁻¹ * A

theorem mul_projector {A : Matrix (Fin c) (Fin D) ℂ} (hA : (A * Aᴴ).det ≠ 0) :
    A * projector A = A := by
  rw [projector, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA.isUnit,
    Matrix.one_mul]

theorem projector_mul_self {A : Matrix (Fin c) (Fin D) ℂ} (hA : (A * Aᴴ).det ≠ 0) :
    projector A * projector A = projector A := by
  conv_lhs => rw [projector, Matrix.mul_assoc, mul_projector hA]

theorem conjTranspose_projector (A : Matrix (Fin c) (Fin D) ℂ) : (projector A)ᴴ = projector A := by
  rw [projector, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_nonsing_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

theorem trace_projector {A : Matrix (Fin c) (Fin D) ℂ} (hA : (A * Aᴴ).det ≠ 0) :
    (projector A).trace = c := by
  rw [projector, Matrix.trace_mul_comm, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hA.isUnit,
    Matrix.trace_one, Fintype.card_fin]

theorem projector_mulVec_eq_zero_iff {A : Matrix (Fin c) (Fin D) ℂ} (hA : (A * Aᴴ).det ≠ 0)
    (y : Fin D → ℂ) : projector A *ᵥ y = 0 ↔ A *ᵥ y = 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← mul_projector hA, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  · rw [projector, ← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]

/-- The projector built from a coframe is a projector of the point. -/
theorem isProjector_projector {W : Grassmannian ℂ V c} {A : Matrix (Fin c) (Fin D) ℂ}
    (h : W.IsCoframe (rowForms B A)) : IsProjector B W (projector A) := by
  have hA := det_mul_conjTranspose_ne_zero h
  refine ⟨projector_mul_self hA, conjTranspose_projector A, fun x => ?_⟩
  rw [h.mem_iff, projector_mulVec_eq_zero_iff hA, funext_iff]
  simp only [rowForms_apply, Pi.zero_apply]

/-- Every point has a projector, of trace its codimension. -/
theorem exists_isProjector (B : Basis (Fin D) ℂ V) (W : Grassmannian ℂ V c) :
    ∃ p, IsProjector B W p ∧ p.trace = c := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe W
  rw [← rowForms_formsMatrix B φ] at hφ
  exact ⟨_, isProjector_projector hφ, trace_projector (det_mul_conjTranspose_ne_zero hφ)⟩

namespace IsProjector

variable {W W' : Grassmannian ℂ V c} {p q : Matrix (Fin D) (Fin D) ℂ}

theorem unique (hp : IsProjector B W p) (hq : IsProjector B W q) : p = q := by
  have key : ∀ {p q}, IsProjector B W p → IsProjector B W q → p = p * q := by
    intro p q hp hq
    refine Matrix.toLin'.injective (LinearMap.ext fun y => ?_)
    simp only [Matrix.toLin'_apply]
    have h0 : q *ᵥ B.equivFun (B.equivFun.symm (y - q *ᵥ y)) = 0 := by
      rw [LinearEquiv.apply_symm_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hq.1, sub_self]
    have h1 := (hp.2.2 _).1 ((hq.2.2 _).2 h0)
    rwa [LinearEquiv.apply_symm_apply, Matrix.mulVec_sub, sub_eq_zero, Matrix.mulVec_mulVec] at h1
  calc p = pᴴ := hp.2.1.symm
    _ = (p * q)ᴴ := by rw [← key hp hq]
    _ = q * p := by rw [Matrix.conjTranspose_mul, hp.2.1, hq.2.1]
    _ = q := (key hq hp).symm

theorem injective (hp : IsProjector B W p) (hp' : IsProjector B W' p) : W = W' :=
  Grassmannian.ext (Submodule.ext fun x => (hp.2.2 x).trans (hp'.2.2 x).symm)

theorem rowForms_eq_zero (hp : IsProjector B W p) (I : Fin c → Fin D) (i : Fin c) {x : V}
    (hx : x ∈ W.toSubmodule) : rowForms B (p.submatrix I id) i x = 0 := by
  rw [rowForms_apply]
  exact congrFun ((hp.2.2 x).1 hx) (I i)

theorem gram_submatrix (hp : IsProjector B W p) (I : Fin c → Fin D) :
    p.submatrix I id * (p.submatrix I id)ᴴ = p.submatrix I I := by
  rw [Matrix.conjTranspose_submatrix, hp.2.1,
    ← Matrix.submatrix_mul p p I id I Function.bijective_id, hp.1]

/-- A non-zero principal minor makes the corresponding rows a coframe. -/
theorem isCoframe_rows (hp : IsProjector B W p) {I : Fin c → Fin D}
    (h : (p.submatrix I I).det ≠ 0) : W.IsCoframe (rowForms B (p.submatrix I id)) := by
  refine isCoframe_of_pluckerCoord_ne_zero (fun i x hx => hp.rowForms_eq_zero I i hx)
    (v := B ∘ I) ?_
  rw [pluckerCoord]
  rwa [show (Matrix.of fun i j => rowForms B (p.submatrix I id) i ((B ∘ I) j)) = p.submatrix I I
    from Matrix.ext fun i j => B.constr_basis ℂ _ _]

/-- Some rows of the projector form a coframe. -/
theorem exists_rows (hp : IsProjector B W p) :
    ∃ I : Fin c → Fin D, W.IsCoframe (rowForms B (p.submatrix I id)) ∧
      (p.submatrix I I).det ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe W
  obtain ⟨v, hv⟩ := hφ.exists_pluckerCoord_ne_zero
  have key : ∀ i x, φ i x = ∑ k, φ i (B k) * (p *ᵥ B.equivFun x) k := by
    intro i x
    set x' := B.equivFun.symm (p *ᵥ B.equivFun x)
    have hmem : x - x' ∈ W.toSubmodule := by
      rw [hp.2.2, map_sub, LinearEquiv.apply_symm_apply, Matrix.mulVec_sub,
        Matrix.mulVec_mulVec, hp.1, sub_self]
    have := hφ.mem_iff.1 hmem i
    rw [map_sub, sub_eq_zero] at this
    rw [this]
    simp [x', Basis.equivFun_symm_apply, mul_comm]
  have hrow : (fun i j => φ i (v j)) =
      fun i => ∑ k, φ i (B k) • fun j => (p *ᵥ B.equivFun (v j)) k := by
    funext i j
    rw [Finset.sum_apply, key i]
    simp
  have hsum : pluckerCoord φ v = ∑ I : Fin c → Fin D,
      (∏ i, φ i (B (I i))) * pluckerCoord (rowForms B (p.submatrix I id)) v := by
    rw [pluckerCoord]
    show Matrix.detRowAlternating (fun i j => φ i (v j)) = _
    rw [hrow, ← AlternatingMap.coe_multilinearMap, MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [MultilinearMap.map_smul_univ, smul_eq_mul, AlternatingMap.coe_multilinearMap, pluckerCoord]
    congr 2
    ext i j
    rw [Matrix.of_apply, rowForms_apply]
    rfl
  obtain ⟨I, -, hI⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hsum ▸ hv)
  have hco : W.IsCoframe (rowForms B (p.submatrix I id)) :=
    isCoframe_of_pluckerCoord_ne_zero (fun i x hx => hp.rowForms_eq_zero I i hx)
      (right_ne_zero_of_mul hI)
  exact ⟨I, hco, hp.gram_submatrix I ▸ det_mul_conjTranspose_ne_zero hco⟩

end IsProjector

/-- A Hermitian idempotent of trace `c` is the projector of a point. -/
theorem exists_isProjector_of_trace_eq (B : Basis (Fin D) ℂ V) {p : Matrix (Fin D) (Fin D) ℂ}
    (h : p * p = p) (h' : pᴴ = p) (ht : p.trace = c) :
    ∃ W : Grassmannian ℂ V c, IsProjector B W p := by
  let L : V →ₗ[ℂ] Fin D → ℂ := p.toLin'.comp B.equivFun.toLinearMap
  have hproj : LinearMap.IsProj (LinearMap.range p.toLin') p.toLin' :=
    ⟨fun y => ⟨y, rfl⟩, by
      rintro _ ⟨y, rfl⟩
      rw [Matrix.toLin'_apply, Matrix.toLin'_apply, Matrix.mulVec_mulVec, h]⟩
  have hc : finrank ℂ (LinearMap.range p.toLin') = c := by
    have := hproj.trace
    rw [Matrix.trace_toLin'_eq, ht] at this
    exact_mod_cast this.symm
  have hrange : LinearMap.range L = LinearMap.range p.toLin' := by
    rw [LinearMap.range_comp, LinearEquiv.range, Submodule.map_top]
  have hq : finrank ℂ (V ⧸ LinearMap.ker L) = c := by
    rw [L.quotKerEquivRange.finrank_eq, hrange, hc]
  have hf : Module.Finite ℂ V := Module.Finite.of_basis B
  obtain ⟨W, hW⟩ := exists_toSubmodule_eq (l := c) (LinearMap.ker L)
    (by rw [← finrank_eq_rank, hq])
  exact ⟨W, h, h', fun x => by rw [hW]; rfl⟩

/-- Linearly independent forms are a coframe of a point. -/
theorem exists_isCoframe_rowForms {A : Matrix (Fin c) (Fin D) ℂ}
    (h : LinearIndependent ℂ (rowForms B A)) : ∃ W : Grassmannian ℂ V c, W.IsCoframe (rowForms B A) := by
  have hA : (A * Aᴴ).det ≠ 0 := by
    intro h0
    obtain ⟨y, hy, hAy⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h0
    rw [Matrix.self_mul_conjTranspose_mulVec_eq_zero] at hAy
    refine hy (funext fun i => star_eq_zero.1
      (Fintype.linearIndependent_iff.1 h (fun i => star (y i)) (B.ext fun k => ?_) i))
    have hk := congrArg star (congrFun hAy k)
    simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, Pi.zero_apply, star_zero,
      star_sum, star_mul', star_star] at hk
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Basis.constr_basis, smul_eq_mul,
      LinearMap.zero_apply]
    rw [← hk]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  obtain ⟨W, hW⟩ := exists_isProjector_of_trace_eq B (projector_mul_self hA)
    (conjTranspose_projector A) (trace_projector hA)
  refine ⟨W, Submodule.ext fun x => ?_⟩
  simp only [Submodule.mem_iInf, LinearMap.mem_ker, rowForms_apply]
  rw [hW.2.2, projector_mulVec_eq_zero_iff hA, funext_iff]
  rfl

/-- A coframe is linearly independent. -/
theorem IsCoframe.linearIndependent {K U : Type*} [Field K] [AddCommGroup U] [Module K U] {l : ℕ}
    {W : Grassmannian K U l} {φ : Fin l → Dual K U} (h : W.IsCoframe φ) :
    LinearIndependent K φ := by
  obtain ⟨v, hv⟩ := h.exists_dual
  refine Fintype.linearIndependent_iff.2 fun g hg j => ?_
  simpa [hv] using LinearMap.congr_fun hg (v j)

end Module.Grassmannian
