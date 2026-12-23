/-
Comparison of two smooth embeddings of a vector bundle in trivial bundles.
-/
import Canon.Lemmas.FurtherTheory.BV.BundleCoordinates
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Transfer between embeddings

For smooth fibrewise linear maps `Φ`, injective on the fibres, and `Ψ` into trivial bundles there
is exactly one matrix field that takes `Φ v` to `Ψ v` and kills the orthogonal complement of the
image of `Φ`, and it is smooth.  For `Ψ = Φ` it is the orthogonal projector onto the image.

## Main results

* `FurtherTheory.eq_frameTransfer`: the formula in a trivialisation.
* `FurtherTheory.exists_transfer`: the transfer.
-/

open Set Bundle Module
open scoped Manifold ContDiff Topology Matrix

noncomputable section

namespace FurtherTheory

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)]
  [∀ x, Module ℝ (V x)] [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  {N N' : ℕ} {Φ : ∀ x, V x →ₗ[ℝ] Fin N → ℝ} {Ψ : ∀ x, V x →ₗ[ℝ] Fin N' → ℝ}

/-- The determinant of a smooth matrix field is smooth. -/
theorem contMDiffOn_det {ι : Type*} [Fintype ι] [DecidableEq ι] {A : M → Matrix ι ι ℝ} {s : Set M}
    (h : ∀ i j, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) s) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (A x).det) s := by
  simp only [Matrix.det_apply']
  exact contMDiffOn_finsetSum fun σ _ => contMDiffOn_const.mul
    (contMDiffOn_finsetProd fun i _ => h _ _)

/-- The inverse of a smooth field of invertible matrices is smooth. -/
theorem contMDiffOn_matrix_inv {ι : Type*} [Fintype ι] [DecidableEq ι] {A : M → Matrix ι ι ℝ}
    {s : Set M} (h : ∀ i j, ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => A x i j) s)
    (hu : ∀ x ∈ s, IsUnit (A x).det) (i j : ι) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (A x)⁻¹ i j) s := by
  have hadj : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => (A x).adjugate i j) s := by
    simp only [Matrix.adjugate_apply]
    refine contMDiffOn_det fun a b => ?_
    by_cases hab : a = j
    · subst hab
      simpa using contMDiffOn_const
    · simpa [Matrix.updateRow_ne hab] using h a b
  refine (((contMDiffOn_det h).inv₀ fun x hx => (hu x hx).ne_zero).mul hadj).congr fun x hx => ?_
  simp [Matrix.inv_def]

variable [FiniteDimensional ℝ F]

/-- The frame of a trivialisation, seen through `Φ`. -/
def frameMatrix (e : Trivialization F (π F V)) (Φ : ∀ x, V x →ₗ[ℝ] Fin N → ℝ) (x : M) :
    Matrix (Fin N) (Fin (finrank ℝ F)) ℝ :=
  Matrix.of fun a j => Φ x (e.symm x (Module.finBasis ℝ F j)) a

/-- The transfer from `Φ` to `Ψ` in a trivialisation. -/
def frameTransfer (e : Trivialization F (π F V)) (Φ : ∀ x, V x →ₗ[ℝ] Fin N → ℝ)
    (Ψ : ∀ x, V x →ₗ[ℝ] Fin N' → ℝ) (x : M) : Matrix (Fin N') (Fin N) ℝ :=
  frameMatrix e Ψ x * ((frameMatrix e Φ x)ᵀ * frameMatrix e Φ x)⁻¹ * (frameMatrix e Φ x)ᵀ

variable {e : Trivialization F (π F V)} [MemTrivializationAtlas e] {x : M}

/-- The frame spans the image of a fibre. -/
theorem frameMatrix_mulVec (hx : x ∈ e.baseSet) (c : Fin (finrank ℝ F) → ℝ) :
    frameMatrix e Φ x *ᵥ c = Φ x (e.symm x ((Module.finBasis ℝ F).equivFun.symm c)) := by
  rw [← Trivialization.symmₗ_apply (R := ℝ) e hx, Basis.equivFun_symm_apply, map_sum, map_sum]
  funext a
  simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
  simp [frameMatrix, Matrix.mulVec, dotProduct, Trivialization.symmₗ_apply (R := ℝ) e hx, mul_comm]

/-- The Gram matrix of the frame of an injective map is invertible. -/
theorem isUnit_det_gram (hx : x ∈ e.baseSet) (hΦ : Function.Injective (Φ x)) :
    IsUnit ((frameMatrix e Φ x)ᵀ * frameMatrix e Φ x).det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  refine (injective_iff_map_eq_zero ((frameMatrix e Φ x)ᵀ * frameMatrix e Φ x).mulVecLin).2
    fun c hc => ?_
  set g := frameMatrix e Φ x
  have h0 : g *ᵥ c = 0 := by
    refine dotProduct_self_eq_zero.1 ?_
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      ← Matrix.dotProduct_mulVec, show (gᵀ * g) *ᵥ c = 0 from hc, dotProduct_zero]
  rw [frameMatrix_mulVec hx, ← map_zero (Φ x)] at h0
  have h1 := hΦ h0
  refine (Module.finBasis ℝ F).equivFun.symm.injective ?_
  rw [← Trivialization.linearMapAt_symm (R := ℝ) e hx ((Module.finBasis ℝ F).equivFun.symm c), h1,
    map_zero, map_zero]

/-- Two orthogonality conditions that are the same. -/
theorem frameMatrix_transpose_mulVec_eq_zero_iff (hx : x ∈ e.baseSet) (w : Fin N → ℝ) :
    (frameMatrix e Φ x)ᵀ *ᵥ w = 0 ↔ ∀ v, Φ x v ⬝ᵥ w = 0 := by
  constructor
  · intro h v
    rw [← Trivialization.symm_linearMapAt (R := ℝ) e hx v,
      ← (Module.finBasis ℝ F).equivFun.symm_apply_apply (e.linearMapAt ℝ x v),
      ← frameMatrix_mulVec hx, dotProduct_comm, Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_transpose, h, zero_dotProduct]
  · exact fun h => funext fun j => h (e.symm x (Module.finBasis ℝ F j))

/-- The transfer takes `Φ v` to `Ψ v`. -/
theorem frameTransfer_mulVec (hx : x ∈ e.baseSet) (hΦ : Function.Injective (Φ x)) (v : V x) :
    frameTransfer e Φ Ψ x *ᵥ Φ x v = Ψ x v := by
  obtain ⟨c, rfl⟩ : ∃ c, v = e.symm x ((Module.finBasis ℝ F).equivFun.symm c) :=
    ⟨(Module.finBasis ℝ F).equivFun (e.linearMapAt ℝ x v), by
      rw [LinearEquiv.symm_apply_apply, Trivialization.symm_linearMapAt (R := ℝ) e hx]⟩
  rw [← frameMatrix_mulVec hx, ← frameMatrix_mulVec hx, frameTransfer, Matrix.mulVec_mulVec,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.nonsing_inv_mul _ (isUnit_det_gram hx hΦ),
    Matrix.mul_one]

/-- A matrix with the properties of the transfer is the transfer in any trivialisation. -/
theorem eq_frameTransfer (hx : x ∈ e.baseSet) (hΦ : Function.Injective (Φ x))
    {T : Matrix (Fin N') (Fin N) ℝ} (h₁ : ∀ v, T *ᵥ Φ x v = Ψ x v)
    (h₂ : ∀ w, (∀ v, Φ x v ⬝ᵥ w = 0) → T *ᵥ w = 0) :
    T = frameTransfer e Φ Ψ x := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  set w : Fin N → ℝ := Pi.single i 1
  set g := frameMatrix e Φ x
  set c := ((gᵀ * g)⁻¹ * gᵀ) *ᵥ w
  have hg : gᵀ *ᵥ (w - g *ᵥ c) = 0 := by
    rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv _ (isUnit_det_gram hx hΦ), Matrix.one_mul, sub_self]
  have hT := h₂ _ ((frameMatrix_transpose_mulVec_eq_zero_iff hx _).1 hg)
  rw [Matrix.mulVec_sub, sub_eq_zero] at hT
  rw [hT, frameMatrix_mulVec hx, h₁, ← frameMatrix_mulVec hx, frameTransfer,
    Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- The transfer of a map to itself is symmetric. -/
theorem transpose_eq_self_of_transfer (hx : x ∈ e.baseSet) (hΦ : Function.Injective (Φ x))
    {T : Matrix (Fin N) (Fin N) ℝ} (h₁ : ∀ v, T *ᵥ Φ x v = Φ x v)
    (h₂ : ∀ w, (∀ v, Φ x v ⬝ᵥ w = 0) → T *ᵥ w = 0) : Tᵀ = T := by
  rw [eq_frameTransfer hx hΦ h₁ h₂, frameTransfer, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_nonsing_inv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.mul_assoc]

variable [ContMDiffVectorBundle ∞ F V (𝓡 n)]

/-- The frame is smooth. -/
theorem contMDiffOn_frameMatrix (hΦ : IsSmoothFibreMap (F := F) n Φ) (a : Fin N)
    (j : Fin (finrank ℝ F)) :
    ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => frameMatrix e Φ x a j) e.baseSet := by
  have h := (contMDiff_pi_space.1 hΦ a).comp_contMDiffOn
    ((Trivialization.contMDiffOn_symm (IB := 𝓡 n) (n := ∞) e).comp
      (contMDiffOn_id.prodMk (contMDiffOn_const (c := Module.finBasis ℝ F j)))
      fun x hx => e.mem_target.2 hx)
  refine h.congr fun x hx => ?_
  simp only [frameMatrix, Matrix.of_apply, Function.comp_apply, id_eq]
  exact congrArg (fun p : TotalSpace F V => Φ p.proj p.2 a) (e.mk_symm hx _)

/-- **Transfer.**  Smooth maps of a bundle into trivial bundles, the first injective on fibres,
differ by a smooth matrix field, unique if it kills the complement of the first image. -/
theorem exists_transfer (hΦ : IsSmoothFibreMap (F := F) n Φ) (hinj : ∀ x, Function.Injective (Φ x))
    (hΨ : IsSmoothFibreMap (F := F) n Ψ) :
    ∃ T : M → Matrix (Fin N') (Fin N) ℝ,
      (∀ a b, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => T x a b) ∧
      (∀ x v, T x *ᵥ Φ x v = Ψ x v) ∧ (∀ x w, (∀ v, Φ x v ⬝ᵥ w = 0) → T x *ᵥ w = 0) ∧
      ∀ x w, ∃ v, T x *ᵥ w = Ψ x v := by
  have hb := fun x => mem_baseSet_trivializationAt F V x
  set T := fun x => frameTransfer (trivializationAt F V x) Φ Ψ x
  have h₁ : ∀ x v, T x *ᵥ Φ x v = Ψ x v := fun x v => frameTransfer_mulVec (hb x) (hinj x) v
  have h₂ : ∀ x w, (∀ v, Φ x v ⬝ᵥ w = 0) → T x *ᵥ w = 0 := fun x w hw => by
    show frameTransfer _ Φ Ψ x *ᵥ w = 0
    rw [frameTransfer, ← Matrix.mulVec_mulVec,
      (frameMatrix_transpose_mulVec_eq_zero_iff (hb x) w).2 hw, Matrix.mulVec_zero]
  have h₃ : ∀ x w, ∃ v, T x *ᵥ w = Ψ x v := fun x w => by
    show ∃ v, frameTransfer _ Φ Ψ x *ᵥ w = Ψ x v
    rw [frameTransfer, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, frameMatrix_mulVec (hb x)]
    exact ⟨_, rfl⟩
  refine ⟨T, fun a b x₀ => ?_, h₁, h₂, h₃⟩
  set e := trivializationAt F V x₀
  have hs : ContMDiffOn (𝓡 n) 𝓘(ℝ, ℝ) ∞ (fun x => frameTransfer e Φ Ψ x a b) e.baseSet := by
    simp only [frameTransfer, Matrix.mul_apply, Matrix.transpose_apply]
    refine contMDiffOn_finsetSum fun i _ => (contMDiffOn_finsetSum fun j _ =>
      (contMDiffOn_frameMatrix hΨ _ _).mul ?_).mul (contMDiffOn_frameMatrix hΦ _ _)
    refine contMDiffOn_matrix_inv (fun p q => ?_) (fun x hx => isUnit_det_gram hx (hinj x)) _ _
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact contMDiffOn_finsetSum fun k _ =>
      (contMDiffOn_frameMatrix hΦ _ _).mul (contMDiffOn_frameMatrix hΦ _ _)
  refine ((hs x₀ (hb x₀)).contMDiffAt (e.open_baseSet.mem_nhds (hb x₀))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_baseSet.mem_nhds (hb x₀)] with x hx
  rw [← eq_frameTransfer hx (hinj x) (h₁ x) (h₂ x)]

end FurtherTheory
