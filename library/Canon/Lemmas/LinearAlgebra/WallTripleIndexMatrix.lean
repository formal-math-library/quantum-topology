/-
Wall's triple index as the signature of a matrix.
-/
import Canon.LinearAlgebra.Matrix.Inertia
import Canon.LinearAlgebra.WallTripleIndex
import Canon.Lemmas.Inertia.QuadraticForm

/-!
# Wall's triple index and the eigenvalues of a matrix

For an antisymmetric form `ω` take solutions of `a_i + b_i + c_i = 0` whose classes `[a_i]` are a
basis of `U`.  The matrix `ω(a_i, b_j)` is symmetric, and Wall's triple index is the number of its
positive minus the number of its negative eigenvalues.

## Main results

* `LinearMap.BilinForm.wallTripleIndex_eq_signature`
-/

noncomputable section

namespace LinearMap.BilinForm

variable {W : Type*} [AddCommGroup W] [Module ℝ W] {ω : LinearMap.BilinForm ℝ W}
  {A B C : Submodule ℝ W}

/-- The form `ψ` is symmetric when `ω` is antisymmetric. -/
theorem isSymm_wallForm (hω : ∀ x y, ω x y = -ω y x) (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) :
    (wallForm ω hA hB hC).IsSymm := by
  refine ⟨fun u v => ?_⟩
  obtain ⟨p, rfl⟩ := wallClass_surjective A B C u
  obtain ⟨q, rfl⟩ := wallClass_surjective A B C v
  obtain ⟨hpa, hpb, hpc⟩ := mem_wallSolutions.1 p.2
  obtain ⟨hqa, hqb, hqc⟩ := mem_wallSolutions.1 q.2
  have h := hC _ hpc _ hqc
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hA _ hpa _ hqa, hB _ hpb _ hqb,
    hω _ (q : W × W).1] at h
  rw [RingHom.id_apply, wallForm_wallClass, wallForm_wallClass]
  linarith

/-- **Wall's triple index by eigenvalues.**  Let `ω` be antisymmetric and let `a_i + b_i + c_i = 0`
with `a_i ∈ A`, `b_i ∈ B` and `c_i ∈ C`, such that the classes `[a_i]` are a basis of
`U = (A ∩ (B + C)) / ((A ∩ B) + (A ∩ C))`.  Then `σ(A, B, C)` is the number of positive minus the
number of negative eigenvalues of the symmetric matrix `ω(a_i, b_j)`. -/
theorem wallTripleIndex_eq_signature {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hω : ∀ x y, ω x y = -ω y x) (hA : ∀ x ∈ A, ∀ y ∈ A, ω x y = 0)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ω x y = 0) (hC : ∀ x ∈ C, ∀ y ∈ C, ω x y = 0) {a b c : ι → W}
    (ha : ∀ i, a i ∈ A ⊓ (B ⊔ C)) (hb : ∀ i, b i ∈ B) (hc : ∀ i, c i ∈ C)
    (habc : ∀ i, a i + b i + c i = 0) (u : Module.Basis ι ℝ (WallQuotient A B C))
    (hu : ∀ i, u i = Submodule.Quotient.mk ⟨a i, ha i⟩) :
    wallTripleIndex ω hA hB hC = (Matrix.of fun i j => ω (a i) (b j)).signature := by
  have hs i : (a i, b i) ∈ wallSolutions A B C := mem_wallSolutions.2
    ⟨(ha i).1, hb i, (eq_neg_of_add_eq_zero_left (habc i)).symm ▸ C.neg_mem (hc i)⟩
  have hu' i : u i = wallClass A B C ⟨(a i, b i), hs i⟩ := hu i
  have hM : (Matrix.of fun i j => ω (a i) (b j)) =
      QuadraticForm.toMatrix u (wallForm ω hA hB hC).toQuadraticMap := by
    ext i j
    rw [QuadraticForm.toMatrix, QuadraticMap.associated_left_inverse ℝ
      fun x y => (isSymm_wallForm hω hA hB hC).eq x y, LinearMap.toMatrix₂_apply, hu', hu',
      wallForm_wallClass, Matrix.of_apply]
  rw [hM, Matrix.signature, QuadraticForm.posInertia_toMatrix, QuadraticForm.negInertia_toMatrix,
    wallTripleIndex]

end LinearMap.BilinForm
