import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup

/-!
# The frames of an `SO(n)`-structure at one point

A bordism with a structure for a classifying pair of `SO(n)` in `O(n)` carries some bases of a
tangent space to frames of the pair.  These bases are the rotations of any one of them.
-/

open Bundle Module HigherBord
open scoped Matrix

noncomputable section

namespace FurtherNotions

variable {n r : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle n E).TotalSpace} {k : Fin n → ℕ}
  {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A basis with orthonormal coordinates in the basis `b` has an orthogonal matrix. -/
theorem toMatrix_mem_orthogonalGroup {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    {b : Basis (Fin n) ℝ V} {v : Fin n → V}
    (h : Orthonormal ℝ fun i => WithLp.toLp 2 (b.equivFun (v i))) :
    b.toMatrix v ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
  refine (Matrix.mem_orthogonalGroup_iff' _ _).2 (Matrix.ext fun i j => ?_)
  rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 h i j]
  simp [PiLp.inner_apply, Basis.toMatrix_apply, mul_comm]

/-- A rotation of a basis that goes to a frame of the pair goes to a frame of the pair. -/
theorem exists_frame_of_orthonormal
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n k 0)
    (Λ : V →ₗ[ℝ] (ℕ → ℝ) × (Fin n → ℝ)) {y : TotalInf n 0} {q : Q} {b b' : Basis (Fin n) ℝ V}
    (hq : ∀ i, ((y, Λ (b i)), (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf)
    (horth' : Orthonormal ℝ fun i => WithLp.toLp 2 (b.equivFun (b' i)))
    (hb : b'.orientation = b.orientation) :
    ∃ q' : Q, ∀ i, ((y, Λ (b' i)),
      (⟨OrthonormalFrameB.proj (φ q'), OrthonormalFrameB.basis (φ q') i⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
  have horth := toMatrix_mem_orthogonalGroup horth'
  obtain ⟨x₀, V₀, T, hT⟩ := σ.exists_linearEquiv_graphInf ⟨_, hq 0, rfl⟩
  obtain rfl : OrthonormalFrameB.proj (φ q) = x₀ :=
    congrArg TotalSpace.proj ((hT _ _).1 (hq 0)).2
  choose hmem he using fun i => (hT _ _).1 (hq i)
  have hTb : ∀ i, T ⟨Λ (b i), hmem i⟩ = OrthonormalFrameB.basis (φ q) i := fun i =>
    (TotalSpace.mk_inj.1 (he i)).symm
  have hdet : (b.toMatrix b').det = 1 := by
    have h1 : 0 < (b.toMatrix b').det := by
      rw [← Basis.det_apply]
      exact (Basis.orientation_eq_iff_det_pos b b').1 hb.symm
    have h2 := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 horth)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h2
    nlinarith
  let g : Matrix.rotationGroup n := ⟨⟨(b.toMatrix b')ᵀ, (Matrix.mem_orthogonalGroup_iff _ _).2
    ((Matrix.mem_orthogonalGroup_iff' _ _).1 horth)⟩,
      MonoidHom.mem_ker.2 ((Matrix.det_transpose _).trans hdet)⟩
  have hg : φ (g • q) = (g : Matrix.orthogonalGroup (Fin n) ℝ) • φ q := hφ.2.2.2.2 g q
  refine ⟨g • q, fun j => ?_⟩
  rw [hg]
  have hj : Λ (b' j) = ∑ i, b.toMatrix b' i j • Λ (b i) := by
    rw [← b.sum_toMatrix_smul_self b' j, map_sum]
    simp only [map_smul]
  have hjm : Λ (b' j) ∈ V₀ := hj ▸ V₀.sum_mem fun i _ => V₀.smul_mem _ (hmem i)
  refine (hT _ _).2 ⟨hjm, TotalSpace.mk_inj.2 ?_⟩
  have e : (⟨Λ (b' j), hjm⟩ : V₀) = ∑ i, b.toMatrix b' i j • ⟨Λ (b i), hmem i⟩ :=
    Subtype.ext (hj.trans (by simp))
  rw [e, map_sum]
  simp only [map_smul, hTb]
  exact rotateBasis_apply (g : Matrix.orthogonalGroup (Fin n) ℝ) (OrthonormalFrameB.basis (φ q)) j

end FurtherNotions
