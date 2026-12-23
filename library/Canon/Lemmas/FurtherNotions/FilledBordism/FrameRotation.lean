import Canon.Bordism.Higher.ColouredBoundary
import Canon.Lemmas.Bordism.Higher.CircleBordism
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup

/-!
# The frames of a bordism with coloured boundary at a point

The structure of a bordism with coloured boundary, for a classifying pair of the rotation group,
carries some bases of its tangent spaces to frames of the pair.  At every point two of them differ
by a rotation, so they have one orientation.

## Main results

* `FurtherNotions.exists_rotation_of_mem_graph`: two such bases differ by a rotation.
* `FurtherNotions.orientation_eq_of_cons`: for a hyperplane in the tangent space, two bases that such
  bases induce, with a first vector on the same side, have one orientation.
-/

open Bundle Module HigherBord

noncomputable section

namespace FurtherNotions

section Rotation

variable {n d m l : ℕ} {k : Fin d → ℕ} {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup n) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle n E).TotalSpace}

/-- Two bases at one point that the structure of a bordism with coloured boundary carries to frames
of a classifying pair of the rotation group differ by a rotation. -/
theorem exists_rotation_of_mem_graph [NeZero n]
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (p : StableBdryTuple (EuclideanSpace ℝ (Fin n)) E n d m k l) (β : Fin m)
    {x : TotalInf d l} {v v' : Fin n → (ℕ → ℝ) × (Fin d → ℝ)} {q q' : P}
    (h : ∀ i, ((x, v i), (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 β)
    (h' : ∀ i, ((x, v' i), (⟨OrthonormalFrameB.proj (φ q'), OrthonormalFrameB.basis (φ q') i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ p.1.2 β) :
    LinearIndependent ℝ v ∧ ∃ g : Matrix (Fin n) (Fin n) ℝ, g.det = 1 ∧
      ∀ i, v' i = ∑ j, g i j • v j := by
  obtain ⟨p₀, -, -, hp⟩ := p.2
  rw [hp β] at h h'
  obtain ⟨y, V, T, hT⟩ := p₀.exists_linearEquiv_graph β ⟨_, (h 0).1, rfl⟩
  have key : ∀ (a : OrthonormalFrameB n E) (u : Fin n → (ℕ → ℝ) × (Fin d → ℝ)),
      (∀ i, ((x, u i), (⟨a.proj, a.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
        p₀.1.2 β) → ∃ b : OrthonormalBasis (Fin n) ℝ (E y), a = .mk y b ∧
          ∀ i, u i = (T.symm (b i) : (ℕ → ℝ) × (Fin d → ℝ)) := by
    rintro ⟨y', b⟩ u hu
    obtain rfl : y' = y := by
      obtain ⟨_, h0⟩ := (hT _ _).1 (hu 0)
      exact congrArg TotalSpace.proj h0
    refine ⟨b, rfl, fun i => ?_⟩
    obtain ⟨hui, h0⟩ := (hT _ _).1 (hu i)
    rw [show b i = T ⟨u i, hui⟩ from TotalSpace.mk_inj.1 h0, T.symm_apply_apply]
  obtain ⟨b, hb, hv⟩ := key (φ q) v fun i => (h i).1
  obtain ⟨b', hb', hv'⟩ := key (φ q') v' fun i => (h' i).1
  obtain ⟨g, hg⟩ := hφ.1.exists_smul_eq ((hφ.2.2.2.1 q).symm.trans
    ((congrArg OrthonormalFrameB.proj hb).trans
      ((congrArg OrthonormalFrameB.proj hb').symm.trans (hφ.2.2.2.1 q'))))
  obtain rfl : rotateBasis g.1 b = b' := by
    have h1 : φ q' = g.1 • φ q := by
      rw [← hg, hφ.2.2.2.2 g q]
      rfl
    rw [hb, hb'] at h1
    exact (TotalSpace.mk_inj.1 h1).symm
  refine ⟨?_, g.1, MonoidHom.mem_ker.1 g.2, fun i => ?_⟩
  · rw [funext hv]
    exact (b.toBasis.linearIndependent.map' T.symm.toLinearMap
      (LinearMap.ker_eq_bot.2 T.symm.injective)).map' V.subtype V.ker_subtype
  · simp [hv, hv', rotateBasis_apply]

end Rotation

/-- Two bases that differ by a matrix with positive determinant have one orientation. -/
theorem orientation_eq_of_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    {b b' : Basis (Fin m) ℝ V} {g : Matrix (Fin m) (Fin m) ℝ} (hg : 0 < g.det)
    (h : ∀ i, b' i = ∑ j, g i j • b j) : b.orientation = b'.orientation := by
  have hb : b.toMatrix b' = g.transpose := by
    ext j i
    rw [Basis.toMatrix_apply, h, Basis.repr_sum_self]
    rfl
  rwa [Basis.orientation_eq_iff_det_pos, Basis.det_apply, hb, Matrix.det_transpose]

/-- A matrix with positive determinant carries a basis to one with the same orientation. -/
theorem exists_basis_sum_smul {V : Type*} [AddCommGroup V] [Module ℝ V] {m : ℕ}
    (b : Basis (Fin m) ℝ V) {g : Matrix (Fin m) (Fin m) ℝ} (hg : 0 < g.det) :
    ∃ b' : Basis (Fin m) ℝ V, b'.orientation = b.orientation ∧ ∀ i, b' i = ∑ j, g i j • b j := by
  have hdet : b.det (fun i => ∑ j, g i j • b j) = g.det := by
    rw [Basis.det_apply, ← Matrix.det_transpose]
    congr 1
    ext i j
    rw [Matrix.transpose_apply, Basis.toMatrix_apply, Basis.repr_sum_self]
  have hli := (b.is_basis_iff_det (v := fun i => ∑ j, g i j • b j)).2 (hdet ▸ hg.ne'.isUnit)
  have hb' : ∀ i, Basis.mk hli.1 hli.2.ge i = ∑ j, g i j • b j := fun i => Basis.mk_apply _ _ i
  exact ⟨Basis.mk hli.1 hli.2.ge, (orientation_eq_of_sum_smul hg hb').symm, hb'⟩

/-- Let `Λ` carry the bases `b` and `b'` of a vector space into the kernel of `f`, which is negative
at `ν` and `ν'`.  If a matrix with positive determinant carries the linearly independent family of
`ν` and the images of `b` to that of `ν'` and the images of `b'`, the two bases have one
orientation. -/
theorem orientation_eq_of_cons {V A : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup A]
    [Module ℝ A] {m : ℕ} {b b' : Basis (Fin m) ℝ V} {Λ : V →ₗ[ℝ] A} {f : A →ₗ[ℝ] ℝ}
    (hf : ∀ v, f (Λ v) = 0) {ν ν' : A} (hν : f ν < 0) (hν' : f ν' < 0)
    (hli : LinearIndependent ℝ (Fin.cons ν fun i => Λ (b i) : Fin (m + 1) → A))
    {g : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ} (hg : 0 < g.det)
    (h : ∀ i, (Fin.cons ν' fun i => Λ (b' i) : Fin (m + 1) → A) i =
      ∑ j, g i j • (Fin.cons ν fun i => Λ (b i) : Fin (m + 1) → A) j) :
    b.orientation = b'.orientation := by
  have hcol : ∀ i : Fin m, g i.succ 0 = 0 := fun i => by
    have h1 := congrArg f (h i.succ)
    simp only [Fin.cons_succ, Fin.sum_univ_succ, Fin.cons_zero, map_add, map_sum, map_smul, hf,
      mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_right hν.ne
  have h00 : 0 < g 0 0 := by
    have h1 := congrArg f (h 0)
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, map_add, map_sum, map_smul, hf,
      mul_zero, Finset.sum_const_zero, add_zero, smul_eq_mul] at h1
    exact pos_of_mul_neg_left (h1 ▸ hν') hν.le
  have hdet : g.det = g 0 0 * (g.submatrix Fin.succ Fin.succ).det := by
    rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
    simp [hcol]
  have hΛ : Function.Injective Λ := LinearMap.injective_of_linearIndependent b.span_eq
    (hli.comp Fin.succ (Fin.succ_injective m))
  refine orientation_eq_of_sum_smul ((pos_iff_pos_of_mul_pos (hdet ▸ hg)).1 h00) fun i => hΛ ?_
  have h1 := h i.succ
  simp only [Fin.cons_succ, Fin.sum_univ_succ, hcol, zero_smul, zero_add] at h1
  rw [h1, map_sum]
  simp

end FurtherNotions
