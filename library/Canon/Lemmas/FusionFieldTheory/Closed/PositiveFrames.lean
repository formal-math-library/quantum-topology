/-
Positive frames of the bundle of a classifying pair of the rotation group.
-/
import Canon.Lemmas.HomotopyGroup.Contractible
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Topology.ClassifyingReduction
import Canon.Topology.RotationGroup

/-!
# Positive frames of a classifying pair

For a classifying pair `(pr, φ)` of the inclusion of `SO(n)` in `O(n)` with bundle `E` a tuple of
vectors of one fibre is a positive frame when its coordinates in a frame of the pair have positive
determinant. The rotation group acts on positive frames, and the Gram–Schmidt process deforms
them to the frames of the pair, so their homotopy groups are trivial as well.

## Main definitions and results

* `FusionFieldTheory.PositiveFrame φ`: the positive frames, with the action of the rotation group.
* `FusionFieldTheory.PositiveFrame.subsingleton_homotopyGroup`: their homotopy groups are trivial.
-/

open Bundle Module Set Topology InnerProductSpace
open scoped unitInterval Matrix

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]

/-- A positive frame: vectors of one fibre whose matrix of coordinates in some frame of the
family `φ` has positive determinant. -/
structure PositiveFrame (φ : Q → OrthonormalFrameB n E) where
  /-- The point of the base. -/
  proj : X
  /-- The vectors. -/
  vec : Fin n → E proj
  exists_coord : ∃ (q : Q) (C : Matrix (Fin n) (Fin n) ℝ), 0 < C.det ∧ ∀ i,
    (⟨proj, vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
      ⟨(φ q).proj, ∑ j, C i j • (φ q).basis j⟩

namespace PositiveFrame

variable {φ : Q → OrthonormalFrameB n E}

instance [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)] :
    TopologicalSpace (PositiveFrame φ) :=
  .induced (fun y => (y.proj, fun i => (⟨y.proj, y.vec i⟩ :
    TotalSpace (EuclideanSpace ℝ (Fin n)) E))) inferInstance

/-- Positive frames over one point with the same vectors are equal. -/
theorem ext_totalSpace {y y' : PositiveFrame φ} (hp : y.proj = y'.proj)
    (h : ∀ i, (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
      ⟨y'.proj, y'.vec i⟩) : y = y' := by
  obtain ⟨x, b, hb⟩ := y
  obtain ⟨x', b', hb'⟩ := y'
  subst hp
  obtain rfl : b = b' := funext fun i => TotalSpace.mk_inj.1 (h i)
  rfl

/-- A tuple given by positive coordinates in a frame of the family is a positive frame. -/
def ofCoord (q : Q) (C : Matrix (Fin n) (Fin n) ℝ) (hC : 0 < C.det) : PositiveFrame φ where
  proj := (φ q).proj
  vec i := ∑ j, C i j • (φ q).basis j
  exists_coord := ⟨q, C, hC, fun _ => rfl⟩

/-- The frame of a point of the family. -/
def ofPoint (q : Q) : PositiveFrame φ where
  proj := (φ q).proj
  vec i := (φ q).basis i
  exists_coord := ⟨q, 1, by rw [Matrix.det_one]; exact one_pos, fun i => by
    simp [Matrix.one_apply]⟩

instance : MulAction (Matrix.rotationGroup n) (PositiveFrame φ) where
  smul g y :=
    { proj := y.proj
      vec := fun j => ∑ i, g.1.1 j i • y.vec i
      exists_coord := by
        obtain ⟨x, b, q, C, hC, hb⟩ := y
        refine ⟨q, g.1.1 * C, ?_, fun j => ?_⟩
        · have hg : g.1.1.det = 1 := MonoidHom.mem_ker.1 g.2
          rw [Matrix.det_mul, hg, one_mul]
          exact hC
        · rcases n with _ | m
          · exact j.elim0
          obtain rfl : x = (φ q).proj := congrArg TotalSpace.proj (hb 0)
          refine congrArg (TotalSpace.mk _) ?_
          simp only [fun i => TotalSpace.mk_inj.1 (hb i), Finset.smul_sum, smul_smul,
            Matrix.mul_apply, Finset.sum_smul]
          exact Finset.sum_comm }
  one_smul y := ext_totalSpace rfl fun j => congrArg (TotalSpace.mk _) (by
    change ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) j i • y.vec i = y.vec j
    simp [Matrix.one_apply])
  mul_smul g h y := ext_totalSpace rfl fun j => congrArg (TotalSpace.mk _) (by
    change ∑ i, (g.1.1 * h.1.1) j i • y.vec i = ∑ k, g.1.1 j k • ∑ i, h.1.1 k i • y.vec i
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm)

/-- The rotated frame has the rotated vectors. -/
theorem vec_smul (g : Matrix.rotationGroup n) (y : PositiveFrame φ) (j : Fin n) :
    (g • y).vec j = ∑ i, g.1.1 j i • y.vec i :=
  rfl

/-- Rotating does not move the point of the base. -/
theorem proj_smul (g : Matrix.rotationGroup n) (y : PositiveFrame φ) : (g • y).proj = y.proj :=
  rfl

/-- Combinations of a positive frame with a matrix of positive determinant form a positive
frame. -/
theorem exists_recombine (y : PositiveFrame φ) {D : Matrix (Fin n) (Fin n) ℝ} (hD : 0 < D.det) :
    ∃ y' : PositiveFrame φ, ∀ i,
      (⟨y.proj, ∑ j, D i j • y.vec j⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨y'.proj, y'.vec i⟩ := by
  obtain ⟨x, b, q, C, hC, hb⟩ := y
  refine ⟨⟨x, fun i => ∑ j, D i j • b j, q, D * C,
    (Matrix.det_mul D C).symm ▸ mul_pos hD hC, fun i => ?_⟩, fun i => rfl⟩
  rcases n with _ | m
  · exact i.elim0
  obtain rfl : x = (φ q).proj := congrArg TotalSpace.proj (hb 0)
  refine congrArg (TotalSpace.mk _) ?_
  simp only [fun j => TotalSpace.mk_inj.1 (hb j), Finset.smul_sum, smul_smul,
    Matrix.mul_apply, Finset.sum_smul]
  exact Finset.sum_comm

/-- A combination of a positive frame does not change when the frame and the coefficients are
rotated together. -/
theorem sum_smul_vec_smul (g : Matrix.rotationGroup n) (y : PositiveFrame φ) (c : Fin n → ℝ) :
    ∑ j, (∑ i, g.1.1 j i * c i) • (g • y).vec j = ∑ i, c i • y.vec i := by
  have hg : g.1.1ᵀ * g.1.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 g.1.2
  change ∑ j, (∑ i, g.1.1 j i * c i) • ∑ l, g.1.1 j l • y.vec l = _
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  calc ∑ j, (∑ i, g.1.1 j i * c i) * g.1.1 j l = ∑ i, (g.1.1ᵀ * g.1.1) l i * c i := by
        simp only [Finset.sum_mul, Matrix.mul_apply, Matrix.transpose_apply]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    _ = c l := by simp [hg, Matrix.one_apply]

variable [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]

/-- The topology is induced by the point and the vectors. -/
theorem isInducing_toProd : IsInducing fun y : PositiveFrame φ =>
    (y.proj, fun i => (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :=
  ⟨rfl⟩

/-- The point of the base depends continuously on the frame. -/
theorem continuous_proj : Continuous (proj : PositiveFrame φ → X) :=
  continuous_fst.comp isInducing_toProd.continuous

/-- The vectors depend continuously on the frame. -/
theorem continuous_vec (i : Fin n) : Continuous fun y : PositiveFrame φ =>
    (⟨y.proj, y.vec i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
  (continuous_apply i).comp (continuous_snd.comp isInducing_toProd.continuous)

variable [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

instance : ContinuousSMul (Matrix.rotationGroup n) (PositiveFrame φ) := by
  have hval : Continuous fun g : Matrix.rotationGroup n => (g.1.1 : Matrix (Fin n) (Fin n) ℝ) :=
    continuous_subtype_val.comp continuous_subtype_val
  refine ⟨isInducing_toProd.continuous_iff.2 ((continuous_proj.comp continuous_snd).prodMk
    (continuous_pi fun j => ?_))⟩
  exact continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
    (f := fun z : Matrix.rotationGroup n × PositiveFrame φ => z.2.proj)
    (continuous_proj.comp continuous_snd) (c := fun i z => z.1.1.1 j i)
    (v := fun i z => z.2.vec i)
    (fun i _ => (continuous_apply i).comp ((continuous_apply j).comp (hval.comp continuous_fst)))
    (fun i _ => (continuous_vec i).comp continuous_snd)

end PositiveFrame

section Triangular

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Vectors with triangular coordinates of positive diagonal in an orthonormal basis have
positive determinant in it. -/
theorem det_inner_pos_of_triangular (e : OrthonormalBasis (Fin n) ℝ V) {v : Fin n → V}
    (h : ∀ i j, i < j → inner ℝ (e j) (v i) = 0) (hd : ∀ i, 0 < inner ℝ (e i) (v i)) :
    0 < (Matrix.of fun i j => inner ℝ (e j) (v i) : Matrix (Fin n) (Fin n) ℝ).det := by
  refine (Finset.prod_pos (s := Finset.univ) fun i _ => hd i).trans_eq ?_
  exact (Matrix.det_of_isLowerTriangular (Matrix.of fun i j => inner ℝ (e j) (v i))
    fun i j hij => h i j hij).symm

/-- A linearly independent tuple is triangular in its Gram–Schmidt basis, with positive
diagonal. -/
theorem inner_gramSchmidtNormed_triangular {v : Fin n → V} (hv : LinearIndependent ℝ v) :
    (∀ i j, i < j → inner ℝ (gramSchmidtNormed ℝ v j) (v i) = 0) ∧
      ∀ i, 0 < inner ℝ (gramSchmidtNormed ℝ v i) (v i) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [gramSchmidtNormed, inner_smul_left, gramSchmidt_inv_triangular ℝ v hij, mul_zero]
  · have : inner ℝ (gramSchmidt ℝ v i) (v i) = ‖gramSchmidt ℝ v i‖ ^ 2 := by
      conv_lhs => rw [gramSchmidt_def'' ℝ v i]
      rw [inner_add_right, inner_sum, Finset.sum_eq_zero fun j hj => ?_, add_zero,
        real_inner_self_eq_norm_sq]
      rw [inner_smul_right, gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.1 hj).ne', mul_zero]
    rw [gramSchmidtNormed, inner_smul_left, this]
    have := norm_pos_iff.2 (gramSchmidt_ne_zero i hv)
    simp only [conj_trivial]
    positivity

end Triangular

namespace PositiveFrame

variable [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup n) Q]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → OrthonormalFrameB n E}

omit [TopologicalSpace Q] in
/-- A positive frame is linearly independent. -/
theorem linearIndependent_vec (y : PositiveFrame φ) :
    LinearIndependent ℝ y.vec := by
  obtain ⟨x, b, q, C, hC, hb⟩ := y
  rcases n with _ | m
  · exact linearIndependent_empty_type
  obtain rfl : x = OrthonormalFrameB.proj (φ q) := congrArg TotalSpace.proj (hb 0)
  let e := OrthonormalFrameB.basis (φ q)
  have h : IsUnit (e.toBasis.det b) := by
    have : e.toBasis.toMatrix b = C.transpose := by
      ext i j
      rw [Basis.toMatrix_apply, TotalSpace.mk_inj.1 (hb j)]
      simp [e, Finset.sum_apply]
    rw [Basis.det_apply, this, Matrix.det_transpose]
    exact hC.ne'.isUnit
  exact (e.toBasis.is_basis_iff_det.2 h).1

/-- The Gram–Schmidt process takes a positive frame to a frame of the pair, of one point. -/
theorem exists_eq_gramSchmidt (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) [NeZero n]
    (y : PositiveFrame φ) :
    ∃! q : Q, ∀ i, (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, gramSchmidtNormed ℝ y.vec i⟩ := by
  have hli := y.linearIndependent_vec
  obtain ⟨x, b, q₀, C, hC, hb⟩ := y
  obtain rfl : x = OrthonormalFrameB.proj (φ q₀) := congrArg TotalSpace.proj (hb 0)
  let e₀ := OrthonormalFrameB.basis (φ q₀)
  have : FiniteDimensional ℝ (E (OrthonormalFrameB.proj (φ q₀))) :=
    Module.Finite.of_basis e₀.toBasis
  have hu := gramSchmidtNormed_orthonormal (𝕜 := ℝ) hli
  let u : OrthonormalBasis (Fin n) ℝ (E (OrthonormalFrameB.proj (φ q₀))) :=
    OrthonormalBasis.mk hu (by
      rw [span_gramSchmidtNormed_range, span_gramSchmidt]
      exact (hli.span_eq_top_of_card_eq_finrank'
        (by rw [finrank_eq_card_basis e₀.toBasis])).ge)
  have hu' : ∀ i, u i = gramSchmidtNormed ℝ b i := fun i => by simp [u]
  let g : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => inner ℝ (e₀ j) (u i)
  let T : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => inner ℝ (u j) (b i)
  have hT : 0 < T.det := det_inner_pos_of_triangular u
    (fun i j h => by rw [hu']; exact (inner_gramSchmidtNormed_triangular hli).1 i j h)
    (fun i => by rw [hu']; exact (inner_gramSchmidtNormed_triangular hli).2 i)
  have hCT : C = T * g := by
    ext i l
    rw [Matrix.mul_apply]
    have h1 : inner ℝ (e₀ l) (b i) = C i l := by
      rw [TotalSpace.mk_inj.1 (hb i), e₀.orthonormal.inner_right_fintype]
    have h2 : inner ℝ (e₀ l) (∑ j, inner ℝ (u j) (b i) • u j) = C i l := by
      rw [u.sum_repr' (b i)]
      exact h1
    rw [inner_sum] at h2
    simpa [T, g, real_inner_smul_right] using h2.symm
  have hgg : g * g.transpose = 1 := by
    ext i l
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 u.orthonormal i l,
      ← e₀.sum_inner_mul_inner (u i) (u l)]
    exact Finset.sum_congr rfl fun j _ => by simp [g, real_inner_comm]
  have hdet : g.det = 1 := by
    have h : 0 < g.det := by
      rw [hCT, Matrix.det_mul] at hC
      exact (pos_iff_pos_of_mul_pos hC).1 hT
    have h1 := congrArg Matrix.det hgg
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h1
    nlinarith
  let γ : Matrix.rotationGroup n :=
    ⟨⟨g, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 hgg⟩, MonoidHom.mem_ker.2 hdet⟩
  refine ⟨γ • q₀, fun i => ?_, fun q hq => ?_⟩
  · rw [hφ.2.2.2.2]
    refine congrArg (TotalSpace.mk _) ?_
    rw [← hu']
    refine (rotateBasis_apply γ.1 e₀ i).trans ?_
    rw [← e₀.sum_repr' (u i)]
    rfl
  · have hp : pr q₀ = pr q := by
      rw [← hφ.2.2.2.1, ← hφ.2.2.2.1]
      exact (congrArg TotalSpace.proj (hq 0)).symm
    obtain ⟨g', rfl⟩ := hφ.1.exists_smul_eq hp
    refine congrArg (fun γ' : Matrix.rotationGroup n => γ' • q₀)
      (Subtype.ext (Subtype.ext (Matrix.ext fun i l => ?_)))
    have h : ∑ j, g'.1.1 i j • e₀ j = u i := by
      rw [hu']
      have h1 := hq i
      rw [hφ.2.2.2.2] at h1
      exact (rotateBasis_apply g'.1 e₀ i).symm.trans (TotalSpace.mk_inj.1 h1)
    change g'.1.1 i l = inner ℝ (e₀ l) (u i)
    rw [← h, e₀.orthonormal.inner_right_fintype]

variable [NeZero n] (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
  Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)

/-- The point of the pair whose frame is the Gram–Schmidt frame of a positive frame. -/
def retract (y : PositiveFrame φ) : Q :=
  (exists_eq_gramSchmidt hφ y).choose

/-- The frame of the retraction is the Gram–Schmidt frame. -/
theorem retract_spec (y : PositiveFrame φ) (i : Fin n) :
    (⟨OrthonormalFrameB.proj (φ (retract hφ y)), OrthonormalFrameB.basis (φ (retract hφ y)) i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, gramSchmidtNormed ℝ y.vec i⟩ :=
  (exists_eq_gramSchmidt hφ y).choose_spec.1 i

/-- The retraction is continuous. -/
theorem continuous_retract : Continuous (retract hφ) := by
  have := hφ.1.continuousSMul
  refine continuous_iff_continuousAt.2 fun y₀ => ?_
  obtain ⟨c, hc, -⟩ := hφ.1 y₀.proj
  let O : Set (PositiveFrame φ) := proj ⁻¹' c.baseSet
  have hO : IsOpen O := c.open_baseSet.preimage continuous_proj
  let s : O → Q := fun y => c.toOpenPartialHomeomorph.symm (y.1.proj, 1)
  have hs : ∀ y : O, pr (s y) = y.1.proj := fun y => c.proj_symm_apply' y.2
  have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
    ((continuous_proj.comp continuous_subtype_val).prodMk continuous_const)
    fun y => c.mem_target.2 y.2
  have hp : ∀ y : O, pr (s y) = pr (retract hφ y.1) := fun y => by
    rw [hs, ← hφ.2.2.2.1]
    exact (congrArg TotalSpace.proj (retract_spec hφ y.1 0)).symm
  choose g hg using fun y => hφ.1.exists_smul_eq (hp y)
  have hgc : Continuous g := by
    refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_matrix fun i l => ?_))
    have h : ∀ y, (g y).1.1 i l = inner ℝ (OrthonormalFrameB.basis (φ (s y)) l)
        ((OrthonormalFrameB.basis ((g y).1 • φ (s y))) i) := fun y => by
      refine Eq.trans ?_ (congrArg (fun w => inner ℝ _ w) (rotateBasis_apply _ _ i).symm)
      exact ((OrthonormalFrameB.basis (φ (s y))).orthonormal.inner_right_fintype _ l).symm
    refine (Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun y : O => OrthonormalFrameB.proj (φ (s y)))
      ((OrthonormalFrameB.continuous_basis_apply l).comp (hφ.2.2.1.comp hsc))
      (w := fun y => (OrthonormalFrameB.basis ((g y).1 • φ (s y))) i) ?_).congr fun y => (h y).symm
    refine (continuous_gramSchmidtNormed (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (fun y : O => y.1.vec) (fun j => (continuous_vec j).comp continuous_subtype_val)
      (fun y => y.1.linearIndependent_vec) i).congr fun y => ?_
    have e : (g y).1 • φ (s y) = φ (retract hφ y.1) :=
      (hφ.2.2.2.2 (g y) (s y)).symm.trans (congrArg φ (hg y))
    exact (retract_spec hφ y.1 i).symm.trans (congrArg (fun w : OrthonormalFrameB n E =>
      (⟨w.proj, w.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) e.symm)
  refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨y₀, hc⟩ : O))).1 ?_
  exact (hgc.smul hsc).continuousAt.congr (Filter.Eventually.of_forall hg)

omit [MulAction (Matrix.rotationGroup n) Q] [FiberBundle (EuclideanSpace ℝ (Fin n)) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] [NeZero n] in
/-- The frame of a point depends continuously on it. -/
theorem continuous_ofPoint (hc : Continuous φ) :
    Continuous (ofPoint (n := n) (E := E) (φ := φ)) :=
  isInducing_toProd.continuous_iff.2 ((OrthonormalFrameB.continuous_proj.comp hc).prodMk
    (continuous_pi fun i => (OrthonormalFrameB.continuous_basis_apply i).comp hc))

include hφ in
/-- Positive frames deform to the frames of the pair. -/
theorem exists_homotopy_retract :
    ∃ H : C(I × PositiveFrame φ, PositiveFrame φ),
      (∀ y, H (0, y) = y) ∧ ∀ y, H (1, y) = ofPoint (retract hφ y) := by
  let v : I → ∀ y : PositiveFrame φ, Fin n → E y.proj := fun t y i =>
    (1 - (t : ℝ)) • y.vec i + (t : ℝ) • gramSchmidtNormed ℝ y.vec i
  have hmem : ∀ t y, ∃ (q : Q) (C : Matrix (Fin n) (Fin n) ℝ), 0 < C.det ∧ ∀ i,
      (⟨y.proj, v t y i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨OrthonormalFrameB.proj (φ q), ∑ j, C i j • OrthonormalFrameB.basis (φ q) j⟩ := by
    intro t y
    have hli := y.linearIndependent_vec
    have hs := retract_spec hφ y
    obtain ⟨x, b, hb⟩ := y
    obtain ⟨q, hq⟩ : ∃ q, q = retract hφ ⟨x, b, hb⟩ := ⟨_, rfl⟩
    rw [← hq] at hs
    obtain rfl : OrthonormalFrameB.proj (φ q) = x := congrArg TotalSpace.proj (hs 0)
    have he : ∀ i, OrthonormalFrameB.basis (φ q) i = gramSchmidtNormed ℝ b i :=
      fun i => TotalSpace.mk_inj.1 (hs i)
    let e := OrthonormalFrameB.basis (φ q)
    have hw : ∀ i, v t ⟨_, b, hb⟩ i = (1 - (t : ℝ)) • b i + (t : ℝ) • e i := fun i => by
      simp [v, e, he]
    obtain ⟨htri, hdia⟩ := inner_gramSchmidtNormed_triangular hli
    refine ⟨q, Matrix.of fun i j => inner ℝ (e j) (v t ⟨_, b, hb⟩ i),
      det_inner_pos_of_triangular e (fun i j hij => ?_) (fun i => ?_),
      fun i => congrArg (TotalSpace.mk _) (e.sum_repr' _).symm⟩
    · rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        e.orthonormal.2 hij.ne', he, htri i j hij]
      simp
    · rw [hw, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq, e.orthonormal.1 i, he]
      rcases t.2.2.eq_or_lt with ht | ht
      · rw [ht]
        norm_num
      · nlinarith [mul_pos (sub_pos.2 ht) (hdia i), t.2.1]
  refine ⟨⟨fun z => ⟨z.2.proj, v z.1 z.2, hmem z.1 z.2⟩, isInducing_toProd.continuous_iff.2
    ((continuous_proj.comp continuous_snd).prodMk (continuous_pi fun i => ?_))⟩,
    fun y => ext_totalSpace rfl fun i => congrArg (TotalSpace.mk _) (by simp [v]),
    fun y => ext_totalSpace (congrArg TotalSpace.proj (retract_spec hφ y 0)).symm fun i => ?_⟩
  · have hgs : Continuous fun z : I × PositiveFrame φ =>
        (⟨z.2.proj, gramSchmidtNormed ℝ z.2.vec i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E) :=
      (continuous_gramSchmidtNormed (F := EuclideanSpace ℝ (Fin n)) (E := E)
        (fun y : PositiveFrame φ => y.vec) continuous_vec
        (fun y => y.linearIndependent_vec) i).comp continuous_snd
    refine (continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
      (f := fun z : I × PositiveFrame φ => z.2.proj)
      (continuous_proj.comp continuous_snd)
      (c := fun (b : Bool) z => if b then (z.1 : ℝ) else 1 - (z.1 : ℝ))
      (v := fun b z => if b then gramSchmidtNormed ℝ z.2.vec i else z.2.vec i)
      (fun b _ => by cases b <;> simp <;> fun_prop)
      (fun b _ => by cases b; exacts [(continuous_vec i).comp continuous_snd, hgs])).congr
      fun z => congrArg (TotalSpace.mk _) ?_
    simp [v, add_comm]
  · refine Eq.trans (congrArg (TotalSpace.mk y.proj) ?_) (retract_spec hφ y i).symm
    simp [v]

include hφ in
/-- **The positive frames have trivial homotopy groups.** -/
theorem subsingleton_homotopyGroup (k : ℕ) (y : PositiveFrame φ) :
    Subsingleton (HomotopyGroup.Pi k (PositiveFrame φ) y) := by
  obtain ⟨H, H0, H1⟩ := exists_homotopy_retract hφ
  let ι : C(Q, PositiveFrame φ) := ⟨ofPoint, continuous_ofPoint hφ.2.2.1⟩
  let r : C(PositiveFrame φ, Q) := ⟨retract hφ, continuous_retract hφ⟩
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hpath : ∀ a : PositiveFrame φ, Joined a (ι (r a)) := fun a =>
      ⟨{ toFun := fun t => H (t, a), continuous_toFun := by fun_prop,
         source' := H0 a, target' := H1 a }⟩
    have : Subsingleton (HomotopyGroup.Pi 0 Q (r y)) := hφ.2.1.2 0 (r y)
    have hQ : Subsingleton (ZerothHomotopy Q) :=
      (HomotopyGroup.pi0EquivZerothHomotopy (X := Q) (x := r y)).symm.subsingleton
    have hY : Subsingleton (ZerothHomotopy (PositiveFrame φ)) := by
      refine ⟨fun a b => ?_⟩
      induction a using Quotient.inductionOn
      induction b using Quotient.inductionOn
      rename_i a b
      obtain ⟨γ⟩ := Quotient.exact (Subsingleton.elim (α := ZerothHomotopy Q)
        (Quotient.mk (pathSetoid Q) (r a)) (Quotient.mk (pathSetoid Q) (r b)))
      exact Quotient.sound ((hpath a).trans (Joined.trans ⟨γ.map ι.continuous⟩ (hpath b).symm))
    exact (HomotopyGroup.pi0EquivZerothHomotopy
      (X := PositiveFrame φ) (x := y)).subsingleton
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  refine subsingleton_of_forall_eq (Quotient.mk _ GenLoop.const) fun g => ?_
  induction g using Quotient.inductionOn with
  | h γ =>
    let γ' : GenLoop (Fin k) Q (r y) :=
      ⟨r.comp γ.1, fun t ht => congrArg r (γ.2 t ht)⟩
    obtain ⟨L⟩ : GenLoop.Homotopic γ' GenLoop.const :=
      Quotient.exact ((hφ.2.1.2 k (r y)).elim _ _)
    let K₁ : ContinuousMap.Homotopy γ.1 ((ι.comp r).comp γ.1) :=
      { toFun := fun p => H (p.1, γ p.2)
        continuous_toFun := by fun_prop
        map_zero_left := fun t => H0 _
        map_one_left := fun t => H1 _ }
    let K₂ : ContinuousMap.Homotopy ((ι.comp r).comp γ.1)
        (ContinuousMap.const _ (ι (r y))) :=
      { toFun := fun p => ι (L p)
        continuous_toFun := ι.continuous.comp L.continuous
        map_zero_left := fun t => congrArg ι (L.apply_zero t)
        map_one_left := fun t => congrArg ι (L.apply_one t) }
    refine Quotient.sound (GenLoop.homotopic_const_of_homotopy γ (K₁.trans K₂)
      fun s t ht t' ht' => ?_)
    have hγ : γ t = γ t' := (γ.2 t ht).trans (γ.2 t' ht').symm
    rw [ContinuousMap.Homotopy.trans_apply, ContinuousMap.Homotopy.trans_apply]
    split
    · exact congrArg H (Prod.ext rfl hγ)
    · exact congrArg ι ((L.eq_fst _ ht).trans ((congrArg r hγ).trans (L.eq_fst _ ht').symm))

end PositiveFrame

end FusionFieldTheory
