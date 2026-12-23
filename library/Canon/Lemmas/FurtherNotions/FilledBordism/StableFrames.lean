import Canon.Lemmas.FusionFieldTheory.Closed.EmbeddedFrames
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantHomotopy
import Canon.Lemmas.FusionFieldTheory.Closed.PositiveFrames

/-!
# Framings of a manifold plus a line

Let the tangent spaces of an oriented closed manifold be embedded in a Euclidean space `V`.
Continuous linear maps from `V × ℝ` to the fibres of the bundle of a classifying pair, of rank one
more, that send the downward unit vector followed by a positive basis of a tangent space to a
positive frame are a structure on the product of the manifold with a line.  Two such families that
are given near a closed part of the manifold are joined by a path on the whole manifold.

## Main definitions and results

* `FurtherNotions.lineRotation`: a rotation with a further first axis that it fixes.
* `FurtherNotions.isOpen_setOf_positiveFrame`: being a positive frame is an open condition.
* `FurtherNotions.exists_linearMaps_between`: the path.
-/

open Bundle Module Set Topology Function FusionFieldTheory
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FurtherNotions

section Rotation

variable {m : ℕ}

/-- A matrix with a further first row and column, which are zero but for a one on the diagonal. -/
def lineMatrix (g : Matrix (Fin m) (Fin m) ℝ) : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (g i))

theorem lineMatrix_mul (g h : Matrix (Fin m) (Fin m) ℝ) :
    lineMatrix (g * h) = lineMatrix g * lineMatrix h := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [lineMatrix, Matrix.mul_apply, Fin.sum_univ_succ]

theorem lineMatrix_one : lineMatrix (1 : Matrix (Fin m) (Fin m) ℝ) = 1 := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [lineMatrix, Matrix.one_apply, Fin.succ_ne_zero, (Fin.succ_ne_zero _).symm]

theorem lineMatrix_transpose (g : Matrix (Fin m) (Fin m) ℝ) :
    lineMatrix gᵀ = (lineMatrix g)ᵀ := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [lineMatrix]

theorem det_lineMatrix (g : Matrix (Fin m) (Fin m) ℝ) : (lineMatrix g).det = g.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [lineMatrix, Matrix.submatrix]
  rfl

/-- A rotation with a further first axis that it fixes. -/
def lineRotation : Matrix.rotationGroup m →* Matrix.rotationGroup (m + 1) where
  toFun g := ⟨⟨lineMatrix g.1.1, (Matrix.mem_orthogonalGroup_iff _ ℝ).2 (by
    rw [← lineMatrix_transpose, ← lineMatrix_mul,
      (Matrix.mem_orthogonalGroup_iff _ ℝ).1 g.1.2, lineMatrix_one])⟩,
    MonoidHom.mem_ker.2 ((det_lineMatrix g.1.1).trans (MonoidHom.mem_ker.1 g.2))⟩
  map_one' := Subtype.ext (Subtype.ext lineMatrix_one)
  map_mul' g h := Subtype.ext (Subtype.ext (lineMatrix_mul g.1.1 h.1.1))

theorem continuous_lineRotation : Continuous (lineRotation (m := m)) := by
  refine continuous_induced_rng.2 (continuous_induced_rng.2 (continuous_matrix fun i j => ?_))
  have h : ∀ a b, Continuous fun g : Matrix.rotationGroup m => g.1.1 a b := fun a b =>
    Continuous.matrix_elem (continuous_subtype_val.comp continuous_subtype_val) a b
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  exacts [continuous_const, continuous_const, continuous_const, h i j]

end Rotation

section Open

variable {n : ℕ} [NeZero n] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] {pr : Q → X}
  {φ : Q → OrthonormalFrameB n E}

/-- Continuously varying vectors of the fibres that are a positive frame at a point are one near
it. -/
theorem isOpen_setOf_positiveFrame
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ) {Z : Type*}
    [TopologicalSpace Z] {g : Z → X} {v : ∀ z, Fin n → E (g z)}
    (hv : ∀ i, Continuous fun z => (⟨g z, v z i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) :
    IsOpen {z | ∃ y : PositiveFrame φ, ∀ i,
      (⟨g z, v z i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y.proj, y.vec i⟩} := by
  have hg : Continuous g := (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin n)) E).comp (hv 0)
  refine isOpen_iff_mem_nhds.2 fun z₀ ⟨y, hy⟩ => ?_
  obtain ⟨q₀, C, hC, hq₀⟩ := y.exists_coord
  have hqz : pr q₀ = g z₀ := (hφ.2.2.2.1 q₀).symm.trans
    (congrArg TotalSpace.proj ((hy 0).trans (hq₀ 0))).symm
  -- a section of the pair through the point
  obtain ⟨c, hc, -⟩ := hφ.1 (g z₀)
  let O : Set Z := g ⁻¹' c.baseSet
  have hO : IsOpen O := c.open_baseSet.preimage hg
  let s : O → Q := fun z => c.toOpenPartialHomeomorph.symm (g z.1, (c q₀).2)
  have hs : ∀ z : O, OrthonormalFrameB.proj (φ (s z)) = g z.1 := fun z =>
    (hφ.2.2.2.1 _).trans (c.proj_symm_apply' z.2)
  have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
    ((hg.comp continuous_subtype_val).prodMk continuous_const) fun z => c.mem_target.2 z.2
  have hs₀ : s ⟨z₀, hc⟩ = q₀ := by
    change c.toOpenPartialHomeomorph.symm (g z₀, (c q₀).2) = q₀
    rw [← hqz]
    exact c.symm_apply_mk_proj (c.mem_source.2 (hqz ▸ hc))
  have hw : ∀ z : O, ∃ w : Fin n → E (OrthonormalFrameB.proj (φ (s z))), ∀ i,
      (⟨_, w i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨g z.1, v z.1 i⟩ := fun z => by
    rw [hs z]
    exact ⟨v z.1, fun _ => rfl⟩
  choose w hw using hw
  -- the coordinates in this section
  let D : O → Matrix (Fin n) (Fin n) ℝ := fun z =>
    Matrix.of fun i j => inner ℝ (OrthonormalFrameB.basis (φ (s z)) j) (w z i)
  have hD : Continuous fun z => (D z).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact Continuous.inner_bundle (F := EuclideanSpace ℝ (Fin n)) (E := E)
      (b := fun z : O => OrthonormalFrameB.proj (φ (s z)))
      ((OrthonormalFrameB.continuous_basis_apply j).comp (hφ.2.2.1.comp hsc))
      (((hv i).comp continuous_subtype_val).congr fun z => (hw z i).symm)
  have hwD : ∀ z i, w z i = ∑ j, D z i j • OrthonormalFrameB.basis (φ (s z)) j := fun z i =>
    ((OrthonormalFrameB.basis (φ (s z))).sum_repr' (w z i)).symm
  have hD₀ : 0 < (D ⟨z₀, hc⟩).det := by
    have h : ∀ i, (⟨_, w ⟨z₀, hc⟩ i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
        ⟨(φ q₀).proj, ∑ j, C i j • (φ q₀).basis j⟩ := fun i =>
      (hw ⟨z₀, hc⟩ i).trans ((hy i).trans (hq₀ i))
    have hDC : D ⟨z₀, hc⟩ = C := by
      ext i j
      change inner ℝ (OrthonormalFrameB.basis (φ (s ⟨z₀, hc⟩)) j) (w ⟨z₀, hc⟩ i) = C i j
      generalize w ⟨z₀, hc⟩ = w₀ at h
      revert w₀
      rw [hs₀]
      intro w₀ h
      rw [TotalSpace.mk_inj.1 (h i)]
      exact (OrthonormalFrameB.basis (φ q₀)).orthonormal.inner_right_fintype _ j
    rwa [hDC]
  refine Filter.mem_of_superset ((hO.isOpenEmbedding_subtypeVal.isOpenMap _
    (isOpen_lt continuous_const hD)).mem_nhds ⟨⟨z₀, hc⟩, hD₀, rfl⟩) ?_
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨PositiveFrame.ofCoord (s z) (D z) hz, fun i => (hw z i).symm.trans
    (congrArg (TotalSpace.mk _) (hwD z i))⟩

end Open

section Family

variable {m : ℕ} [NeZero m] {X Q : Type} {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {φ : Q → OrthonormalFrameB (m + 1) E}
  {H : Type} [TopologicalSpace H] {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin m)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {o : Manifold.Orientation IM M} {L : ∀ x : M, TangentSpace IM x →ₗ[ℝ] V}

/-- The downward unit vector, followed by the vectors of a frame. -/
def lineVec (z : EmbeddedFrames o L) : Fin (m + 1) → V × ℝ :=
  Fin.cons (0, -1) fun i => (EmbeddedFrames.vec z i, 0)

/-- The coordinates of a vector in the downward unit vector and a frame. -/
def lineCoord (z : EmbeddedFrames o L) (w : V × ℝ) : Fin (m + 1) → ℝ :=
  Fin.cons (-w.2) fun i => inner ℝ (EmbeddedFrames.vec z i) w.1

theorem lineVec_smul (γ : Matrix.rotationGroup m) (z : EmbeddedFrames o L) (j : Fin (m + 1)) :
    lineVec (γ • z) j = ∑ i, (lineRotation γ).1.1 j i • lineVec z i := by
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [lineVec, lineRotation, lineMatrix, Fin.sum_univ_succ]
  · rw [Fin.sum_univ_succ]
    refine Prod.ext ?_ ?_ <;>
      simp [lineVec, lineRotation, lineMatrix, EmbeddedFrames.vec_smul, Prod.fst_sum, Prod.snd_sum]

theorem lineCoord_smul (γ : Matrix.rotationGroup m) (z : EmbeddedFrames o L) (w : V × ℝ) :
    lineCoord (γ • z) w = fun j => ∑ i, (lineRotation γ).1.1 j i * lineCoord z w i := by
  funext j
  refine Fin.cases ?_ (fun j => ?_) j <;>
    simp [lineCoord, lineRotation, lineMatrix, Fin.sum_univ_succ, EmbeddedFrames.vec_smul,
      sum_inner, real_inner_smul_left]

theorem continuous_lineVec (i : Fin (m + 1)) :
    Continuous fun z : EmbeddedFrames o L => lineVec z i := by
  refine Fin.cases continuous_const (fun i => ?_) i
  exact ((continuous_apply i).comp EmbeddedFrames.continuous_vec).prodMk continuous_const

omit [NeZero m] in
/-- A tangent vector and a height are combined from their coordinates. -/
theorem sum_lineCoord_smul_lineVec (z : EmbeddedFrames o L)
    (u : TangentSpace IM (EmbeddedFrames.proj z)) (s : ℝ) :
    ∑ i, lineCoord z (L _ u, s) i • lineVec z i = (L _ u, s) := by
  obtain ⟨horth, b, -, hb⟩ := z.2
  have hLb : L (EmbeddedFrames.proj z) u = ∑ i, b.repr u i • EmbeddedFrames.vec z i :=
    (congrArg (L (EmbeddedFrames.proj z)) (b.sum_repr u).symm).trans ((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun i _ => (map_smul _ _ _).trans (congrArg _ (hb i))))
  have hc : ∀ i, inner ℝ (EmbeddedFrames.vec z i) (L (EmbeddedFrames.proj z) u) = b.repr u i :=
    fun i => by
      rw [hLb]
      exact (show Orthonormal ℝ (EmbeddedFrames.vec z) from horth).inner_right_fintype _ i
  rw [Fin.sum_univ_succ]
  refine Prod.ext ?_ ?_
  · simp [lineCoord, lineVec, Prod.fst_sum, hc, ← hLb]
  · simp [lineCoord, lineVec, Prod.snd_sum]

variable [TopologicalSpace X] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup (m + 1)) Q]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1))) E] {pr : Q → X}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1) :
    Matrix.rotationGroup (m + 1) →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) pr φ)
  [T2Space M] [CompactSpace M]
  (hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin m → ℝ), x ∈ c.source)
  (hL : ∀ x, Injective (L x)) (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2)
  {K : Set M} (hK : IsClosed K)

include hφ hchart hL hLc hK in
/-- Linear maps that are positive over a closed part of the manifold are given there by an
equivariant family of positive frames on the frames of the whole manifold. -/
theorem exists_equivariant_of_linearMaps {g : M → X} (B : ∀ x, V × ℝ →ₗ[ℝ] E (g x))
    (hB : Continuous fun w : M × (V × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g w.1) (B w.1 w.2))
    (hpos : ∀ z : EmbeddedFrames o L, EmbeddedFrames.proj z ∈ K → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g (EmbeddedFrames.proj z), B (EmbeddedFrames.proj z) (lineVec z i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨y.proj, y.vec i⟩) :
    ∃ F : C(EmbeddedFrames o L, PositiveFrame φ),
      (∀ (γ : Matrix.rotationGroup m) z, F (γ • z) = lineRotation γ • F z) ∧
      ∀ z, EmbeddedFrames.proj z ∈ K → ∀ i,
        (⟨g (EmbeddedFrames.proj z), B (EmbeddedFrames.proj z) (lineVec z i)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨(F z).proj, (F z).vec i⟩ := by
  classical
  let _ : MulAction (Matrix.rotationGroup m) (PositiveFrame φ) :=
    MulAction.compHom _ (lineRotation (m := m))
  have : ContinuousSMul (Matrix.rotationGroup m) (PositiveFrame φ) :=
    ⟨(continuous_lineRotation.comp continuous_fst).smul continuous_snd⟩
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let val : EmbeddedFrames o L → Fin (m + 1) → TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E :=
    fun z i => ⟨g (EmbeddedFrames.proj z), B (EmbeddedFrames.proj z) (lineVec z i)⟩
  have hval : ∀ i, Continuous fun z => val z i := fun i =>
    hB.comp (EmbeddedFrames.continuous_proj.prodMk (continuous_lineVec i))
  let O : Set (EmbeddedFrames o L) := {z | ∃ y : PositiveFrame φ, ∀ i, val z i = ⟨y.proj, y.vec i⟩}
  have hO : IsOpen O := isOpen_setOf_positiveFrame hφ hval
  have hrot : ∀ (γ : Matrix.rotationGroup m) z (y : PositiveFrame φ),
      (∀ i, val z i = ⟨y.proj, y.vec i⟩) → ∀ i, val (γ • z) i =
        ⟨(lineRotation γ • y).proj, (lineRotation γ • y).vec i⟩ := by
    rintro γ z ⟨x, w, hw⟩ hy i
    obtain rfl : g (EmbeddedFrames.proj z) = x := congrArg TotalSpace.proj (hy 0)
    refine congrArg (TotalSpace.mk _) ?_
    change B (EmbeddedFrames.proj z) (lineVec (γ • z) i) = ∑ k, (lineRotation γ).1.1 i k • w k
    rw [lineVec_smul, map_sum]
    exact Finset.sum_congr rfl fun k _ =>
      (map_smul _ _ _).trans (congrArg _ (TotalSpace.mk_inj.1 (hy k)))
  let f₀ : EmbeddedFrames o L → PositiveFrame φ := fun z =>
    if hz : z ∈ O then hz.choose else Classical.arbitrary _
  have hf₀ : ∀ z ∈ O, ∀ i, val z i = ⟨(f₀ z).proj, (f₀ z).vec i⟩ := fun z hz => by
    rw [show f₀ z = hz.choose from dif_pos hz]
    exact hz.choose_spec
  let U : Set M := EmbeddedFrames.proj '' O
  have hU : EmbeddedFrames.proj (o := o) (L := L) ⁻¹' U = O := by
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro z ⟨z', ⟨y, hy⟩, hz⟩
    obtain ⟨γ, rfl⟩ := hP.exists_smul_eq hz
    exact ⟨_, hrot γ z' y hy⟩
  have hKU : K ⊆ U := fun x hx => by
    obtain ⟨z, rfl⟩ := hP.surjective x
    exact ⟨z, hpos z hx, rfl⟩
  obtain ⟨F, hF, hFK⟩ := exists_continuousMap_smul_eqOn hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) hK.isCompact
    (hP.isOpenQuotientMap.isOpenMap _ hO) hKU (f₀ := f₀) (by
      rw [hU]
      refine continuousOn_iff_continuous_domRestrict.2
        (PositiveFrame.isInducing_toProd.continuous_iff.2 ?_)
      refine Continuous.prodMk ?_ (continuous_pi fun i => ?_)
      · exact ((FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin (m + 1))) E).comp
          ((hval 0).comp continuous_subtype_val)).congr fun z =>
            congrArg TotalSpace.proj (hf₀ z.1 z.2 0)
      · exact ((hval i).comp continuous_subtype_val).congr fun z => hf₀ z.1 z.2 i)
    fun z hz γ => by
      have hz : z ∈ O := hU.le hz
      have h := hrot γ z (f₀ z) (hf₀ z hz)
      have h' := hf₀ (γ • z) ⟨_, h⟩
      exact PositiveFrame.ext_totalSpace (congrArg TotalSpace.proj ((h' 0).symm.trans (h 0)))
        fun i => (h' i).symm.trans (h i)
  exact ⟨F, hF, fun z hz i => (hf₀ z (hpos z hz) i).trans
    (congrArg (fun y : PositiveFrame φ => (⟨y.proj, y.vec i⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) (hFK hz).symm)⟩

omit [T2Space M] [CompactSpace M] [TopologicalSpace Q] [MulAction (Matrix.rotationGroup (m + 1)) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1))) E] in
include hL hLc in
/-- An equivariant family of positive frames comes from linear maps. -/
theorem exists_linearMaps_of_equivariant {T : Type} [TopologicalSpace T]
    (F : C(EmbeddedFrames o L × T, PositiveFrame φ))
    (hF : ∀ (γ : Matrix.rotationGroup m) z t, F (γ • z, t) = lineRotation γ • F (z, t)) :
    ∃ (g : T → M → X) (A : ∀ t x, V × ℝ →ₗ[ℝ] E (g t x)),
      Continuous (fun w : (T × M) × (V × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g w.1.1 w.1.2) (A w.1.1 w.1.2 w.2)) ∧
      ∀ z t w, (⟨g t (EmbeddedFrames.proj z), A t (EmbeddedFrames.proj z) w⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) =
        ⟨(F (z, t)).proj, ∑ i, lineCoord z w i • (F (z, t)).vec i⟩ := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  let R : EmbeddedFrames o L → T → V × ℝ → TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E :=
    fun z t w => ⟨(F (z, t)).proj, ∑ i, lineCoord z w i • (F (z, t)).vec i⟩
  have hR : ∀ (γ : Matrix.rotationGroup m) z t w, R (γ • z) t w = R z t w := by
    intro γ z t w
    simp only [R, lineCoord_smul]
    rw [hF]
    exact congrArg (TotalSpace.mk _) (PositiveFrame.sum_smul_vec_smul _ _ _)
  choose z₀ hz₀ using fun x => hP.surjective x
  let g : T → M → X := fun t x => (F (z₀ x, t)).proj
  let A : ∀ t x, V × ℝ →ₗ[ℝ] E (g t x) := fun t x =>
    { toFun := fun w => ∑ i, lineCoord (z₀ x) w i • (F (z₀ x, t)).vec i
      map_add' := fun v w => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← add_smul]
        congr 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [lineCoord, add_comm]
        · simp [lineCoord, inner_add_right]
      map_smul' := fun c w => by
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [smul_smul]
        congr 1
        refine Fin.cases ?_ (fun i => ?_) i
        · simp [lineCoord]
        · simp [lineCoord, real_inner_smul_right] }
  have hR₀ : ∀ z t w, (⟨g t (EmbeddedFrames.proj z), A t (EmbeddedFrames.proj z) w⟩ :
      TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = R z t w := fun z t w => by
    obtain ⟨γ, hγ⟩ := hP.exists_smul_eq (hz₀ (EmbeddedFrames.proj z))
    exact (hR γ (z₀ (EmbeddedFrames.proj z)) t w).symm.trans (by rw [hγ])
  refine ⟨g, A, continuous_iff_continuousAt.2 fun w₀ => ?_, hR₀⟩
  obtain ⟨c, hc, -⟩ := hP w₀.1.2
  let O : Set ((T × M) × (V × ℝ)) := (fun w => w.1.2) ⁻¹' c.baseSet
  have hO : IsOpen O := c.open_baseSet.preimage (continuous_snd.comp continuous_fst)
  let s : O → EmbeddedFrames o L := fun w => c.toOpenPartialHomeomorph.symm (w.1.1.2, 1)
  have hs : ∀ w : O, EmbeddedFrames.proj (s w) = w.1.1.2 := fun w => c.proj_symm_apply' w.2
  have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
    ((continuous_snd.comp (continuous_fst.comp continuous_subtype_val)).prodMk continuous_const)
    fun w => c.mem_target.2 w.2
  have hFs : Continuous fun w : O => F (s w, w.1.1.1) := F.continuous.comp
    (hsc.prodMk (continuous_fst.comp (continuous_fst.comp continuous_subtype_val)))
  have hw : Continuous fun w : O => w.1.2 := continuous_snd.comp continuous_subtype_val
  have hcoord : ∀ i, Continuous fun w : O => lineCoord (s w) w.1.2 i := by
    refine Fin.cases (continuous_snd.comp hw).neg fun i => ?_
    exact ((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp hsc)).inner
      (continuous_fst.comp hw)
  have hloc : Continuous fun w : O => R (s w) w.1.1.1 w.1.2 :=
    continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin (m + 1))) (E := E) Finset.univ
      (f := fun w : O => (F (s w, w.1.1.1)).proj) (PositiveFrame.continuous_proj.comp hFs)
      (fun i _ => hcoord i) (fun i _ => (PositiveFrame.continuous_vec i).comp hFs)
  refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨w₀, hc⟩ : O))).1
    (hloc.continuousAt.congr (Filter.Eventually.of_forall fun w => ?_))
  exact (hR₀ (s w) w.1.1.1 w.1.2).symm.trans (congrArg
    (fun x => TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g w.1.1.1 x) (A w.1.1.1 x w.1.2))
    (hs w))

include hφ hchart hL hLc hK in
/-- **Framings are joined by a path.**  Two families of linear maps that are positive over a closed
part of the manifold are there the ends of a path of such families on the whole manifold. -/
theorem exists_linearMaps_between {g₀ g₁ : M → X} (B₀ : ∀ x, V × ℝ →ₗ[ℝ] E (g₀ x))
    (B₁ : ∀ x, V × ℝ →ₗ[ℝ] E (g₁ x))
    (hB₀ : Continuous fun w : M × (V × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g₀ w.1) (B₀ w.1 w.2))
    (hB₁ : Continuous fun w : M × (V × ℝ) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g₁ w.1) (B₁ w.1 w.2))
    (hpos₀ : ∀ z : EmbeddedFrames o L, EmbeddedFrames.proj z ∈ K → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₀ (EmbeddedFrames.proj z), B₀ (EmbeddedFrames.proj z) (lineVec z i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨y.proj, y.vec i⟩)
    (hpos₁ : ∀ z : EmbeddedFrames o L, EmbeddedFrames.proj z ∈ K → ∃ y : PositiveFrame φ, ∀ i,
      (⟨g₁ (EmbeddedFrames.proj z), B₁ (EmbeddedFrames.proj z) (lineVec z i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨y.proj, y.vec i⟩) :
    ∃ (g : ℝ → M → X) (A : ∀ t x, V × ℝ →ₗ[ℝ] E (g t x)),
      Continuous (fun w : (ℝ × M) × (V × ℝ) =>
        TotalSpace.mk' (EuclideanSpace ℝ (Fin (m + 1))) (g w.1.1 w.1.2) (A w.1.1 w.1.2 w.2)) ∧
      (∀ t x, Injective fun w : TangentSpace IM x × ℝ => A t x (L x w.1, w.2)) ∧
      ∀ x ∈ K, ∀ u s, (⟨g 0 x, A 0 x (L x u, s)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨g₀ x, B₀ x (L x u, s)⟩ ∧
        (⟨g 1 x, A 1 x (L x u, s)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) = ⟨g₁ x, B₁ x (L x u, s)⟩ := by
  obtain ⟨F₀, hF₀, h₀⟩ := exists_equivariant_of_linearMaps hφ hchart hL hLc hK B₀ hB₀ hpos₀
  obtain ⟨F₁, hF₁, h₁⟩ := exists_equivariant_of_linearMaps hφ hchart hL hLc hK B₁ hB₁ hpos₁
  let _ : MulAction (Matrix.rotationGroup m) (PositiveFrame φ) :=
    MulAction.compHom _ (lineRotation (m := m))
  have : ContinuousSMul (Matrix.rotationGroup m) (PositiveFrame φ) :=
    ⟨(continuous_lineRotation.comp continuous_fst).smul continuous_snd⟩
  have : Nonempty (PositiveFrame φ) := hφ.2.1.1.map PositiveFrame.ofPoint
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  obtain ⟨F, hF, hF0, hF1⟩ := exists_equivariant_homotopy hP hchart
    (PositiveFrame.subsingleton_homotopyGroup hφ) F₀ F₁ hF₀ hF₁
  let F' : C(EmbeddedFrames o L × ℝ, PositiveFrame φ) :=
    ⟨fun w => F (w.1, projIcc (0 : ℝ) 1 zero_le_one w.2),
      F.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp continuous_snd))⟩
  obtain ⟨g, A, hA, h⟩ := exists_linearMaps_of_equivariant hL hLc F' fun γ z t => hF γ z _
  refine ⟨g, A, hA, fun t x => ?_, fun x hx u s => ?_⟩
  · obtain ⟨z, rfl⟩ := hP.surjective x
    have key {x : X} {e : E x} (y : PositiveFrame φ) {c : Fin (m + 1) → ℝ}
        (h : (⟨x, e⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) =
          ⟨y.proj, ∑ i, c i • y.vec i⟩) (he : e = 0) (i) : c i = 0 := by
      have hy := y.linearIndependent_vec
      obtain ⟨x', v, hv⟩ := y
      obtain rfl : x = x' := congrArg TotalSpace.proj h
      exact Fintype.linearIndependent_iff.1 hy c ((TotalSpace.mk_inj.1 h).symm.trans he) i
    let Λ : TangentSpace IM (EmbeddedFrames.proj z) × ℝ →ₗ[ℝ] E (g t (EmbeddedFrames.proj z)) :=
      (A t (EmbeddedFrames.proj z)).comp ((L (EmbeddedFrames.proj z)).prodMap LinearMap.id)
    refine (injective_iff_map_eq_zero Λ).2 fun w hw => ?_
    have h0 := sum_lineCoord_smul_lineVec z w.1 w.2
    rw [Finset.sum_eq_zero fun i _ => by rw [key _ (h z t (L _ w.1, w.2)) hw i, zero_smul]] at h0
    refine Prod.ext (hL _ ?_) (congrArg Prod.snd h0).symm
    exact (congrArg Prod.fst h0).symm.trans (map_zero _).symm
  · obtain ⟨z, rfl⟩ := hP.surjective x
    have key {x : X} (B : V × ℝ →ₗ[ℝ] E x) (y : PositiveFrame φ)
        (h : ∀ i, (⟨x, B (lineVec z i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) =
          ⟨y.proj, y.vec i⟩) :
        (⟨x, B (L _ u, s)⟩ : TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E) =
          ⟨y.proj, ∑ i, lineCoord z (L _ u, s) i • y.vec i⟩ := by
      obtain ⟨x', v, hv⟩ := y
      obtain rfl : x = x' := congrArg TotalSpace.proj (h 0)
      refine congrArg (TotalSpace.mk _) ?_
      rw [← sum_lineCoord_smul_lineVec z u s, map_sum]
      simp only [map_smul, fun i => TotalSpace.mk_inj.1 (h i)]
      rw [sum_lineCoord_smul_lineVec z u s]
    have e0 : F' (z, 0) = F₀ z :=
      (congrArg (fun s => F (z, s)) (projIcc_left _)).trans (hF0 z)
    have e1 : F' (z, 1) = F₁ z :=
      (congrArg (fun s => F (z, s)) (projIcc_right _)).trans (hF1 z)
    exact ⟨(e0 ▸ h z 0 (L _ u, s)).trans (key (B₀ _) _ (h₀ z hx)).symm,
      (e1 ▸ h z 1 (L _ u, s)).trans (key (B₁ _) _ (h₁ z hx)).symm⟩

end Family

end FurtherNotions
