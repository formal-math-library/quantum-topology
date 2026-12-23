import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Topology.PrincipalBundle
import Canon.Topology.RotationGroup
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# Oriented orthonormal frames of an immersed manifold

Let `L` be a fibrewise injective linear map from the tangent bundle of an oriented manifold with
model vector space `ℝ^n` to an inner product space `V`, such as the differential of an
immersion. The orthonormal frames of the images of the tangent spaces that come from positive
bases form a principal `SO(n)`-bundle over the manifold.

## Main definitions and results

* `FusionFieldTheory.EmbeddedFrames o L`: the frames, with the action of the rotation group.
* `FusionFieldTheory.EmbeddedFrames.isPrincipalBundle_proj`: the bundle.
-/

open Bundle Module Set Topology Filter InnerProductSpace
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FusionFieldTheory

variable {n : ℕ} [NeZero n] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- An orthonormal tuple of vectors of `V` is a frame at `m` when it is the image under `L` of a
positive basis of the tangent space at `m`. -/
def IsEmbeddedFrame (o : Manifold.Orientation I M)
    (L : ∀ m : M, TangentSpace I m →ₗ[ℝ] V) (m : M) (v : Fin n → V) : Prop :=
  Orthonormal ℝ v ∧ ∃ b : Basis (Fin n) ℝ (TangentSpace I m),
    (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
      ∀ i, L m (b i) = v i

/-- The space of the positively oriented orthonormal frames of the images of the tangent spaces,
a subspace of `M × V^n`. -/
def EmbeddedFrames (o : Manifold.Orientation I M)
    (L : ∀ m : M, TangentSpace I m →ₗ[ℝ] V) : Type :=
  {z : M × (Fin n → V) // IsEmbeddedFrame o L z.1 z.2}

namespace EmbeddedFrames

variable {o : Manifold.Orientation I M} {L : ∀ m : M, TangentSpace I m →ₗ[ℝ] V}

instance : TopologicalSpace (EmbeddedFrames o L) :=
  inferInstanceAs (TopologicalSpace {z : M × (Fin n → V) // IsEmbeddedFrame o L z.1 z.2})

/-- A frame at a point as a point of the space of frames. -/
def mk (m : M) (v : Fin n → V) (h : IsEmbeddedFrame o L m v) : EmbeddedFrames o L :=
  ⟨(m, v), h⟩

/-- The point of the manifold under a frame. -/
def proj (z : EmbeddedFrames o L) : M :=
  z.1.1

/-- The vectors of a frame. -/
def vec (z : EmbeddedFrames o L) : Fin n → V :=
  z.1.2

/-- The point under a frame depends continuously on the frame. -/
theorem continuous_proj : Continuous (proj : EmbeddedFrames o L → M) :=
  continuous_fst.comp continuous_subtype_val

/-- The vectors of a frame depend continuously on the frame. -/
theorem continuous_vec : Continuous (vec : EmbeddedFrames o L → Fin n → V) :=
  continuous_snd.comp continuous_subtype_val

/-- Two bases of one orientation class differ by a matrix of positive determinant. -/
theorem det_pos_of_orientation_eq {m : M} {b b' : Basis (Fin n) ℝ (TangentSpace I m)}
    (h : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m)
    (h' : (b'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m) :
    0 < b.det b' := by
  have h1 := (Basis.orientation_eq_iff_det_pos _ _).1 (h.trans h'.symm)
  rw [Basis.det_reindex] at h1
  have e : ((b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) ∘
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) = b' := funext fun i => by simp
  rwa [e] at h1

/-- A basis whose determinant in a positive basis is positive is positive. -/
theorem orientation_eq_of_det_pos {m : M} {b b' : Basis (Fin n) ℝ (TangentSpace I m)}
    (h : (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m)
    (hd : 0 < b.det b') :
    (b'.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m := by
  rw [← h, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
  have e : ((b'.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) ∘
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)) = b' := funext fun i => by simp
  rwa [e]

omit [NeZero n] in
/-- Orthonormal vectors rotated by a matrix with orthonormal rows are orthonormal. -/
theorem orthonormal_rotate {v : Fin n → V} (hv : Orthonormal ℝ v) {g : Matrix (Fin n) (Fin n) ℝ}
    (hg : g * gᵀ = 1) : Orthonormal ℝ fun j => ∑ i, g j i • v i := by
  rw [orthonormal_iff_ite]
  intro j l
  rw [hv.inner_sum]
  have h := congrFun (congrFun hg j) l
  rw [Matrix.mul_apply, Matrix.one_apply] at h
  simpa using h

/-- A rotation of a frame is a frame. -/
theorem isEmbeddedFrame_rotate {m : M} {v : Fin n → V} (h : IsEmbeddedFrame o L m v)
    (g : Matrix.rotationGroup n) :
    IsEmbeddedFrame o L m fun j => ∑ i, (g.1.1 : Matrix (Fin n) (Fin n) ℝ) j i • v i := by
  obtain ⟨hv, b, hb, hbv⟩ := h
  have hg : g.1.1 * g.1.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1 g.1.2
  have hdet : g.1.1.det = 1 := MonoidHom.mem_ker.1 g.2
  refine ⟨orthonormal_rotate hv hg, ?_⟩
  let w : Fin n → TangentSpace I m := fun j => ∑ i, g.1.1 j i • b i
  have hM : b.toMatrix w = g.1.1ᵀ := by
    ext i j
    rw [Basis.toMatrix_apply, Matrix.transpose_apply, b.repr_sum_self]
  have hwd : b.det w = 1 := by rw [Basis.det_apply, hM, Matrix.det_transpose, hdet]
  have hli := (b.is_basis_iff_det (v := w)).2 (by rw [hwd]; exact isUnit_one)
  refine ⟨Basis.mk hli.1 hli.2.ge, orientation_eq_of_det_pos hb ?_, fun j => ?_⟩
  · rw [Basis.coe_mk, hwd]
    exact one_pos
  · rw [Basis.mk_apply]
    simp [w, map_sum, hbv]

instance : MulAction (Matrix.rotationGroup n) (EmbeddedFrames o L) where
  smul g z := ⟨(z.1.1, fun j => ∑ i, g.1.1 j i • z.1.2 i), isEmbeddedFrame_rotate z.2 g⟩
  one_smul z := Subtype.ext (Prod.ext rfl (funext fun j => by
    change ∑ i, (1 : Matrix (Fin n) (Fin n) ℝ) j i • z.1.2 i = z.1.2 j
    simp [Matrix.one_apply]))
  mul_smul g h z := Subtype.ext (Prod.ext rfl (funext fun j => by
    change ∑ i, (g.1.1 * h.1.1) j i • z.1.2 i = ∑ k, g.1.1 j k • ∑ i, h.1.1 k i • z.1.2 i
    simp only [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm))

/-- The rotated frame has the rotated vectors. -/
theorem vec_smul (g : Matrix.rotationGroup n) (z : EmbeddedFrames o L) (j : Fin n) :
    vec (g • z) j = ∑ i, g.1.1 j i • vec z i :=
  rfl

/-- The matrix of the coefficients of one frame in another at the same point is a rotation that
carries the second to the first. -/
theorem exists_rotation {m : M} {v s : Fin n → V}
    (hv : IsEmbeddedFrame o L m v) (hs : IsEmbeddedFrame o L m s) :
    ∃ g : Matrix.rotationGroup n, (∀ i j, g.1.1 j i = inner ℝ (s i) (v j)) ∧
      ∀ j, v j = ∑ i, g.1.1 j i • s i := by
  obtain ⟨hv, b, hb, hbv⟩ := hv
  obtain ⟨hs, c, hc, hcs⟩ := hs
  have hcoef : ∀ i j, c.repr (b j) i = inner ℝ (s i) (v j) := fun i j => by
    conv_rhs => rw [← hbv j, ← c.sum_repr (b j), map_sum]
    simp only [map_smul, hcs]
    rw [hs.inner_right_fintype]
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j i => inner ℝ (s i) (v j)
  have hA : A = (c.toMatrix b)ᵀ := by
    ext j i
    simp [A, Basis.toMatrix_apply, hcoef]
  have hsum : ∀ j, v j = ∑ i, A j i • s i := fun j => by
    conv_lhs => rw [← hbv j, ← c.sum_repr (b j), map_sum]
    simp [A, hcoef, hcs]
  have hAA : A * Aᵀ = 1 := by
    ext j l
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.1 hv j l, hsum j, hsum l,
      hs.inner_sum]
    simp
  have hpos : 0 < A.det := by
    rw [hA, Matrix.det_transpose, ← Basis.det_apply]
    exact det_pos_of_orientation_eq hc hb
  have hdet : A.det = 1 := by
    have h := congrArg Matrix.det hAA
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
    nlinarith
  exact ⟨⟨⟨A, (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).2 hAA⟩, MonoidHom.mem_ker.2 hdet⟩,
    fun i j => rfl, hsum⟩

/-- Near every point the manifold has a continuous frame. -/
theorem exists_continuousOn_frame
    (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle I M => L ξ.1 ξ.2) (m₀ : M) :
    ∃ (U : Set M) (s : M → Fin n → V), IsOpen U ∧ m₀ ∈ U ∧ ContinuousOn s U ∧
      ∀ m ∈ U, IsEmbeddedFrame o L m (s m) := by
  let e : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) ≃ Fin n := finCongr finrank_euclideanSpace_fin
  obtain ⟨c₀, hc₀⟩ : ∃ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ
      (TangentSpace I m₀), c.orientation = o.toFun m₀ := by
    have : Nonempty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) := e.nonempty
    have : FiniteDimensional ℝ (TangentSpace I m₀) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin n)))
    refine ⟨Orientation.someBasis (o.toFun m₀) (Fintype.card_fin _), ?_⟩
    exact Orientation.someBasis_orientation _ _
  let w : ∀ m : M, Fin n → TangentSpace I m := fun m i =>
    tangentCoordChange I m₀ m m (c₀ (e.symm i))
  let u : M → Fin n → V := fun m i => L m (w m i)
  -- positive bases near the point
  have hbasis : ∀ᶠ m in 𝓝 m₀, ∃ b : Basis (Fin n) ℝ (TangentSpace I m),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
        ∀ i, b i = w m i := by
    filter_upwards [o.locally_const m₀, (chartAt H m₀).open_source.mem_nhds
      (mem_chart_source _ m₀)] with m hm hms
    obtain ⟨A, hA, hAo⟩ := hm
    refine ⟨(c₀.map A.symm).reindex e, ?_, fun i => ?_⟩
    · have : ((c₀.map A.symm).reindex e).reindex (finCongr finrank_euclideanSpace_fin.symm) =
          c₀.map A.symm := by
        ext i
        simp [e]
      rw [this, Basis.orientation_map, hc₀, ← hAo, ← Orientation.map_symm]
      exact Equiv.symm_apply_apply _ _
    · rw [Basis.reindex_apply, Basis.map_apply, LinearEquiv.symm_apply_eq, hA]
      have h : m ∈ (extChartAt I m₀).source ∩ (extChartAt I m).source ∩
          (extChartAt I m₀).source := by
        simp only [extChartAt_source]
        exact ⟨⟨hms, mem_chart_source _ m⟩, hms⟩
      exact ((tangentCoordChange_comp (I := I) h).trans
        (tangentCoordChange_self (by rwa [extChartAt_source]))).symm
  -- their images depend continuously on the point
  have hu : ∀ i, ∀ᶠ m in 𝓝 m₀, ContinuousAt (fun m => u m i) m := by
    intro i
    filter_upwards [(chartAt H m₀).open_source.mem_nhds
      (mem_chart_source _ m₀)] with m hm
    refine (hLc.continuousAt).comp (f := fun m => (⟨m, w m i⟩ : TangentBundle I M)) ?_
    have htriv : ∀ x ∈ (chartAt H m₀).source,
        (trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) m₀
          ⟨x, w x i⟩).2 = c₀ (e.symm i) := fun x hx => by
      exact (Manifold.tangentCoordChangeEquiv (I := I) hx).apply_symm_apply _
    refine ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) m₀).continuousAt_iff_continuousAt_comp_left
      (f := fun x : M => (⟨x, w x i⟩ : TangentBundle I M)) (x := m) ?_).2 ?_
    · exact ((chartAt H m₀).open_source.mem_nhds hm)
    · refine (continuousAt_id.prodMk (continuousAt_const (y := c₀ (e.symm i)))).congr ?_
      filter_upwards [(chartAt H m₀).open_source.mem_nhds hm] with x hx
      exact Prod.ext ((trivializationAt (EuclideanSpace ℝ (Fin n)) (TangentSpace I) m₀).coe_fst
        (show (⟨x, w x i⟩ : TangentBundle I M) ∈ _ from hx)).symm (htriv x hx).symm
  obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 (hbasis.and (eventually_all.2 hu))
  refine ⟨U, fun m => gramSchmidtNormed ℝ (u m), hUo, hmU, ?_, fun m hm => ?_⟩
  · intro m hm
    have huc : ContinuousAt u m := continuousAt_pi.2 fun i => (hU m hm).2 i
    have hli : LinearIndependent ℝ (u m) := by
      obtain ⟨b, -, hb⟩ := (hU m hm).1
      have : u m = L m ∘ b := funext fun i => congrArg (L m) (hb i).symm
      rw [this]
      exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (hL m))
    have hgs : ∀ i : Fin n, ContinuousAt (fun x => gramSchmidt ℝ (u x) i) m := by
      intro i
      induction i using WellFoundedLT.induction with
      | _ i ih =>
        have h : (fun x => gramSchmidt ℝ (u x) i) = fun x => u x i - ∑ j ∈ Finset.Iio i,
            (inner ℝ (gramSchmidt ℝ (u x) j) (u x i) / ‖gramSchmidt ℝ (u x) j‖ ^ 2) •
              gramSchmidt ℝ (u x) j :=
          funext fun x => eq_sub_of_add_eq (gramSchmidt_def'' ℝ (u x) i).symm
        rw [h]
        refine ((hU m hm).2 i).sub (tendsto_finsetSum _ fun j hj => ?_)
        have hj := ih j (Finset.mem_Iio.1 hj)
        exact (((hj.inner ((hU m hm).2 i)).div (hj.norm.pow 2)
          (pow_ne_zero _ (norm_ne_zero_iff.2 (gramSchmidt_ne_zero j hli)))).smul hj)
    refine (continuousAt_pi.2 fun i => ?_).continuousWithinAt
    exact (((hgs i).norm.inv₀ (norm_ne_zero_iff.2 (gramSchmidt_ne_zero i hli))).smul (hgs i))
  · obtain ⟨b, hbo, hb⟩ := (hU m hm).1
    have hub : u m = L m ∘ b := funext fun i => congrArg (L m) (hb i).symm
    have hli : LinearIndependent ℝ (u m) := by
      rw [hub]
      exact b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 (hL m))
    have horth := gramSchmidtNormed_orthonormal (𝕜 := ℝ) hli
    refine ⟨horth, ?_⟩
    have hspan : Submodule.span ℝ (Set.range (gramSchmidtNormed ℝ (u m))) = LinearMap.range (L m) := by
      rw [span_gramSchmidtNormed_range, span_gramSchmidt, hub, Set.range_comp,
        Submodule.span_image, b.span_eq, Submodule.map_top]
    choose w' hw' using fun i => (hspan.le (Submodule.subset_span (Set.mem_range_self i)) :
      gramSchmidtNormed ℝ (u m) i ∈ LinearMap.range (L m))
    have hli' : LinearIndependent ℝ w' := by
      refine LinearIndependent.of_comp (L m) ?_
      have : ⇑(L m) ∘ w' = gramSchmidtNormed ℝ (u m) := funext hw'
      rw [this]
      exact horth.linearIndependent
    let b' : Basis (Fin n) ℝ (TangentSpace I m) :=
      basisOfLinearIndependentOfCardEqFinrank hli'
        ((Fintype.card_fin n).trans (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)
    have hb' : ∀ i, L m (b' i) = gramSchmidtNormed ℝ (u m) i := fun i => by simp [b', hw']
    refine ⟨b', orientation_eq_of_det_pos hbo ?_, hb'⟩
    -- the coefficients of the basis in the orthonormal one are triangular
    have hcoef : ∀ i j, b'.repr (b j) i = inner ℝ (gramSchmidtNormed ℝ (u m) i) (u m j) := by
      intro i j
      have hj : u m j = L m (b j) := congrFun hub j
      conv_rhs => rw [hj, ← b'.sum_repr (b j), map_sum]
      simp only [map_smul, hb']
      rw [horth.inner_right_fintype]
    have hpos : 0 < b'.det b := by
      rw [Basis.det_apply, Matrix.det_of_isUpperTriangular ?_]
      · refine Finset.prod_pos fun i _ => ?_
        rw [Basis.toMatrix_apply, hcoef, gramSchmidtNormed, inner_smul_left]
        have hne := gramSchmidt_ne_zero i hli
        have : inner ℝ (gramSchmidt ℝ (u m) i) (u m i) =
            ‖gramSchmidt ℝ (u m) i‖ ^ 2 := by
          conv_lhs => rw [gramSchmidt_def'' ℝ (u m) i]
          rw [inner_add_right, inner_sum, Finset.sum_eq_zero fun j hj => ?_, add_zero,
            real_inner_self_eq_norm_sq]
          rw [inner_smul_right, gramSchmidt_orthogonal ℝ (u m) (Finset.mem_Iio.1 hj).ne',
            mul_zero]
        rw [this]
        have := norm_pos_iff.2 hne
        simp only [conj_trivial]
        positivity
      · intro i j hij
        rw [Basis.toMatrix_apply, hcoef, gramSchmidtNormed, inner_smul_left,
          gramSchmidt_inv_triangular ℝ (u m) (show j < i from hij), mul_zero]
    have hmul : b.det b' * b'.det b = 1 := by
      rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul, Basis.toMatrix_mul_toMatrix_flip,
        Matrix.det_one]
    by_contra h
    nlinarith [not_lt.1 h]

/-- The positively oriented orthonormal frames form a principal bundle of the rotation group. -/
theorem isPrincipalBundle_proj (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle I M => L ξ.1 ξ.2) :
    IsPrincipalBundle (Matrix.rotationGroup n) (proj : EmbeddedFrames o L → M) := by
  classical
  refine IsPrincipalBundle.of_leftChart fun m₀ => ?_
  obtain ⟨U, s, hU, hmU, hsc, hs⟩ := exists_continuousOn_frame (o := o) hL hLc m₀
  choose g hg hgs using fun (z : EmbeddedFrames o L) (h : proj z ∈ U) =>
    exists_rotation z.2 (hs (proj z) h)
  let κ : EmbeddedFrames o L → Matrix.rotationGroup n := fun z =>
    if h : proj z ∈ U then g z h else 1
  let inv : M × Matrix.rotationGroup n → EmbeddedFrames o L := fun q =>
    if h : q.1 ∈ U then q.2 • mk q.1 (s q.1) (hs q.1 h)
    else q.2 • mk m₀ (s m₀) (hs m₀ hmU)
  let T : Bundle.Trivialization (Matrix.rotationGroup n) (proj : EmbeddedFrames o L → M) :=
    { toFun := fun z => (proj z, κ z)
      invFun := inv
      source := proj ⁻¹' U
      target := U ×ˢ univ
      map_source' := fun z hz => ⟨hz, trivial⟩
      map_target' := fun q hq => by
        change (inv q).1.1 ∈ U
        simp only [inv, dif_pos hq.1]
        exact hq.1
      left_inv' := fun z hz => by
        simp only [inv, κ, dif_pos (show proj z ∈ U from hz)]
        exact Subtype.ext (Prod.ext rfl (funext fun j => (hgs z hz j).symm))
      right_inv' := fun q hq => by
        obtain ⟨m, a⟩ := q
        have hm : m ∈ U := hq.1
        have hinv : inv (m, a) = a • mk m (s m) (hs m hm) := dif_pos hm
        rw [hinv]
        refine Prod.ext rfl (Subtype.ext (Subtype.ext (Matrix.ext fun j i => ?_)))
        simp only [κ]
        rw [dif_pos (show proj (a • mk m (s m) (hs m hm)) ∈ U from hm),
          hg _ _ i j]
        exact (hs m hm).1.inner_right_fintype _ i
      open_source := hU.preimage continuous_proj
      open_target := hU.prod isOpen_univ
      continuousOn_toFun := by
        refine continuous_proj.continuousOn.prodMk ?_
        refine IsInducing.subtypeVal.continuousOn_iff.2 (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
        refine continuousOn_pi.2 fun j => continuousOn_pi.2 fun i => ?_
        have h : ContinuousOn (fun z : EmbeddedFrames o L => inner ℝ (s (proj z) i) (vec z j))
            (proj ⁻¹' U) :=
          ((continuous_apply i).comp_continuousOn (hsc.comp continuous_proj.continuousOn
            fun z hz => hz)).inner ((continuous_apply j).comp continuous_vec).continuousOn
        refine h.congr fun z hz => ?_
        simp only [Function.comp_apply, κ, dif_pos (show proj z ∈ U from hz)]
        exact hg z hz i j
      continuousOn_invFun := by
        refine IsInducing.subtypeVal.continuousOn_iff.2 ?_
        have h : ContinuousOn (fun q : M × Matrix.rotationGroup n =>
            (q.1, fun j => ∑ i, q.2.1.1 j i • s q.1 i)) (U ×ˢ univ) := by
          refine continuousOn_fst.prodMk (continuousOn_pi.2 fun j =>
            continuousOn_finsetSum _ fun i _ => ?_)
          exact ((Continuous.matrix_elem (continuous_subtype_val.comp (continuous_subtype_val.comp
              continuous_snd)) j i).continuousOn).smul
            ((continuous_apply i).comp_continuousOn (hsc.comp continuousOn_fst
              fun (q : M × Matrix.rotationGroup n) (hq : q ∈ U ×ˢ univ) => hq.1))
        refine h.congr fun q hq => ?_
        change (inv q).1 = _
        simp only [inv]
        rw [dif_pos hq.1]
        rfl
      baseSet := U
      open_baseSet := hU
      source_eq := rfl
      target_eq := rfl
      proj_toFun := fun _ _ => rfl }
  refine ⟨T, hmU, fun z hz a => ⟨hz, Prod.ext rfl (Subtype.ext (Subtype.ext (Matrix.ext
    fun j i => ?_)))⟩⟩
  have hz' : proj z ∈ U := hz
  change (κ (a • z)).1.1 j i = (a * κ z).1.1 j i
  simp only [κ]
  rw [dif_pos (show proj (a • z) ∈ U from hz'), dif_pos hz', hg _ _ i j]
  change inner ℝ (s (proj z) i) (vec (a • z) j) = (a.1.1 * (g z hz').1.1) j i
  rw [vec_smul, inner_sum, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun k _ => by rw [inner_smul_right, hg z hz' i k]; rfl

end EmbeddedFrames

end FusionFieldTheory
