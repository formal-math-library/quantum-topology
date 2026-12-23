import Canon.Bordism.Higher.ClosedManifold
import Canon.Lemmas.Bordism.Higher.ClosedVertices
import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.Bordism.Higher.StructureOrientation
import Canon.Lemmas.FusionFieldTheory.Closed.EmbeddedFrames
import Canon.Lemmas.FusionFieldTheory.Closed.EquivariantExtension
import Canon.Lemmas.Manifold.InteriorChart
import Canon.Lemmas.Topology.VectorBundleSum
import Canon.Topology.OrthonormalFrameBundle.Action

/-!
# Every closed oriented manifold is a structured bordism

For every classifying pair of the inclusion of `SO(n)` in `O(n)`, every closed oriented
`n`-manifold is an `n`-morphism of the bordisms with that structure from the empty bordism to
itself: it embeds between fixed intervals, and its oriented orthonormal frames map equivariantly
to the total space of the classifying pair, whose homotopy groups are trivial.

## Main results

* `FusionFieldTheory.exists_pBordSimplex_range_of_cuts`,
  `FusionFieldTheory.exists_strSimplex_range`: an embedded manifold as a structured bordism.
* `FusionFieldTheory.exists_isClosedOrientedManifold`: the statement.
-/

open Bundle Module Set Topology Filter CategoryTheory Opposite Simplicial HigherBord
open scoped Manifold ContDiff Matrix

noncomputable section

namespace FusionFieldTheory

section

variable {n : ℕ} {H : Type} [TopologicalSpace H]
  {IM : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H}
  {M : Type} [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold IM ∞ M]
  [BoundarylessManifold IM M]

/-- A closed manifold embedded in the box of fixed intervals is the manifold of a bordism when,
over every interval, it projects submersively to the coordinates from that direction on. -/
theorem exists_pBordSimplex_range_of_cuts {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ m, Function.Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m))
    {K : Fin n → ℕ} (I : ∀ i, IntSimplex (K i) 0)
    (hbox : ∀ m i, (I i).a 0 (ExtSimplex.vertex 0) < (j m).2 i ∧
      (j m).2 i < (I i).b (Fin.last _) (ExtSimplex.vertex 0))
    (hcut : ∀ m i t, (I i).a t (ExtSimplex.vertex 0) ≤ (j m).2 i →
      (j m).2 i ≤ (I i).b t (ExtSimplex.vertex 0) → ∀ w : Fin n → ℝ, ∃ v : TangentSpace IM m,
        ∀ i', i ≤ i' → (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v).2 i' = w i') :
    ∃ τ : PBordSimplex r n n K 0, τ.I = I ∧
      τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0) := by
  let pt : M → Total r n 0 := fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0)
  let e : M → Ambient r n 0 := fun m => (pt m).toAmbient
  let Λ : (Fin r → ℝ) × (Fin n → ℝ) →L[ℝ] Ambient r n 0 :=
    (ContinuousLinearMap.fst ℝ (Fin r → ℝ) (Fin n → ℝ)).prod
      ((ContinuousLinearMap.snd ℝ (Fin r → ℝ) (Fin n → ℝ)).prod
        (0 : (Fin r → ℝ) × (Fin n → ℝ) →L[ℝ] (Fin 1 → ℝ)))
  let A : (Fin r → ℝ) × (Fin n → ℝ) → Ambient r n 0 := fun u =>
    ((0, 0, (ExtSimplex.vertex (0 : Fin 1)).1) : Ambient r n 0) + Λ u
  have hA : ∀ u, HasFDerivAt A Λ u := fun u => Λ.hasFDerivAt.const_add _
  have heA : e = A ∘ j := funext fun m => by
    simp [e, pt, A, Λ, Total.toAmbient]
  have hAs : ContDiff ℝ ∞ A := contDiff_const.add Λ.contDiff
  have he : ContMDiff IM 𝓘(ℝ, Ambient r n 0) ∞ e := heA ▸ hAs.contMDiff.comp hj
  have einj : Function.Injective e := fun m m' h => hinj (Prod.ext
    (congrArg (fun z : Ambient r n 0 => z.1) h) (congrArg (fun z : Ambient r n 0 => z.2.1) h))
  have hemb : IsClosedEmbedding e := he.continuous.isClosedEmbedding einj
  have hdA : ∀ m v, mfderiv IM 𝓘(ℝ, Ambient r n 0) e m v =
      Λ (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v) := by
    intro m v
    rw [heA, mfderiv_comp m (hA _).differentiableAt.mdifferentiableAt
      (hj.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, (hA _).fderiv]
    rfl
  have hde : ∀ m, Function.Injective (mfderiv IM 𝓘(ℝ, Ambient r n 0) e m) := by
    intro m a b h
    rw [hdA, hdA] at h
    exact hd m (Prod.ext (congrArg (fun z : Ambient r n 0 => z.1) h)
      (congrArg (fun z : Ambient r n 0 => z.2.1) h))
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin n)) = n + 0 := finrank_euclideanSpace_fin
  have hsub : IsSubmanifold (n + 0) (range e) :=
    hfin ▸ isSubmanifold_range_of_isClosedEmbedding he hemb hde
  have hker : ∀ m {c : ℕ} {F : Ambient r n 0 → Fin c → ℝ}, IsLocalEquation (range e) (e m) F →
      ∀ v, fderiv ℝ F (e m) (mfderiv IM 𝓘(ℝ, Ambient r n 0) e m v) = 0 := by
    intro m c F hF v
    obtain ⟨hFs, -, U, hUo, hmU, hUeq⟩ := hF
    have hev : (F ∘ e) =ᶠ[𝓝 m] fun _ => (0 : Fin c → ℝ) := by
      filter_upwards [(hUo.preimage he.continuous).mem_nhds hmU] with q hq
      exact (hUeq.subset ⟨mem_range_self q, hq⟩).1
    have hc := mfderiv_comp m (hFs.contMDiff.mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp) (x := m))
    rw [hev.mfderiv_eq, mfderiv_const, mfderiv_eq_fderiv] at hc
    exact (congrArg (fun L => L v) hc).symm
  let S : Set (Total r n 0) := range pt
  have himg : Total.toAmbient '' S = range e := (range_comp _ _).symm
  have hsum : ∀ y ∈ range e, ∑ i, y.2.2 i = 1 := by
    rintro _ ⟨q, rfl⟩
    exact (ExtSimplex.vertex (0 : Fin 1)).2
  have hpt : Continuous pt := (continuous_fst.comp hj.continuous).prodMk
    ((continuous_snd.comp hj.continuous).prodMk continuous_const)
  have hclosed : IsClosed S := (isCompact_range hpt).isClosed
  have hbdd : Bornology.IsBounded (Prod.fst '' S) :=
    ((isCompact_range hpt).image continuous_fst).isBounded
  have hdir : ∀ w ∈ simplexDirection 0, w = 0 := fun w hw => funext fun i => by
    obtain rfl : i = 0 := Fin.fin_one_eq_zero i
    have h0 : ∑ i, w i = 0 := by simpa [simplexDirection] using hw
    rwa [Fin.sum_univ_one] at h0
  refine ⟨{
    I := I
    M := S
    subset_box := by
      rintro _ ⟨m, rfl⟩ i
      exact hbox m i
    isBounded := hbdd
    isClosed := fun y hy _ => hclosed.closure_subset hy
    proper := fun _ hK hKc =>
      isCompact_inter_preimage_of_isBounded hbdd (fun y hy _ => hclosed.closure_subset hy) hK hKc
    submersion := by
      rintro _ ⟨m, rfl⟩
      obtain ⟨c, G, hc, hG⟩ := hsub (e m) (mem_range_self m)
      rw [himg]
      exact ⟨mem_range_self m, c, G, hc, hG,
        fun v hv => hG.mem_simplexDirection hsum (mem_range_self m) hv,
        fun w hw => ⟨0, map_zero _, (map_zero _).trans (hdir w hw).symm⟩⟩
    cut_submersive := by
      rintro i t _ ⟨m, rfl⟩ h1 h2
      obtain ⟨c, G, hc, hG⟩ := hsub (e m) (mem_range_self m)
      rw [himg]
      refine ⟨mem_range_self m, c, G, hc, hG,
        fun v hv => ⟨trivial, hG.mem_simplexDirection hsum (mem_range_self m) hv⟩,
        fun w hw => ?_⟩
      obtain ⟨v, hv⟩ := hcut m i t h1 h2 fun i' => if h : i ≤ i' then w.1 ⟨i', h⟩ else 0
      refine ⟨_, hker m hG v, Prod.ext (funext fun i' => ?_) ?_⟩
      · rw [hdA]
        change (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v).2 i'.1 = w.1 i'
        rw [hv i'.1 i'.2, dif_pos i'.2]
      · rw [hdA]
        exact (hdir w.2 hw.2).symm }, rfl, rfl⟩

variable [NeZero n] [T2Space M] [SecondCountableTopology M]
variable {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

omit [NeZero n] [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- The vector of the fibre with the coordinates in a frame that a vector of `V` has in an
orthonormal tuple does not change when the frame and the tuple are rotated together. -/
theorem mk_sum_inner_smul_basis_smul {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (g : Matrix.orthogonalGroup (Fin n) ℝ) (q : OrthonormalFrameB n E) (v : Fin n → V) (u : V) :
    (⟨(g • q).proj, ∑ j, inner ℝ (∑ i, g.1 j i • v i) u • (g • q).basis j⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
      ⟨q.proj, ∑ i, inner ℝ (v i) u • q.basis i⟩ := by
  refine congrArg (TotalSpace.mk q.proj) ?_
  have hg : g.1ᵀ * g.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1 g.2
  change ∑ j, inner ℝ (∑ i, g.1 j i • v i) u • rotateBasis g q.basis j = _
  have hexp : ∀ j, inner ℝ (∑ i, g.1 j i • v i) u • rotateBasis g q.basis j =
      ∑ i, ∑ l, (g.1 j i * g.1 j l * inner ℝ (v i) u) • q.basis l := by
    intro j
    rw [rotateBasis_apply, sum_inner, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, smul_smul]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun j _ => hexp j, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  have h : ∀ l, ∑ j, (g.1 j i * g.1 j l * inner ℝ (v i) u) • q.basis l =
      ((g.1ᵀ * g.1) i l * inner ℝ (v i) u) • q.basis l := fun l => by
    rw [← Finset.sum_smul, Matrix.mul_apply, Finset.sum_mul]
    rfl
  rw [Finset.sum_congr rfl fun l _ => h l, hg]
  simp [Matrix.one_apply]

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {o : Manifold.Orientation IM M} {L : ∀ m : M, TangentSpace IM m →ₗ[ℝ] V}

omit [SecondCountableTopology M] in
/-- The classifying map of the oriented orthonormal frames, with the frames: at every point some
positive basis has an orthonormal image, and it is sent to a frame of the pair. -/
theorem exists_classifyingMap_orthonormal
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2) :
    ∃ (g : M → X) (A : ∀ m, V →ₗ[ℝ] E (g m)), Continuous g ∧
      Continuous (fun z : M × V => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1) (A z.1 z.2)) ∧
      ∀ m, ∃ (b : Basis (Fin n) ℝ (TangentSpace IM m)) (q : Q),
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
          Orthonormal ℝ (fun i => L m (b i)) ∧
          ∀ i, (⟨g m, A m (L m (b i))⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
            ⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ := by
  have hP := EmbeddedFrames.isPrincipalBundle_proj (o := o) hL hLc
  have : ContinuousSMul (Matrix.rotationGroup n) Q := hφ.1.continuousSMul
  have := hφ.2.1.1
  have hchart : ∀ x : M, ∃ c : OpenPartialHomeomorph M (Fin n → ℝ), x ∈ c.source := by
    intro x
    obtain ⟨c, hxc, -⟩ := Manifold.exists_openPartialHomeomorph_of_isInteriorPoint
      (I := IM) (ContinuousLinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)))
      (BoundarylessManifold.isInteriorPoint (x := x)) Filter.univ_mem
    exact ⟨c.transHomeomorph (EuclideanSpace.equiv (Fin n) ℝ).toHomeomorph, hxc⟩
  obtain ⟨f, hf⟩ := exists_continuousMap_smul_of_subsingleton_homotopyGroup hP hchart hφ.2.1.2
  let F : EmbeddedFrames o L → OrthonormalFrameB n E := fun z => φ (f z)
  have hFc : Continuous F := hφ.2.2.1.comp f.continuous
  have hFg : ∀ (g : Matrix.rotationGroup n) z, F (g • z) = g.1 • F z := fun g z => by
    change φ (f (g • z)) = _
    rw [hf, hφ.2.2.2.2]
    rfl
  let T : EmbeddedFrames o L → V → TotalSpace (EuclideanSpace ℝ (Fin n)) E :=
    fun z v => ⟨(F z).proj, ∑ i, inner ℝ (EmbeddedFrames.vec z i) v • (F z).basis i⟩
  have hTinv : ∀ (g : Matrix.rotationGroup n) z v, T (g • z) v = T z v := by
    intro g z v
    simp only [T, EmbeddedFrames.vec_smul]
    rw [hFg]
    exact mk_sum_inner_smul_basis_smul g.1 (F z) (EmbeddedFrames.vec z) v
  choose z₀ hz₀ using fun m => hP.surjective m
  have hT₀ : ∀ z v, T (z₀ (EmbeddedFrames.proj z)) v = T z v := fun z v => by
    obtain ⟨g, hg⟩ := hP.exists_smul_eq (hz₀ (EmbeddedFrames.proj z))
    exact (hTinv g (z₀ (EmbeddedFrames.proj z)) v).symm.trans (by rw [hg])
  refine ⟨fun m => (F (z₀ m)).proj, fun m => ∑ i, ((innerSL ℝ
    (EmbeddedFrames.vec (z₀ m) i)).toLinearMap).smulRight ((F (z₀ m)).basis i), ?_, ?_, fun m => ?_⟩
  · rw [hP.isOpenQuotientMap.isQuotientMap.continuous_iff]
    exact (OrthonormalFrameB.continuous_proj.comp hFc).congr fun z =>
      (congrArg TotalSpace.proj (hT₀ z 0)).symm
  · refine continuous_iff_continuousAt.2 fun w₀ => ?_
    obtain ⟨c, hc, -⟩ := hP w₀.1
    let O : Set (M × V) := Prod.fst ⁻¹' c.baseSet
    have hO : IsOpen O := c.open_baseSet.preimage continuous_fst
    let s : O → EmbeddedFrames o L := fun w => c.toOpenPartialHomeomorph.symm (w.1.1, 1)
    have hs : ∀ w : O, EmbeddedFrames.proj (s w) = w.1.1 := fun w => c.proj_symm_apply' w.2
    have hsc : Continuous s := c.toOpenPartialHomeomorph.symm.continuousOn.comp_continuous
      ((continuous_fst.comp continuous_subtype_val).prodMk continuous_const)
      fun w => c.mem_target.2 w.2
    have hloc : Continuous fun w : O => T (s w) w.1.2 :=
      continuous_totalSpace_sum_smul (F := EuclideanSpace ℝ (Fin n)) (E := E) Finset.univ
        (f := fun w : O => (F (s w)).proj)
        (OrthonormalFrameB.continuous_proj.comp (hFc.comp hsc))
        (fun i _ => (((continuous_apply i).comp (EmbeddedFrames.continuous_vec.comp hsc))).inner
          (continuous_snd.comp continuous_subtype_val))
        (fun i _ => (OrthonormalFrameB.continuous_basis_apply i).comp (hFc.comp hsc))
    refine (hO.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (⟨w₀, hc⟩ : O))).1
      (hloc.continuousAt.congr (Eventually.of_forall fun w => ?_))
    have h : T (s w) w.1.2 = T (z₀ w.1.1) w.1.2 := by
      rw [← hs w]
      exact (hT₀ _ _).symm
    refine h.trans (congrArg (TotalSpace.mk _) ?_)
    simp
  · obtain ⟨horth, b, hb, hbv⟩ := (z₀ m).2
    have hgen : ∀ m', EmbeddedFrames.proj (z₀ m) = m' →
        ∃ b : Basis (Fin n) ℝ (TangentSpace IM m'),
          (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m' ∧
            ∀ i, L m' (b i) = EmbeddedFrames.vec (z₀ m) i := by
      rintro _ rfl
      exact ⟨b, hb, hbv⟩
    obtain ⟨b', hb', hbv'⟩ := hgen m (hz₀ m)
    refine ⟨b', f (z₀ m), hb', ?_, fun i => congrArg (TotalSpace.mk _) ?_⟩
    · rw [show (fun i => L m (b' i)) = EmbeddedFrames.vec (z₀ m) from funext hbv']
      exact horth
    rw [hbv', LinearMap.sum_apply, Finset.sum_eq_single i]
    · simp [EmbeddedFrames.vec, horth.1 i]
      rfl
    · intro k _ hk
      have : inner ℝ (EmbeddedFrames.vec (z₀ m) k) (EmbeddedFrames.vec (z₀ m) i) = (0 : ℝ) :=
        horth.2 hk
      simp [this]
    · intro h
      exact absurd (Finset.mem_univ _) h

omit [SecondCountableTopology M] in
/-- The classifying map of the oriented orthonormal frames: a continuous map to the base of a
classifying pair with linear maps to the fibres that send some positive orthonormal frame at each
point to a frame of the pair. -/
theorem exists_classifyingMap
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (hL : ∀ m, Function.Injective (L m))
    (hLc : Continuous fun ξ : TangentBundle IM M => L ξ.1 ξ.2) :
    ∃ (g : M → X) (A : ∀ m, V →ₗ[ℝ] E (g m)), Continuous g ∧
      Continuous (fun z : M × V => TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1) (A z.1 z.2)) ∧
      ∀ m, ∃ (b : Basis (Fin n) ℝ (TangentSpace IM m)) (q : Q),
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun m ∧
          ∀ i, (⟨g m, A m (L m (b i))⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) =
            ⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ := by
  obtain ⟨g, A, hg, hA, hfr⟩ := exists_classifyingMap_orthonormal (o := o) hφ hL hLc
  refine ⟨g, A, hg, hA, fun m => ?_⟩
  obtain ⟨b, q, hb, -, hq⟩ := hfr m
  exact ⟨b, q, hb, hq⟩

omit [TopologicalSpace X] [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- A linear map with values in a fibre is injective on a space with a basis that it sends to a
basis of a fibre. -/
theorem eq_zero_of_map_eq_zero {W : Type} [AddCommGroup W] [Module ℝ W] (b : Basis (Fin n) ℝ W)
    {x : X} (R : W →ₗ[ℝ] E x) {y : X} (c : Basis (Fin n) ℝ (E y))
    (hR : ∀ i, (⟨x, R (b i)⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = ⟨y, c i⟩) {v : W}
    (hv : R v = 0) : v = 0 := by
  obtain rfl : x = y := congrArg TotalSpace.proj (hR 0)
  have h : R = (b.equiv c (Equiv.refl _)).toLinearMap :=
    b.ext fun i => by simpa using TotalSpace.mk_inj.1 (hR i)
  exact (b.equiv c (Equiv.refl _)).injective ((LinearMap.congr_fun h v).symm.trans
    (hv.trans (map_zero _).symm))

omit [NeZero n] [IsManifold IM ∞ M] [BoundarylessManifold IM M] [T2Space M]
  [SecondCountableTopology M] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E] in
/-- Continuous linear maps to the fibres, injective on the tangent spaces, are a structure on a
bordism on the image of an embedded closed manifold: its graph sends the image of a tangent vector
to its value. -/
theorem exists_strSimplex_of_linearMaps {K : Fin n → ℕ} {r : ℕ}
    {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ m, Function.Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m))
    (τ : PBordSimplex r n n K 0)
    (hτM : τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0))
    {g : M → X} (A : ∀ m, ((Fin r → ℝ) × (Fin n → ℝ)) →ₗ[ℝ] E (g m)) (hg : Continuous g)
    (hA : Continuous fun z : M × ((Fin r → ℝ) × (Fin n → ℝ)) =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g z.1) (A z.1 z.2))
    (hker : ∀ m v, A m (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v) = 0 → v = 0) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K 0, σ.I = τ.I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E σ.graphInf =
        range (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) ∧
      ∀ m v, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
          extendZeroProd r n (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v)),
        (⟨g m, A m (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m v)⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
  classical
  have hmem : ∀ m, ((j m).1, (j m).2, ExtSimplex.vertex 0) ∈ τ.M := fun m =>
    hτM ▸ mem_range_self m
  let D : ∀ m, TangentSpace IM m →ₗ[ℝ] (Fin r → ℝ) × (Fin n → ℝ) := fun m =>
    (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m).toLinearMap
  -- the points of the bordism
  let pt : M → τ.M := fun m => ⟨_, hmem m⟩
  have hptb : Function.Bijective pt := by
    refine ⟨fun m m' h => hinj (Prod.ext (congrArg (fun y : τ.M => y.1.1) h)
      (congrArg (fun y : τ.M => y.1.2.1) h)), fun y => ?_⟩
    obtain ⟨m, hm⟩ := hτM.le y.2
    exact ⟨m, Subtype.ext hm⟩
  have hptc : Continuous pt := ((continuous_fst.comp hj.continuous).prodMk
    ((continuous_snd.comp hj.continuous).prodMk continuous_const)).subtype_mk _
  let Φ : M ≃ₜ τ.M := Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective pt hptb) hptc
  have hΦ : ∀ y : τ.M, (((j (Φ.symm y)).1, (j (Φ.symm y)).2, ExtSimplex.vertex 0) : Total r n 0) =
      y := fun y => congrArg Subtype.val (Φ.apply_symm_apply y)
  have hDv : ∀ m v, D m v ∈ verticalSpace τ.M ((j m).1, (j m).2, ExtSimplex.vertex 0) :=
    fun m v => τ.mfderiv_mem_verticalSpace hmem (hj.mdifferentiableAt (by simp)) v
  have hrange : ∀ y : τ.M, LinearMap.range (D (Φ.symm y)) = verticalSpace τ.M y := by
    intro y
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact hΦ y ▸ hDv _ v
    · rw [LinearMap.finrank_range_of_inj (f := D (Φ.symm y)) (hd _),
        τ.finrank_verticalSpace y.2]
      exact finrank_euclideanSpace_fin
  let triv₀ : ∀ y : τ.M, verticalSpace τ.M y →ₗ[ℝ] E (g (Φ.symm y)) := fun y =>
    (A (Φ.symm y)).comp (Submodule.subtype _)
  have hinj₀ : ∀ y, Function.Injective (triv₀ y) := fun y => by
    refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
    obtain ⟨v, hv⟩ := (hrange y).ge w.2
    have hv0 : v = 0 := hker _ v ((congrArg (A (Φ.symm y)) hv).trans hw)
    exact Subtype.ext (hv.symm.trans (hv0 ▸ map_zero _))
  let triv : ∀ y : τ.M, verticalSpace τ.M y ≃ₗ[ℝ] E (g (Φ.symm y)) := fun y =>
    have e := ((trivializationAt (EuclideanSpace ℝ (Fin n)) E (g (Φ.symm y))).linearEquivAt ℝ
      (g (Φ.symm y)) (mem_baseSet_trivializationAt _ _ _))
    have : FiniteDimensional ℝ (E (g (Φ.symm y))) := e.symm.finiteDimensional
    LinearEquiv.ofInjectiveOfFinrankEq (triv₀ y) (hinj₀ y) ((τ.finrank_verticalSpace y.2).trans
      (e.finrank_eq.trans finrank_euclideanSpace_fin).symm)
  have hcont : Continuous fun q : verticalBundle τ.M =>
      TotalSpace.mk' (EuclideanSpace ℝ (Fin n)) (g (Φ.symm ⟨q.1.1, q.2.1⟩))
        (triv ⟨q.1.1, q.2.1⟩ ⟨q.1.2, q.2.2⟩) :=
    hA.comp ((Φ.symm.continuous.comp
      ((continuous_fst.comp continuous_subtype_val).subtype_mk _)).prodMk
        (continuous_snd.comp continuous_subtype_val))
  -- the structured bordism
  let σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K 0 :=
    StrSimplex.ofContinuous τ (fun y => g (Φ.symm y)) (hg.comp Φ.symm.continuous) triv hcont
  refine ⟨σ, rfl, ?_, fun m v => ?_⟩
  · refine σ.image_graphInf.trans ?_
    change Total.toInf '' τ.M = _
    rw [hτM]
    exact (range_comp _ _).symm
  · refine ⟨⟨((pt m).1, D m v), (pt m).2, hDv m v⟩, Prod.ext rfl ?_⟩
    change (⟨g (Φ.symm (pt m)), A (Φ.symm (pt m)) _⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E) = _
    rw [show Φ.symm (pt m) = m from Φ.symm_apply_apply m]
    rfl

omit [SecondCountableTopology M] in
/-- A bordism on the image of an embedded closed oriented manifold has a structure for every
classifying pair that sends positive bases of the manifold to frames of the pair. -/
theorem exists_strSimplex_range {K : Fin n → ℕ}
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (o : Manifold.Orientation IM M) {r : ℕ} {j : M → (Fin r → ℝ) × (Fin n → ℝ)}
    (hj : ContMDiff IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j) (hinj : Function.Injective j)
    (hd : ∀ m, Function.Injective (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m))
    (τ : PBordSimplex r n n K 0)
    (hτM : τ.M = range fun m => ((j m).1, (j m).2, ExtSimplex.vertex 0)) :
    ∃ σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n n K 0, σ.I = τ.I ∧
      GraphInf.support (EuclideanSpace ℝ (Fin n)) E σ.graphInf =
        range (fun m => Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0)) ∧
      ∀ m, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (TangentSpace IM m))
          (q : Q), b.orientation = o.toFun m ∧
        ∀ i, ((Total.toInf ((j m).1, (j m).2, ExtSimplex.vertex 0),
            (extendZero r (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).1,
              (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m (b i)).2)),
            (⟨(φ q).proj, (φ q).basis (Fin.cast finrank_euclideanSpace_fin i)⟩ :
              TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈ σ.graphInf := by
  obtain ⟨g, A, hg, hA, hfr⟩ := exists_classifyingMap (o := o)
    (L := fun m => (euclid r n).toLinearEquiv.toLinearMap.comp
      (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m).toLinearMap) hφ
    (fun m => (euclid r n).injective.comp (hd m))
    ((euclid r n).continuous.comp ((continuous_snd.comp (tangentBundleModelSpaceHomeomorph
      𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ))).continuous).comp (hj.continuous_tangentMap (by simp))))
  obtain ⟨σ, hI, hS, hG⟩ := exists_strSimplex_of_linearMaps hj hinj hd τ hτM
    (fun m => (A m).comp (euclid r n).toLinearEquiv.toLinearMap) hg
    (hA.comp (continuous_fst.prodMk ((euclid r n).continuous.comp continuous_snd)))
    fun m v hv => by
      obtain ⟨b, q, -, hb⟩ := hfr m
      exact eq_zero_of_map_eq_zero b ((A m).comp ((euclid r n).toLinearEquiv.toLinearMap.comp
        (mfderiv IM 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m).toLinearMap))
        (OrthonormalFrameB.basis (φ q)).toBasis (fun i => by simpa using hb i) hv
  refine ⟨σ, hI, hS, fun m => ?_⟩
  obtain ⟨b, q, hb, hbq⟩ := hfr m
  refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin.symm), q, hb, fun i => ?_⟩
  rw [← hbq, Basis.reindex_apply]
  exact hG m _

end

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M] [CompactSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M] [IsManifold (𝓡∂ n) ∞ M]
  [BoundarylessManifold (𝓡∂ n) M] [T2Space M] [SecondCountableTopology M]
  {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup n) Q]
  {E : X → Type} [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin n)) E]
  {pr : Q → X} {φ : Q → (orthonormalFrameBundle n E).TotalSpace}

/-- **Every closed oriented manifold is a structured bordism.** For a classifying pair of the
inclusion of `SO(n)` in `O(n)` and a closed oriented `n`-manifold some vertex of the level
`(1, …, 1)` of the structured bordisms is that manifold with that orientation. -/
theorem exists_isClosedOrientedManifold
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion n :
      Matrix.rotationGroup n →* Matrix.orthogonalGroup (Fin n) ℝ) pr φ)
    (o : Manifold.Orientation (𝓡∂ n) M) :
    ∃ p : (((PBordStrGamma (EuclideanSpace ℝ (Fin n)) E n n).obj (1 : ℕ)).obj
      (op fun _ : Fin n => SimplexCategory.mk 1)) _⦋0⦌,
      PBordStrGamma.IsClosedOrientedManifold pr φ p M o := by
  classical
  obtain ⟨r, e, he, hemb, hde⟩ := exists_embedding_euclidean_of_compact (I := 𝓡∂ n) (M := M)
  -- the embedding at height zero and the bordism
  let Λ : EuclideanSpace ℝ (Fin r) →L[ℝ] (Fin r → ℝ) × (Fin n → ℝ) :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.prod 0
  have hΛ : Function.Injective Λ := fun a b h =>
    (EuclideanSpace.equiv (Fin r) ℝ).injective (congrArg Prod.fst h)
  let j : M → (Fin r → ℝ) × (Fin n → ℝ) := fun m => Λ (e m)
  have hj : ContMDiff (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) ∞ j := Λ.contMDiff.comp he
  have hinj : Function.Injective j := hΛ.comp hemb.injective
  have hd : ∀ m, Function.Injective (mfderiv (𝓡∂ n) 𝓘(ℝ, (Fin r → ℝ) × (Fin n → ℝ)) j m) := by
    intro m
    change Function.Injective (mfderiv (𝓡∂ n) _ (Λ ∘ e) m)
    rw [mfderiv_comp m Λ.differentiableAt.mdifferentiableAt (he.mdifferentiableAt (by simp)),
      mfderiv_eq_fderiv, Λ.fderiv]
    exact hΛ.comp (hde m)
  have hbtw : ∀ m i, (aroundZero (n := n) i).b 0 (ExtSimplex.vertex 0) < (j m).2 i ∧
      (j m).2 i < (aroundZero (n := n) i).a 1 (ExtSimplex.vertex 0) := fun m i => by
    simp [j, Λ, aroundZero, IntSimplex.constPair]
  obtain ⟨τ, hτI, hτM⟩ := exists_pBordSimplex_range_of_cuts hj hinj hd aroundZero
    (fun m i => ⟨((aroundZero i).lt 0 _).trans (hbtw m i).1,
      (hbtw m i).2.trans ((aroundZero i).lt (Fin.last 1) _)⟩) fun m i t h1 h2 => by
    exfalso
    fin_cases t
    · exact not_le.2 (hbtw m i).1 h2
    · exact not_le.2 (hbtw m i).2 h1
  obtain ⟨σ, hσI, hσM, hσ⟩ := exists_strSimplex_range hφ o hj hinj hd τ hτM
  refine ⟨⟨(τ.I, fun _ => σ.graphInf), ⟨r, fun _ => ⟨σ, hσI, rfl⟩⟩,
    fun β β' h => absurd (Subsingleton.elim (α := Fin 1) β β') h⟩, hφ, r, j, hj, hinj, hd, hσM, ?_,
    hσ⟩
  intro m i
  change (τ.I i).b 0 _ < _ ∧ _ < (τ.I i).a 1 _
  rw [hτI]
  exact hbtw m i

end FusionFieldTheory
