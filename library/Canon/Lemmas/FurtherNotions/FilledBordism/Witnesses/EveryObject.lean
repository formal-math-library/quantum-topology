import Canon.Lemmas.Bordism.OrientedBoundaryCollar
import Canon.Lemmas.Manifold.HalfSpaceBoundaryCollar
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.FurtherNotions.FilledBordism.Compact
import Canon.Lemmas.FurtherNotions.FilledBordism.PositiveBasis
import Canon.Lemmas.FurtherNotions.FilledBordism.Rotation
import Canon.Lemmas.FurtherNotions.FilledBordism.SliceManifold
import Canon.Published3.Manifold.OrientedLevelSet.Sanity

/-!
# Every closed 3-morphism is a surface with a filling

The slice of a closed 3-morphism of the bordisms with coloured boundary, in the middle of its
interval, is a compact 3-manifold whose boundary is the coloured one.  With the orientation of an
incoming face it is a filling of its boundary.

## Main results

* `FurtherNotions.forall_of_forall_bordism`: a compact oriented manifold is a filling of its boundary.
* `FurtherNotions.exists_filledSurface_cell_eq`: every object of the category of filled cobordisms comes
  from a filled surface.
-/

open Bundle Module Set Function CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB Manifold
open scoped ContDiff

noncomputable section

namespace FurtherNotions

/-- **A compact oriented manifold is a filling of its boundary**: what holds for every bordism from
the empty manifold holds for it. -/
theorem forall_of_forall_bordism {m : ℕ} [NeZero m]
    {P : ∀ (W : Type) [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
      [IsManifold (𝓡∂ (m + 1)) ∞ W], Manifold.Orientation (𝓡∂ (m + 1)) W → Prop}
    (h : ∀ (L : ClosedOrientedManifold m) (U : BordismB (ClosedOrientedManifold.empty m) L),
      P U.carrier U.orientation)
    (W : Type) [TopologicalSpace W] [T2Space W] [CompactSpace W]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) W] [IsManifold (𝓡∂ (m + 1)) ∞ W]
    (o : Manifold.Orientation (𝓡∂ (m + 1)) W) : P W o := by
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary W) :=
    BoundaryChart.boundaryChartedSpace (m + 1) W
  have hcs := BoundaryChart.chartsRestrict_boundaryChartedSpace (m + 1) W
  have : IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary W) :=
    BoundaryChart.isManifold_boundary (m + 1) W
  have : CompactSpace ((𝓡∂ (m + 1)).boundary W) := isCompact_iff_compactSpace.1
    (ModelWithCorners.isClosed_boundary (I := 𝓡∂ (m + 1)) (M := W) (n := ∞) (by simp)).isCompact
  obtain ⟨oY, hY⟩ : ∃ oY : Manifold.Orientation (𝓡 m) ((𝓡∂ (m + 1)).boundary W),
      oY.IsBoundary Subtype.val o := Manifold.Orientation.exists_isBoundary_subtypeVal hcs o
  obtain ⟨c, hc, hci, hc0, hrev⟩ := hY.exists_collar_reverses
    (BoundaryChart.contMDiff_subtypeVal (n := m + 1) _ hcs)
  exact h _ (bordismOfCollar hc hci hc0 Subtype.range_coe hrev)

section Frame

/-- A vector outside a hyperplane, followed by a basis of the hyperplane, is a basis. -/
theorem exists_basis_hyperplane {V V' : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup V']
    [Module ℝ V'] {m : ℕ} (hdim : finrank ℝ V' = m + 1) {D : V →ₗ[ℝ] V'} (hD : Injective D)
    {f : V' →ₗ[ℝ] ℝ} (hf : ∀ v, f (D v) = 0) {ν : V'} (hν : f ν ≠ 0) (e : Basis (Fin m) ℝ V) :
    ∃ B : Basis (Fin (m + 1)) ℝ V', B 0 = ν ∧ ∀ i : Fin m, B i.succ = D (e i) := by
  have hli : LinearIndependent ℝ (Fin.cons ν fun i => D (e i) : Fin (m + 1) → V') := by
    refine linearIndependent_finCons.2 ⟨e.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 hD),
      fun h => hν ?_⟩
    refine (Submodule.span_le.2 ?_ : _ ≤ LinearMap.ker f) h
    rintro _ ⟨i, rfl⟩
    exact hf (e i)
  have hB := coe_basisOfLinearIndependentOfCardEqFinrank hli
    ((Fintype.card_fin _).trans hdim.symm)
  exact ⟨_, congrFun hB 0, fun i => congrFun hB i.succ⟩

variable {m r : ℕ} [NeZero m] {X Q : Type} [TopologicalSpace X] [TopologicalSpace Q]
  [MulAction (Matrix.rotationGroup (m + 1)) Q] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin (m + 1))) E]
  [VectorBundle ℝ (EuclideanSpace ℝ (Fin (m + 1))) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin (m + 1))) E] {pr : Q → X}
  {φ : Q → (orthonormalFrameBundle (m + 1) E).TotalSpace} {k : Fin (m + 1) → ℕ}
  {W N : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace (m + 1)) W]
  [IsManifold (𝓡∂ (m + 1)) ∞ W] {oW : Manifold.Orientation (𝓡∂ (m + 1)) W}
  [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace m) N] [IsManifold (𝓡∂ m) ∞ N]
  {oN : Manifold.Orientation (𝓡∂ m) N} {j : N → W} {f : W → ℝ} {t : ℝ}

/-- At a point of an oriented level set, a vector along which the function increases and a positive
basis of the level set are a frame. -/
theorem exists_frame_level
    (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion (m + 1) :
      Matrix.rotationGroup (m + 1) →* Matrix.orthogonalGroup (Fin (m + 1)) ℝ) pr φ)
    (σ : StrSimplex (EuclideanSpace ℝ (Fin (m + 1))) E r (m + 1) (m + 1) k 0)
    (h : Published3.IsOrientedLevelSet oN j oW f t) (x : N)
    (Λ : TangentSpace (𝓡∂ (m + 1)) (j x) →ₗ[ℝ] (ℕ → ℝ) × (Fin (m + 1) → ℝ))
    {c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))))) ℝ
      (TangentSpace (𝓡∂ (m + 1)) (j x))}
    (hc : c.orientation = oW.toFun (j x)) {y : TotalInf (m + 1) 0} {q : Q}
    (hq : ∀ i, ((y, Λ (c i)), (⟨OrthonormalFrameB.proj (φ q),
      OrthonormalFrameB.basis (φ q) (Fin.cast finrank_euclideanSpace_fin i)⟩ :
        TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) ∈ σ.graphInf) :
    ∃ (e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin m)))) ℝ (TangentSpace (𝓡∂ m) x))
      (ν : TangentSpace (𝓡∂ (m + 1)) (j x)), e.orientation = oN.toFun x ∧
      0 < mvfderiv (𝓡∂ (m + 1)) f (j x) ν ∧ ∃ q' : Q, ∀ i,
        ((y, Fin.cons (α := fun _ => (ℕ → ℝ) × (Fin (m + 1) → ℝ)) (Λ ν) (fun i =>
          Λ (mfderiv (𝓡∂ m) (𝓡∂ (m + 1)) j x (e (Fin.cast finrank_euclideanSpace_fin.symm i)))) i),
        (⟨OrthonormalFrameB.proj (φ q'), OrthonormalFrameB.basis (φ q') i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin (m + 1))) E)) ∈ σ.graphInf := by
  let c' := c.reindex (finCongr finrank_euclideanSpace_fin)
  let g : TangentSpace (𝓡∂ (m + 1)) (j x) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    c'.equivFun.trans (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm
  let D : TangentSpace (𝓡∂ m) x →ₗ[ℝ] TangentSpace (𝓡∂ (m + 1)) (j x) :=
    (mfderiv (𝓡∂ m) (𝓡∂ (m + 1)) j x).toLinearMap
  let df : TangentSpace (𝓡∂ (m + 1)) (j x) →ₗ[ℝ] ℝ := (mvfderiv (𝓡∂ (m + 1)) f (j x)).toLinearMap
  have hN : finrank ℝ (TangentSpace (𝓡∂ m) x) = m := finrank_euclideanSpace_fin
  have hW : finrank ℝ (TangentSpace (𝓡∂ (m + 1)) (j x)) = m + 1 := finrank_euclideanSpace_fin
  obtain ⟨e, he, heo⟩ := exists_basis_orientation_eq hN (L := g.toLinearMap.comp D)
    (g.injective.comp (h.injective_mfderiv x)) finrank_euclideanSpace_fin (oN.toFun x)
  obtain ⟨-, b, hb, -⟩ := h.exists_basis x
  obtain ⟨B, hB0, hBs⟩ := exists_basis_hyperplane hW (D := D) (h.injective_mfderiv x) (f := df)
    (h.mvfderiv_mfderiv_eq_zero x) (ne_of_gt hb) e
  have hBo : (B.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
      oW.toFun (j x) := by
    refine (h.orientation_iff x _ _ ?_ fun i => ?_).1 he
    · rw [Basis.reindex_apply]
      exact hb.trans_eq (congrArg df hB0.symm)
    · rw [Basis.reindex_apply, Basis.reindex_apply]
      exact hBs (Fin.cast finrank_euclideanSpace_fin i)
  obtain ⟨B', s, a, hs, hB'o, hB'0, hB's, hB'⟩ := exists_basis_orthonormal
    (g := g.toLinearMap) g.injective B
    ((congrArg (Orthonormal ℝ) (funext fun l => congrArg g (hBs l))).mpr heo)
  obtain ⟨q', hq'⟩ := exists_frame_of_orthonormal hφ σ Λ (b := c') (fun i => by
    rw [Basis.reindex_apply]
    exact hq (Fin.cast finrank_euclideanSpace_fin.symm i)) hB'
      (hB'o.trans (orientation_reindex_finCongr_eq finrank_euclideanSpace_fin
        (hBo.trans hc.symm)).symm)
  refine ⟨_, B' 0, he, ?_, q', fun i => ?_⟩
  · have h1 : df (B' 0) = s * df (B 0) := by
      rw [hB'0, map_smul, map_sub, map_sum, Finset.sum_eq_zero, sub_zero, smul_eq_mul]
      intro i _
      rw [map_smul, hBs]
      exact (congrArg (a i • ·) (h.mvfderiv_mfderiv_eq_zero x (e i))).trans (smul_zero _)
    exact (mul_pos hs (hb.trans_eq (congrArg df hB0.symm))).trans_eq h1.symm
  · induction i using Fin.cases with
    | zero => exact hq' 0
    | succ i =>
      have h1 := hq' i.succ
      rw [hB's, hBs] at h1
      rw [Fin.cons_succ, Basis.reindex_apply]
      exact h1

end Frame

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  (hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ)

/-- A closed 3-morphism whose slice is a compact oriented 3-manifold comes from a filled surface. -/
theorem exists_filledSurface_of_isFace {C : ((filledBord E).obj (1 : ℕ)).Obj} {W : Type}
    [TopologicalSpace W] [T2Space W] [ChartedSpace (EuclideanHalfSpace 3) W]
    [IsManifold (𝓡∂ 3) ∞ W] {o : Manifold.Orientation (𝓡∂ 3) W} {r : ℕ}
    {J : W → (Fin r → ℝ) × (Fin 4 → ℝ)} (hJ : Topology.IsEmbedding J)
    (h : IsFace (positiveFrames hφ C (1 / 2) (1 / 2)) univ (fun v => v.2 3) o J) :
    ∃ N : FilledSurface hφ, N.cell = C := by
  have : CompactSpace W := by
    have hc := isCompact_image_positiveFrames hφ C (s := 1 / 2) (t := 1 / 2) (by norm_num)
      (by norm_num)
    rw [← univ_inter (Prod.fst '' _), ← h.2.2.1, ← image_univ] at hc
    exact isCompact_univ_iff.1 (((LinearMap.isClosedEmbedding_of_injective
      (f := extendZeroProd r 4) (LinearMap.ker_eq_bot.2
        (extendZeroProd_injective r 4))).isEmbedding.comp hJ).isCompact_iff.2 hc)
  exact forall_of_forall_bordism (P := fun W _ _ _ o => ∀ J : W → (Fin r → ℝ) × (Fin 4 → ℝ),
    IsFace (positiveFrames hφ C (1 / 2) (1 / 2)) univ (fun v => v.2 3) o J →
      ∃ N : FilledSurface hφ, N.cell = C) (fun L U J h => ⟨⟨L, U, C, r, J, h⟩, rfl⟩) W o J h

/-- **Every object of the category of filled cobordisms comes from a filled surface.** -/
theorem exists_filledSurface_cell_eq (C : ((filledBord E).obj (1 : ℕ)).Obj) :
    ∃ N : FilledSurface hφ, N.cell = C := by
  obtain ⟨p, hp⟩ : ∃ p, (closedCells.toCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _).app (op ⦋0⦌) C = p := ⟨_, rfl⟩
  obtain ⟨q, hI, htr, hG⟩ := p.2
  obtain ⟨r, hr⟩ := q.2.1
  obtain ⟨σ, hσI, hσG⟩ := hr 0
  have htr : GraphInf.IsTransverse σ.I σ.graphInf := by
    rw [hσI, hI, hσG]
    exact htr 0
  have hG : p.1.2 0 = σ.graphInf ∩ GraphInf.halfSpace _ E 4 0 := by rw [hG, hσG]
  -- the slice in the middle of the interval, as a part of the bordism
  obtain ⟨c, hc⟩ : ∃ c, height p 0 (1 / 2) = c := ⟨_, rfl⟩
  have ha : (σ.I 3).a 0 (ExtSimplex.vertex 0) ≤ c := by
    rw [hσI, hI, ← hc]
    exact le_height (by norm_num) 0
  have hb : c ≤ (σ.I 3).b 0 (ExtSimplex.vertex 0) := by
    rw [hσI, hI, ← hc]
    exact height_le (by norm_num) 0
  let V := (Fin r → ℝ) × (Fin 4 → ℝ)
  let W : Set V := {y | y ∈ bordismPoints σ.toPBordSimplex ∧ 0 ≤ wallCoord r 4 y}
  let K : Set V := {y | y ∈ bordismSlice σ.toPBordSimplex 3 c ∧ 0 ≤ wallCoord r 4 y}
  have hW := exists_domainChart_half (L := wallCoord r 4) σ.isSubmanifold_base
    fun y hy => isSubmersiveOnAt_bordismPoints htr hy
  have hK := exists_domainChart_half (L := wallCoord r 4) (isSubmanifold_bordismSlice ha hb)
    fun y hy => isSubmersiveOnAt_bordismSlice ha hb htr hy
  let _ := DomainChart.chartedSpace hW
  let _ := DomainChart.chartedSpace hK
  have := DomainChart.isManifold hW
  have := DomainChart.isManifold hK
  have hval := DomainChart.contMDiff_val hW
  have hvalK := DomainChart.contMDiff_val hK
  let ι : K → W := fun x => ⟨x, x.2.1.1, x.2.2⟩
  have hι : ContMDiff (𝓡∂ 3) (𝓡∂ 4) ∞ ι := fun x =>
    DomainChart.contMDiffAt_of_comp_val hW (𝓡∂ 3) ι x (hvalK x)
  have hder : ∀ x v, mfderiv (𝓡∂ 3) 𝓘(ℝ, V) (Subtype.val : K → V) x v =
      mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (Subtype.val : W → V) (ι x) (mfderiv (𝓡∂ 3) (𝓡∂ 4) ι x v) :=
    fun x v =>
      mfderiv_comp_apply x (hval.mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp)) v
  -- it is oriented as a level set of the height, from above to below
  obtain ⟨oW, hoW⟩ := σ.exists_orientation_of_forall_mem hφ (J := (Subtype.val : W → V)) hval
    (DomainChart.injective_mfderiv_val hW) fun w => w.2.1
  let g : V →L[ℝ] ℝ := -heightCoord r 3
  have hgc : ∀ w : W, g w = -c ↔ heightCoord r 3 (w : V) = c := fun w => neg_inj
  have hg : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ (g ∘ (Subtype.val : W → V)) := g.contMDiff.comp hval
  have hdg : ∀ (w : W) v, mvfderiv (𝓡∂ 4) (g ∘ (Subtype.val : W → V)) w v =
      g (mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (Subtype.val : W → V) w v) := fun w v => by
    refine (mfderiv_comp_apply w g.differentiableAt.mdifferentiableAt
      (hval.mdifferentiableAt (by simp)) v).trans ?_
    rw [mfderiv_eq_fderiv, g.fderiv]
    rfl
  have hreg : ∀ w : W, g w = -c → ∀ s : ℝ, ∃ v,
      mvfderiv (𝓡∂ 4) (g ∘ (Subtype.val : W → V)) w v = s := fun w hw s => by
    have hwc := (hgc w).1 hw
    obtain ⟨e, he, he1⟩ := exists_heightCoord_eq_one w.2.1 0 (ha.trans_eq hwc.symm)
      (hwc.trans_le hb)
    obtain ⟨v, hv⟩ := exists_mfderiv_val_eq hW w (Submodule.smul_mem _ (-s) he)
    refine ⟨v, ?_⟩
    rw [hdg, hv]
    simp [g, he1]
  obtain ⟨oK, hoK, -⟩ : ∃! oK : Manifold.Orientation (𝓡∂ 3) K,
      Published3.IsOrientedLevelSet oK ι oW (g ∘ (Subtype.val : W → V)) (-c) := by
    refine Published3.existsUnique_isOrientedLevelSet oW hg (fun w _ hw =>
      ⟨hg.mdifferentiableAt (by simp), hreg w hw⟩) hι
      (Topology.IsEmbedding.of_comp hι.continuous continuous_subtype_val .subtypeVal)
      (fun x v v' h => DomainChart.injective_mfderiv_val hK x ?_) ?_ (by simp)
    · rw [hder, hder, h]
    · refine Subset.antisymm ?_ fun w hw => ⟨⟨w, ⟨w.2.1, (hgc w).1 hw⟩, w.2.2⟩, rfl⟩
      rintro _ ⟨x, rfl⟩
      exact (hgc _).2 x.2.1.2
  have hframe : ∀ x : K, ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (TangentSpace (𝓡∂ 3) x)) (ν : Ambient), b.orientation = oK.toFun x ∧ ν.2 3 < 0 ∧
      (extend (x : V), Fin.cons ν fun i => extend (mfderiv (𝓡∂ 3) 𝓘(ℝ, V) (Subtype.val : K → V) x
        (b (Fin.cast finrank_euclideanSpace_fin.symm i)))) ∈ positiveFrames hφ C (1 / 2) (1 / 2) :=
    fun x => by
      let D := mfderiv (𝓡∂ 4) 𝓘(ℝ, V) (Subtype.val : W → V) (ι x)
      obtain ⟨b, q, hb, hq⟩ := hoW (ι x)
      obtain ⟨e, ν, he, hν, q', hq'⟩ := exists_frame_level hφ σ hoK x
        ((extendZeroProd r 4).comp D.toLinearMap) hb hq
      refine ⟨e, extendZeroProd r 4 (D ν), he, neg_pos.1 (hν.trans_eq (hdg _ _)),
        (mem_positiveFrames_iff hp).2 ⟨⟨(hc.trans x.2.1.2.symm).le, (x.2.1.2.trans hc.symm).le⟩, q',
          fun i => hG.ge ⟨?_, x.2.2.trans_eq (firstCoord_apply _)⟩⟩⟩
      exact (congrArg (fun u : Fin 4 → Ambient => ((Total.toInf (x.1.1, x.1.2,
        ExtSimplex.vertex 0), u i), (⟨OrthonormalFrameB.proj (φ q'),
          OrthonormalFrameB.basis (φ q') i⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈
            σ.graphInf) (congrArg (Fin.cons (extendZeroProd r 4 (D ν)))
              (funext fun l => (congrArg extend (hder x _)).symm))).mp (hq' i)
  refine exists_filledSurface_of_isFace hφ (J := (Subtype.val : K → V)) .subtypeVal
    ⟨hvalK, Subtype.val_injective, ?_, hframe⟩
  rw [univ_inter]
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, ν, -, -, h⟩ := hframe x
    exact ⟨_, h, rfl⟩
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨hw3, q', hq'⟩ := (mem_positiveFrames_iff hp).1 hw
    obtain ⟨⟨⟨⟨y, v⟩, hy, hv⟩, h1⟩, hpos⟩ := hG.le (hq' 0)
    have hy1 : extendZero r y.1 = w.1.1 := congrArg (fun z => z.1.1.1) h1
    have hy2 : y.2.1 = w.1.2 := congrArg (fun z => z.1.1.2.1) h1
    refine ⟨⟨(y.1, y.2.1), ⟨?_, (congrFun hy2 3).trans (le_antisymm (hw3.2.trans_eq hc)
      (hc.symm.trans_le hw3.1))⟩, hpos.trans_eq ((congrFun hy1 0).symm.trans
        (firstCoord_apply _).symm)⟩, Prod.ext hy1 hy2⟩
    exact (congrArg (fun s => (y.1, y.2.1, s) ∈ σ.M) (ExtSimplex.eq_vertex_zero y.2.2)).mp hy

end FurtherNotions
