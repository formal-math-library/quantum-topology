import Canon.Lemmas.Bordism.BoundarylessEnds
import Canon.Lemmas.Bordism.ClosedBordism
import Canon.Lemmas.FurtherNotions.FilledBordism.BoundedFrames
import Canon.Lemmas.FurtherNotions.FilledBordism.ClosedManifoldCell
import Canon.Lemmas.FurtherNotions.FilledBordism.FilledSurface
import Canon.Lemmas.Bordism.OutEndBoundary
import Canon.Lemmas.Checks.HigherBord.EveryBoundedManifold
import Canon.Lemmas.Manifold.OrientedBoundaryPreserves

/-!
# Compact 4-manifolds with boundary as filled cobordisms

The boundary `M` of a compact oriented 4-manifold `W` is a bordism between two empty surfaces, and
`W` bounds it together with the empty fillings.  The class of this filled cobordism is that of the
4-morphism `W` with its boundary coloured.

## Main definitions and results

* `FurtherNotions.FilledSurface.ofEmpty`: the empty surface with the empty filling.
* `FurtherNotions.exists_filledCobordism_of_isBoundary`: `W` is a filled cobordism.
* `FurtherNotions.exists_filledCobordism_of_empty`: the same for a bordism out of the empty 3-manifold.
-/

open Bundle Module Set CategoryTheory Opposite Simplicial HigherBord HigherCat
  HigherCat.NUpleSimplicialSpace BordismB PrTensor.BrTensPresentation.IsScalarValue
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

section Frame

variable {n d r : ℕ} {l : ℕ} {k : Fin d → ℕ} {X : Type} [TopologicalSpace X] {E : X → Type}
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- The vectors that go to a frame span the tangent space. -/
theorem exists_sum_of_mem_graphInf (σ : StrSimplex (EuclideanSpace ℝ (Fin n)) E r n d k l)
    [NeZero n] {y : TotalInf d l} {u : Fin n → (ℕ → ℝ) × (Fin d → ℝ)} {e : OrthonormalFrameB n E}
    (h : ∀ i, ((y, u i), (⟨e.proj, e.basis i⟩ : TotalSpace (EuclideanSpace ℝ (Fin n)) E)) ∈
      σ.graphInf) {v : (ℕ → ℝ) × (Fin d → ℝ)} {z : TotalSpace (EuclideanSpace ℝ (Fin n)) E}
    (hv : ((y, v), z) ∈ σ.graphInf) : ∃ c : Fin n → ℝ, v = ∑ i, c i • u i := by
  obtain ⟨x, V, T, hT⟩ := σ.exists_linearEquiv_graphInf ⟨_, hv, rfl⟩
  obtain rfl : e.proj = x := congrArg TotalSpace.proj ((hT _ _).1 (h 0)).2
  choose hmem he using fun i => (hT _ _).1 (h i)
  obtain ⟨hvm, -⟩ := (hT _ _).1 hv
  refine ⟨fun i => e.basis.repr (T ⟨v, hvm⟩) i, ?_⟩
  have h1 : (⟨v, hvm⟩ : V) = ∑ i, e.basis.repr (T ⟨v, hvm⟩) i • ⟨u i, hmem i⟩ := by
    refine T.injective ?_
    rw [map_sum]
    refine (e.basis.sum_repr (T ⟨v, hvm⟩)).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [map_smul]
    exact congrArg _ (TotalSpace.mk_inj.1 (he i))
  exact (congrArg Subtype.val h1).trans (by simp)

end Frame

variable {X P : Type} [TopologicalSpace X] [TopologicalSpace P]
  [MulAction (Matrix.rotationGroup 4) P] {E : X → Type} [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (TotalSpace (EuclideanSpace ℝ (Fin 4)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin 4)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin 4)) E]
  [IsContinuousRiemannianBundle (EuclideanSpace ℝ (Fin 4)) E] {pr : P → X}
  {φ : P → (orthonormalFrameBundle 4 E).TotalSpace}
  {hφ : IsClassifyingReduction (Matrix.rotationGroup.inclusion 4 :
    Matrix.rotationGroup 4 →* Matrix.orthogonalGroup (Fin 4) ℝ) pr φ}

section Whole

variable {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {J : W → (Fin r → ℝ) × (Fin 4 → ℝ)}

/-- An oriented 4-manifold with boundary, as a manifold with corners. -/
def boundedPiece [T2Space W] [SecondCountableTopology W] (oW : Manifold.Orientation (𝓡∂ 4) W) :
    Bordism.CornerPiece where
  vectorSpace := EuclideanSpace ℝ (Fin 4)
  model := EuclideanHalfSpace 4
  modelWithCorners := 𝓡∂ 4
  manifold :=
    { carrier := W
      orientation := oW }

variable (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p oW J)
  {C : (((filledBord E).obj (1 : ℕ)).obj
    (op ((consFunctor 0).obj ((⦋1⦌ : SimplexCategory), zeroIndex 0)))) _⦋0⦌}
  (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
    _).app (op ⦋0⦌) C = loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj
      (1 : ℕ)) p)
  {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t)

include h hC hs ht

/-- The positive frames of the arrow of a 4-manifold are those of the cell. -/
theorem mem_positiveFrames_iff_of_isEmbedding {w : Ambient × (Fin 4 → Ambient)} :
    w ∈ positiveFrames hφ C s t ↔ ∃ q : P, ∀ i, (((w.1.1, w.1.2, ExtSimplex.vertex 0), w.2 i),
        (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) i⟩ :
          TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0 := by
  have hgr := (map_eqToHom_eq (p := p) (loopIndex_zeroIndex 4)).1
  refine (mem_positiveFrames_iff hC).trans
    ⟨fun ⟨_, q, hq⟩ => ⟨q, fun i => (congrFun hgr 0).subset (hq i)⟩, fun ⟨q, hq⟩ => ?_⟩
  have hq' := fun i => (congrFun hgr 0).ge (hq i)
  have hw := mem_Icc_of_mem_loopCell h (hq' 0) 3
  exact ⟨⟨(height_le hs 0).trans hw.1, hw.2.trans (le_height ht (Fin.last _))⟩, q, hq'⟩

/-- The points of the arrow of a 4-manifold are those of the 4-manifold. -/
theorem fst_image_positiveFrames_of_isEmbedding :
    Prod.fst '' positiveFrames hφ C s t = range fun x => extend (J x) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨q, hq⟩ := (mem_positiveFrames_iff_of_isEmbedding h hC hs ht).1 hw
    obtain ⟨x, hx⟩ := h.2.2.2.1.subset ⟨_, hq 0, rfl⟩
    exact ⟨x, congrArg (fun y : TotalInf 4 0 => (y.1, y.2.1)) hx⟩
  · rintro _ ⟨x, rfl⟩
    obtain ⟨b, q, -, hq⟩ := h.2.2.2.2.2.2 x
    exact ⟨(_, _), (mem_positiveFrames_iff_of_isEmbedding h hC hs ht).2
      ⟨q, fun i => hq (Fin.cast finrank_euclideanSpace_fin.symm i)⟩, rfl⟩

/-- The arrow of a 4-manifold is the 4-manifold. -/
theorem isWhole_of_isEmbedding [T2Space W] [SecondCountableTopology W] [CompactSpace W] :
    IsWhole (positiveFrames hφ C s t) (boundedPiece oW) J := by
  refine ⟨‹_›, h.1, h.2.1, (fst_image_positiveFrames_of_isEmbedding h hC hs ht).symm, fun x => ?_⟩
  obtain ⟨b, q, hb, hq⟩ := h.2.2.2.2.2.2 x
  exact ⟨b, finrank_euclideanSpace_fin, hb, (mem_positiveFrames_iff_of_isEmbedding h hC hs ht).2
    ⟨q, fun i => hq (Fin.cast finrank_euclideanSpace_fin.symm i)⟩⟩

end Whole

section Face

variable {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {J : W → (Fin r → ℝ) × (Fin 4 → ℝ)}
  (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p oW J)
  {C : (((filledBord E).obj (1 : ℕ)).obj
    (op ((consFunctor 0).obj ((⦋1⦌ : SimplexCategory), zeroIndex 0)))) _⦋0⦌}
  (hC : (closedCells.toCell 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
    _).app (op ⦋0⦌) C = loopCell (X := (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj
      (1 : ℕ)) p)
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanHalfSpace 3) N] [IsManifold (𝓡∂ 3) ∞ N]
  [BoundarylessManifold (𝓡∂ 3) N] {oN : Manifold.Orientation (𝓡∂ 3) N} {i : N → W}
  {s t : ℝ} (hs : s ≤ 1) (ht : 0 ≤ t)

include h hC hs ht

/-- The coloured boundary of the arrow of a 4-manifold is the boundary of the 4-manifold. -/
theorem isFace_of_isBoundary (hi : ContMDiff (𝓡∂ 3) (𝓡∂ 4) ∞ i) (hN : oN.IsBoundary i oW) :
    IsFace (positiveFrames hφ C s t) {y | y.1 0 = 0} (fun v => v.1 0) oN (J ∘ i) := by
  obtain ⟨hJ, hinj, hJd, hsupp, hbd, -, hor⟩ := id h
  obtain ⟨q₀, -, htr, hG⟩ := p.2
  obtain ⟨r₀, σ, hσ⟩ := PBordStrGamma.exists_strSimplex_graphInf_eq q₀
  have hGσ : ∀ {z}, z ∈ p.1.2 0 ↔ z ∈ σ.graphInf ∧ 0 ≤ z.1.1.1 0 := fun {z} => by
    rw [hG 0, hσ]
    rfl
  have hor' : ∀ w, ∃ (b : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) w)) (q : P),
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = oW.toFun w ∧
      ∀ k, ((Total.toInf ((J w).1, (J w).2, ExtSimplex.vertex 0), extendZeroProd r 4
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) J w (b k))),
          (⟨OrthonormalFrameB.proj (φ q), OrthonormalFrameB.basis (φ q) k⟩ :
            TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ p.1.2 0 := fun w => by
    obtain ⟨b, q, hb, hq⟩ := hor w
    refine ⟨b.reindex (finCongr finrank_euclideanSpace_fin), q, ?_, fun k => ?_⟩
    · exact (congrArg Basis.orientation (DFunLike.ext _ _ fun k => by simp)).trans hb
    · rw [Basis.reindex_apply]
      exact hq (Fin.cast finrank_euclideanSpace_fin.symm k)
  have h0 : ∀ w, 0 ≤ extendZero r (J w).1 0 := fun w => by
    obtain ⟨b, q, -, hq⟩ := hor' w
    exact (hGσ.1 (hq 0)).2
  refine ⟨hJ.comp hi, hinj.comp hN.2.1.injective, ?_, fun x => ?_⟩
  · rw [fst_image_positiveFrames_of_isEmbedding h hC hs ht]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨x, rfl⟩
      exact ⟨(hbd _).1 (hN.2.2.1.subset (mem_range_self x)), _, rfl⟩
    · rintro _ ⟨hw, w, rfl⟩
      obtain ⟨x, rfl⟩ := hN.2.2.1.ge ((hbd w).2 hw)
      exact ⟨x, rfl⟩
  · obtain ⟨b, q, hb, hq⟩ := hor' (i x)
    have hx0 : extendZero r (J (i x)).1 0 = 0 := (hbd _).1 (hN.2.2.1.subset (mem_range_self x))
    obtain ⟨z, hz, hzx, hz0⟩ := (htr 0).1 _ (hσ.subset (hGσ.1 (hq 0)).1) hx0
    have hd : ∃ v, extendZero r (mfderiv (𝓡∂ 4) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) J
        (i x) v).1 0 ≠ 0 := by
      have hz' : ((Total.toInf ((J (i x)).1, (J (i x)).2, ExtSimplex.vertex 0), z.1.2), z.2) ∈
          σ.graphInf := (congrArg (fun y => ((y, z.1.2), z.2) ∈ σ.graphInf) hzx).mp (hσ.ge hz)
      obtain ⟨c, hc⟩ := exists_sum_of_mem_graphInf σ (e := φ q) (fun k => (hGσ.1 (hq k)).1) hz'
      let L : TangentSpace (𝓡∂ 4) (i x) →ₗ[ℝ] Ambient := (extendZeroProd r 4).comp
        (mfderiv (𝓡∂ 4) 𝓘(ℝ, (Fin r → ℝ) × (Fin 4 → ℝ)) J (i x)).toLinearMap
      have hL : L (∑ k, c k • b k) = z.1.2 := by
        rw [map_sum]
        exact (Finset.sum_congr rfl fun k _ => map_smul L _ _).trans hc.symm
      exact ⟨∑ k, c k • b k, fun h0 => hz0 ((congrArg (fun u : Ambient => u.1 0) hL).symm.trans h0)⟩
    obtain ⟨e, ν, he, hν, q', hq'⟩ := exists_frame_boundary hφ σ hN hJ h0 (fun w => (hbd w).1) x hd
      (c := b) (q := q) (y := Total.toInf ((J (i x)).1, (J (i x)).2, ExtSimplex.vertex 0)) hb
      fun k => (hGσ.1 (hq k)).1
    refine ⟨e.reindex (finCongr finrank_euclideanSpace_fin.symm), ν, he, hν,
      (mem_positiveFrames_iff_of_isEmbedding h hC hs ht).2 ⟨q', fun k => hGσ.2 ⟨?_, hx0.ge⟩⟩⟩
    refine (congrArg (fun u : Fin 4 → Ambient => ((Total.toInf ((J (i x)).1, (J (i x)).2,
      ExtSimplex.vertex 0), u k), (⟨OrthonormalFrameB.proj (φ q'),
        OrthonormalFrameB.basis (φ q') k⟩ : TotalSpace (EuclideanSpace ℝ (Fin 4)) E)) ∈ σ.graphInf)
          (congrArg (Fin.cons ν) (funext fun l => ?_))).mp (hq' k)
    rw [Basis.reindex_apply, mfderiv_comp x (hJ.mdifferentiableAt (by simp))
      (hi.mdifferentiableAt (by simp))]
    rfl

end Face

section Cobordism

variable (hφ)

/-- A closed 3-morphism with no points is the empty surface with the empty filling. -/
def FilledSurface.ofEmpty
    {q : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
      (op (loopIndex 3 (zeroIndex 1)))) _⦋0⦌}
    (hq : closedCells.HasUnitFaces 3 (n := 1) (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4)
      (zeroIndex 1) q) (h : q.1.2 0 = ∅) : FilledSurface hφ where
  surface := ClosedOrientedManifold.empty 2
  filling := emptyBordism _ _
  cell := ClosedCells.obj hq
  dim := 0
  embedding x := isEmptyElim x
  isFace := by
    have hF : Prod.fst '' positiveFrames hφ (ClosedCells.obj hq) (1 / 2) (1 / 2) = ∅ := by
      refine eq_empty_of_forall_notMem ?_
      rintro _ ⟨w, hw, rfl⟩
      obtain ⟨-, q', hq'⟩ := (mem_positiveFrames_iff (closedCells.toCell_ofCell 3 (n := 1)
        (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ q hq)).1 hw
      exact h.subset (hq' 0)
    refine ⟨fun x => isEmptyElim x, fun x => isEmptyElim x, ?_, fun x => isEmptyElim x⟩
    rw [hF, inter_empty]
    exact range_eq_empty _

variable {p : (((PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4).obj (1 : ℕ)).obj
    (op fun _ : Fin 4 => SimplexCategory.mk 1)) _⦋0⦌}
  {W : Type} [TopologicalSpace W] [T2Space W] [SecondCountableTopology W]
  [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] [CompactSpace W]
  {oW : Manifold.Orientation (𝓡∂ 4) W} {r : ℕ} {J : W → (Fin r → ℝ) × (Fin 4 → ℝ)}
  (h : PBordStrBdryGamma.IsOrientedManifold.IsEmbedding φ p oW J)
  {M : BordismB (ClosedOrientedManifold.empty 2) (ClosedOrientedManifold.empty 2)}
  {i : M.carrier → W} {s : ℤ}

/-- **A compact oriented 4-manifold with boundary is a filled cobordism** between two empty
fillings.  The bordism is the boundary, the bounding 4-manifold is the manifold itself. -/
theorem exists_filledCobordism_of_isBoundary (hi : ContMDiff (𝓡∂ 3) (𝓡∂ 4) ∞ i)
    (hM : M.orientation.IsBoundary i oW) (hs : Manifold.IsSignature 1 oW s) :
    ∃ F : FilledCobordism (N₀ := FilledSurface.ofEmpty hφ
        (ClosedCells.hasUnitFaces_map (vertexMap fun _ => 0) (isClosed_loopCell h))
          (map_loopCell_eq_empty h _))
      (N₁ := FilledSurface.ofEmpty hφ
        (ClosedCells.hasUnitFaces_map (vertexMap Fin.last) (isClosed_loopCell h))
          (map_loopCell_eq_empty h _))
      (ClosedCells.hom (isClosed_loopCell h) (ClosedCells.map_const_cell _ (vertexMap fun _ => 0))
        (ClosedCells.map_const_cell _ (vertexMap Fin.last))),
      F.cell = ClosedCells.cell (isClosed_loopCell h) ∧ F.bordism = M ∧
        F.bounding = boundedPiece oW ∧ F.signature = s := by
  have e := closedCells.toCell_ofCell 3 (n := 1)
    (PBordStrBdryGamma (EuclideanSpace ℝ (Fin 4)) E 4 4) _ _ (isClosed_loopCell h)
  exact ⟨{
    bordism := M
    bounding := boundedPiece oW
    signature := s
    isSignature := hs
    cell := ClosedCells.cell (isClosed_loopCell h)
    source := ClosedCells.map_const_cell (isClosed_loopCell h) (vertexMap fun _ => 0)
    target := ClosedCells.map_const_cell (isClosed_loopCell h) (vertexMap Fin.last)
    homOfEdge_eq := rfl
    dim := r
    boundingEmbedding := J
    isWhole := isWhole_of_isEmbedding h e (by norm_num) (by norm_num)
    embedding := J ∘ i
    isFace := isFace_of_isBoundary h e (by norm_num) (by norm_num) hi hM
    embedding_inEnd := fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x
    embedding_outEnd := fun x => isEmptyElim (α := (ClosedOrientedManifold.empty 2).carrier) x },
    rfl, rfl, rfl, rfl⟩

/-- **A 4-manifold with boundary `N` is a filled cobordism**, of its own signature, between two
empty surfaces: the bordism is the closed 3-manifold `N`. -/
theorem exists_filledCobordism_of_empty {N : ClosedOrientedManifold 3}
    (W : BordismB (ClosedOrientedManifold.empty 3) N) {s : ℤ}
    (hs : Manifold.IsSignature 1 W.orientation s) :
    ∃ (N₀ N₁ : FilledSurface hφ) (f : N₀ ⟶ N₁) (F : FilledCobordism f), F.signature = s ∧
      (⟨N₀.surface, N₁.surface, F.bordism⟩ : Σ S S', BordismB S S') =
        ⟨ClosedOrientedManifold.empty 2, ClosedOrientedManifold.empty 2,
          BordismB.ofClosed (Manifold.OverHalfSpace 3 N.carrier)
            (Manifold.OverHalfSpace.orientation 3 N.orientation)⟩ := by
  have := (𝓡∂ 4).secondCountableTopology
  have : SecondCountableTopology W.carrier := ChartedSpace.secondCountable_of_sigmaCompact
    (EuclideanHalfSpace 4) W.carrier
  obtain ⟨p, -, r, J, h⟩ :=
    Checks.BoundedManifold.exists_isOrientedManifold (n := 4) hφ W.orientation
  let D := (Manifold.OverHalfSpace.diffeomorph 3 N.carrier ∞).symm
  have hD : (Manifold.OverHalfSpace.orientation 3 N.orientation).Preserves N.orientation D :=
    Manifold.ModelChange.preserves_equiv_symm _ _ _
  obtain ⟨F, -, hF, -, hFs⟩ := exists_filledCobordism_of_isBoundary hφ h
    (M := BordismB.ofClosed (Manifold.OverHalfSpace 3 N.carrier)
      (Manifold.OverHalfSpace.orientation 3 N.orientation)) (i := W.outEnd ∘ D)
    (W.contMDiff_outEnd.comp D.contMDiff)
    (W.isBoundary_outEnd_of_empty.comp_of_preserves (D.contMDiff.of_le (by simp))
      D.toHomeomorph.isEmbedding D.surjective hD) hs
  exact ⟨_, _, _, F, hFs, congrArg (fun M => (⟨ClosedOrientedManifold.empty 2,
    ClosedOrientedManifold.empty 2, M⟩ : Σ S S', BordismB S S')) hF⟩

end Cobordism

end FurtherNotions
