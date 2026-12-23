/-
Split structures on the model of a stabilised multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.HS.PairData
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathBase
import Canon.Lemmas.FloerAnalysis.Stab.ModelData
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMultiDiagram

/-!
# Split structures on the model of a multi-diagram

A structure of the data of a multi-diagram gives the split one on the model, which is nearly
symmetric for any two of its families.

## Main results

* `FurtherProofs.NeckTriangles.isNearlySymmetric_modelBase`: the split structure is nearly
  symmetric.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {n : ℕ} {D : MultiDiagram n} (Δ : MultiAnalyticData D)
  {c : BoundaryCoordinates D.Surface 1} (hc : (c.coord 0).target = ball 0 4)
  (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w))
  {δ : Fin n → Circle → AngleTorus} (hδ : IsTorusSystem δ)

/-- The circles of a family of the model, as sets. -/
theorem range_comp_modelMultiDiagram (i : Fin n) :
    range ∘ (modelMultiDiagram D c hc hdis hδ).curve i =
      Fin.snoc (fun m => oldPiece c '' range (D.curve i m)) (newMap c '' range (δ i)) := by
  funext m
  refine m.lastCases ?_ fun k => ?_ <;> simp [modelMultiDiagram, range_comp, coe_oldPiece]

/-- **The split structure is nearly symmetric on the model** for any two families, for a metric that
is that of the surface on the core. -/
theorem isNearlySymmetric_modelBase
    (hΔ : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ Δ.nearDiagonal)
    {χ : AngleTorus → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg' : IsInvariantI g')
    (hgf : ∀ x ∈ wideCore c, ∀ v w : ℂ, g'.inner (oldMap c x) (planeDeriv (oldMap c) x v)
      (planeDeriv (oldMap c) x w) = Δ.metric.inner x v w)
    {J : ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric fun _ => J)
    (i j : Fin n) :
    IsNearlySymmetric (S := ModelSurface c) (range ∘ (modelMultiDiagram D c hc hdis hδ).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis hδ).curve j) (modelMarked c Δ.marked)
        (neckNearDiagonal c Δ.nearDiagonal) g' (neckBasePath c χ (fun _ => J) 0) ∧
      Disjoint (closure (neckNearDiagonal c Δ.nearDiagonal))
        (torus (S := ModelSurface c) (range ∘ (modelMultiDiagram D c hc hdis hδ).curve i) ∪
          torus (range ∘ (modelMultiDiagram D c hc hdis hδ).curve j)) := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨hBf, -, hVo, hVd, hVB, -, hg⟩ := (hJ₀ i j).1
  have hBoff : ∀ l, Disjoint Δ.marked (⋃ m, range (D.curve l m)) := fun l =>
    (hJ₀ l l).1.2.1.mono_right (iUnion_mono fun m => subset_union_left)
  have hcirc : ∀ l, Disjoint (c.coord 0).source (⋃ m, range (D.curve l m)) := fun l =>
    hdis.mono_right fun x hx => Or.inl (mem_iUnion.2 ⟨l, hx⟩)
  have hT : ∀ l, Disjoint (torusCoordinates.coord 0).source (range (δ l)) := fun l =>
    disjoint_right.2 (forall_mem_range.2 (hδ.notMem l))
  obtain ⟨hfh, hfh'⟩ := contMDiffOn_oldPiece c
  have hK₀f := wideCore_subset c
  have hVK : ∀ x : SymmetricProductSpace D.Surface D.d,
      (∃ a ∈ points x, a ∉ wideCore c) → x ∈ Δ.nearDiagonal := by
    rintro x ⟨a, ha, haK⟩
    obtain ⟨w, hw, rfl⟩ := not_not.1 haK
    exact hΔ x ⟨_, ha, (c.coord 0).map_target (hc ▸ ball_subset_ball (by norm_num) hw)⟩
  have hoff : Disjoint (modelMarked c Δ.marked)
      (⋃ k, (Fin.snoc (fun m => oldPiece c '' range (D.curve i m)) (newMap c '' range (δ i)) :
          Fin (D.d + 1) → Set (ModelSurface c)) k ∪
        (Fin.snoc (fun m => oldPiece c '' range (D.curve j m)) (newMap c '' range (δ j)) :
          Fin (D.d + 1) → Set (ModelSurface c)) k) := by
    have h : ∀ l, ⋃ k, (Fin.snoc (fun m => oldPiece c '' range (D.curve l m))
        (newMap c '' range (δ l)) : Fin (D.d + 1) → Set (ModelSurface c)) k =
          oldMap c '' (⋃ m, range (D.curve l m)) ∪ newMap c '' range (δ l) := fun l => by
      rw [image_iUnion]
      ext q
      simp only [mem_iUnion, mem_union, Fin.exists_fin_succ', Fin.snoc_castSucc, Fin.snoc_last,
        coe_oldPiece]
    rw [iUnion_union_distrib, h, h, disjoint_union_right]
    exact ⟨disjoint_modelMarked c hc (hcirc i) (hBoff i) (hT i),
      disjoint_modelMarked c hc (hcirc j) (hBoff j) (hT j)⟩
  have hB₀ : ∀ x : SymmetricProductSpace D.Surface D.d, (∀ p ∈ points x, p ∈ wideCore c) →
      (∃ p ∈ points x, oldPiece c p ∈ modelMarked c Δ.marked) → x ∈ Δ.nearDiagonal := by
    rintro x hx ⟨p, hp, h | ⟨b, hb, hbp⟩⟩
    · obtain ⟨⟨hos, hcs⟩, hval⟩ := neck_coord c hc
      have := (oldMap c).injOn (oldPiece_source_subset c (hK₀f (hx p hp))) hos h
      refine absurd ⟨c.coord 0 p, ?_, ?_⟩ (hx p hp)
      · rw [this, hval, mem_ball_zero_iff]
        norm_num
      · exact (c.coord 0).left_inv (this ▸ hcs)
    · have hbs : b ∈ (oldMap c).source := by rw [oldMap_source]; exact notMem_small_disc c hb.2
      have := (oldMap c).injOn hbs (oldPiece_source_subset c (hK₀f (hx p hp))) hbp
      subst this
      obtain ⟨q, rfl⟩ := mk_surjective x
      obtain ⟨k, hk⟩ := mem_points_mk.1 hp
      exact hVB ⟨q, ⟨k, by rw [hk]; exact hb.1⟩, rfl⟩
  have : CompactSpace (ModelSurface c) := (isOfType_modelSurface c D.isOfType).compactSpace
  obtain ⟨hχs, hχz⟩ := contMDiff_torusFunction hc hχ hχ0
  have hχI' : ∀ z, torusFunction c χ z ∈ Icc (0 : ℝ) 1 := fun z => by
    rw [torusFunction]
    split_ifs
    exacts [hχI _, ⟨le_rfl, zero_le_one⟩]
  refine (congrArg₂ (fun A B : Fin (D.d + 1) → Set (ModelSurface c) =>
    IsNearlySymmetric A B (modelMarked c Δ.marked) (neckNearDiagonal c Δ.nearDiagonal) g'
        (neckBasePath c χ (fun _ => J) 0) ∧
      Disjoint (closure (neckNearDiagonal c Δ.nearDiagonal)) (torus A ∪ torus B))
    (range_comp_modelMultiDiagram hc hdis hδ i) (range_comp_modelMultiDiagram hc hdis hδ j)).mpr ?_
  exact isNearlySymmetric_splitPath (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hK₀f (torusCore_subset_band c hc) hVd hVK hfh hfh'
    (isCompact_wideCore hc) (isCompact_torusCore c hc) hVo hg hg' hgf hJ hχs hχI' hχz
    (image_subset_interior_torusCore c hc (hT i)) (image_subset_interior_torusCore c hc (hT j))
    (disjoint_union_right.2 ⟨Δ.disjoint_closure i, Δ.disjoint_closure j⟩)
    (((hBf.sdiff).image _).insert _) hoff (disjoint_modelMarked_torusCore c hc Δ.marked) hB₀
    (s := 0) ⟨le_rfl, zero_le_one⟩

end FurtherProofs.NeckTriangles

end
