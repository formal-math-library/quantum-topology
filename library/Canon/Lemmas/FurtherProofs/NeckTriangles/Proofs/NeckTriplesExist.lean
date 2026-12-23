/-
Long necks on a triple of families exist.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkedNeckExists
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelMarks
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelStructure
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TripleSetup
import Canon.Lemmas.FurtherProofs.NeckTriangles.ThinRegions

/-!
# Long necks on a triple exist

The operation of long necks with marked points, applied to the paths and the family of a triple,
gives the paths and the family of the model, with its data.

## Main results

* `FurtherProofs.NeckTriangles.isData_union_markedTuples`: data with marked points in the torus.
* `FurtherProofs.NeckTriangles.TripleSetup.hasNeckTriples`: the theorem.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal Real

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab AngleTorus

/-- The tuples with a point near a marked one of the torus join the data of a model. -/
theorem isData_union_markedTuples {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
    {T : MarkedCircles} {a : ℝ} {M : Set (ModelSurface c)}
    {W : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p} (ha : 0 < a) (haT : a ≤ 2 * T.radius)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) {i j : Fin 3}
    (h : IsNearlySymmetric.Data (S := ModelSurface c) SymmetricProductSpace.mk
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j) M W g')
    (hcl : Disjoint (closure W) (torus (S := ModelSurface c)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ∪
      torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j))) :
    IsNearlySymmetric.Data (S := ModelSurface c) SymmetricProductSpace.mk
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        (M ∪ newMap c '' range fun i => proj (T.mark i))
        (W ∪ markedTuples c T.mark a (D.d + 1)) g' ∧
      Disjoint (closure (W ∪ markedTuples c T.mark a (D.d + 1))) (torus (S := ModelSurface c)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ∪
        torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) := by
  have hms : ∀ e ∈ markDiscs T.mark a, e ∈ (newMap c).source ∧
      newMap c e ∉ (oldMap c).target := fun e he =>
    mem_newMap_source_crossNbhd hc (crossNbhd_mono (by norm_num)
      (T.markDiscs_subset (markDiscs_mono _ haT he)))
  have hcurve : ∀ l, ∀ e ∈ markDiscs T.mark a, ∀ k : Fin (D.d + 1), newMap c e ∉
      (Fin.snoc (fun m => oldPiece c '' range (D.curve l m))
        (newMap c '' range (T.circle l)) : Fin (D.d + 1) → Set (ModelSurface c)) k := by
    intro l e he k
    refine k.lastCases ?_ fun m => ?_
    · rw [Fin.snoc_last]
      rintro ⟨_, ⟨s, rfl⟩, hee⟩
      have hes : T.circle l s ∈ (newMap c).source := by
        rw [newMap_source c hc]
        exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem l s)
      exact disjoint_left.1 (T.markDiscs_disjoint l) (markDiscs_mono _ haT he)
        ((newMap c).injOn hes (hms e he).1 hee ▸ mem_range_self s)
    · rw [Fin.snoc_castSucc]
      rintro ⟨_, ⟨s, rfl⟩, hae⟩
      refine (hms e he).2 (hae ▸ (oldMap c).map_source ?_)
      rw [oldMap_source]
      exact notMem_small_disc c ((curve_notMem_coord_source hdis).1 l m s)
  obtain ⟨hdata, hcl'⟩ := isNearlySymmetricData_union (q := T.mark) (a := a) h ha
    (fun e he => (hms e he).1) (by
      rw [disjoint_left]
      rintro _ ⟨e, he, rfl⟩ hm
      obtain ⟨k, hk | hk⟩ := mem_iUnion.1 hm
      exacts [hcurve i e he k (congrFun (range_comp_modelMultiDiagram hc hdis _ i) k ▸ hk),
        hcurve j e he k (congrFun (range_comp_modelMultiDiagram hc hdis _ j) k ▸ hk)])
  exact ⟨hdata, by
    rw [closure_union]
    exact disjoint_union_left.2 ⟨hcl, hcl'⟩⟩

namespace TripleSetup

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-! ### The data of the model -/

variable {S : TripleSetup Δ J K V T} {B ρ t : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)}
  {χ : AngleTorus → ℝ} {c : BoundaryCoordinates D.Surface 1} {β : ℂ → ℝ}
  {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {W : Set (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  {E : (∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x) →
    ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y}

/-- The data of the pairs of families of the model of a long neck. -/
theorem isData_model (h : IsMarkedNeck S.coord Δ.nearDiagonal Δ.metric Δ.marked S.guard T.mark
      T.radius B C O ρ t χ c β g' Θ W E) (hρ : ρ ∈ Ioo 0 T.radius)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) (i j : Fin 3) :
    IsNearlySymmetric.Data (S := ModelSurface c) SymmetricProductSpace.mk
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)
        (modelMarked c Δ.marked ∪ newMap c '' range fun i => proj (T.mark i))
        (W ∪ markedTuples c T.mark (ρ / 2) (D.d + 1)) g' ∧
      Disjoint (closure (W ∪ markedTuples c T.mark (ρ / 2) (D.d + 1)))
        (torus (S := ModelSurface c)
            (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i) ∪
          torus (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve j)) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hsh := h.toIsNeckCoordinate.shrunk
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  have hsub : ∀ x, x ∈ (c.coord 0).source → x ∈ (S.coord.coord 0).source := fun x hx =>
    ((hsh.mem_source x).1 hx).1
  obtain ⟨hbase, hcl⟩ := isNearlySymmetric_modelBase Δ hc hdis T.isTorusSystem
    (fun x ⟨a, ha, hac⟩ => S.mem_nearDiagonal x ⟨a, ha, hsub a hac⟩) (χ := fun _ => 0)
    contMDiff_const (fun _ => ⟨le_rfl, zero_le_one⟩) (fun _ _ => rfl) h.isInvariantI
    (fun x hx => h.metric_eq x hx) (hJ₀ 0 1).2 i j
  obtain ⟨hfin, hoff, hdat⟩ := hbase.1
  exact isData_union_markedTuples (half_pos hρ.1) (by linarith [hρ.1, hρ.2]) hc hdis
    ⟨hfin, hoff, h.data _ hdat⟩ (hcl.mono_left (closure_mono h.subset))

/-- The data of the model of a long neck, with the marked points of the torus. -/
theorem exists_modelData (h : IsMarkedNeck S.coord Δ.nearDiagonal Δ.metric Δ.marked S.guard T.mark
      T.radius B C O ρ t χ c β g' Θ W E) (hρ : ρ ∈ Ioo 0 T.radius)
    (hc : (c.coord 0).target = ball 0 4)
    (hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)) :
    ∃ Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem),
      Δ'.marked = modelMarked c Δ.marked ∪ newMap c '' (range fun i => proj (T.mark i)) ∧
        Δ'.nearDiagonal = W ∪ markedTuples c T.mark (ρ / 2) (D.d + 1) ∧ Δ'.metric = g' := by
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  refine ⟨⟨_, _, g', ⟨E J₀, fun i j => ⟨(isData_model h hρ hc hdis i j).1,
    h.path (fun _ => J₀) (hJ₀ 0 1).2⟩⟩, fun p hp => ?_, fun m => Or.inl (Or.inr
    ⟨D.w m, ⟨Δ.w_mem m, (curve_notMem_coord_source hdis).2 m⟩, rfl⟩),
    fun i => (isData_model h hρ hc hdis i i).2.mono_right subset_union_left⟩, rfl, rfl, rfl⟩
  exact exists_mark_mem_model_component hc hdis T.isTorusSystem
    (fun e he => (T.exists_mem_component e he).imp_right fun ⟨i, hi⟩ => ⟨_, mem_range_self i, hi⟩)
    Δ.meetsEveryRegion hp

/-- **Long necks on a triple exist.** -/
theorem hasNeckTriples (S : TripleSetup Δ J K V T) : S.HasNeckTriples := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨J₀, hJ₀⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨hMfin, -, -, hVd, -, -, hg⟩ := (hJ₀ 0 1).1
  obtain ⟨B, C, O, hO, hΞO, H⟩ := exists_isMarkedNeck (c₀ := S.coord) (g := Δ.metric)
    (M := Δ.marked) (G := S.guard) (q := T.mark) (R := T.radius) (Ξ := ↑S.crossings) D.d_pos
    S.target hg hVd S.mem_nearDiagonal hMfin S.guard_nearDiagonal S.disjoint_guard
    S.crossings.finite_toSet S.points_crossing S.notMem_marked S.notMem_guard T.radius_pos
    (T.markDiscs_subset.trans (crossNbhd_mono (by norm_num)))
  refine ⟨B, C, O, hO, hΞO, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT T.radius_pos] with ρ hρ
  obtain ⟨χ, hχ, hχI, hχ1, hev⟩ := H ρ hρ
  filter_upwards [hev] with t ⟨c, β, g', Θ, W, E, h⟩
  have hsh := h.toIsNeckCoordinate.shrunk
  have hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w) :=
    S.disjoint.mono_left fun x hx => ((hsh.mem_source x).1 hx).1
  obtain ⟨Δ', hm, hn, hg'⟩ := exists_modelData h hρ hsh.target hdis
  have hpath : ∀ i j, i < j → ∀ s ∈ Icc (0 : ℝ) 1,
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric
        fun _ => J i j s := fun i j hij s hs =>
    isNearlySymmetricPathFor_const (S.regular_path i j hij).path hs
  obtain ⟨-, τ, hτ, hKs, hKn, hK₁, hK₂, hK₃⟩ := S.regular_family
  refine ⟨χ, c, hsh.target, hdis, β, Δ', fun i j s => E (J i j s), fun z => E (K z), Θ,
    { h.toIsNeckCoordinate, h.toIsSplitMap with
      contMDiff_cutoff := hχ
      cutoff_mem_Icc := hχI
      cutoff_eq_one := hχ1
      mark_mem := fun i => hm ▸ Or.inr ⟨_, ⟨i, rfl⟩, rfl⟩
      old_mem := fun a ha hac => hm ▸ Or.inl (Or.inr ⟨a, ⟨ha, hac⟩, rfl⟩)
      isInvariantI := hg' ▸ h.isInvariantI
      metric_eq := hg' ▸ h.metric_eq
      metric_new := hg' ▸ h.metric_new
      area_le := hg' ▸ h.area_le
      neck_mem := fun y hy => hn ▸ Or.inl (h.neck_mem y hy)
      path := fun i j hij => hn ▸ hg' ▸ h.path _ (S.regular_path i j hij).path
      family := ?_
      path_eq_I_guard := fun i j hij s hs => h.eq_I_guard _ (hpath i j hij s hs)
      family_eq_I_guard := fun z hz => h.eq_I_guard _ (hKn z hz).1.2
      structure_path := fun i j hij s hs => hg' ▸ h.isMarkedStructure _ (hpath i j hij s hs)
      structure_family := fun z hz => hg' ▸ h.isMarkedStructure _ (hKn z hz).1.2 }⟩
  have hnear : ∀ z ∈ puncturedTriangle, ∀ i j,
      IsNearlySymmetric (range ∘ (modelMultiDiagram D c hsh.target hdis T.isTorusSystem).curve i)
        (range ∘ (modelMultiDiagram D c hsh.target hdis T.isTorusSystem).curve j) Δ'.marked
        Δ'.nearDiagonal Δ'.metric (E (K z)) := fun z hz i j =>
    ⟨hm ▸ hn ▸ hg' ▸ (isData_model h hρ hsh.target hdis i j).1,
      hn ▸ hg' ▸ h.path (fun _ => K z) (hKn z hz).1.2⟩
  exact ⟨τ, hτ, h.family _ K (fun z hz => (hKn z hz).1.2) hKs,
    fun z hz => ⟨hnear z hz 0 1, hnear z hz 1 2⟩, fun z hz hzτ => congrArg E (hK₁ z hz hzτ),
    fun z hz hzτ => congrArg E (hK₂ z hz hzτ), fun z hz hzτ => congrArg E (hK₃ z hz hzτ)⟩

end TripleSetup

end FurtherProofs.NeckTriangles

end
