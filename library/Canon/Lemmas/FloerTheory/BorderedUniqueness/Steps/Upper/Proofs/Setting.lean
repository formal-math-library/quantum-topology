/-
Lemmas only: numberings, marks and data for a step through a middle family.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.ThinTriple
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Quotient.Shielded
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.BlockPathData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.GoodPathExists
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.NeckRegions
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Supply.MarkedData
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Steps.Upper.Proofs.Transfer

/-!
# The setting of a step

The pairs with equal idempotents number generators of the glued diagram.  Finitely many points off
a thin set meet every region of a diagram, two capped triples have data with given marks that share
open set and metric, and a right path gives data of a family with a scaled product as a path.

## Main results

* `FloerTheory.BorderedUniqueness.exists_gluedPairs`: the numbering.
* `FloerTheory.BorderedUniqueness.exists_diagramMarks`: marks.
* `FloerTheory.BorderedUniqueness.exists_tripleData`: data of the triples.
* `FloerTheory.BorderedUniqueness.exists_blockData`: data of scaled products.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis BorderedFloer BorderedFloer.Gluing
open Manifold3 (circleSet)
open FarFloer.Based
open FarFloer.Based.Isotopy (IsDiagramFamily withCircles withTriple isDiagramFamily_lower)
open FloerTheory.BorderedUniqueness.Cap FloerTheory.BorderedUniqueness.Glue
open SymmetricProductSpace (points)

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {W : PointedMatchedCircle 1} {L : AnalyticBorderedDiagram W.reverse}
  {H : AnalyticBorderedDiagram W}

local instance : Nonempty (GluedSurface L H) := ⟨gluedBasepoint L H⟩

/-- Equal idempotents occupy complementary arcs. -/
theorem occupied_eq_compl {x : L.Generator} {y : H.Generator} (h : leftIdem L x = rightIdem H y) :
    L.occupied x = (H.occupied y)ᶜ := by
  obtain ⟨j, hj⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied x)
  obtain ⟨i, hi⟩ := Finset.card_eq_one.1 (CurveArcs.card_occupied y)
  rw [leftIdem, rightIdem, hj, hi] at h
  rw [hj, hi]
  fin_cases i <;> fin_cases j <;> simp_all <;> decide

/-- **The pairs number glued generators.** -/
theorem exists_gluedPairs (L : AnalyticBorderedDiagram W.reverse) (H : AnalyticBorderedDiagram W)
    {A : Type} (eL : A → L.Generator) :
    ∃ e : {p : A × MatchedGenerator L H eL // chosenIdem L eL p.1 = matchedIdem L H p.2} →
        (gluedBased L H).Generator, ∀ p, IsGluedPair L H (e p) (eL p.1.1) p.1.2.1 := by
  obtain ⟨g, hg⟩ := exists_generator_equiv L H
    (by simp only [AnalyticBorderedDiagram.genus]; omega)
  refine ⟨fun p => g.symm ⟨(eL p.1.1, p.1.2.1), occupied_eq_compl p.2⟩, fun p t ht => ?_⟩
  have := hg _ t ht
  rwa [g.apply_symm_apply] at this

/-- The circles of a diagram have empty interior. -/
theorem interior_circleSet_eq_empty (D : BasedDiagram) :
    interior (circleSet D.upper) = ∅ ∧ IsClosed (circleSet D.upper) ∧
      interior (circleSet D.lower) = ∅ ∧ IsClosed (circleSet D.lower) := by
  refine ⟨interior_eq_empty_iff_dense_compl.2 (dense_compl_iUnion_range D.isCurveFamily_upper),
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed,
    interior_eq_empty_iff_dense_compl.2 (dense_compl_iUnion_range D.isCurveFamily_lower),
    isClosed_iUnion_of_finite fun k =>
      (isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed⟩

/-- **Marks of a diagram** off a set with empty interior. -/
theorem exists_diagramMarks (D : BasedDiagram) {X : Set D.Surface} (hXi : interior X = ∅) :
    ∃ Q : Set D.Surface, Q.Finite ∧ Disjoint Q X ∧
      Q ⊆ offCurves (range ∘ D.lower) (range ∘ D.upper) ∧
      MeetsEveryRegion (range ∘ D.lower) (range ∘ D.upper) Q := by
  set Ω := (⋃ k, range (D.lower k) ∪ range (D.upper k))ᶜ with hΩ
  have hoff : offCurves (range ∘ D.lower) (range ∘ D.upper) = Ω := by
    rw [hΩ, iUnion_union_distrib]; rfl
  have hΩo : IsOpen Ω := (isClosed_iUnion_of_finite fun k =>
    (isCompact_range (D.lower_isSmoothEmbedding k).isEmbedding.continuous).isClosed.union
      (isCompact_range (D.upper_isSmoothEmbedding k).isEmbedding.continuous).isClosed).isOpen_compl
  obtain ⟨M₀, hM₀, -, hoff₀, hmeet⟩ := Diag.exists_finite_meetsEveryRegion
    D.isCurveFamily_lower D.isCurveFamily_upper D.crosses finite_empty (empty_disjoint _)
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  have hpick : ∀ z : M₀, ∃ z', z' ∈ connectedComponentIn Ω z.1 ∧ z' ∉ X := fun z => by
    by_contra! h
    have := hXi ▸ interior_maximal h hΩo.connectedComponentIn
      (mem_connectedComponentIn fun hz => disjoint_left.1 hoff₀ z.2 hz)
    exact this
  choose f hf hfX using hpick
  have := hM₀.to_subtype
  refine ⟨range f, finite_range f, disjoint_left.2 (by rintro _ ⟨z, rfl⟩; exact hfX z),
    hoff ▸ by rintro _ ⟨z, rfl⟩; exact connectedComponentIn_subset _ _ (hf z), fun x hx => ?_⟩
  obtain ⟨z, hz, hzc⟩ := hmeet x hx
  exact ⟨f ⟨z, hz⟩, ⟨_, rfl⟩, connectedComponentIn_eq hzc ▸ hf ⟨z, hz⟩⟩

/-- The open set of data may be cut down. -/
theorem exists_multiData_shrink {n : ℕ} {D : FarFloer.Based.MultiDiagram n}
    (Δ : MultiAnalyticData D) {V : Set (SymmetricProductSpace D.Surface D.d)} (hVo : IsOpen V)
    (hVd : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ¬ Injective p} ⊆ V)
    (hVM : SymmetricProductSpace.mk '' {p : Fin D.d → D.Surface | ∃ k, p k ∈ Δ.marked} ⊆ V)
    (hsub : V ⊆ Δ.nearDiagonal) :
    ∃ Δ' : MultiAnalyticData D,
      Δ'.marked = Δ.marked ∧ Δ'.metric = Δ.metric ∧ Δ'.nearDiagonal = V := by
  obtain ⟨J, hJ⟩ := Δ.exists_isNearlySymmetric
  exact ⟨{ marked := Δ.marked
           nearDiagonal := V
           metric := Δ.metric
           exists_isNearlySymmetric := ⟨_, fun i j => ⟨⟨(hJ i j).1.1, (hJ i j).1.2.1, hVo, hVd, hVM,
             (hJ i j).1.2.2.2.2.2.1.mono_left hsub, (hJ i j).1.2.2.2.2.2.2⟩,
             ComplexStructurePath.isNearlySymmetricPathFor_smul_I hVd Δ.metric⟩⟩
           meetsEveryRegion := Δ.meetsEveryRegion
           w_mem := Δ.w_mem
           disjoint_closure := fun i => (Δ.disjoint_closure i).mono_left (closure_mono hsub) },
    rfl, rfl, rfl⟩

/-- A union of two closed sets with empty interior has empty interior. -/
theorem interior_union_eq_empty {S : Type*} [TopologicalSpace S] {s t : Set S} (hs : IsClosed s)
    (hs' : interior s = ∅) (ht' : interior t = ∅) : interior (s ∪ t) = ∅ := by
  rw [interior_union_isClosed_of_interior_empty hs ht', hs']

/-- **The curves of a node**: a closed set with empty interior off the basepoint with the circles
of a family of the glued surface, of the node and of the lower families. -/
theorem exists_nodeCurves {Qw : Set (GluedSurface L H)} {a : Fin H.genus → Circle → GluedSurface L H}
    (h : IsRightNode L H Qw a) {b : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    (hd : IsDiagramFamily (gluedBased L H) b)
    (hx : CurveFamily.Crosses (gluedBased L H).lower b) :
    ∃ C : Set (GluedSurface L H), IsClosed C ∧ interior C = ∅ ∧ gluedBasepoint L H ∉ C ∧
      circleSet (lowerCircle L H) ⊆ C ∧ circleSet b ⊆ C ∧
      (∀ i, circleSet (cappedBased L H i).lower ⊆ C) ∧ circleSet a ⊆ C := by
  obtain ⟨hbi, hbc, hli, hlc⟩ := interior_circleSet_eq_empty
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx)
  let Wa := fun i : Fin 2 => interior_circleSet_eq_empty (withCircles
    (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1 (capped_of_node h i).2.1)
  have hlow : circleSet (gluedBased L H).lower = circleSet (lowerCircle L H) :=
    circleSet_comp (lowerCircle L H) (lowerIndex L H)
  refine ⟨circleSet (gluedBased L H).lower ∪ (circleSet b ∪ (circleSet (cappedBased L H 0).lower ∪
      (circleSet (cappedBased L H 1).lower ∪ circleSet a))),
    hlc.union (hbc.union ((Wa 0).2.2.2.union ((Wa 1).2.2.2.union (Wa 0).2.1))),
    interior_union_eq_empty hlc hli (interior_union_eq_empty hbc hbi (interior_union_eq_empty
      (Wa 0).2.2.2 (Wa 0).2.2.1 (interior_union_eq_empty (Wa 1).2.2.2 (Wa 1).2.2.1 (Wa 0).1))),
    ?_, hlow ▸ subset_union_left, fun z hz => .inr (.inl hz),
    Fin.forall_fin_two.2 ⟨fun z hz => .inr (.inr (.inl hz)),
      fun z hz => .inr (.inr (.inr (.inl hz)))⟩, fun z hz => .inr (.inr (.inr (.inr hz)))⟩
  have hb : gluedBasepoint L H ∉ circleSet (gluedBased L H).lower ∪ circleSet b :=
    (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).w_notMem (0 : Fin 1)
  have ha : ∀ i : Fin 2, gluedBasepoint L H ∉ circleSet (cappedBased L H i).lower ∪ circleSet a :=
    fun i => (withCircles (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1
      (capped_of_node h i).2.1).w_notMem (0 : Fin 1)
  rintro (h | h | h | h | h)
  exacts [hb (.inl h), hb (.inr h), ha 0 (.inl h), ha 1 (.inl h), ha 0 (.inr h)]

section Data

variable {Qw : Set (GluedSurface L H)} {a a' : Fin H.genus → Circle → GluedSurface L H}
  (h : IsRightNode L H Qw a) (h' : IsRightNode L H Qw a')
  (hxx : CurveFamily.Crosses (S := (gluedBased L H).Surface) a a')
  (h3 : ∀ i, circleSet (cappedBased L H i).lower ∩ circleSet a ∩ circleSet a' = ∅)

/-- **Data of the two capped triples** with given marks and metric, with one open set in a given
one. -/
theorem exists_tripleData {M : Set (GluedSurface L H)} (hM : M.Finite)
    (hw : gluedBasepoint L H ∈ M)
    (hoff : ∀ i, Disjoint M (⋃ j, ⋃ c, range ((withTriple
      (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1 (capped_of_node h' i).1
      (capped_of_node h i).2.1 hxx (capped_of_node h' i).2.1 (h3 i)).curve j c)))
    (hmeet : ∀ i, ∀ p ∉ ⋃ j, ⋃ c, range ((withTriple
        (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1 (capped_of_node h' i).1
        (capped_of_node h i).2.1 hxx (capped_of_node h' i).2.1 (h3 i)).curve j c),
      ∃ z ∈ M, z ∈ connectedComponentIn (⋃ j, ⋃ c, range ((withTriple
        (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1 (capped_of_node h' i).1
        (capped_of_node h i).2.1 hxx (capped_of_node h' i).2.1 (h3 i)).curve j c))ᶜ p)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : (cappedBased L H 0).Surface => TangentSpace 𝓘(ℝ, ℂ) p)
    (hg : ∀ (p : (cappedBased L H 0).Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {O : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus)} (hO : IsOpen O)
    (hOd : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ O)
    (hOM : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ O) :
    ∃ Δ : (i : Fin 2) → MultiAnalyticData (withTriple (isDiagramFamily_lower (cappedBased L H i))
        (capped_of_node h i).1 (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx
        (capped_of_node h' i).2.1 (h3 i)),
      ∀ i, (Δ i).marked = M ∧ (Δ i).nearDiagonal = (Δ 0).nearDiagonal ∧
        (Δ i).metric = (Δ 0).metric ∧ (Δ i).metric = g ∧ (Δ i).nearDiagonal ⊆ O := by
  choose Δ hΔm hΔg hΔO using fun i => exists_multiData_marked
    (withTriple (isDiagramFamily_lower (cappedBased L H i)) (capped_of_node h i).1
      (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx (capped_of_node h' i).2.1 (h3 i))
    hM (by rintro _ ⟨_, rfl⟩; exact hw) (hoff i) (hmeet i) g hg hO hOd hOM
  let V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus) := ⋂ i, (Δ i).nearDiagonal
  have hVo : IsOpen V := isOpen_iInter_of_finite fun j => by
    obtain ⟨J, hJ⟩ := (Δ j).exists_isNearlySymmetric
    exact (hJ 0 1).1.2.2.1
  have hVd : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V :=
    subset_iInter fun j => by
      obtain ⟨J, hJ⟩ := (Δ j).exists_isNearlySymmetric
      exact (hJ 0 1).1.2.2.2.1
  have hVM : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ V :=
    subset_iInter fun j => by
      obtain ⟨J, hJ⟩ := (Δ j).exists_isNearlySymmetric
      exact hΔm j ▸ (hJ 0 1).1.2.2.2.2.1
  choose Δ' hm' hg' hV' using fun i => exists_multiData_shrink (Δ i) hVo hVd
    (hΔm i ▸ hVM) (iInter_subset _ i)
  exact ⟨Δ', fun i => ⟨(hm' i).trans (hΔm i), (hV' i).trans (hV' 0).symm,
    ((hg' i).trans (hΔg i)).trans ((hg' 0).trans (hΔg 0)).symm, (hg' i).trans (hΔg i),
    (hV' i).trans_subset ((iInter_subset _ i).trans (hΔO i))⟩⟩

/-- Marks off the circles of two nodes are off the circles of their capped triples. -/
theorem disjoint_tripleCurves {M : Set (GluedSurface L H)}
    (hl : ∀ i, Disjoint M (circleSet (cappedBased L H i).lower))
    (ha : Disjoint M (circleSet a)) (ha' : Disjoint M (circleSet a')) (i : Fin 2) :
    Disjoint M (⋃ j, ⋃ c, range ((withTriple (isDiagramFamily_lower (cappedBased L H i))
      (capped_of_node h i).1 (capped_of_node h' i).1 (capped_of_node h i).2.1 hxx
      (capped_of_node h' i).2.1 (h3 i)).curve j c)) :=
  disjoint_left.2 fun z hz hzc => by
    obtain ⟨j, c, hc⟩ := mem_iUnion₂.1 hzc
    fin_cases j
    · exact disjoint_left.1 (hl i) hz (mem_iUnion.2 ⟨c, hc⟩)
    · exact disjoint_left.1 ha hz (mem_iUnion.2 ⟨c, hc⟩)
    · exact disjoint_left.1 ha' hz (mem_iUnion.2 ⟨c, hc⟩)

end Data

/-- Data of a diagram with a scaled product as a path, for two blocks of any sizes. -/
theorem exists_data_isPath_blockPath {D : BasedDiagram} {dL dR : ℕ} (e : D.d = dL + dR)
    (A : AnalyticData (D.recount e)) {U W C K : Set D.Surface} (hU : IsOpen U) (hW : IsOpen W)
    (hd : Disjoint U W) (hC : IsCompact C) (hCU : C ⊆ U) (hK : IsCompact K) (hKW : K ⊆ W)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : D.Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {V : Set (SymmetricProductSpace D.Surface dR)} (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk '' {p : Fin dR → D.Surface | ¬ Injective p} ⊆ V)
    (hVm : ∀ y : SymmetricProductSpace D.Surface dR, (∃ p ∈ points y, p ∈ A.marked) → y ∈ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace D.Surface dR)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace D.Surface dR,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
    {χ : SymmetricProductSpace D.Surface dL → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχC : ∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0)
    {V₁ : Set (SymmetricProductSpace D.Surface dL)} (hV₁o : IsOpen V₁)
    (hV₁ : SymmetricProductSpace.mk '' {p : Fin dL → D.Surface | ¬ Injective p} ⊆ V₁)
    (hV₁m : ∀ x, (∃ p ∈ points x, p ∈ A.marked) → x ∈ V₁) (hχ0 : ∀ x ∈ V₁, χ x = 0) :
    ∃ E : AnalyticData (D.recount e),
      E.marked = A.marked ∧ E.IsPath (blockPath hU hW hd χ J) := by
  obtain ⟨hBf, hBoff, hAo, hAd, hAB, hAT, -⟩ := A.isData
  let A' : AnalyticData (D.recount e) :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := g
      isData := ⟨hBf, hBoff, hAo, hAd, hAB, hAT, hg⟩
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := A.disjoint_closure
      w_mem := A.w_mem }
  obtain ⟨E, hm, hmet, hO, -⟩ := exists_data_subset A'
    (isOpen_blockNearDiagonal hU hW hd hC hCU hK hKW hV₁o hVo)
    (diagonal_subset_blockNearDiagonal hU hW hd hCU hKW hV hV₁)
    (divisor_subset_blockNearDiagonal hU hW hd hCU hKW hV₁m fun y _ hy => hVm y hy)
  refine ⟨E, hm, E.toNearlySymmetricData.isPath_of_subset hO ?_⟩
  rw [hmet]
  exact isNearlySymmetricPathFor_blockPath hU hW hd hC hCU hK hKW hg hV hJ hJK hχ hχI hχC hV₁ hχ0

/-- Data with the scaled product as a path that is a split path. -/
theorem exists_splitData {D : BasedDiagram} {dL dR : ℕ} (e : D.d = dL + dR)
    (A : AnalyticData (D.recount e)) {U W C K : Set D.Surface} (hU : IsOpen U) (hW : IsOpen W)
    (hd : Disjoint U W) (hC : IsCompact C) (hCU : C ⊆ U) (hK : IsCompact K) (hKW : K ⊆ W)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : D.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : D.Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {V : Set (SymmetricProductSpace D.Surface dR)} (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk '' {p : Fin dR → D.Surface | ¬ Injective p} ⊆ V)
    (hVm : ∀ y : SymmetricProductSpace D.Surface dR, (∃ p ∈ points y, p ∈ A.marked) → y ∈ V)
    {J : EndomorphismPath 𝓘(ℝ, Fin dR → ℂ) (SymmetricProductSpace D.Surface dR)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y : SymmetricProductSpace D.Surface dR,
      (∃ p ∈ points y, p ∉ K) → ∀ v : Fin dR → ℂ, J s y v = Complex.I • v)
    {χ : SymmetricProductSpace D.Surface dL → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin dL → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    (hχC : ∀ x, (∃ p ∈ points x, p ∉ C) → χ x = 0)
    {N : Set (SymmetricProductSpace D.Surface dL)} (hN : ∀ x ∉ N, χ x = 1)
    {V₁ : Set (SymmetricProductSpace D.Surface dL)} (hV₁o : IsOpen V₁)
    (hV₁ : SymmetricProductSpace.mk '' {p : Fin dL → D.Surface | ¬ Injective p} ⊆ V₁)
    (hV₁m : ∀ x, (∃ p ∈ points x, p ∈ A.marked) → x ∈ V₁) (hχ0 : ∀ x ∈ V₁, χ x = 0) :
    ∃ (E : AnalyticData (D.recount e))
      (P : EndomorphismPath 𝓘(ℝ, Fin (dL + dR) → ℂ) (SymmetricProductSpace D.Surface (dL + dR))),
      P = blockPath hU hW hd χ J ∧ E.marked = A.marked ∧ E.IsPath P ∧
        IsScaledSplit C K J N P := by
  obtain ⟨E, hm, hP⟩ := exists_data_isPath_blockPath e A hU hW hd hC hCU hK hKW hg hVo hV hVm hJ
    hJK hχ hχI hχC hV₁o hV₁ hV₁m hχ0
  exact ⟨E, _, rfl, hm, hP, isScaledSplit_blockPath hU hW hd hCU hKW hJK hχ hχI hχC hN⟩

/-- **Data of a scaled product.**  For marks of some data of a family and a right path of data
with these marks there are data of the family with the scaled product as a path. -/
theorem exists_blockData {b : Fin (gluedBased L H).d → Circle → GluedSurface L H}
    {hd : IsDiagramFamily (gluedBased L H) b}
    {hx : CurveFamily.Crosses (gluedBased L H).lower b} {M : Set (GluedSurface L H)}
    (A : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx))
    (hA : A.marked = M) {V : Set (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hVo : IsOpen V)
    (hV : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V)
    (hVM : SymmetricProductSpace.mk ''
      {p : Fin H.genus → (gluedBased L H).Surface | ∃ k, p k ∈ M} ⊆ V)
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : (gluedBased L H).Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : ∀ (p : (gluedBased L H).Surface) (v w : ℂ),
      g.inner p (Complex.I * v) (Complex.I * w) = g.inner p v w)
    {J : EndomorphismPath 𝓘(ℝ, Fin H.genus → ℂ)
      (SymmetricProductSpace (gluedBased L H).Surface H.genus)}
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J)
    (hJK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z, (∃ p ∈ points z, p ∉ rightCore L H) →
      ∀ v : Fin H.genus → ℂ, J s z v = Complex.I • v)
    {χ : SymmetricProductSpace (gluedBased L H).Surface L.genus → ℝ}
    (hχ : ContMDiff 𝓘(ℝ, Fin L.genus → ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ x, χ x ∈ Icc (0 : ℝ) 1)
    {V₁ : Set (SymmetricProductSpace (gluedBased L H).Surface L.genus)} (hV₁o : IsOpen V₁)
    (hV₁ : SymmetricProductSpace.mk ''
      {p : Fin L.genus → (gluedBased L H).Surface | ¬ Injective p} ⊆ V₁)
    (hV₁C : ∀ x, (∃ p ∈ points x, p ∉ leftCore L H) → x ∈ V₁)
    (hV₁M : ∀ x, (∃ p ∈ points x, p ∈ M) → x ∈ V₁) (hχ0 : ∀ x ∈ V₁, χ x = 0) :
    ∃ E : AnalyticData (withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx),
      E.marked = M ∧ E.IsPath (blockPath (S := GluedSurface L H) (isOpen_leftPart L H)
        (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) χ J) := by
  have hsp := isSplitPiece_cappedBased L H 0
  obtain ⟨hCU, hKW⟩ := cores_subset_parts (L := L) (H := H)
  let A' : AnalyticData ((withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx).recount
      (n := L.genus + H.genus) rfl) :=
    { marked := A.marked
      nearDiagonal := A.nearDiagonal
      metric := A.metric
      isData := A.isData
      meetsEveryRegion := A.meetsEveryRegion
      disjoint_closure := A.disjoint_closure
      w_mem := A.w_mem }
  obtain ⟨E, hm, hP⟩ := exists_data_isPath_blockPath
    (D := withCircles (isDiagramFamily_lower (gluedBased L H)) hd hx) rfl A' (isOpen_leftPart L H)
    (isOpen_rightPart L H) (disjoint_leftPart_rightPart L H) hsp.isCompact_left hCU hsp.isCompact
    hKW hg hVo hV
    (fun y hy => by
      obtain ⟨r, rfl⟩ := SymmetricProductSpace.mk_surjective y
      obtain ⟨p, hp, hpM⟩ := hy
      obtain ⟨k, rfl⟩ := SymmetricProductSpace.mem_points_mk.1 hp
      exact hVM ⟨r, ⟨k, hA ▸ hpM⟩, rfl⟩)
    hJ hJK hχ hχI (fun x hx => hχ0 x (hV₁C x hx)) hV₁o hV₁ (fun x hx => hV₁M x (hA ▸ hx)) hχ0
  exact ⟨E, hm.trans hA, hP⟩

end FloerTheory.BorderedUniqueness
