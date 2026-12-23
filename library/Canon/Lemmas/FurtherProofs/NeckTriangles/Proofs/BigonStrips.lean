/-
The low discs of long necks as maps of the strip.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.InnerSum
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.BigonBounds
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ConfinedStrips

/-!
# Low discs on the strip

Off the small squares at which a low disc of a long neck is not split, its outer part solves the
equation of the path of the pair, between the generators below the corners.  Its Dirichlet integral
there is at most a constant times the area.

## Main definitions

* `FurtherProofs.NeckTriangles.NeckBigon.outer`: the outer part.

## Main results

* `FurtherProofs.NeckTriangles.NeckBigon.IsBounded.isNeckStrip`: the disc on the strip.
* `FurtherProofs.NeckTriangles.TripleSetup.exists_lintegral_bigon_le`: the Dirichlet integral.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- The paths of the triple consist of complex structures that can be scaled. -/
theorem NeckPoint.path_sq_eq_neg_one_and_isUnit (S : NeckPoint Δ J K V) {i j : Fin 3} (hij : i < j)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (x : SymmetricProductSpace D.Surface D.d) :
    Scaling.modelMap (J i j s x) * Scaling.modelMap (J i j s x) = -1 ∧
      IsUnit (Scaling.modelMap (J i j s x) + Scaling.mulI (Fin D.d → ℂ)) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  have hJ := (S.regular_path i j hij).path
  exact ⟨ContinuousLinearMap.ext fun v => hJ.1.1 s hs x v,
    (Stab.isUnit_scaling hdiag hg hJ hs (t := 1) ⟨zero_le_one, le_rfl⟩ x).1⟩

section Tori

variable {c : BoundaryCoordinates D.Surface 1} {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {B t : ℝ} {β : ℂ → ℝ}

/-- The tuples of the tori of the model are split, with outer parts on the tori of the triple. -/
theorem TripleSetup.outerPart_mem_torus (S : TripleSetup Δ J K V T)
    (hC : IsNeckCoordinate S.coord B t c β) {i : Fin 3}
    {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)} (hy : y ∈ torus (S := ModelSurface c)
      (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve i)) :
    y ∈ splitTuples c S.coord t D.d ∧ outerPart c S.coord t y ∈ torus (range ∘ D.curve i) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  refine hC.outerPart_mem_torus (γ := D.curve i) (δ := T.circle i)
    (fun m s => disjoint_right.1 S.disjoint (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, s, rfl⟩⟩)))
    (fun s => ?_) hy
  rw [newMap_source c hc]
  exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem i s)

/-- The outer part of a tuple over one of the triple. -/
theorem TripleSetup.outerPart_eq (S : TripleSetup Δ J K V T)
    (hC : IsNeckCoordinate S.coord B t c β) {i : Fin 3} {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i)) {y : SymmetricProductSpace (ModelSurface c) (D.d + 1)}
    (hy : y ∈ splitTuples c S.coord t D.d) {p : ModelSurface c}
    (hxy : y = gluePoint (oldMap c) (x, p)) : outerPart c S.coord t y = x := by
  set Φ := splitChart (d := D.d) (outerPiece c S.coord (t ^ 3))
    (isOpen_innerSide c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide c S.coord _) with hΦ
  have hsrc : ∀ a ∈ points x, a ∈ (outerPiece c S.coord (t ^ 3)).source := fun a ha => by
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨s, hs⟩ := hq m
    exact (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube (by linarith [hC.radii.2.2.2.2])).2
      fun h => disjoint_right.1 S.disjoint (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, s, hs⟩⟩)) h.1
  subst hxy
  obtain ⟨h1, h2, -⟩ := innerPoint_spec hy
  have hp : p ∈ innerSide c S.coord (t ^ 3) := by
    rw [points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at h1
    rcases h1 with h1 | ⟨a, ha, h1⟩
    · exact mem_of_eq_of_mem h1.symm h2
    · exact absurd h2 (disjoint_left.1 (disjoint_outerPiece_innerSide c S.coord _)
        (h1 ▸ (outerPiece c S.coord (t ^ 3)).map_source (hsrc a ha)))
  have hv : gluePoint (oldMap c) (x, p) = Φ (x, p) := rfl
  rw [outerPart, ← hΦ, hv, Φ.left_inv ((mem_splitChart_source _ _ _).2 ⟨hsrc, hp⟩)]

end Tori

namespace NeckBigon

variable {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {i j : Fin 3} {x y : D.Generator i j}
  {X : NeckBigon S B C O ρ t x y}

/-- The part of the disc outside the neck. -/
def outer (X : NeckBigon S B C O ρ t x y) (z : ℝ × ℝ) : SymmetricProductSpace D.Surface D.d :=
  outerPart X.c S.coord t (stripForm X.u z)

/-- At the times at which the disc is split the cut-off of the torus is one. -/
theorem IsSplitAt.torusFunction_eq_one {z : ℝ × ℝ} (h : X.IsSplitAt z) :
    torusFunction X.c X.χ (innerPoint X.c S.coord t (stripForm X.u z)) = 1 := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨hs, he⟩ := X.isNeckTriple.toIsNeckCoordinate.innerPoint_eq h.split (by norm_num) h.near
  rw [he, torusFunction, if_pos ((newMap X.c).map_source hs), (newMap X.c).left_inv hs]
  refine X.isNeckTriple.cutoff_eq_one _ (crossNbhd_mono (by norm_num) h.near) fun hm => ?_
  exact h.notMem _ hm (he ▸ (innerPoint_spec h.split).1)

/-- **The equation of the outer part.** -/
theorem isStripSolution_outer {U : Set (ℝ × ℝ)} (hUo : IsOpen U)
    (hU : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, X.IsSplitAt z) :
    IsStripSolution (torus (range ∘ D.curve j)) (torus (range ∘ D.curve i)) (fun z => J i j z.1) U
      X.outer := by
  have hI : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
  have hC := X.isNeckTriple.toIsNeckCoordinate
  exact isStripSolution_outerPart (X.isStripSolution.mono hUo (subset_univ U))
    (fun z hz => (X.isNeckTriple.structure_path i j X.lt z.1 (hI z hz).2.1).toIsNeckStructure)
    (fun z hz => S.path_sq_eq_neg_one_and_isUnit X.lt (hI z hz).2.1)
    (fun z hz => (hU z hz).split) (fun z hz => (hU z (hI z hz)).torusFunction_eq_one)
    (fun y hy _ => (S.outerPart_mem_torus hC hy).2) fun y hy _ => (S.outerPart_mem_torus hC hy).2

/-- The ends of the outer part are the generators. -/
theorem tendsto_outer : Tendsto X.outer GLUB.stripBot (𝓝 x.1) ∧
    Tendsto X.outer GLUB.stripTop (𝓝 y.1) := by
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have key : ∀ {l : Filter (ℝ × ℝ)} {x : D.Generator i j} {x' : X.model.Generator i j}
      {e : AngleTorus}, x'.1 = gluePoint (oldMap X.c) (x.1, newMap X.c e) →
      Tendsto (stripForm X.u) l (𝓝 x'.1) → Tendsto X.outer l (𝓝 x.1) := fun {l x x' e} h ht => by
    have hs := (S.outerPart_mem_torus hC x'.2.1).1
    have hcont := (continuousOn_outerPart (d := D.d) (c := X.c) (c₀ := S.coord)
      (t := t)).continuousAt ((splitChart _ _ _).open_target.mem_nhds hs)
    have := hcont.tendsto.comp ht
    rwa [S.outerPart_eq hC x.2.1 hs h] at this
  exact ⟨key X.x'_eq (GLUB.tendsto_stripForm_atBot X.mem.2.1),
    key X.y'_eq (GLUB.tendsto_stripForm_atTop X.mem.2.1)⟩

/-- **The disc on the strip.** -/
theorem IsBounded.isNeckStrip {k M : ℕ} {δ : ℝ} (h : X.IsBounded k M δ) (hT : T.IsThin)
    {ι : Type*} [Finite ι] {Z : ι → ℝ × ℝ}
    (hZ : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a, δ < dist z (Z a)) → X.IsSplitAt z) :
    IsNeckStrip (D := D.pair i j X.lt.ne) (J i j) S.coord B x.1 y.1 k Z δ t X.c X.β
      (stripForm X.u) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hN := X.isNeckTriple
  have hC := hN.toIsNeckCoordinate
  obtain ⟨L, hL, hdir, -⟩ := h.exists_lift
  refine ⟨hC, StripDisc.continuousOn_stripForm _, ⟨C, X.χ, X.data.metric, fun w => J i j w.re,
    fun w => X.path i j w.re, fun w hw => ?_⟩, fun r s => ?_, fun z hz hfar => ?_, ?_,
    tendsto_outer.1, tendsto_outer.2, fun q hq hlo hhi => ?_,
    ⟨stripForm L, StripDisc.continuousOn_stripForm L, fun z hz => ?_, hdir⟩⟩
  · obtain ⟨h1, h2⟩ := hN.solvesAt_stripForm X.lt X.mem hw
    exact ⟨h1.toIsNeckStructure, h2⟩
  · exact ⟨(X.isEdgeTuple (Or.inl rfl) s).isOuterNeckTuple hC hT.iUnion_subset,
      (X.isEdgeTuple (Or.inr rfl) s).isOuterNeckTuple hC hT.iUnion_subset⟩
  · exact ⟨(hZ z hz hfar).split, (hZ z hz hfar).near⟩
  · exact isStripSolution_outer (isOpen_farFrom Z δ) fun z hz => hZ z hz.2 hz.1
  · obtain ⟨g, φ, f, μ, m, hg, hf, -, -, hold, hk⟩ := h.exists_class
    have hqo : q ∈ (oldMap X.c).source := hC.shrunk.mem_oldMap_source fun h => by
      linarith [h.2, hC.radii.2.2.1, hC.four_mul_le, hC.four_mul_le_pow (m := 4) (by norm_num),
        pow_pos hC.pos 20]
    obtain ⟨hfin, hle⟩ := hN.ncard_disc_band_le X.lt X.mem hg
      (Or.inr ((oldMap_mem_neckBand_iff hqo).2 ⟨hq, hlo, hhi⟩))
    have hdis := S.disjoint.mono_right (subset_union_left (t := range D.w))
    rw [hold q hqo (mem_offCurves_of_notMem_circleUnion (disjoint_left.1 hdis hq)),
      domain_eq_of_mem_coord_source S.target hdis hf hq, ← hC.point_eq, hk] at hle
    exact ⟨hfin, by exact_mod_cast hle⟩
  · rw [stripForm_eq_apply L hz, hL, stripForm_eq_apply X.u hz]

end NeckBigon

/-- **The Dirichlet integral of the outer parts** is at most a constant times the area, with one
constant for all long necks. -/
theorem TripleSetup.exists_lintegral_bigon_le (S : TripleSetup Δ J K V T) {i j : Fin 3}
    (hij : i < j) {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ A : ℝ, ∀ {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ}
      {x y : D.Generator i j} (X : NeckBigon S B C O ρ t x y) {U : Set (ℝ × ℝ)}, IsOpen U →
      (∀ z ∈ U ∩ Pinch.openStrip, X.IsSplitAt z) →
      ∫⁻ z in Pinch.openStrip ∩ U, ENNReal.ofReal (‖fderiv ℝ (e ∘ X.outer) z‖ ^ 2) ≤
        ENNReal.ofReal A * ∫⁻ z in Complex.equivRealProdCLM ⁻¹' Pinch.openStrip, ENNReal.ofReal
          (areaDensity X.data.metric (stripForm X.u ∘ Complex.equivRealProdCLM) z) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C', hC'0, hC'⟩ := exists_isTamedField_of_path Δ.metric G hV hdiag hg
    (S.regular_path i j hij).path
  obtain ⟨A, hA0, hA⟩ := exists_lintegral_outerPart_le G he (g := Δ.metric) (V := Δ.nearDiagonal)
    hC'0.le
  refine ⟨A, fun {B C O ρ t x y} X {U} hU hs => ?_⟩
  have hC := X.isNeckTriple.toIsNeckCoordinate
  have hI : ∀ z ∈ U ∩ Pinch.openStrip, z.1 ∈ Icc (0 : ℝ) 1 := fun z hz =>
    Ioo_subset_Icc_self hz.2.1
  refine hA (c₀ := S.coord) (c := X.c) (t := t) (β := X.β) (K := C) (χ := X.χ)
    (J := fun z => J i j z.1) (J' := fun z => X.path i j z.1) (fun x hx a b => ?_)
    (X.isStripSolution.mono hU (subset_univ U))
    (fun z hz => (X.isNeckTriple.structure_path i j X.lt z.1 (hI z hz)).toIsNeckStructure)
    (fun z hz => S.path_sq_eq_neg_one_and_isUnit X.lt (hI z hz)) (fun z hz => hC' _ (hI z hz))
    (fun z hz => (hs z hz).split) (fun z hz => (hs z hz).torusFunction_eq_one) ?_
  · refine X.isNeckTriple.metric_eq x ?_ a b
    rintro ⟨w, hw, rfl⟩
    have h := (hC.shrunk.mem_source _).1 ((X.c.coord 0).map_target
      (X.target ▸ ball_subset_ball (by norm_num) hw))
    exact (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube
      (by linarith [hC.radii.2.2.2.2])).1 hx ⟨h.1, h.2.le.trans hC.four_mul_le_cube⟩
  · obtain ⟨-, ⟨E, hE, -, hnd⟩, -⟩ := exists_strip_facts (D := X.model.pair i j X.lt.ne)
      (X.data.pairData i j X.lt.ne) (X.isNeckTriple.path i j X.lt) X.mem
    exact (hE.subset fun z hz => by_contra fun h =>
      hz.2 (hnd z ⟨hI z hz.1, mem_univ _⟩ h)).countable

end FurtherProofs.NeckTriangles

end
