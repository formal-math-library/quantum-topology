/-
The parts outside and inside the neck of a low triangle.
-/
import Canon.Lemmas.FurtherProofs.NeckTriangles.InnerSum
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.TriangleBounds

/-!
# The parts of a low triangle

Off the small squares at which a low triangle of a long neck is not split, its outer part solves the
equation of the family of the triple, with edges on the tori of the triple, and its sum in the torus
is holomorphic with edges on the circles of the torus.  The Dirichlet integral of the outer part is
at most a constant times the area.

## Main definitions

* `FurtherProofs.NeckTriangles.NeckTriangle.outer`: the outer part.

## Main results

* `FurtherProofs.NeckTriangles.NeckTriangle.isStripSolution_outer`,
  `FurtherProofs.NeckTriangles.NeckTriangle.isStripSolution_sum`: the equations.
* `FurtherProofs.NeckTriangles.TripleSetup.exists_offSquares`: the parts as triangles off squares.
-/

open MeasureTheory Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff ENNReal NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}

/-- The family of the triple consists of complex structures that can be scaled. -/
theorem NeckPoint.sq_eq_neg_one_and_isUnit (S : NeckPoint Δ J K V) {z : ℂ}
    (hz : z ∈ puncturedTriangle) (x : SymmetricProductSpace D.Surface D.d) :
    Scaling.modelMap (K z x) * Scaling.modelMap (K z x) = -1 ∧
      IsUnit (Scaling.modelMap (K z x) + Scaling.mulI (Fin D.d → ℂ)) := by
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨-, τ, -, hfam⟩ := S.regular_family
  have hK := (hfam.2.1 z hz).1.2
  exact ⟨ContinuousLinearMap.ext fun v => hK.1.1 0 ⟨le_rfl, zero_le_one⟩ x v,
    (Stab.isUnit_scaling hdiag hg hK (s := 0) ⟨le_rfl, zero_le_one⟩ (t := 1)
      ⟨zero_le_one, le_rfl⟩ x).1⟩

namespace NeckTriangle

variable {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {x : D.Generator 0 1}
  {y : D.Generator 1 2} {v : D.Generator 0 2} (X : NeckTriangle S B C O ρ t x y v)

/-- The part of the triangle outside the neck. -/
def outer (z : ℂ) : SymmetricProductSpace D.Surface D.d :=
  outerPart X.c S.coord t (diskExtension X.u z)

variable {X}

/-- At the times at which the triangle is split the cut-off of the torus is one. -/
theorem IsSplitAt.torusFunction_eq_one {z : ℂ} (h : X.IsSplitAt z) :
    torusFunction X.c X.χ (innerPoint X.c S.coord t (diskExtension X.u z)) = 1 := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  obtain ⟨hs, he⟩ := X.isNeckTriple.toIsNeckCoordinate.innerPoint_eq h.split (by norm_num) h.near
  rw [he, torusFunction, if_pos ((newMap X.c).map_source hs), (newMap X.c).left_inv hs]
  refine X.isNeckTriple.cutoff_eq_one _ (crossNbhd_mono (by norm_num) h.near) fun hm => ?_
  exact h.notMem _ hm (he ▸ (innerPoint_spec h.split).1)

variable {q : ℂ} (hq : ‖q‖ = 1) {i j : Fin 3} {U : Set (ℝ × ℝ)}
  (hU : ∀ z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ univ, X.IsSplitAt (discChart q (z.1 + z.2 * Complex.I)))

/-- The structures on the model along a chart. -/
theorem isNeckStructure_chart {z : ℝ × ℝ} (hq : ‖q‖ = 1) (hz : z.1 ∈ Ioo (0 : ℝ) 1) :
    IsNeckStructure S.coord C X.χ t X.c X.β X.data.metric
      (K (discChart q (z.1 + z.2 * Complex.I)))
      (X.family (discChart q (z.1 + z.2 * Complex.I))) :=
  (X.isNeckTriple.structure_ball (mem_ball_zero_iff.2
    (norm_discChart_lt hq (by rwa [re_coord])))).toIsNeckStructure

/-- The tuples of the tori of the model are split, with outer parts on the tori of the triple. -/
theorem outerPart_mem_torus {i : Fin 3} {y : SymmetricProductSpace (ModelSurface X.c) (D.d + 1)}
    (hy : y ∈ torus (S := ModelSurface X.c) (range ∘ X.model.curve i)) :
    y ∈ splitTuples X.c S.coord t D.d ∧
      outerPart X.c S.coord t y ∈ torus (range ∘ D.curve i) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  refine X.isNeckTriple.toIsNeckCoordinate.outerPart_mem_torus (γ := D.curve i) (δ := T.circle i)
    (fun m s => disjoint_right.1 S.disjoint (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, s, rfl⟩⟩)))
    (fun s => ?_) hy
  rw [newMap_source X.c X.target]
  exact notMem_small_disc torusCoordinates (T.isTorusSystem.notMem i s)

include hq hU in
/-- **The equation of the outer part.** -/
theorem isStripSolution_outer
    (hv : IsStripSolution (torus (range ∘ X.model.curve i)) (torus (range ∘ X.model.curve j))
      (fun p => X.family (discChart q (p.1 + p.2 * Complex.I))) U
      (cornerForm q (diskExtension X.u))) :
    IsStripSolution (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (fun p => K (discChart q (p.1 + p.2 * Complex.I))) U (cornerForm q X.outer) := by
  have hI : ∀ z ∈ U ∩ Ioo (0 : ℝ) 1 ×ˢ univ, z ∈ U ∩ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
    fun z hz => ⟨hz.1, Ioo_subset_Icc_self hz.2.1, hz.2.2⟩
  exact isStripSolution_outerPart hv (fun z hz => X.isNeckStructure_chart hq hz.2.1)
    (fun z hz => S.sq_eq_neg_one_and_isUnit (mem_puncturedTriangle_of_mem_ball (mem_ball_zero_iff.2
      (norm_discChart_lt hq (by rw [re_coord]; exact hz.2.1)))))
    (fun z hz => (hU z hz).split) (fun z hz => (hU z (hI z hz)).torusFunction_eq_one)
    (fun y hy _ => (outerPart_mem_torus hy).2) fun y hy _ => (outerPart_mem_torus hy).2

include hq hU in
/-- **The equation of the sum.** -/
theorem isStripSolution_sum
    (hv : IsStripSolution (torus (range ∘ X.model.curve i)) (torus (range ∘ X.model.curve j))
      (fun p => X.family (discChart q (p.1 + p.2 * Complex.I))) U
      (cornerForm q (diskExtension X.u))) :
    IsStripSolution (range (T.circle i)) (range (T.circle j))
      (fun _ x => (Complex.I • ContinuousLinearMap.id ℝ ℂ :
        TangentSpace 𝓘(ℝ, ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) x)) U (cornerForm q X.sum) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have hC := X.isNeckTriple.toIsNeckCoordinate
  exact isStripSolution_torusSum hC hv (fun z hz => X.isNeckStructure_chart hq hz.2.1)
    (fun z hz => (hU z hz).split) (by norm_num) (fun z hz => (hU z hz).near)
    (fun y hy => (S.isEdgeTuple hy).torusSum_mem hC) fun y hy => (S.isEdgeTuple hy).torusSum_mem hC

/-- The outer part of a tuple over one of the triple. -/
theorem outerPart_eq {i : Fin 3} {x : SymmetricProductSpace D.Surface D.d}
    (hx : x ∈ torus (range ∘ D.curve i)) {y : SymmetricProductSpace (ModelSurface X.c) (D.d + 1)}
    (hy : y ∈ torus (S := ModelSurface X.c) (range ∘ X.model.curve i)) {p : ModelSurface X.c}
    (hxy : y = gluePoint (oldMap X.c) (x, p)) : outerPart X.c S.coord t y = x := by
  have hC := X.isNeckTriple.toIsNeckCoordinate
  set Φ := splitChart (d := D.d) (outerPiece X.c S.coord (t ^ 3))
    (isOpen_innerSide X.c S.coord (t ^ 3)) (disjoint_outerPiece_innerSide X.c S.coord _) with hΦ
  have hsrc : ∀ a ∈ points x, a ∈ (outerPiece X.c S.coord (t ^ 3)).source := fun a ha => by
    obtain ⟨q, hq, rfl⟩ := hx
    obtain ⟨m, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨s, hs⟩ := hq m
    exact (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube (by linarith [hC.radii.2.2.2.2])).2
      fun h => disjoint_right.1 S.disjoint (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨m, s, hs⟩⟩)) h.1
  subst hxy
  obtain ⟨h1, h2, -⟩ := innerPoint_spec (outerPart_mem_torus hy).1
  have hp : p ∈ innerSide X.c S.coord (t ^ 3) := by
    rw [points_gluePoint, Multiset.mem_cons, Multiset.mem_map] at h1
    rcases h1 with h1 | ⟨a, ha, h1⟩
    · exact mem_of_eq_of_mem h1.symm h2
    · exact absurd h2 (disjoint_left.1 (disjoint_outerPiece_innerSide X.c S.coord _)
        (h1 ▸ (outerPiece X.c S.coord (t ^ 3)).map_source (hsrc a ha)))
  have hv : gluePoint (oldMap X.c) (x, p) = Φ (x, p) := rfl
  rw [outerPart, ← hΦ, hv, Φ.left_inv ((mem_splitChart_source _ _ _).2 ⟨hsrc, hp⟩)]

include hq in
/-- **The vertices.**  At an end of a chart the outer part tends to that of the value there. -/
theorem exists_halfLine_outer {W : Type*} [PseudoMetricSpace W]
    {e : SymmetricProductSpace D.Surface D.d → W} (he : Continuous e) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {w : SymmetricProductSpace (ModelSurface X.c) (D.d + 1)}
    (hw : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = q * (σ * Complex.I) → X.u z = w)
    (hws : w ∈ splitTuples X.c S.coord t D.d) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ halfLine σ R,
      dist (e (cornerForm q X.outer z)) (e (outerPart X.c S.coord t w)) < η := by
  obtain ⟨m, e', he'⟩ := X.data.exists_isStripTarget
  have hemb := (he' 0 1 (by decide)).isClosedEmbedding
  have hN : ∀ᶠ y in 𝓝 w, dist (e (outerPart X.c S.coord t y)) (e (outerPart X.c S.coord t w)) < η :=
    (he.continuousAt.comp (continuousOn_outerPart.continuousAt
      ((splitChart _ _ _).open_target.mem_nhds hws))).eventually (ball_mem_nhds _ hη)
  obtain ⟨ε, hε, hsub⟩ := ((nhds_basis_ball (x := e' w)).comap e').mem_iff.1
    ((hemb.isInducing.nhds_eq_comap w).ge hN)
  obtain ⟨R, hR⟩ := exists_halfLine_dist_lt_of_vertex hemb.continuous X.u hq hσ hw hε
  exact ⟨R, fun z hz => hsub (hR z hz)⟩

end NeckTriangle

/-- **The Dirichlet integral of the outer parts** is at most a constant times the area, with one
constant for all long necks. -/
theorem TripleSetup.exists_lintegral_outer_le (S : TripleSetup Δ J K V T) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) :
    ∃ A : ℝ, ∀ {B : ℝ} {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ}
      {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
      (X : NeckTriangle S B C O ρ t x y v) {q : ℂ}, ‖q‖ = 1 → ∀ {U : Set (ℝ × ℝ)}, IsOpen U →
      (∀ z ∈ U ∩ Pinch.openStrip, X.IsSplitAt (discChart q (z.1 + z.2 * Complex.I))) →
      ∫⁻ z in Pinch.openStrip ∩ U,
          ENNReal.ofReal (‖fderiv ℝ (e ∘ cornerForm q X.outer) z‖ ^ 2) ≤
        ENNReal.ofReal A * ∫⁻ z in ball (0 : ℂ) 1,
          ENNReal.ofReal (areaDensity X.data.metric (diskExtension X.u) z) := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (E := Fin D.d → ℂ)
    (M := SymmetricProductSpace D.Surface D.d)
  obtain ⟨hV, hdiag, -, hg⟩ := Δ.data_conditions
  obtain ⟨-, τ, -, hfam⟩ := S.regular_family
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨C', hC'⟩ := hfam.exists_isTamedField G hg (S.regular_path 0 1 (by decide)).path
    (S.regular_path 1 2 (by decide)).path (S.regular_path 0 2 (by decide)).path hV hdiag
  obtain ⟨A, hA0, hA⟩ := exists_lintegral_outerPart_le G he (g := Δ.metric) (V := Δ.nearDiagonal)
    C'.coe_nonneg
  refine ⟨A, fun {B C O ρ t x y v} X {q} hq {U} hU hs => ?_⟩
  obtain ⟨τ', -, hfam'⟩ := X.isNeckTriple.family
  obtain ⟨-, hv, hd⟩ := triangle_in_chart X.data hfam' X.mem hq
  have hball : ∀ z ∈ Pinch.openStrip, discChart q (z.1 + z.2 * Complex.I) ∈ ball (0 : ℂ) 1 :=
    fun z hz => mem_ball_zero_iff.2 (norm_discChart_lt hq (by rw [re_coord]; exact hz.1))
  refine le_of_le_of_eq ?_ (congrArg (ENNReal.ofReal A * ·)
    (lintegral_areaDensity_cornerForm X.isNeckTriple.isInvariantI hq X.mem.2.2.1))
  rw [show Pinch.openStrip ∩ U = Pinch.openStrip ∩ (Pinch.openStrip ∩ U) by
    rw [← inter_assoc, inter_self]]
  refine hA (c₀ := S.coord) (c := X.c) (t := t) (β := X.β) (K := C) (χ := X.χ)
    (J := fun z => K (discChart q (z.1 + z.2 * Complex.I)))
    (J' := fun z => X.family (discChart q (z.1 + z.2 * Complex.I))) (fun x hx a b => ?_)
    (hv.mono (hv.isOpen.inter hU) inter_subset_left)
    (fun z hz => X.isNeckStructure_chart hq hz.2.1)
    (fun z hz => S.sq_eq_neg_one_and_isUnit (mem_puncturedTriangle_of_mem_ball (hball z hz.2)))
    (fun z hz => hC' _ (mem_puncturedTriangle_of_mem_ball (hball z hz.2)))
    (fun z hz => (hs z ⟨hz.1.2, hz.2⟩).split)
    (fun z hz => (hs z ⟨hz.1.2, hz.2⟩).torusFunction_eq_one)
    ?_
  · have hC := X.isNeckTriple.toIsNeckCoordinate
    refine X.isNeckTriple.metric_eq x ?_ a b
    rintro ⟨w, hw, rfl⟩
    have h := (hC.shrunk.mem_source _).1 ((X.c.coord 0).map_target
      (X.target ▸ ball_subset_ball (by norm_num) hw))
    exact (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube
      (by linarith [hC.radii.2.2.2.2])).1 hx ⟨h.1, h.2.le.trans hC.four_mul_le_cube⟩
  · refine hd.mono fun z hz => ?_
    exact ⟨hz.1.2, hz.2⟩

/-- **The parts of the low triangles are triangles off squares**, with one bound for all long
necks. -/
theorem TripleSetup.exists_offSquares (S : TripleSetup Δ J K V T) {W : Type*}
    [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ContMDiff 𝓘(ℝ, Fin D.d → ℂ) 𝓘(ℝ, W) ∞ e) (C : ℝ≥0) (M : ℕ) :
    ∃ A : ℝ, ∀ {B : ℝ} {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ}
      {x : D.Generator 0 1} {y : D.Generator 1 2} {v : D.Generator 0 2}
      (X : NeckTriangle S B C O ρ t x y v) {k : ℕ} {δ : ℝ}, X.IsBounded k M δ →
      ∃ Z₁ Z₂ : Fin ((2 + T.size) * M) → ℝ × ℝ,
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ farFrom Z₁ δ →
          X.IsSplitAt (discChart 1 (z.1 + z.2 * Complex.I))) ∧
        (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z ∈ farFrom Z₂ δ →
          X.IsSplitAt (discChart (-Complex.I) (z.1 + z.2 * Complex.I))) ∧
        ∀ {ε c : ℝ}, 0 ≤ c → IsTriangleOffSquares e K ε c A δ Z₁ Z₂ x y v X.outer ∧
          IsTorusTriangleOffSquares T.circle (ENNReal.ofReal (3 / 4)) ε c δ Z₁ Z₂ X.sum := by
  obtain ⟨A, hA⟩ := S.exists_lintegral_outer_le he
  refine ⟨A * (C * M), fun {B O ρ t x y v} X {k δ} hX => ?_⟩
  obtain ⟨Z₁, h₁⟩ := hX.exists_squares 1 (Or.inl rfl)
  obtain ⟨Z₂, h₂⟩ := hX.exists_squares (-Complex.I) (Or.inr rfl)
  refine ⟨Z₁, Z₂, h₁, h₂, fun {ε c} hc => ?_⟩
  obtain ⟨τ, -, hfam⟩ := X.isNeckTriple.family
  obtain ⟨hup, hlow, hcor⟩ := X.data.isStripSolution_triangle hfam X.mem
    (X.data.triangle_regularity (by decide) (by decide) (by decide)
      (X.isNeckTriple.path 0 1 (by decide)) (X.isNeckTriple.path 1 2 (by decide))
      (X.isNeckTriple.path 0 2 (by decide)) hfam X.mem).1
  have ho₁ : IsOpen ({p : ℝ × ℝ | ε < dist p 0} ∩ farFrom Z₁ δ) :=
    (isOpen_lt continuous_const (continuous_id.dist continuous_const)).inter (isOpen_farFrom Z₁ δ)
  have ho₂ : IsOpen ({p : ℝ × ℝ | p.2 < -c} ∩ farFrom Z₂ δ) :=
    (isOpen_lt continuous_snd continuous_const).inter (isOpen_farFrom Z₂ δ)
  have hlow' := hlow.mono (isOpen_lowerDomain.inter ho₁) inter_subset_left
  have hup' := hup.mono (isOpen_upperDomain.inter ho₁) inter_subset_left
  have hcor' := hcor.mono ho₂ fun p hp => show p.2 < 0 from hp.1.trans_le (neg_nonpos.2 hc)
  have hI : ‖-Complex.I‖ = 1 := by simp
  have harea : ∀ {a : ℝ≥0∞}, a ≤ ENNReal.ofReal A * ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal (areaDensity X.data.metric (diskExtension X.u) z) →
      a ≤ ENNReal.ofReal (A * (C * M)) := fun h => by
    refine h.trans ((mul_le_mul_right hX.area_le _).trans_eq ?_)
    rw [ENNReal.ofReal_mul' (by positivity), ENNReal.ofReal_mul C.coe_nonneg,
      ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_natCast]
  obtain ⟨⟨hx, hy, hv, -⟩, -⟩ := X.mem
  refine ⟨⟨⟨NeckTriangle.isStripSolution_outer norm_one (fun z hz => h₁ z hz.2 hz.1.2.2) hlow',
    NeckTriangle.isStripSolution_outer norm_one (fun z hz => h₁ z hz.2 hz.1.2.2) hup',
    NeckTriangle.isStripSolution_outer hI (fun z hz => h₂ z hz.2 hz.1.2) hcor',
    harea (hA X norm_one ho₁ fun z hz => h₁ z ⟨Ioo_subset_Icc_self hz.2.1, hz.2.2⟩ hz.1.2),
    harea (hA X hI ho₂ fun z hz => h₂ z ⟨Ioo_subset_Icc_self hz.2.1, hz.2.2⟩ hz.1.2)⟩,
    ?_, ?_, ?_⟩, hX.exists_lift,
    NeckTriangle.isStripSolution_sum norm_one (fun z hz => h₁ z hz.2 hz.1.2.2) hlow',
    NeckTriangle.isStripSolution_sum norm_one (fun z hz => h₁ z hz.2 hz.1.2.2) hup',
    NeckTriangle.isStripSolution_sum hI (fun z hz => h₂ z hz.2 hz.1.2) hcor'⟩
  · intro η hη
    have := NeckTriangle.exists_halfLine_outer norm_one he.continuous (Or.inr rfl)
      (fun z hz => hx z (by rw [hz]; push_cast; ring))
      (NeckTriangle.outerPart_mem_torus X.x'.2.1).1 hη
    rwa [NeckTriangle.outerPart_eq x.2.1 X.x'.2.1 X.x'_eq] at this
  · intro η hη
    have := NeckTriangle.exists_halfLine_outer hI he.continuous (Or.inr rfl)
      (fun z hz => hy z (by rw [hz]; push_cast; linear_combination Complex.I_mul_I))
      (NeckTriangle.outerPart_mem_torus X.y'.2.1).1 hη
    rwa [NeckTriangle.outerPart_eq y.2.1 X.y'.2.1 X.y'_eq] at this
  · intro η hη
    have := NeckTriangle.exists_halfLine_outer norm_one he.continuous (Or.inl rfl)
      (fun z hz => hv z (by rw [hz]; push_cast; ring))
      (NeckTriangle.outerPart_mem_torus X.v'.2.1).1 hη
    rwa [NeckTriangle.outerPart_eq v.2.1 X.v'.2.1 X.v'_eq] at this

end FurtherProofs.NeckTriangles

end
