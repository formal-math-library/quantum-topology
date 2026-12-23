/-
Along a sequence of long necks the solutions on the strip are confined.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.ChainCount
import Canon.Lemmas.FurtherProofs.NeckTriangles.OuterPart
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.CrossingSquares

/-!
# Confined strips on long necks

Let maps of the strip solve the equations of structures of longer and longer necks, with outer
tuples on the edges.  When their outer parts converge in a window, off finitely many points, to a
disc of the surface that takes up all their crossings near the centre of the neck, the maps are
confined: small squares about the crossings of the disc with the divisor of the centre are regions
of crossing tuples, and off them one point is in the torus, with sum near the cross, and the others
keep a distance from the centre.

Nothing is asked of the circles of the torus but that the tuples on the edges are outer ones, and
the structures may depend on the time.  So the statement serves the discs of every pair of families.

## Main definitions

* `FurtherProofs.NeckTriangles.IsNeckStrip`: a map of the strip on a long neck, with its bounds.
* `FurtherProofs.NeckTriangles.IsCrossingSquare`: a square about a crossing.
* `FurtherProofs.NeckTriangles.IsConfinedStrip`: a confined map.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckStrip.outside`: the map away from the squares.
* `FurtherProofs.NeckTriangles.IsNeckStrip.isConfinedStrip_of_count_eq_zero`: the map without
  crossings.
* `FurtherProofs.NeckTriangles.exists_confined_of_window`: the statement.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

open GLUB (stripBot stripTop)

/-- What holds eventually in both ends of the strip holds far in time. -/
theorem exists_forall_abs_of_eventually {p : ℝ × ℝ → Prop} (hbot : ∀ᶠ z in stripBot, p z)
    (htop : ∀ᶠ z in stripTop, p z) :
    ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| → p z := by
  rw [GLUB.stripBot, eventually_inf_principal, eventually_comap] at hbot
  rw [GLUB.stripTop, eventually_inf_principal, eventually_comap] at htop
  obtain ⟨R₁, hR₁⟩ := eventually_atBot.1 hbot
  obtain ⟨R₂, hR₂⟩ := eventually_atTop.1 htop
  refine ⟨max (-R₁) R₂, fun z hz hR => ?_⟩
  rcases le_abs.1 hR with h | h
  · exact hR₂ _ ((le_max_right _ _).trans h) z rfl hz
  · exact hR₁ _ (by linarith [le_max_left (-R₁) R₂]) z rfl hz

/-- The area of a function on a region of the strip is at most its Dirichlet integral. -/
theorem lintegral_abs_det_le {F : ℝ × ℝ → ℂ} {Q : Set ℂ}
    (hQ : MapsTo Complex.equivRealProdCLM Q (Icc (0 : ℝ) 1 ×ˢ univ)) :
    ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ (F ∘ Complex.equivRealProdCLM) w).det| ≤
      ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) := by
  set e := Complex.equivRealProdCLM
  have hsub : interior Q ⊆ e ⁻¹' Pinch.openStrip := by
    have h : interior Q ⊆ interior (e.toHomeomorph ⁻¹' Icc (0 : ℝ) 1 ×ˢ univ) := interior_mono hQ
    rw [← e.toHomeomorph.preimage_interior, interior_prod_eq, interior_Icc, interior_univ] at h
    exact h
  rw [← Complex.volume_preserving_equiv_real_prod.setLIntegral_comp_preimage_emb
    Complex.measurableEquivRealProd.measurableEmbedding _ Pinch.openStrip]
  exact (lintegral_mono fun w => ENNReal.ofReal_le_ofReal (abs_det_comp_equivRealProd_le F w)).trans
    (lintegral_mono_set hsub)

section Tuples

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {d : ℕ}
  {c₀ c : BoundaryCoordinates X 1} {B t r : ℝ} {β : ℂ → ℝ}
  {y : SymmetricProductSpace (ModelSurface c) (d + 1)}

/-- At a split tuple the points outside are those of the tuple outside. -/
theorem mem_points_outerPart (hy : y ∈ splitTuples c c₀ t d) {q : X}
    (hq : q ∈ (outerPiece c c₀ (t ^ 3)).source) :
    oldMap c q ∈ points y ↔ q ∈ points (outerPart c c₀ t y) := by
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ (t ^ 3))
  have hp := Φ.map_target hy
  rw [splitChart_source] at hp
  conv_lhs => rw [← Φ.right_inv hy]
  exact mem_points_gluePoint_iff (disjoint_outerPiece_innerSide c c₀ (t ^ 3)) hp hq

/-- **Outer tuples** are the split ones with sum near the cross whose outer part keeps a distance
from the centre. -/
theorem IsNeckCoordinate.isOuterNeckTuple_of_outerPart [CompactSpace X]
    (hC : IsNeckCoordinate c₀ B t c β) (hy : y ∈ splitTuples c c₀ t d)
    (hn : torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) y ∈ crossNbhd (1 / 2))
    (hout : ∀ a ∈ points (outerPart c c₀ t y), a ∈ (c₀.coord 0).source → r ≤ ‖c₀.coord 0 a‖) :
    IsOuterNeckTuple c c₀ β t r y := by
  refine ⟨hy, hn, fun z hz hband => ?_⟩
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
    (disjoint_outerPiece_innerSide c c₀ (t ^ 3)) with hΦ
  have hnew := hC.mem_newMap_target_of_sum hy
    (notMem_punctureDisc_of_mem_crossNbhd (by norm_num) hn)
  rw [← Φ.right_inv hy, hΦ, coe_splitChart, points_gluePoint, Multiset.mem_cons,
    Multiset.mem_map] at hz
  obtain ⟨b, ⟨hb, hb₀, hlo, hhi⟩, hbz⟩ := hband
  rcases hz with rfl | ⟨x, hx, rfl⟩
  · obtain ⟨h1, h2, h3, -, -⟩ := hC.radii
    linarith [(hC.shrunk.norm_lt_of_mem_newMap_target hb (hbz ▸ hnew)).2, pow_pos hC.pos 5]
  · obtain rfl := (oldMap c).injOn hb
      (((mem_splitChart_source _ _ _).1 (Φ.map_target hy)).1 x hx).1 hbz
    linarith [hout b hx hb₀]

end Tuples

variable {D : PointedDiagram} {A : AnalyticData D} {J : MinusContinuation.DiagramPath D}

/-- A map of the strip into the tuples of a long neck that solves the equations of structures of the
neck, with outer tuples on the edges.  Off the squares of half side `δ` about the points `Z i` it is
split with sum near the cross, and the tuple outside solves the equation of the surface from `x` to
`y`; it passes a point of the neck at most `k` times, and its sum has a lift of little area. -/
structure IsNeckStrip (J : MinusContinuation.DiagramPath D) (c₀ : BoundaryCoordinates D.Surface 1)
    (B : ℝ) (x y : SymmetricProductSpace D.Surface D.d) (k : ℕ) {ι : Type*} (Z : ι → ℝ × ℝ)
    (δ t : ℝ) (c : BoundaryCoordinates D.Surface 1) (β : ℂ → ℝ)
    (v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (D.d + 1)) : Prop
    extends IsNeckCoordinate c₀ B t c β where
  /-- It is continuous. -/
  continuousOn : ContinuousOn v (Icc (0 : ℝ) 1 ×ˢ univ)
  /-- It solves the equations of structures of the neck. -/
  exists_structure : ∃ (K : ℝ≥0) (χ : AngleTorus → ℝ)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p)
    (J₁ : ℂ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x)
    (J' : ℂ → ∀ y : SymmetricProductSpace (ModelSurface c) (D.d + 1),
      TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (D.d + 1) → ℂ) y),
    ∀ w : ℂ, Complex.equivRealProdCLM w ∈ Pinch.openStrip →
      IsNeckStructure c₀ K χ t c β g (J₁ w) (J' w) ∧
        SolvesAt (J' w) (v ∘ Complex.equivRealProdCLM) w
  /-- The tuples on the edges are outer ones. -/
  edge : ∀ r s : ℝ,
    IsOuterNeckTuple c c₀ β t r (v (0, s)) ∧ IsOuterNeckTuple c c₀ β t r (v (1, s))
  /-- Off the squares it is split with sum near the cross. -/
  split_and_near : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ i, δ < dist z (Z i)) →
    v z ∈ splitTuples c c₀ t D.d ∧
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z) ∈ crossNbhd (1 / 2)
  /-- There the tuple outside solves the equation of the surface. -/
  outer : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) (fun z => J z.1)
    {z | ∀ i, δ < dist z (Z i)} (fun z => outerPart c c₀ t (v z))
  /-- It starts at `x`. -/
  tendsto_bot : Tendsto (fun z => outerPart c c₀ t (v z)) stripBot (𝓝 x)
  /-- It ends at `y`. -/
  tendsto_top : Tendsto (fun z => outerPart c c₀ t (v z)) stripTop (𝓝 y)
  /-- A point of the neck is passed at most `k` times. -/
  ncard_le : ∀ q ∈ (c₀.coord 0).source, t ^ 4 < ‖c₀.coord 0 q‖ → ‖c₀.coord 0 q‖ < 2 →
    {z ∈ Pinch.openStrip | oldMap c q ∈ points (v z)}.Finite ∧
      {z ∈ Pinch.openStrip | oldMap c q ∈ points (v z)}.ncard ≤ k
  /-- The sum has a lift of little area. -/
  exists_lift : ∃ F : ℝ × ℝ → ℂ, ContinuousOn F (Icc (0 : ℝ) 1 ×ˢ univ) ∧
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z)) ∧
    ∫⁻ z in Pinch.openStrip, ENNReal.ofReal (Pinch.sqLength F z) < ENNReal.ofReal (Real.pi / 4)

/-- A compact region `Q` of the strip about a crossing: on its frontier the map takes outer tuples
with tuple outside in the region of a crossing tuple, and it misses a point near the circle of
radius one. -/
structure IsCrossingSquare {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] {d : ℕ} (c₀ : BoundaryCoordinates X 1) (O : Set (SymmetricProductSpace X d))
    (t r : ℝ) (c : BoundaryCoordinates X 1) (β : ℂ → ℝ)
    (v : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1)) (Q : Set ℂ) : Prop where
  /-- It is compact. -/
  isCompact : IsCompact Q
  /-- It lies in the open strip. -/
  mapsTo : MapsTo Complex.equivRealProdCLM Q Pinch.openStrip
  /-- The tuples on the frontier. -/
  exists_region : ∃ W L, IsCrossingRegion c₀ O W L ∧ ∀ z ∈ Q, z ∉ interior Q →
    IsOuterNeckTuple c c₀ β t r (v z) ∧ outerPart c c₀ t (v z) ∈ W
  /-- A point that is missed. -/
  exists_notMem : ∃ q ∈ neckBand c c₀ (1 / 2) (3 / 2), ∀ z ∈ Q, q ∉ points (v z)

/-- A square about a crossing is one for every smaller radius. -/
theorem IsCrossingSquare.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [Nonempty X] {d : ℕ} {c₀ c : BoundaryCoordinates X 1}
    {O : Set (SymmetricProductSpace X d)} {t r r' : ℝ} {β : ℂ → ℝ}
    {v : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1)} {Q : Set ℂ}
    (h : IsCrossingSquare c₀ O t r c β v Q) (hr : r' ≤ r) : IsCrossingSquare c₀ O t r' c β v Q := by
  obtain ⟨W, L, hR, hbd⟩ := h.exists_region
  refine ⟨h.isCompact, h.mapsTo, ⟨W, L, hR, fun z hz hzi => ?_⟩, h.exists_notMem⟩
  obtain ⟨⟨h1, h2, h3⟩, h4⟩ := hbd z hz hzi
  exact ⟨⟨h1, h2, fun a ha ⟨b, ⟨hb, hbs, hlo, hhi⟩, hba⟩ =>
    h3 a ha ⟨b, ⟨hb, hbs, hlo, hhi.trans_le hr⟩, hba⟩⟩, h4⟩

/-- A map of the strip is confined on a long neck when at every time it is split with sum within
`7 / 8` of the cross and no point in the neck inside `‖ζ‖ < r`, or in a square about a crossing. -/
def IsConfinedStrip {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]
    [Nonempty X] {d : ℕ} (c₀ : BoundaryCoordinates X 1) (O : Set (SymmetricProductSpace X d))
    (t r : ℝ) (c : BoundaryCoordinates X 1) (β : ℂ → ℝ)
    (v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (d + 1)) : Prop :=
  ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
    (v z ∈ splitTuples c c₀ t d ∧
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z) ∈ crossNbhd (7 / 8) ∧
      ∀ a ∈ points (v z), a ∉ neckBand c c₀ (t ^ 4) r) ∨
    ∃ Q, IsCrossingSquare c₀ O t r c β (v ∘ Complex.equivRealProdCLM) Q ∧
      Complex.equivRealProdCLM.symm z ∈ Q

/-- A confined map is confined for every smaller radius. -/
theorem IsConfinedStrip.mono {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    [RiemannSurface X] [Nonempty X] {d : ℕ} {c₀ c : BoundaryCoordinates X 1}
    {O : Set (SymmetricProductSpace X d)} {t r r' : ℝ} {β : ℂ → ℝ}
    {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (d + 1)}
    (h : IsConfinedStrip c₀ O t r c β v) (hr : r' ≤ r) : IsConfinedStrip c₀ O t r' c β v :=
  fun z hz => (h z hz).imp (fun ⟨h1, h2, h3⟩ => ⟨h1, h2, fun a ha ⟨b, ⟨hb, hbs, hlo, hhi⟩, hba⟩ =>
    h3 a ha ⟨b, ⟨hb, hbs, hlo, hhi.trans_le hr⟩, hba⟩⟩) fun ⟨Q, hQ, hzQ⟩ => ⟨Q, hQ.mono hr, hzQ⟩

namespace IsNeckStrip

variable {c₀ c : BoundaryCoordinates D.Surface 1} {B δ t : ℝ}
  {x y : SymmetricProductSpace D.Surface D.d} {k : ℕ} {ι : Type*} {Z : ι → ℝ × ℝ} {β : ℂ → ℝ}
  {v : ℝ × ℝ → SymmetricProductSpace (ModelSurface c) (D.d + 1)}
  (hv : IsNeckStrip J c₀ B x y k Z δ t c β v)

include hv

/-- **Far in time the tuples are outer ones.** -/
theorem exists_isOuterNeckTuple [Finite ι] (hx : ∀ a ∈ points x, a ∉ (c₀.coord 0).source)
    (hy : ∀ a ∈ points y, a ∉ (c₀.coord 0).source) :
    ∃ R : ℝ, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| → ∀ r ≤ 3,
      IsOuterNeckTuple c c₀ β t r (v z) := by
  have hc₀ := hv.shrunk.target₀
  have hO := isOpen_setOf_forall_lt (d := D.d) hc₀ (r := 3) (by norm_num)
  obtain ⟨R, hR⟩ := exists_forall_abs_of_eventually
    (hv.tendsto_bot.eventually (hO.mem_nhds fun b hb hbs => absurd hbs (hx b hb)))
    (hv.tendsto_top.eventually (hO.mem_nhds fun b hb hbs => absurd hbs (hy b hb)))
  obtain ⟨R', hR'⟩ := (finite_range fun i => |(Z i).2| + δ).bddAbove
  refine ⟨max R (R' + 1), fun z hz hzR r hr => ?_⟩
  obtain ⟨hs, hn⟩ := hv.split_and_near z hz fun i => by
    refine lt_of_lt_of_le ?_ ((Real.dist_eq _ _).symm.le.trans (le_max_right _ _))
    have h1 := hR' (mem_range_self i)
    have h2 := abs_sub_abs_le_abs_sub z.2 (Z i).2
    linarith [(le_max_right R (R' + 1)).trans hzR]
  exact hv.isOuterNeckTuple_of_outerPart hs hn fun b hb hbs =>
    hr.trans (hR z hz ((le_max_left _ _).trans hzR) b hb hbs).le

/-- **Away from the squares.**  If on the spheres about finitely many points the tuples are outer
ones and a point of the neck is missed outside them, then outside them the tuples are split with sum
near the cross and no point in the neck. -/
theorem outside {C : Set (ℝ × ℝ)} (hC : C.Finite) {ρ r R : ℝ} (hr₃ : t ^ 3 < r) (hr : r ≤ 2)
    (hsph : ∀ a ∈ C, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), dist z a = ρ →
      IsOuterNeckTuple c c₀ β t r (v z))
    (hR : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), R ≤ |z.2| → IsOuterNeckTuple c c₀ β t r (v z))
    {q : ModelSurface c} (hq : q ∈ neckBand c c₀ (t ^ 4) r)
    (hnone : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), (∀ a ∈ C, ρ ≤ dist z a) → q ∉ points (v z))
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) (hzC : ∀ a ∈ C, ρ ≤ dist z a) :
    v z ∈ splitTuples c c₀ t D.d ∧
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z) ∈ crossNbhd (7 / 8) ∧
      ∀ a ∈ points (v z), a ∉ neckBand c c₀ (t ^ 4) r := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  by_cases hzR : R ≤ |z.2|
  · obtain ⟨h1, h2, h3⟩ := hR z hz hzR
    exact ⟨h1, crossNbhd_mono (by norm_num) h2, h3⟩
  set e := Complex.equivRealProdCLM with he
  set Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R \ ⋃ a ∈ C, ball a ρ with hQ
  have hQc : IsCompact (e.toHomeomorph ⁻¹' Q) := e.toHomeomorph.isCompact_preimage.2
    ((isCompact_Icc.prod isCompact_Icc).diff (isOpen_biUnion fun a _ => isOpen_ball))
  have hmem : ∀ p, p ∈ Q ↔ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-R) R ∧ ∀ a ∈ C, ρ ≤ dist p a := fun p => by
    simp [hQ]
  have hstrip : ∀ p ∈ Q, p ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p hp => ⟨hp.1.1, mem_univ _⟩
  have hint : interior (e.toHomeomorph ⁻¹' Q) = e ⁻¹' interior Q :=
    (e.toHomeomorph.preimage_interior Q).symm
  -- the frontier
  have hbd : ∀ p ∈ Q, p ∉ interior Q → IsOuterNeckTuple c c₀ β t r (v p) := by
    rintro ⟨s, τ⟩ hp hpi
    obtain ⟨⟨hs, hτ⟩, hpC⟩ := (hmem _).1 hp
    by_cases hs0 : s = 0
    · subst hs0; exact (hv.edge r τ).1
    by_cases hs1 : s = 1
    · subst hs1; exact (hv.edge r τ).2
    by_cases hτR : R ≤ |τ|
    · exact hR _ (hstrip _ hp) hτR
    by_contra hcon
    refine hpi (mem_interior.2 ⟨Ioo (0 : ℝ) 1 ×ˢ Ioo (-R) R ∩ ⋂ a ∈ C, {p | ρ < dist p a},
      fun p hp' => (hmem p).2 ⟨⟨Ioo_subset_Icc_self hp'.1.1, Ioo_subset_Icc_self hp'.1.2⟩,
        fun a ha => (mem_iInter₂.1 hp'.2 a ha).le⟩,
      (isOpen_Ioo.prod isOpen_Ioo).inter (hC.isOpen_biInter fun a _ =>
        isOpen_lt continuous_const (continuous_id.dist continuous_const)),
      ⟨⟨⟨hs.1.lt_of_ne' hs0, hs.2.lt_of_ne hs1⟩, abs_lt.1 (not_le.1 hτR)⟩,
        mem_iInter₂.2 fun a ha => (hpC a ha).lt_of_ne fun h =>
          hcon (hsph a ha _ (hstrip _ hp) h.symm)⟩⟩)
  obtain ⟨K, χ, g, J₁, J', hJ⟩ := hv.exists_structure
  obtain ⟨F, hFc, hF, harea⟩ := hv.exists_lift
  have hsub : interior (e.toHomeomorph ⁻¹' Q) ⊆ e ⁻¹' Pinch.openStrip := by
    have h : interior Q ⊆ interior (Icc (0 : ℝ) 1 ×ˢ univ) := interior_mono hstrip
    rw [interior_prod_eq, interior_Icc, interior_univ] at h
    exact hint ▸ preimage_mono h
  have hzQ : e.symm z ∈ e.toHomeomorph ⁻¹' Q := by
    show e (e.symm z) ∈ Q
    rw [e.apply_symm_apply]
    exact (hmem z).2 ⟨⟨hz.1, abs_le.1 (not_le.1 hzR).le⟩, hzC⟩
  have hbd' : ∀ w ∈ e.toHomeomorph ⁻¹' Q, w ∉ interior (e.toHomeomorph ⁻¹' Q) →
      IsOuterNeckTuple c c₀ β t r ((v ∘ e) w) := fun w hw hwi =>
    hbd (e w) hw fun h => hwi (hint ▸ h)
  have hvc : ContinuousOn (v ∘ e) (e.toHomeomorph ⁻¹' Q) :=
    hv.continuousOn.comp e.continuous.continuousOn fun w hw => hstrip _ hw
  have hnone' : ∀ w ∈ e.toHomeomorph ⁻¹' Q, q ∉ points ((v ∘ e) w) := fun w hw =>
    hnone _ (hstrip _ hw) ((hmem _).1 hw).2
  have hfar := fun a (ha : a ∈ points ((v ∘ e) (e.symm z))) =>
    hv.toIsNeckCoordinate.notMem_band_outside hQc (fun w hw => (hJ w (hsub hw)).1) hvc
      (fun w hw => (hJ w (hsub hw)).2) hr hbd' hq hnone' hzQ ha
  obtain ⟨h1, h2⟩ := hv.toIsNeckCoordinate.split_and_near_outside hQc
    (fun w hw => (hJ w (hsub hw)).1) hvc (fun w hw => (hJ w (hsub hw)).2) hr₃ hr hbd' hq hnone'
    (F := F ∘ e) (hFc.comp e.continuous.continuousOn fun w hw => hstrip _ hw)
    (fun w hw => hF _ (hstrip _ hw))
    ((lintegral_abs_det_le fun w hw => hstrip _ hw).trans_lt harea) hzQ
  rw [Function.comp_apply, e.apply_symm_apply] at h1 h2
  rw [Function.comp_apply, e.apply_symm_apply] at hfar
  exact ⟨h1, h2, hfar⟩

/-- **Without crossings** the tuples are split with sum near the cross at all times, and the points
outside keep a distance from the centre. -/
theorem isConfinedStrip_of_count_eq_zero [Finite ι] (hk : k = 0)
    (hx : ∀ a ∈ points x, a ∉ (c₀.coord 0).source) (hy : ∀ a ∈ points y, a ∉ (c₀.coord 0).source)
    (O : Set (SymmetricProductSpace D.Surface D.d)) :
    IsConfinedStrip c₀ O t (1 / 4) c β v := by
  refine fun z hz => Or.inl ?_
  obtain ⟨hr₁, hr₂, hr₃, hr₄, hr₅⟩ := hv.radii
  obtain ⟨R, hR⟩ := hv.exists_isOuterNeckTuple hx hy
  have hn : ‖((3 / 16 : ℝ) : ℂ)‖ = 3 / 16 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have hζ : ((3 / 16 : ℝ) : ℂ) ∈ (c₀.coord 0).target := by
    rw [hv.shrunk.target₀, mem_ball_zero_iff, hn]
    norm_num
  have hq := (c₀.coord 0).map_target hζ
  have hqn : ‖c₀.coord 0 ((c₀.coord 0).symm ((3 / 16 : ℝ) : ℂ))‖ = 3 / 16 := by
    rw [(c₀.coord 0).right_inv hζ, hn]
  have hband := (oldMap_mem_neckBand_iff (a := t ^ 4) (b := 1 / 4)
    (hv.shrunk.mem_oldMap_source fun h => by
      linarith [h.2, hv.toIsNeckCoordinate.four_mul_le_cube, pow_pos hv.pos 20])).2
    ⟨hq, by linarith, by rw [hqn]; norm_num⟩
  refine hv.outside finite_empty (ρ := 0) (by linarith) (by norm_num) (fun a ha => ha.elim)
    (fun z hz hzR => hR z hz hzR _ (by norm_num)) hband (fun z hz _ hzq => ?_) hz
    fun a ha => ha.elim
  obtain ⟨σ, τ⟩ := z
  by_cases h0 : σ = 0
  · subst h0
    exact (hv.edge _ τ).1.notMem _ hzq hband
  by_cases h1 : σ = 1
  · subst h1
    exact (hv.edge _ τ).2.notMem _ hzq hband
  obtain ⟨hfin, hle⟩ := hv.ncard_le _ hq (by linarith) (by rw [hqn]; norm_num)
  exact (((ncard_eq_zero hfin).1 (Nat.le_zero.1 (hk ▸ hle))).subset
    ⟨⟨⟨hz.1.1.lt_of_ne' h0, hz.1.2.lt_of_ne h1⟩, mem_univ _⟩, hzq⟩ : _ ∈ (∅ : Set (ℝ × ℝ)))

end IsNeckStrip

/-! ### The sequence -/

section Sequence

variable {c₀ : BoundaryCoordinates D.Surface 1} {B : ℝ} {x y : D.Generator} {k : ℕ} {ι : Type*}
  {Z : ℕ → ι → ℝ × ℝ} {δ t : ℕ → ℝ} {c : ℕ → BoundaryCoordinates D.Surface 1} {β : ℕ → ℂ → ℝ}
  {v : ∀ n, ℝ × ℝ → SymmetricProductSpace (ModelSurface (c n)) (D.d + 1)}
  (hJ : A.IsPath J)
  (hdis : Disjoint (c₀.coord 0).source (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper))
  (hnear : ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ A.nearDiagonal)
  (hv : ∀ n, IsNeckStrip J c₀ B x.1 y.1 k (Z n) (δ n) (t n) (c n) (β n) (v n))
  (ht : Tendsto t atTop (𝓝 0)) (hδ0 : ∀ n, 0 < δ n)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : SymmetricProductSpace D.Surface D.d → W}
  (he : Topology.IsInducing e) {s : ℕ → ℝ} {B' : Set (ℝ × ℝ)}
  {w : ℝ × ℝ → SymmetricProductSpace D.Surface D.d}
  (hw : IsStripSolution (torus (range ∘ D.upper)) (torus (range ∘ D.lower))
    (fun z => J z.1) univ w)
  (hlim : IsPuncturedLimit
    (fun n z => e (outerPart (c n) c₀ (t n) (v n (z.1, z.2 + s n)))) 0 B' (e ∘ w))
  (havoid : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B', ∃ r > 0, ∀ᶠ n in atTop, ∀ i, Disjoint
    (closedBall z r) (closedBall ((Z n i).1, (Z n i).2 - s n) (2 * δ n)))
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {ψ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1}
  (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
    (torus (range ∘ D.upper)) x.1 y.1 ψ)
  (hug : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), stripForm u z = w z)
  (hψ : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (c₀.point 0) ψ k)

include hdis in
/-- The domain of the coordinate is off the curves, in the region of the centre. -/
theorem coord_source_subset_region (hc₀ : (c₀.coord 0).target = ball 0 4) :
    (c₀.coord 0).source ⊆
      connectedComponentIn (offCurves (range ∘ D.lower) (range ∘ D.upper)) (c₀.point 0) := by
  refine IsPreconnected.subset_connectedComponentIn ?_ (c₀.point_mem 0) fun a ha h => ?_
  · rw [← (c₀.coord 0).symm_image_target_eq_source, hc₀]
    exact (convex_ball _ _).isPreconnected.image _ (hc₀ ▸ (c₀.coord 0).continuousOn_symm)
  · exact disjoint_left.1 hdis ha h

include hv ht hδ0 in
/-- At a point of the punctured disc the crossings of the tuples outside are eventually crossings of
the maps, at most `k` of them. -/
theorem eventually_ncard_outerPart_le {q : D.Surface} (hq : q ∈ (c₀.coord 0).source)
    (hlo : 0 < ‖c₀.coord 0 q‖) (hhi : ‖c₀.coord 0 q‖ < 2) :
    ∀ᶠ n in atTop,
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | z ∉ ⋃ i, closedBall (Z n i) (2 * δ n) ∧
          q ∈ points (outerPart (c n) c₀ (t n) (v n z))} ⊆
        {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | oldMap (c n) q ∈ points (v n z)} ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | oldMap (c n) q ∈ points (v n z)}.Finite ∧
      {z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) | oldMap (c n) q ∈ points (v n z)}.ncard ≤ k := by
  have hpow : ∀ m : ℕ, m ≠ 0 → ∀ᶠ n in atTop, t n ^ m < ‖c₀.coord 0 q‖ := fun m hm =>
    (ht.pow m).eventually_lt_const (by rwa [zero_pow hm])
  filter_upwards [hpow 4 (by norm_num), hpow 3 (by norm_num)] with n h4 h3
  refine ⟨fun z ⟨hz, hfree, hzq⟩ => ⟨hz, ?_⟩, (hv n).ncard_le q hq h4 hhi⟩
  refine (mem_points_outerPart ((hv n).split_and_near z ⟨Ioo_subset_Icc_self hz.1, mem_univ _⟩
    fun i => ?_).1 ?_).2 hzq
  · have := not_le.1 fun h => hfree (mem_iUnion.2 ⟨i, mem_closedBall.2 h⟩)
    linarith [hδ0 n]
  · exact ((hv n).shrunk.mem_outerPiece_source (hv n).toIsNeckCoordinate.four_mul_le_cube
      (by linarith [(hv n).toIsNeckCoordinate.radii.2.2.2.2])).2 fun h => h3.not_ge h.2

include hJ hdis hnear hv ht hδ0 he hw hlim havoid hu hug hψ in
/-- **The crossings are near those of the limit.**  Each open set of the punctured disc has a point
at which all crossings of the maps are close to the translated crossings of the limit. -/
theorem exists_crossing_near (hc₀ : (c₀.coord 0).target = ball 0 4) {W₀ : Set D.Surface}
    (hW₀ : IsOpen W₀) (hW₀ne : W₀.Nonempty)
    (hW₀s : ∀ q ∈ W₀, q ∈ (c₀.coord 0).source ∧ 0 < ‖c₀.coord 0 q‖ ∧ ‖c₀.coord 0 q‖ < 2) :
    ∃ q ∈ W₀, ∀ ρ > 0, ∀ᶠ n in atTop, ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
      oldMap (c n) q ∈ points (v n z) → ∃ z₀ ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        q ∈ points (w z₀) ∧ dist (z.1, z.2 - s n) z₀ ≤ ρ := by
  have hsub := fun q (hq : q ∈ W₀) =>
    eventually_ncard_outerPart_le hv ht hδ0 (hW₀s q hq).1 (hW₀s q hq).2.1 (hW₀s q hq).2.2
  obtain ⟨-, q, hqW, -, hfull⟩ := PointedDiagram.exists_point_crossings hJ he (p₀ := c₀.point 0)
    hW₀ hW₀ne (fun q hq => coord_source_subset_region hdis hc₀ (hW₀s q hq).1)
    (fun q hq s ⟨j, hj⟩ => hnear _ ⟨q, mem_points_mk.2 ⟨j, hj⟩, (hW₀s q hq).1⟩)
    (Z := Z) (δ := fun n => 2 * δ n) (O := fun n => {z | ∀ i, δ n < dist z (Z n i)})
    (v := fun n z => outerPart (c n) c₀ (t n) (v n z))
    (fun n z hz i => lt_of_lt_of_le (by linarith [hδ0 n] : δ n < 2 * δ n)
      (not_lt.1 fun h => hz.2 (mem_iUnion.2 ⟨i, mem_ball.2 h⟩)))
    (fun n => (hv n).outer) (k := k)
    (fun q hq => (hsub q hq).mono fun n ⟨h1, h2, h3⟩ =>
      ⟨h2.subset h1, (ncard_le_ncard h1 h2).trans h3⟩)
    (m := 1) (c := fun n _ => s n) (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (B := fun _ => B') (w := fun _ => w) (fun _ => ⟨hw, hlim, havoid⟩) (a := fun _ => x)
    (b := fun _ => y) (u := fun _ => u) (ψ := fun _ => ψ) (fun _ => hu) (fun _ => hug)
    (N := fun _ => (k : ℤ)) fun _ => hψ
  refine ⟨q, hqW, fun ρ hρ => ?_⟩
  filter_upwards [hfull (by simp) ρ hρ, hsub q hqW] with n ⟨hn, hn'⟩ ⟨h1, h2, h3⟩ z hz hzq
  obtain ⟨-, hzK, hzo⟩ := (eq_of_subset_of_ncard_le h1 (h3.trans hn.ge) h2).symm.subset ⟨hz, hzq⟩
  obtain ⟨-, h⟩ := hn' z hz hzK hzo
  exact h

include hJ hdis hnear hv ht hδ0 he hw hlim havoid hu hug hψ in
/-- **The maps are confined.**  When the outer parts converge to a disc that takes up all their
crossings near the centre, there is a radius such that eventually each time is either one at which
the tuple is split with sum near the cross and the points outside are farther from the centre, or
in a square about a crossing. -/
theorem exists_confined_of_window [Finite ι] (hc₀ : (c₀.coord 0).target = ball 0 4)
    {O : Set (SymmetricProductSpace D.Surface D.d)} (hO : IsOpen O)
    (hcross : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), c₀.point 0 ∈ points (w z) →
      w z ∈ O ∧ (points (w z)).Nodup ∧
        ∀ a ∈ points (w z), a ∈ (c₀.coord 0).source → a = c₀.point 0) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1 / 4 ∧
      ∀ᶠ n in atTop, IsConfinedStrip c₀ O (t n) r (c n) (β n) (v n) := by
  classical
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : ConnectedSpace D.Surface := D.isOfType.connectedSpace
  have hwc : ContinuousOn w (Icc (0 : ℝ) 1 ×ˢ univ) :=
    hw.contMDiffOn.continuousOn.mono fun z hz => ⟨mem_univ z, hz⟩
  obtain ⟨-, hW, hcls, -⟩ := id hu
  obtain ⟨-, ⟨-, -, hV, -, -, -, -⟩, -⟩ := A.exists_isNearlySymmetric
  -- the circles and the generators are outside the disc
  have hcirc : ∀ {γ : Fin D.d → Circle → D.Surface}, (γ = D.lower ∨ γ = D.upper) →
      ∀ g ∈ torus (range ∘ γ), ∀ a ∈ points g, a ∉ (c₀.coord 0).source := by
    rintro γ hγ _ ⟨p, hp, rfl⟩ a ha hs
    obtain ⟨j, rfl⟩ := mem_points_mk.1 ha
    obtain ⟨τ, hτ⟩ := hp j
    refine disjoint_left.1 hdis hs ?_
    rcases hγ with rfl | rfl
    exacts [Or.inl (mem_iUnion.2 ⟨j, τ, hτ⟩), Or.inr (mem_iUnion.2 ⟨j, τ, hτ⟩)]
  have hgen := fun (g : D.Generator) => hcirc (Or.inl rfl) g.1 g.2.1
  -- the times of the crossings
  have hoff := notMem_of_mem_offCurves
    (connectedComponentIn_subset _ _ (coord_source_subset_region hdis hc₀ (c₀.point_mem 0)))
  have hfin := (Bubble.finite_and_ncard_preimage_le hV hoff.1 hoff.2
    (fun s ⟨j, hj⟩ => hnear _ ⟨c₀.point 0, mem_points_mk.2 ⟨j, hj⟩, c₀.point_mem 0⟩) hψ hW hcls
    (Bubble.IsHolomorphicIn.of_mem_moduliSpace (fun s hs => hJ.2.1 s hs) hu)).1
  set C := hfin.toFinset with hC
  have hstrip : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ Icc (0 : ℝ) 1 ×ˢ univ :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  have hCmem : ∀ a, a ∈ C ↔ a ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ∧ c₀.point 0 ∈ points (w a) :=
    fun a => by
      rw [hC, hfin.mem_toFinset, mem_ofPred_eq]
      exact and_congr_right fun ha => by rw [hug a (hstrip ha)]
  obtain ⟨R, hR⟩ := exists_forall_abs_of_eventually
    ((GLUB.tendsto_stripForm_atBot hW).eventually
      ((isOpen_setOf_forall_lt hc₀ (r := 3) (by norm_num)).mem_nhds
        fun b hb hbs => absurd hbs (hgen x b hb)))
    ((GLUB.tendsto_stripForm_atTop hW).eventually
      ((isOpen_setOf_forall_lt hc₀ (r := 3) (by norm_num)).mem_nhds
        fun b hb hbs => absurd hbs (hgen y b hb)))
  obtain ⟨ρ, r, hρ, hr, hr4, hCprop, hCfar⟩ := exists_crossing_squares hc₀ hwc (C := C) (O := O)
    (fun a ha => ((hCmem a).1 ha).1)
    (fun a ha => by
      obtain ⟨h1, h2, h3⟩ := hcross a (hstrip ((hCmem a).1 ha).1) ((hCmem a).1 ha).2
      exact exists_isCrossingRegion c₀ hc₀ hO ((hCmem a).1 ha).2 h2 h3 h1)
    (fun z hz hp => by
      refine (hCmem z).2 ⟨⟨?_, mem_univ _⟩, hp⟩
      obtain ⟨σ, τ⟩ := z
      refine ⟨hz.1.1.lt_of_ne' ?_, hz.1.2.lt_of_ne ?_⟩ <;> rintro rfl
      · exact hcirc (Or.inr rfl) _ (hw.edge_zero τ (mem_univ _)) _ hp (c₀.point_mem 0)
      · exact hcirc (Or.inl rfl) _ (hw.edge_one τ (mem_univ _)) _ hp (c₀.point_mem 0))
    (fun z hz hzR => hug z hz ▸ hR z hz hzR) hlim.finite
  choose! hball hsph Wc L hWc hRc using hCprop
  -- the points of the surface at which all crossings are near those of the limit
  have hopen : ∀ a b : ℝ, IsOpen ((c₀.coord 0).source ∩
      c₀.coord 0 ⁻¹' {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b}) := fun a b =>
    (c₀.coord 0).isOpen_inter_preimage ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const))
  have hnonempty : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 4 → ((c₀.coord 0).source ∩
      c₀.coord 0 ⁻¹' {ζ : ℂ | a < ‖ζ‖ ∧ ‖ζ‖ < b}).Nonempty := fun a b ha hab hb => by
    have hn : ‖(((a + b) / 2 : ℝ) : ℂ)‖ = (a + b) / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    have hζ : (((a + b) / 2 : ℝ) : ℂ) ∈ (c₀.coord 0).target := by
      rw [hc₀, mem_ball_zero_iff, hn]
      linarith
    refine ⟨_, (c₀.coord 0).map_target hζ, ?_⟩
    rw [mem_preimage, (c₀.coord 0).right_inv hζ, mem_ofPred_eq, hn]
    constructor <;> linarith
  obtain ⟨q₁, hq₁, hnear₁⟩ := exists_crossing_near hJ hdis hnear hv ht hδ0 he hw hlim havoid hu hug
    hψ hc₀ (hopen 0 r) (hnonempty 0 r le_rfl hr (by linarith))
    fun q hq => ⟨hq.1, hq.2.1, by linarith [hq.2.2]⟩
  obtain ⟨q₂, hq₂, hnear₂⟩ := exists_crossing_near hJ hdis hnear hv ht hδ0 he hw hlim havoid hu hug
    hψ hc₀ (hopen (1 / 2) (3 / 2))
    (hnonempty (1 / 2) (3 / 2) (by norm_num) (by norm_num) (by norm_num))
    fun q hq => ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  -- on the spheres the outer parts follow the limit
  have hsphere : ∀ᶠ n in atTop, ∀ a ∈ C, ∀ z ∈ sphere a ρ,
      (∀ i, δ n < dist (z.1, z.2 + s n) (Z n i)) ∧
      outerPart (c n) c₀ (t n) (v n (z.1, z.2 + s n)) ∈ Wc a ∩
        {v | ∀ b ∈ points v, b ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 b‖} := by
    refine (Finset.eventually_all C).2 fun a ha => ?_
    have hb : sphere a ρ ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := sphere_subset_closedBall.trans
      ((closedBall_subset_closedBall (by linarith)).trans (hball a ha))
    suffices key : ∀ z ∈ sphere a ρ, ∀ᶠ p : ℕ × (ℝ × ℝ) in atTop ×ˢ 𝓝 z,
        (∀ i, δ p.1 < dist (p.2.1, p.2.2 + s p.1) (Z p.1 i)) ∧
        outerPart (c p.1) c₀ (t p.1) (v p.1 (p.2.1, p.2.2 + s p.1)) ∈ Wc a ∩
          {v | ∀ b ∈ points v, b ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 b‖} by
      refine (isCompact_sphere a ρ).induction_on (p := fun S => ∀ᶠ n in atTop, ∀ z ∈ S,
          (∀ i, δ n < dist (z.1, z.2 + s n) (Z n i)) ∧
          outerPart (c n) c₀ (t n) (v n (z.1, z.2 + s n)) ∈ Wc a ∩
            {v | ∀ b ∈ points v, b ∈ (c₀.coord 0).source → r < ‖c₀.coord 0 b‖})
        (Eventually.of_forall fun n z hz => hz.elim)
        (fun S S' hSS h => h.mono fun n hn z hz => hn z (hSS hz))
        (fun S S' h h' => (h.and h').mono fun n hn z hz => hz.elim (hn.1 z) (hn.2 z))
        fun z hz => ?_
      obtain ⟨pn, hpn, pz, hpz, hpp⟩ := eventually_prod_iff.1 (key z hz)
      exact ⟨{v | pz v}, mem_nhdsWithin_of_mem_nhds hpz, hpn.mono fun n hn v hv => hpp hn hv⟩
    intro z hz
    have hzT : z ∈ Icc (0 : ℝ) 1 ×ˢ univ \ B' := ⟨hstrip (hb hz), (hsph a ha z hz).1⟩
    obtain ⟨σ, hσ, hfar⟩ := havoid z hzT
    have hlimz := Bubble.tendsto_of_tendstoLocallyUniformlyOn he hlim.tendsto
      (hwc.mono sdiff_subset) hzT
    have hTn : Icc (0 : ℝ) 1 ×ˢ univ \ B' ∈ 𝓝 z :=
      mem_of_superset (inter_mem ((isOpen_Ioo.prod isOpen_univ).mem_nhds (hb hz))
        (hlim.finite.isClosed.isOpen_compl.mem_nhds hzT.2)) fun p hp => ⟨hstrip hp.1, hp.2⟩
    rw [nhdsWithin_eq_nhds.2 hTn] at hlimz
    filter_upwards [hlimz.eventually
        (((hRc a ha).isOpen.inter (isOpen_setOf_forall_lt hc₀ (r := r) (by linarith))).mem_nhds
          ⟨hWc a ha z (sphere_subset_closedBall.trans (closedBall_subset_closedBall (by linarith))
            hz), hCfar z hzT.1 (hsph a ha z hz).2⟩),
      hfar.prod_mk (closedBall_mem_nhds z hσ)] with p hp ⟨hsq, hps⟩
    refine ⟨fun i => ?_, hp⟩
    by_contra hle
    refine disjoint_left.1 (hsq i) hps (mem_closedBall.2 ?_)
    have hd : dist p.2 ((Z p.1 i).1, (Z p.1 i).2 - s p.1) =
        dist (p.2.1, p.2.2 + s p.1) (Z p.1 i) := by
      simp only [Prod.dist_eq, Real.dist_eq]
      ring_nf
    exact hd.trans_le ((not_lt.1 hle).trans (by linarith [hδ0 p.1]))
  refine ⟨r, hr, hr4, ?_⟩
  have hpow : ∀ (m : ℕ) {a : ℝ}, m ≠ 0 → 0 < a → ∀ᶠ n in atTop, t n ^ m < a := fun m a hm ha =>
    (ht.pow m).eventually_lt_const (by rwa [zero_pow hm])
  filter_upwards [hsphere, hnear₁ (ρ / 4) (by linarith), hnear₂ (ρ / 4) (by linarith),
    hpow 3 (by norm_num) hr, hpow 4 (by norm_num) hq₁.2.1] with n hsphn h₁ h₂ htr htq
  have hn := hv n
  obtain ⟨hr₁, hr₂, hr₃, hr₄, hr₅⟩ := hn.radii
  set E := Complex.equivRealProdCLM with hE
  have hdist : ∀ z a : ℝ × ℝ, dist z (a.1, a.2 + s n) = dist (z.1, z.2 - s n) a := fun z a => by
    simp only [Prod.dist_eq, Real.dist_eq]
    ring_nf
  -- the tuples on the spheres
  have hcirc' : ∀ a ∈ C, ∀ z, dist (z.1, z.2 - s n) a = ρ →
      IsOuterNeckTuple (c n) c₀ (β n) (t n) r (v n z) ∧
        outerPart (c n) c₀ (t n) (v n z) ∈ Wc a := fun a ha z hza => by
    obtain ⟨hoffz, hWz, hrz⟩ := hsphn a ha (z.1, z.2 - s n) (mem_sphere.2 hza)
    simp only [sub_add_cancel, Prod.mk.eta] at hoffz hWz hrz
    have hzT : z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ) :=
      ⟨(hstrip (hball a ha (mem_closedBall.2 (by linarith) :
        (z.1, z.2 - s n) ∈ closedBall a (2 * ρ)))).1, mem_univ _⟩
    obtain ⟨h1, h2⟩ := hn.split_and_near z hzT hoffz
    exact ⟨hn.isOuterNeckTuple_of_outerPart h1 h2 fun b hb hbs => (hrz b hb hbs).le, hWz⟩
  have hband : ∀ {q : D.Surface} {a b : ℝ}, q ∈ (c₀.coord 0).source → t n ^ 4 < ‖c₀.coord 0 q‖ →
      a < ‖c₀.coord 0 q‖ → ‖c₀.coord 0 q‖ < b → oldMap (c n) q ∈ neckBand (c n) c₀ a b :=
    fun hq h4 ha hb => (oldMap_mem_neckBand_iff (hn.shrunk.mem_oldMap_source fun h => by
      linarith [h.2, hn.toIsNeckCoordinate.four_mul_le, pow_pos hn.pos 5,
        pow_pos hn.pos 20])).2 ⟨hq, ha, hb⟩
  obtain ⟨R', hR'⟩ := hn.exists_isOuterNeckTuple (hgen x) (hgen y)
  have hedge : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), z.1 ∉ Ioo (0 : ℝ) 1 → ∀ r',
      IsOuterNeckTuple (c n) c₀ (β n) (t n) r' (v n z) := by
    rintro ⟨σ, τ⟩ hz hzΩ r'
    rcases hz.1.1.eq_or_lt with h | h
    · simp only at h; subst h
      exact (hn.edge r' τ).1
    · obtain rfl : σ = 1 := le_antisymm hz.1.2 (not_lt.1 fun h' => hzΩ ⟨h, h'⟩)
      exact (hn.edge r' τ).2
  set Cn : Set (ℝ × ℝ) := (fun a : ℝ × ℝ => (a.1, a.2 + s n)) '' C with hCn
  intro z hz
  by_cases hfree : ∀ a ∈ Cn, ρ ≤ dist z a
  · refine Or.inl (hn.outside (C.finite_toSet.image _) (ρ := ρ) htr (by linarith) ?_
      (fun z hz hzR => hR' z hz hzR r (by linarith)) (hband hq₁.1 htq htq hq₁.2.2) ?_ hz hfree)
    · rintro _ ⟨a, ha, rfl⟩ z - hza
      exact (hcirc' a ha z ((hdist z a).symm.trans hza)).1
    · intro z hz hfree hzq
      by_cases hzΩ : z.1 ∈ Ioo (0 : ℝ) 1
      · obtain ⟨z₀, hz₀, hzq₀, hd⟩ := h₁ z ⟨hzΩ, mem_univ _⟩ hzq
        obtain ⟨a, ha, hza⟩ : ∃ a ∈ C, dist z₀ a < ρ / 2 := by
          by_contra h
          push Not at h
          linarith [hCfar z₀ (hstrip hz₀) h q₁ hzq₀ hq₁.1, hq₁.2.2]
        have := (hdist z a).symm.trans_ge (hfree _ ⟨a, ha, rfl⟩)
        linarith [dist_triangle (z.1, z.2 - s n) z₀ a]
      · exact (hedge z hz hzΩ r).notMem _ hzq (hband hq₁.1 htq htq hq₁.2.2)
  push Not at hfree
  obtain ⟨_, ⟨a, ha, rfl⟩, hza⟩ := hfree
  set b : ℝ × ℝ := (a.1, a.2 + s n) with hb
  have hball' : closedBall b ρ ⊆ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) := fun p hp => by
    rw [mem_closedBall, hb, hdist] at hp
    exact ⟨(hball a ha (mem_closedBall.2 (by linarith) :
      (p.1, p.2 - s n) ∈ closedBall a (2 * ρ))).1, mem_univ _⟩
  refine Or.inr ⟨E.toHomeomorph ⁻¹' closedBall b ρ,
    ⟨E.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall b ρ), fun p hp => hball' hp,
      ⟨Wc a, L a, hRc a ha, fun p hp hpi => hcirc' a ha (E p) ?_⟩,
      ⟨oldMap (c n) q₂, hband hq₂.1 ?_ hq₂.2.1 hq₂.2.2, fun p hp hpq => ?_⟩⟩, ?_⟩
  · rw [← hdist]
    refine le_antisymm (mem_closedBall.1 hp) (not_lt.1 fun h => hpi ?_)
    rw [← E.toHomeomorph.preimage_interior]
    exact ball_subset_interior_closedBall h
  · linarith [hq₂.2.1]
  · obtain ⟨z₀, -, hzq₀, hd⟩ := h₂ (E p) (hball' hp) hpq
    have hp' : dist (E p) b ≤ ρ := mem_closedBall.1 hp
    rw [hb, hdist] at hp'
    have hwz := hWc a ha z₀ (mem_closedBall.2 (by
      linarith [dist_triangle z₀ ((E p).1, (E p).2 - s n) a,
        dist_comm z₀ ((E p).1, (E p).2 - s n)]))
    rcases ((hRc a ha).points_mem _ hwz).2 q₂ hzq₀ with ⟨-, h⟩ | ⟨-, h⟩
    · linarith [hq₂.2.1]
    · exact h ⟨hq₂.1, by linarith [hq₂.2.2]⟩
  · show E (E.symm z) ∈ closedBall b ρ
    rw [E.apply_symm_apply]
    exact mem_closedBall.2 hza.le

end Sequence

end FurtherProofs.NeckTriangles

end
