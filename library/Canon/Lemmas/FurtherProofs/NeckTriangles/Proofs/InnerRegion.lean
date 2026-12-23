/-
A solution of a long neck on a region about one of its crossings.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.Proofs.CrossingInside
import Canon.Lemmas.FurtherProofs.NeckTriangles.OuterRegion

/-!
# Near the crossings

Let a map of a compact region of the plane solve the equations of structures of a long neck in the
interior, with outer tuples on the frontier whose old points are in the region of a crossing tuple,
and let it miss one point of the band `1/2 < ‖ζ‖ < 3/2`.  Then it misses the band, two points are
inside `‖ζ‖ < 1`, and the others avoid the connected set of the region, so they stay near the
crossing tuple; if the sum is holomorphic there off the puncture and of little area, it stays near
the cross.

## Main definitions

* `FurtherProofs.NeckTriangles.IsCrossingRegion`: the region of a crossing tuple.

## Main results

* `FurtherProofs.NeckTriangles.exists_isCrossingRegion`: such regions exist.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.countP_inside`: two points are inside.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.map_oldRetract_inside`: the others stay near the
  crossing tuple.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.eventually_differentiableAt_inside`: the sum is
  holomorphic.
* `FurtherProofs.NeckTriangles.IsNeckCoordinate.near_inside`: the sum stays near the cross.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer MeasureTheory

open scoped Manifold ContDiff NNReal ENNReal Classical

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ}

/-- The region `W` of the tuples near a crossing tuple, and a connected set `L` outside `‖ζ‖ ≤ 1`,
which comes close to that circle and is avoided by the other points of these tuples: a family of
tuples with a point at the centre and the others at the centre or off `L` and `‖ζ‖ < 3/2` that
starts at a tuple of `W` stays in the open set `O` about the crossing tuple. -/
structure IsCrossingRegion (c₀ : BoundaryCoordinates X 1) (O W : Set (SymmetricProductSpace X d))
    (L : Set X) : Prop where
  /-- The region is open. -/
  isOpen : IsOpen W
  /-- The set is connected. -/
  isPreconnected : IsPreconnected L
  /-- It is outside `‖ζ‖ ≤ 1`. -/
  notMem_disc : ∀ a ∈ L, ¬ (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ ≤ 1)
  /-- It has a point with `1 < ‖ζ‖ < 3/2`. -/
  exists_mem : ∃ a ∈ L, a ∈ (c₀.coord 0).source ∧ 1 < ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ < 3 / 2
  /-- A tuple of the region has one point near the centre and the others off `L` and
  `‖ζ‖ ≤ 3`. -/
  points_mem : ∀ x ∈ W, (points x).countP (· ∈ coordDisc c₀ 1) = 1 ∧
    ∀ a ∈ points x, (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ < 1 / 4) ∨
      (a ∉ L ∧ ¬ (a ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 a‖ ≤ 3))
  /-- Families that start in the region stay near the crossing tuple. -/
  mem_image : ∀ (T : Set ℂ) (G : ℂ → SymmetricProductSpace X (d + 1)),
    IsPreconnected T → ContinuousOn G T →
    (∀ z ∈ T, ∀ a ∈ points (G z), a = c₀.point 0 ∨ (a ∉ L ∧ a ∉ coordDisc c₀ (3 / 2))) →
    ∀ z₀ ∈ T, (∃ x ∈ W, G z₀ =
      appendPoint (SymmetricProductSpace.map (collapseDisc c₀ 1) x, c₀.point 0)) →
    ∀ z ∈ T, G z ∈ (fun x => appendPoint (x, c₀.point 0)) '' O

/-- **The region of a tuple with one point at the centre of a coordinate** and the others distinct
and outside its domain. -/
theorem exists_isCrossingRegion [CompactSpace X] [PreconnectedSpace X]
    (c₀ : BoundaryCoordinates X 1) (hc₀ : (c₀.coord 0).target = ball 0 4)
    {O : Set (SymmetricProductSpace X d)} (hO : IsOpen O) {ξ : SymmetricProductSpace X d}
    (hpξ : c₀.point 0 ∈ points ξ) (hnd : (points ξ).Nodup)
    (hfar : ∀ a ∈ points ξ, a ∈ (c₀.coord 0).source → a = c₀.point 0) (hξO : ξ ∈ O) :
    ∃ (W : Set (SymmetricProductSpace X d)) (L : Set X), ξ ∈ W ∧ IsCrossingRegion c₀ O W L := by
  obtain ⟨W, L, h1, h2, h3, h4, h5, h6, h7⟩ :=
    exists_crossingRegion_of_coord c₀ hc₀ hO hpξ hnd hfar hξO
  refine ⟨W, L, h2, ⟨h1, h3, h4, h5, h6, fun T G hT hG hpts z₀ hz₀ hGz₀ z hz => ?_⟩⟩
  set e := Complex.equivRealProdCLM with he
  have h := h7 (e '' T) (G ∘ e.symm) (hT.image _ e.continuous.continuousOn)
    (hG.comp e.symm.continuous.continuousOn (by
      rintro _ ⟨w, hw, rfl⟩
      rwa [e.symm_apply_apply]))
    (by
      rintro _ ⟨w, hw, rfl⟩ a ha
      rw [Function.comp_apply, e.symm_apply_apply] at ha
      exact hpts w hw a ha)
    (e z₀) ⟨z₀, hz₀, rfl⟩ (by rwa [Function.comp_apply, e.symm_apply_apply]) (e z) ⟨z, hz, rfl⟩
  rwa [Function.comp_apply, e.symm_apply_apply] at h

variable [CompactSpace X] {c₀ c : BoundaryCoordinates X 1} {B t : ℝ} {β : ℂ → ℝ} {K : ℝ≥0}
  {χ : AngleTorus → ℝ}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p}
  {J : ℂ → ∀ x : SymmetricProductSpace X d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
  {J' : ℂ → ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y}
  {v : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1)} {Q : Set ℂ}
  {O W : Set (SymmetricProductSpace X d)} {L : Set X} {r : ℝ}
  (hC : IsNeckCoordinate c₀ B t c β)

omit [Nonempty X] in
include hC in
/-- A point that is not in the band `1/2 < ‖ζ‖ < 3/2` is off the circle of radius one. -/
theorem IsNeckCoordinate.notMem_frontier_of_notMem_band {a : ModelSurface c}
    (ha : a ∉ neckBand c c₀ (1 / 2) (3 / 2)) : a ∉ frontier (innerSide c c₀ 1) := by
  intro hfr
  obtain ⟨b, ⟨hb, hb₀, hb1⟩, rfl⟩ :=
    hC.shrunk.frontier_innerSide hC.four_mul_le_one (by norm_num) hfr
  rw [mem_preimage, mem_sphere_zero_iff_norm] at hb1
  exact ha ((oldMap_mem_neckBand_iff hb).2 ⟨hb₀, by linarith, by linarith⟩)

variable
  (hbd : ∀ z ∈ Q, z ∉ interior Q → IsOuterNeckTuple c c₀ β t r (v z) ∧
    ((splitChart (d := d) (outerPiece c c₀ (t ^ 3)) (isOpen_innerSide c c₀ (t ^ 3))
      (disjoint_outerPiece_innerSide c c₀ _)).symm (v z)).1 ∈ W)

omit [Nonempty X] in
include hC hbd in
/-- The points of a tuple on the frontier: one inside `‖ζ‖ < t ^ 3`, the others those of a tuple
of the region. -/
theorem IsNeckCoordinate.exists_points_frontier {z : ℂ} (hz : z ∈ Q) (hzi : z ∉ interior Q) :
    ∃ (b : ModelSurface c) (w : SymmetricProductSpace X d),
      b ∈ innerSide c c₀ (t ^ 3) ∧ w ∈ W ∧
      (∀ p ∈ points w, p ∈ (oldMap c).source ∧
        ¬ (p ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 p‖ ≤ t ^ 3)) ∧
      points (v z) = b ::ₘ (points w).map (oldMap c) := by
  obtain ⟨hout, hW⟩ := hbd z hz hzi
  set Φ := splitChart (d := d) (outerPiece c c₀ (t ^ 3))
    (isOpen_innerSide c c₀ (t ^ 3)) (disjoint_outerPiece_innerSide c c₀ _) with hΦ
  obtain ⟨hsrc, hin⟩ := (mem_splitChart_source _ _ _).1 (Φ.map_target hout.split)
  refine ⟨(Φ.symm (v z)).2, _, hin, hW, fun p hp => ⟨(hsrc p hp).1, ?_⟩, ?_⟩
  · exact (hC.shrunk.mem_outerPiece_source hC.four_mul_le_cube
      (by linarith [hC.radii.2.2.2.2])).1 (hsrc p hp)
  · conv_lhs => rw [← Φ.right_inv hout.split]
    rw [hΦ, coe_splitChart, points_gluePoint]
    rfl

variable (hR : IsCrossingRegion c₀ O W L)

omit [Nonempty X] in
include hC hbd hR in
/-- On the frontier no point is in the band `1/2 < ‖ζ‖ < 3/2`. -/
theorem IsNeckCoordinate.notMem_band_frontier {z : ℂ} (hz : z ∈ Q) (hzi : z ∉ interior Q)
    {p : ModelSurface c} (hp : p ∈ points (v z)) : p ∉ neckBand c c₀ (1 / 2) (3 / 2) := by
  obtain ⟨b, w, hb, hw, hwo, hpts⟩ := hC.exists_points_frontier hbd hz hzi
  rw [hpts, Multiset.mem_cons, Multiset.mem_map] at hp
  rintro ⟨q, ⟨hq, hq₀, hlo, hhi⟩, hqp⟩
  rcases hp with rfl | ⟨q', hq', rfl⟩
  · have h := (hC.shrunk.oldMap_mem_innerSide_iff hC.four_mul_le_cube hq).1 (hqp ▸ hb)
    linarith [h.2, hC.radii.2.2.2.2]
  · obtain rfl := (oldMap c).injOn hq (hwo q' hq').1 hqp
    rcases (hR.points_mem w hw).2 q hq' with h | h
    · linarith [h.2]
    · exact h.2 ⟨hq₀, by linarith⟩

variable (hQ : IsCompact Q)
  (hJ : ∀ z ∈ interior Q, IsNeckStructure c₀ K χ t c β g (J z) (J' z))
  (hvc : ContinuousOn v Q) (hv : ∀ z ∈ interior Q, SolvesAt (J' z) v z)
  {q : ModelSurface c} (hq : q ∈ neckBand c c₀ (1 / 2) (3 / 2))
  (hnone : ∀ z ∈ Q, q ∉ points (v z))
include hC hbd hR hQ hJ hvc hv hq hnone

/-- **The band is missed on the region** when one of its points is. -/
theorem IsNeckCoordinate.notMem_band_inside {z : ℂ} (hz : z ∈ Q) {p : ModelSurface c}
    (hp : p ∈ points (v z)) : p ∉ neckBand c c₀ (1 / 2) (3 / 2) := by
  intro hpb
  have := compactSpace_modelSurface c hC.shrunk.target
  have hband : neckBand c c₀ (1 / 2) (3 / 2) ⊆ neckBand c c₀ (t ^ 4) 2 := by
    rintro _ ⟨b, ⟨hb, hb₀, h1, h2⟩, rfl⟩
    exact (oldMap_mem_neckBand_iff hb).2
      ⟨hb₀, by linarith [hC.radii.2.2.2.1, hC.radii.2.2.2.2], by linarith⟩
  obtain ⟨w, hw, hqw⟩ := forall_exists_mem_points_of_frontier hQ hvc hv (isOpen_neckBand _ _)
    hband (hC.shrunk.isPreconnected_neckBand
      (by linarith [hC.four_mul_le_cube, hC.radii.2.2.2.2, pow_pos hC.pos 20]) (by norm_num))
    (fun w hw y ⟨b, hb, hbb⟩ ξ => (hJ w hw).eq_I_band y ⟨b, hb, Or.inr hbb⟩ ξ)
    (fun w hw hwi p hp hpw => hC.notMem_band_frontier hbd hR hw hwi hpw hp) hpb hz hp q hq
  exact hnone w (interior_subset hw) hqw

/-- **Two points are inside** `‖ζ‖ < 1`, and none is on the circle. -/
theorem IsNeckCoordinate.countP_inside {z : ℂ} (hz : z ∈ Q) :
    (points (v z)).countP (· ∈ innerSide c c₀ 1) = 2 ∧
      ∀ b ∈ points (v z), b ∈ innerSide c c₀ 1 ∪ (closure (innerSide c c₀ 1))ᶜ := by
  have hfr : ∀ w ∈ Q, ∀ b ∈ points (v w), b ∉ frontier (innerSide c c₀ 1) := fun w hw b hb =>
    hC.notMem_frontier_of_notMem_band
      (hC.notMem_band_inside hbd hR hQ hJ hvc hv hq hnone hw hb)
  refine ⟨?_, fun b hb => ?_⟩
  · obtain ⟨T, hTQ, hT, hzT, z₀, hz₀, hz₀'⟩ := exists_isPreconnected_reaching_frontier hQ hz
    obtain ⟨b, w, hb, hw, hwo, hpts⟩ := hC.exists_points_frontier hbd (hTQ hz₀) hz₀'
    refine (countP_eq_of_isPreconnected hT (hvc.mono hTQ) (isOpen_innerSide c c₀ 1)
      (fun w hw => hfr w (hTQ hw)) hzT hz₀).trans ?_
    rw [hpts, Multiset.countP_cons_of_pos _
        (innerSide_subset_innerSide (by linarith [hC.radii.2.2.2.2]) hb), Multiset.countP_map,
      ← Multiset.countP_eq_card_filter]
    rw [Multiset.countP_congr (p' := (· ∈ coordDisc c₀ 1)) rfl fun p hp => propext ?_,
      (hR.points_mem w hw).1]
    rw [hC.shrunk.oldMap_mem_innerSide_iff hC.four_mul_le_one (hwo p hp).1]
    exact and_congr Iff.rfl mem_ball_zero_iff.symm
  · by_cases hbi : b ∈ innerSide c c₀ 1
    · exact Or.inl hbi
    · refine Or.inr fun hcl => hfr z hz b hb ?_
      rw [(isOpen_innerSide c c₀ 1).frontier_eq]
      exact ⟨hcl, hbi⟩

/-- **The connected set of the region is missed.** -/
theorem IsNeckCoordinate.notMem_image_inside {z : ℂ} (hz : z ∈ Q) {b : X} (hb : b ∈ L) :
    oldMap c b ∉ points (v z) := by
  intro hbz
  have := compactSpace_modelSurface c hC.shrunk.target
  have h20 : t ^ 20 / 4 ≤ 1 := by linarith [hC.four_mul_le_one, pow_pos hC.pos 20]
  have hLs : ∀ p ∈ L, p ∈ (oldMap c).source := fun p hp =>
    hC.shrunk.mem_oldMap_source fun h => hR.notMem_disc p hp ⟨h.1, h.2.trans h20⟩
  have hLi : ∀ p ∈ L, oldMap c p ∉ innerSide c c₀ 1 := fun p hp h => by
    have h' := (hC.shrunk.oldMap_mem_innerSide_iff hC.four_mul_le_one (hLs p hp)).1 h
    exact hR.notMem_disc p hp ⟨h'.1, h'.2.le⟩
  -- collapse the inner side to one point
  obtain ⟨-, -, -, -, z₀, hz₀, hz₀'⟩ : ∃ T ⊆ Q, IsPreconnected T ∧ z ∈ T ∧
      ∃ w ∈ Q, w ∉ interior Q := by
    obtain ⟨T, hTQ, hT, hzT, w, hw, hwi⟩ := exists_isPreconnected_reaching_frontier hQ hz
    exact ⟨T, hTQ, hT, hzT, w, hTQ hw, hwi⟩
  obtain ⟨b₀, w₀, hb₀, -, -, -⟩ := hC.exists_points_frontier hbd hz₀ hz₀'
  have hb₀' : b₀ ∈ innerSide c c₀ 1 :=
    innerSide_subset_innerSide (by linarith [hC.radii.2.2.2.2]) hb₀
  set f : ModelSurface c → ModelSurface c :=
    fun p => if p ∈ innerSide c c₀ 1 then b₀ else p with hf
  have hmem : ∀ p ∈ L, ∀ y' : SymmetricProductSpace (ModelSurface c) (d + 1),
      (oldMap c p ∈ points (SymmetricProductSpace.map f y') ↔ oldMap c p ∈ points y') := by
    intro p hp y'
    rw [points_map, Multiset.mem_map]
    constructor
    · rintro ⟨p', hp', he⟩
      simp only [hf] at he
      split_ifs at he with h
      · exact absurd (he ▸ hb₀') (hLi p hp)
      · exact he ▸ hp'
    · exact fun h => ⟨_, h, if_neg (hLi p hp)⟩
  have hhol : ∀ w ∈ Q, MDifferentiableAt 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ)
      (SymmetricProductSpace.map (d := d + 1) f) (v w) := by
    intro w hw
    refine mdifferentiableAt_map fun p hp => ?_
    rcases (hC.countP_inside hbd hR hQ hJ hvc hv hq hnone hw).2 p hp with h | h
    · filter_upwards [(isOpen_innerSide c c₀ 1).mem_nhds h] with p' hp'
      refine (mdifferentiableAt_const (c := b₀)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_innerSide c c₀ 1).mem_nhds hp'] with p'' hp''
      exact if_pos hp''
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds h] with p' hp'
      refine mdifferentiableAt_id.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp'] with p'' hp''
      exact if_neg fun h' => hp'' (subset_closure h')
  set G : ℂ → SymmetricProductSpace (ModelSurface c) (d + 1) :=
    fun w => SymmetricProductSpace.map f (v w) with hG
  have hGc : ContinuousOn G Q := fun w hw =>
    ContinuousAt.comp_continuousWithinAt (f := v) (x := w) (hhol w hw).continuousAt (hvc w hw)
  have hGs : ∀ w ∈ interior Q, SolvesAt (fun _ => Scaling.mulI (Fin (d + 1) → ℂ)) G w := by
    intro w hw
    have hwQ := interior_subset hw
    have hc' := (hhol w hwQ).hasMFDerivAt
    set L' : (Fin (d + 1) → ℂ) →L[ℂ] (Fin (d + 1) → ℂ) :=
      mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (SymmetricProductSpace.map f) (v w)
    have h2 : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℂ, Fin (d + 1) → ℂ)
        𝓘(ℂ, Fin (d + 1) → ℂ) (v w) (SymmetricProductSpace.map f)) L'
        (Set.range 𝓘(ℂ, Fin (d + 1) → ℂ)) (extChartAt 𝓘(ℂ, Fin (d + 1) → ℂ) (v w) (v w)) := hc'.2
    have hr : HasMFDerivAt 𝓘(ℝ, Fin (d + 1) → ℂ) 𝓘(ℝ, Fin (d + 1) → ℂ)
        (SymmetricProductSpace.map f) (v w) (L'.restrictScalars ℝ) :=
      ⟨hc'.1, h2.restrictScalars ℝ⟩
    have hcnt := hC.countP_inside hbd hR hQ hJ hvc hv hq hnone hwQ
    exact (hv w hw).planeDeriv_comp hr.mdifferentiableAt fun ξ =>
      (hJ w hw).collapse _ b₀ hcnt.2 hcnt.1 f (fun p hp => if_pos hp) (fun p hp => if_neg hp) ξ
  obtain ⟨b₁, hb₁, hb₁s, hb₁lo, hb₁hi⟩ := hR.exists_mem
  obtain ⟨w, hw, hbw⟩ := forall_exists_mem_points_of_frontier (S := ModelSurface c) hQ hGc hGs
    isOpen_univ (subset_univ (oldMap c '' L))
    (hR.isPreconnected.image _ ((oldMap c).continuousOn.mono hLs)) (fun _ _ _ _ _ => rfl)
    (by
      rintro w hw hwi _ ⟨p, hp, rfl⟩ h
      obtain ⟨b', w', hb', hw', hwo', hpts⟩ := hC.exists_points_frontier hbd hw hwi
      rw [hG, hmem p hp, hpts, Multiset.mem_cons, Multiset.mem_map] at h
      rcases h with h | ⟨p', hp', hpe⟩
      · exact hLi p hp (h ▸ innerSide_subset_innerSide (by linarith [hC.radii.2.2.2.2]) hb')
      · obtain rfl := (oldMap c).injOn (hwo' p' hp').1 (hLs p hp) hpe
        rcases (hR.points_mem w' hw').2 p' hp' with h | h
        · exact hR.notMem_disc p' hp ⟨h.1, h.2.le.trans (by norm_num)⟩
        · exact h.1 hp)
    (mem_image_of_mem _ hb) hz ((hmem b hb _).2 hbz) _ (mem_image_of_mem _ hb₁)
  refine hC.notMem_band_inside hbd hR hQ hJ hvc hv hq hnone (interior_subset hw)
    ((hmem b₁ hb₁ _).1 hbw) ((oldMap_mem_neckBand_iff (hLs b₁ hb₁)).2 ⟨hb₁s, ?_, hb₁hi⟩)
  linarith

/-- The tuple read on the surface is a crossing tuple of the region with the centre added. -/
theorem IsNeckCoordinate.map_oldRetract_inside {z : ℂ} (hz : z ∈ Q) :
    SymmetricProductSpace.map (oldRetract c c₀ 1) (v z) ∈
      (fun x => appendPoint (x, c₀.point 0)) '' O := by
  have hout : ∀ w ∈ Q, ∀ p ∈ points (v w),
      p ∉ innerSide c c₀ 1 → p ∈ (oldMap c).target ∧ p ∉ closure (innerSide c c₀ 1) :=
    fun w hw p hp hpi => ⟨(mem_oldMap_target_or c p).resolve_right fun h => hpi (Or.inl h),
      ((hC.countP_inside hbd hR hQ hJ hvc hv hq hnone hw).2 p hp).resolve_left hpi⟩
  obtain ⟨T, hTQ, hT, hzT, z₀, hz₀, hz₀'⟩ := exists_isPreconnected_reaching_frontier hQ hz
  refine hR.mem_image T (fun w => SymmetricProductSpace.map (oldRetract c c₀ 1) (v w)) hT
    (fun w hw => ?_) (fun w hw p hp => ?_) z₀ hz₀ ?_ z hzT
  rotate_left 2
  · obtain ⟨b, w, hb, hw, hwo, hpts⟩ := hC.exists_points_frontier hbd (hTQ hz₀) hz₀'
    refine ⟨w, hw, SymmetricProductSpace.ext ?_⟩
    rw [points_appendPoint, points_map, points_map, hpts, Multiset.map_cons, Multiset.map_map,
      oldRetract, if_pos (innerSide_subset_innerSide (by linarith [hC.radii.2.2.2.2]) hb)]
    congr 1
    refine Multiset.map_congr rfl fun p hp => ?_
    rw [Function.comp_apply, oldRetract, collapseDisc, (oldMap c).left_inv (hwo p hp).1]
    exact if_congr (hC.shrunk.oldMap_mem_innerSide_iff hC.four_mul_le_one (hwo p hp).1) rfl rfl
  · refine (mdifferentiableAt_map fun p hp => ?_).continuousAt.comp_continuousWithinAt
      ((hvc.mono hTQ) w hw)
    by_cases hpi : p ∈ innerSide c c₀ 1
    · filter_upwards [(isOpen_innerSide c c₀ 1).mem_nhds hpi] with p' hp'
      refine (mdifferentiableAt_const (c := c₀.point 0)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_innerSide c c₀ 1).mem_nhds hp'] with p'' hp''
      exact if_pos hp''
    · obtain ⟨ht', hcl⟩ := hout w (hTQ hw) p hp hpi
      filter_upwards [((oldMap c).open_target.inter isClosed_closure.isOpen_compl).mem_nhds
        ⟨ht', hcl⟩] with p' hp'
      refine (((contMDiffOn_oldMap c).2.contMDiffAt ((oldMap c).open_target.mem_nhds hp'.1))
        |>.mdifferentiableAt (by simp)).congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hp'.2] with p'' hp''
      exact if_neg fun h => hp'' (subset_closure h)
  · rw [points_map, Multiset.mem_map] at hp
    obtain ⟨p', hp', rfl⟩ := hp
    by_cases hpi : p' ∈ innerSide c c₀ 1
    · exact Or.inl (if_pos hpi)
    obtain ⟨ht', hcl⟩ := hout w (hTQ hw) p' hp' hpi
    have hsrc := (oldMap c).map_target ht'
    have hinv := (oldMap c).right_inv ht'
    refine Or.inr ?_
    rw [oldRetract, if_neg hpi]
    refine ⟨fun hL' => hC.notMem_image_inside hbd hR hQ hJ hvc hv hq hnone (hTQ hw) hL'
      (by rwa [hinv]), fun hD => ?_⟩
    obtain ⟨hs, hlt⟩ := hD
    refine hC.notMem_band_inside hbd hR hQ hJ hvc hv hq hnone (hTQ hw) hp' (hinv ▸
      (oldMap_mem_neckBand_iff hsrc).2 ⟨hs, ?_, mem_ball_zero_iff.1 hlt⟩)
    by_contra hle
    exact hpi (hinv ▸ (hC.shrunk.oldMap_mem_innerSide_iff hC.four_mul_le_one hsrc).2
      ⟨hs, by linarith⟩)

/-- **The sum is holomorphic** where its values are in an open set off the set `N`, when the sum is
holomorphic for the structures off `N`. -/
theorem IsNeckCoordinate.eventually_differentiableAt_inside {N : Set AngleTorus}
    (hσ : ∀ z ∈ interior Q, HasHolomorphicSum c₀ O N t c β (J' z))
    (hrep : {z ∈ interior Q | ¬ (points (v z)).Nodup}.Finite)
    {F : ℂ → ℂ} (hFc : ContinuousOn F Q) (hF : ∀ z ∈ Q, AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z))
    {U : Set ℂ} (hU : IsOpen U) (hUN : ∀ w ∈ U, AngleTorus.proj w ∉ N) {z : ℂ}
    (hz : z ∈ interior Q) (hzU : F z ∈ U) : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ F w := by
  have hopen : IsOpen (interior Q ∩ F ⁻¹' U) :=
    (hFc.mono interior_subset).isOpen_inter_preimage isOpen_interior hU
  refine eventually_differentiableAt_of_finite hopen hrep
    (hFc.mono (inter_subset_left.trans interior_subset)) (fun w hw hnd => ?_) ⟨hz, hzU⟩
  have hwQ := interior_subset hw.1
  have hnodup : (points (v w)).Nodup := not_not.1 fun h => hnd ⟨hw.1, h⟩
  have hQn : Q ∈ 𝓝 w := mem_interior_iff_mem_nhds.1 hw.1
  exact (hv w hw.1).differentiableAt_lift (hFc.continuousAt hQn) (eventually_of_mem hQn hF)
    (mdifferentiableAt_torusSum_of_nodup (S := ModelSurface c) hC.contMDiff_pinch hnodup)
    (hσ w hw.1 _ (hC.countP_inside hbd hR hQ hJ hvc hv hq hnone hwQ).1
      (hC.map_oldRetract_inside hbd hR hQ hJ hvc hv hq hnone hwQ) (hF _ hwQ ▸ hUN _ hw.2))

/-- **The sum stays near the cross** where it is of little area and holomorphic off a set which is
near the cross and the puncture. -/
theorem IsNeckCoordinate.near_inside {N : Set AngleTorus}
    (hN : N ⊆ crossNbhd (3 / 4) ∪ (torusCoordinates.coord 0).symm '' closedBall 0 3)
    (hσ : ∀ z ∈ interior Q, HasHolomorphicSum c₀ O N t c β (J' z))
    (hrep : {z ∈ interior Q | ¬ (points (v z)).Nodup}.Finite)
    {F : ℂ → ℂ} (hFc : ContinuousOn F Q) (hF : ∀ z ∈ Q, AngleTorus.proj (F z) =
      torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z))
    (harea : ∫⁻ w in interior Q, ENNReal.ofReal |(fderiv ℝ F w).det| <
      ENNReal.ofReal (Real.pi / 4))
    {z : ℂ} (hz : z ∈ Q) :
    torusSum (pinchMap c (neckFunction c₀ β (t ^ 20))) (v z) ∈ crossNbhd (7 / 8) := by
  rw [← hF z hz]
  refine proj_mem_crossNbhd_of_isCompact hQ hFc (fun w hw hwi => ?_) (fun w hw ⟨m, n, hcell⟩ =>
    hC.eventually_differentiableAt_inside hbd hR hQ hJ hvc hv hq hnone hσ hrep hFc hF
      (isOpen_frameCell m n) (fun w hw h => (hN h).elim (fun h => notMem_frameCell h m n hw)
        (proj_notMem_punctureDisc hw)) hw hcell) harea hz
  rw [hF w hw]
  exact crossNbhd_mono (by norm_num) (hbd w hw hwi).1.near

end FurtherProofs.NeckTriangles

end
