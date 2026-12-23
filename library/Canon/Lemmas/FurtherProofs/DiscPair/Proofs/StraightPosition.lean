/-
A band across the square face is moved to the straight band while the knot stays where it is.
-/
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.Flattening
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.StraightBand
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.StripInSquare
import Canon.Lemmas.FurtherProofs.DiscPair.Proofs.StripSquare

/-!
# Straight bands

Over the square face of a frame of `J` an embedded band joins two opposite sides.  Homeomorphisms of
space that keep the knot carry it to the straight band at the height of these sides.

## Main definitions and results

* `FurtherProofs.DiscPair.straightBand`: the straight bands.
* `FurtherProofs.DiscPair.exists_straightening`.
-/

noncomputable section

open Set Function Topology Diagram Knot Knot.HaydenSundberg

namespace FurtherProofs.DiscPair

/-- The straight band number `i` across the square face. -/
def straightBand (i : Fin 2) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | x 2 = bandHeight i ∧ |squareChart i (vertProj x) 0| ≤ 1 ∧
    |squareChart i (vertProj x) 1| ≤ 1 / 2}

/-- The coordinates shorten all distances by the factor six. -/
theorem dist_squareChart_symm (i : Fin 2) (x y : EuclideanSpace ℝ (Fin 2)) :
    dist ((squareChart i).symm x) ((squareChart i).symm y) = 6 * dist x y := by
  have h0 : ∀ x, (squareChart 0).symm x = !₂[18 - 6 * x 0, 22 + 6 * x 1] := fun x => rfl
  have h1 : ∀ x, (squareChart 1).symm x = !₂[18 + 6 * x 1, 22 + 6 * x 0] := fun x => rfl
  have h6 : (6 : ℝ) = √(6 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq, Fin.sum_univ_two, Fin.sum_univ_two]
  nth_rw 1 [h6]
  rw [← Real.sqrt_mul (by norm_num)]
  congr 1
  simp only [Real.dist_eq, sq_abs]
  revert i
  refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
  · rw [h0, h0]
    simp
    ring
  · rw [h1, h1]
    simp
    ring

/-- A function on a compact set that is embedded in the plane is the restriction of one on the
plane. -/
theorem exists_extension_of_injOn {X : Type*} [TopologicalSpace X] {K : Set X} (hK : IsCompact K)
    {r : X → EuclideanSpace ℝ (Fin 2)} (hr : ContinuousOn r K) (hinj : InjOn r K) {f : X → ℝ}
    (hf : ContinuousOn f K) :
    ∃ g : EuclideanSpace ℝ (Fin 2) → ℝ, Continuous g ∧ ∀ x ∈ K, g (r x) = f x := by
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have he : IsClosedEmbedding (K.domRestrict r) :=
    hr.domRestrict.isClosedEmbedding (injOn_iff_injective.1 hinj)
  obtain ⟨g, hg⟩ := ContinuousMap.exists_extension he ⟨K.domRestrict f, hf.domRestrict⟩
  exact ⟨g, g.continuous, fun x hx => congrArg (fun k => k ⟨x, hx⟩) hg⟩

/-- The points of the plane that lie on the diagram of a frame. -/
def diagramSet (F : Frame knotCode) : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ j, range (F.diagram j)

theorem isCompact_diagramSet (F : Frame knotCode) : IsCompact (diagramSet F) :=
  isCompact_iUnion_range_of_periodic (fun i => (F.diagram.contDiff' i).continuous)
    F.diagram.periodic'

theorem mem_diagramSet {F : Frame knotCode} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ diagramSet F ↔ ∃ j t, F.diagram j t = x := by
  simp only [diagramSet, mem_iUnion, mem_range]

theorem diagram_eq_vertProj (F : Frame knotCode) (j : Fin F.n) (t : ℝ) :
    F.diagram j t = vertProj (F.link j t) :=
  F.isProjectionOf.1 j t

/-- The corners of the square are on the diagram. -/
theorem HasSquareFace.corner_mem {F : Frame knotCode} (hF : HasSquareFace F) (i : Fin 2) {c q : ℝ}
    (hc : |c| = 1) (hq : |q| = 1) : (squareChart i).symm (planePoint c q) ∈ diagramSet F := by
  have key : (squareChart i).symm (planePoint c q) ∈ F.diagram.crossings := by
    have h0 : (squareChart 0).symm (planePoint c q) = !₂[18 - 6 * c, 22 + 6 * q] := rfl
    have h1 : (squareChart 1).symm (planePoint c q) = !₂[18 + 6 * q, 22 + 6 * c] := rfl
    revert i
    refine Fin.forall_fin_two.2 ⟨hF.corner _ ?_ ?_, hF.corner _ ?_ ?_⟩
    all_goals
      first | rw [h0] | rw [h1]
      rcases (abs_eq zero_le_one).1 hc with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 hq with rfl | rfl <;> norm_num
  obtain ⟨j, k, s, t, h, -, -⟩ := key
  exact mem_diagramSet.2 ⟨_, _, h⟩

/-- **Sliding along the sides keeps the knot.**  A homeomorphism of the plane fixes the diagram but
slides points along the two sides that the band `i` joins; with the heights kept it carries the
knot to itself. -/
theorem planeLift_image_carrier {F : Frame knotCode} (hF : HasSquareFace F) (i : Fin 2)
    {χ : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)}
    (hχ : ∀ x ∈ squareChart i '' diagramSet F, χ x = x ∨
      (|x 0| = 1 ∧ |x 1| < 1 ∧ χ x 0 = x 0 ∧ |χ x 1| < 1)) :
    planeLift (((squareChart i).trans χ).trans (squareChart i).symm) '' F.link.carrier =
      F.link.carrier := by
  set a := squareChart i with ha
  set χ' := (a.trans χ).trans a.symm with hχ'
  have haχ : ∀ x, a (χ' x) = χ (a x) := fun x => a.apply_symm_apply _
  have hmem : ∀ j t, a (F.diagram j t) ∈ a '' diagramSet F := fun j t =>
    mem_image_of_mem a (mem_diagramSet.2 ⟨j, t, rfl⟩)
  -- a point of the knot over a side and a point over the image of its projection
  have hside : ∀ j t j' t', F.diagram j' t' = χ' (F.diagram j t) →
      F.link j' t' 2 = F.link j t 2 → planeLift χ' (F.link j t) = F.link j' t' := by
    intro j t j' t' h h2
    refine eq_of_vertProj_eq_of_height_eq ?_ ?_
    · rw [planeLift_apply, vertProj_liftPlane, ← diagram_eq_vertProj, ← diagram_eq_vertProj, h]
    · rw [planeLift_apply, liftPlane_apply_two, h2]
  have hfix : ∀ j t, χ (a (F.diagram j t)) = a (F.diagram j t) →
      planeLift χ' (F.link j t) = F.link j t := fun j t h =>
    hside j t j t (a.injective (by rw [haχ, h])) rfl
  have hcar : ∀ j t, F.link j t ∈ F.link.carrier := fun j t => mem_iUnion.2 ⟨j, mem_range_self t⟩
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    rcases hχ _ (hmem j t) with h | ⟨h0, h1, h2, h3⟩
    · rw [hfix j t h]
      exact hcar j t
    · rw [← haχ] at h2 h3
      obtain ⟨j', t', h4⟩ := hF.exists_eq i (x := χ' (F.diagram j t)) (by rw [← ha, h2, h0]) h3
      rw [hside j t j' t' h4]
      · exact hcar j' t'
      · rw [hF.height_eq i j t h0 h1, hF.height_eq i j' t' (by rw [h4, ← ha, h2, h0])
          (by rw [h4]; exact h3)]
  · intro x hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    by_cases hy : |a (F.diagram j t) 0| = 1 ∧ |a (F.diagram j t) 1| < 1
    · set c := a (F.diagram j t) 0 with hc
      set g : ℝ → ℝ := fun q => χ (planePoint c q) 1 with hg
      have hgc : Continuous g := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
        (χ.continuous.comp (continuous_planePoint.comp (continuous_const.prodMk continuous_id)))
      have hcorner : ∀ q : ℝ, |q| = 1 → g q = q := by
        intro q hq
        have h1 : planePoint c q ∈ a '' diagramSet F :=
          ⟨_, hF.corner_mem i hy.1 hq, a.apply_symm_apply _⟩
        rcases hχ _ h1 with h | ⟨-, h, -⟩
        · exact congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) h
        · exact absurd hq h.ne
      obtain ⟨q, hq, hgq⟩ : a (F.diagram j t) 1 ∈ g '' Icc (-1) 1 := by
        refine intermediate_value_Icc (by norm_num) hgc.continuousOn ?_
        rw [hcorner 1 (by norm_num), hcorner (-1) (by norm_num)]
        exact abs_le.1 hy.2.le
      have hq1 : |q| < 1 := lt_of_le_of_ne (abs_le.2 hq) fun h => by
        have h1 := hy.2
        rw [← hgq, hcorner q h, h] at h1
        exact lt_irrefl _ h1
      obtain ⟨j', t', h'⟩ := hF.exists_eq i (x := a.symm (planePoint c q))
        (by rw [← ha, a.apply_symm_apply]; exact hy.1) (by rw [← ha, a.apply_symm_apply]; exact hq1)
      have h2 : a (F.diagram j' t') = planePoint c q := by rw [h', a.apply_symm_apply]
      have h3 : χ (planePoint c q) = a (F.diagram j t) := by
        have h4 : χ (planePoint c q) 0 = c := by
          rcases hχ _ (h2 ▸ hmem j' t') with h | ⟨-, -, h, -⟩
          · have h5 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) h
            exact h5
          · exact h
        ext k
        fin_cases k
        exacts [h4, hgq]
      refine ⟨F.link j' t', hcar j' t', hside j' t' j t (a.injective ?_) ?_⟩
      · rw [haχ, h2, h3]
      · rw [hF.height_eq i j t hy.1 hy.2, hF.height_eq i j' t' (by rw [← ha, h2]; exact hy.1)
          (by rw [← ha, h2]; exact hq1)]
    · rcases hχ _ (hmem j t) with h | ⟨h0, h1, -⟩
      · exact ⟨F.link j t, hcar j t, hfix j t h⟩
      · exact absurd ⟨h0, h1⟩ hy

/-- An embedded band in the square face that joins two opposite sides is made straight by
homeomorphisms of the plane whose lifts keep the knot. -/
theorem exists_plane_straightening {F : Frame knotCode} (hF : HasSquareFace F) (i : Fin 2)
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hρ : ContinuousOn ρ unitSquare)
    (hinj : InjOn ρ unitSquare) (hin : ∀ z ∈ unitSquare, |z 0| < 1 → ρ z ∈ openSquare)
    (hend : ∀ z ∈ unitSquare, |z 0| = 1 →
      squareChart i (ρ z) 0 = z 0 ∧ |squareChart i (ρ z) 1| < 1) :
    ∃ (χ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)) (C : ℝ),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => χ p.1 p.2) ∧ (∀ x, χ 0 x = x) ∧
      (∀ u x, dist (χ u x) x ≤ C) ∧ (∀ u, planeLift (χ u) '' F.link.carrier = F.link.carrier) ∧
      (fun z => χ 1 (ρ z)) '' unitSquare =
        {x | |squareChart i x 0| ≤ 1 ∧ |squareChart i x 1| ≤ 1 / 2} := by
  set a := squareChart i with ha
  obtain ⟨χ, hχ, hχ0, ⟨C, hC⟩, hχD, hχ1⟩ := exists_isotopy_straight_band
    (D := a '' diagramSet F)
    (by
      rintro _ ⟨x, hx, rfl⟩ h
      obtain ⟨j, t, rfl⟩ := mem_diagramSet.1 hx
      exact hF.notMem j t ((mem_openSquare_iff i _).2 h))
    (fun x h0 h1 => by
      have h2 := hF.eventually_eq i (x := a.symm x) (by rw [← ha, a.apply_symm_apply]; exact h0)
        (by rw [← ha, a.apply_symm_apply]; exact h1)
      filter_upwards [a.symm.continuous.continuousAt.eventually h2] with y hy
      rintro ⟨w, hw, rfl⟩
      obtain ⟨j, t, rfl⟩ := mem_diagramSet.1 hw
      have h3 := hy j t (by rw [a.symm_apply_apply])
      rwa [← ha, a.apply_symm_apply, a.apply_symm_apply] at h3)
    (ρ := fun z => a (ρ z)) (a.continuous.comp_continuousOn hρ)
    (fun z hz w hw h => hinj hz hw (a.injective h))
    (fun z hz h => (mem_openSquare_iff i _).1 (hin z hz h)) hend
  refine ⟨fun u => (a.trans (χ u)).trans a.symm, 6 * C, ?_, fun x => ?_, fun u x => ?_,
    fun u => planeLift_image_carrier hF i (hχD u), ?_⟩
  · exact a.symm.continuous.comp
      (hχ.comp (continuous_fst.prodMk (a.continuous.comp continuous_snd)))
  · change a.symm (χ 0 (a x)) = x
    rw [hχ0, a.symm_apply_apply]
  · change dist (a.symm (χ u (a x))) x ≤ _
    nth_rw 2 [← a.symm_apply_apply x]
    rw [dist_squareChart_symm]
    exact mul_le_mul_of_nonneg_left (hC u _) (by norm_num)
  · have h1 : (fun z => ((a.trans (χ 1)).trans a.symm) (ρ z)) '' unitSquare =
        a.symm '' (χ 1 '' ((fun z => a (ρ z)) '' unitSquare)) := by
      simp only [image_image]
      rfl
    rw [h1, hχ1, a.symm.image_eq_preimage_symm]
    rfl

/-- **Straightening.**  The map `b` of the square into space stands over an embedding `ρ` whose
image lies in the square face and joins two opposite sides, where `b` runs on the knot.
Homeomorphisms of space that keep the knot carry the image of `b` to the straight band. -/
theorem exists_straightening {F : Frame knotCode} (hF : HasSquareFace F) (i : Fin 2)
    {b : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hb : ContinuousOn b unitSquare)
    {ρ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hρ : ContinuousOn ρ unitSquare)
    (hinj : InjOn ρ unitSquare) (hbρ : ∀ z ∈ unitSquare, vertProj (b z) = ρ z)
    (hin : ∀ z ∈ unitSquare, |z 0| < 1 → ρ z ∈ openSquare)
    (hend : ∀ z ∈ unitSquare, |z 0| = 1 →
      squareChart i (ρ z) 0 = z 0 ∧ |squareChart i (ρ z) 1| < 1)
    (hknot : ∀ z ∈ unitSquare, |z 0| = 1 → b z ∈ F.link.carrier) :
    ∃ (X : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)) (C : ℝ),
      Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => X p.1 p.2) ∧ (∀ x, X 0 x = x) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ x, dist (X u x) x ≤ C) ∧
      (∀ u, X u '' F.link.carrier = F.link.carrier) ∧
      X 1 '' (b '' unitSquare) = straightBand i := by
  obtain ⟨χ, C₁, hχ, hχ0, hC₁, hlift, hχ1⟩ := exists_plane_straightening hF i hρ hinj hin hend
  have hχρ := (χ 1).continuous.comp_continuousOn hρ
  -- the heights of the band as a function on the plane
  obtain ⟨s, hs, hsb⟩ := exists_extension_of_injOn isCompact_unitSquare
    (r := fun z => χ 1 (ρ z)) hχρ (fun z hz w hw h => hinj hz hw ((χ 1).injective h))
    (continuous_height.comp_continuousOn hb)
  have hcar : ∀ x ∈ F.link.carrier, vertProj x ∈ diagramSet F := by
    intro x hx
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hx
    exact mem_diagramSet.2 ⟨j, t, diagram_eq_vertProj F j t⟩
  have hsD : ∀ x ∈ (fun z => χ 1 (ρ z)) '' unitSquare, x ∈ diagramSet F → s x = bandHeight i := by
    rintro _ ⟨z, hz, rfl⟩ hx
    rw [hsb z hz]
    obtain ⟨j, t, hjt⟩ := mem_diagramSet.1 hx
    obtain ⟨w, hw, hwj⟩ : F.link j t ∈ planeLift (χ 1) '' F.link.carrier := by
      rw [hlift]
      exact mem_iUnion.2 ⟨j, mem_range_self t⟩
    have hρw : ρ z = vertProj w := by
      have h := congrArg vertProj hwj
      rw [planeLift_apply, vertProj_liftPlane, ← diagram_eq_vertProj, hjt] at h
      exact (χ 1).injective h.symm
    have hz0 : |z 0| = 1 := by
      refine (lt_or_eq_of_le hz.1).resolve_left fun h => ?_
      obtain ⟨j', t', h'⟩ := mem_diagramSet.1 (hcar w hw)
      exact hF.notMem j' t' (by rw [h', ← hρw]; exact hin z hz h)
    obtain ⟨j', t', h'⟩ := mem_iUnion.1 (hknot z hz hz0)
    have h1 : F.diagram j' t' = ρ z := (diagram_eq_vertProj F j' t').trans
      ((congrArg vertProj h').trans (hbρ z hz))
    refine (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h').symm.trans
      (hF.height_eq i j' t' ?_ ?_)
    · rw [h1, (hend z hz hz0).1, hz0]
    · rw [h1]
      exact (hend z hz hz0).2
  obtain ⟨V, C₂, hV, hV0, hC₂, hVD, -, hV1⟩ := exists_flattening
    (isCompact_unitSquare.image_of_continuousOn hχρ) (isCompact_diagramSet F).isClosed hs
    (continuous_const (y := bandHeight i)) hsD
  have hX1 : ∀ z ∈ unitSquare, V 1 (planeLift (χ 1) (b z)) =
      overPoint (χ 1 (ρ z)) (bandHeight i) := by
    intro z hz
    refine Eq.trans (congrArg (V 1) ?_) (hV1 (χ 1 (ρ z)) (mem_image_of_mem _ hz))
    rw [hsb z hz]
    refine eq_of_vertProj_eq_of_height_eq ?_ ?_
    · rw [planeLift_apply, vertProj_liftPlane, vertProj_overPoint, hbρ z hz]
    · rw [planeLift_apply, liftPlane_apply_two, overPoint_two, comp_apply]
  have hY : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) => planeLift (χ p.1) p.2 :=
    continuous_liftPlane (g := fun p : ℝ × EuclideanSpace ℝ (Fin 3) => χ p.1) continuous_snd
      (hχ.comp (continuous_fst.prodMk (continuous_vertProj.comp continuous_snd)))
  refine ⟨fun u => (planeLift (χ u)).trans (V u), C₂ + C₁, hV.comp (continuous_fst.prodMk hY),
    fun x => ?_, fun u hu x => ?_, fun u => ?_, Subset.antisymm ?_ fun y hy => ?_⟩
  · change V 0 (planeLift (χ 0) x) = x
    rw [hV0]
    refine eq_of_vertProj_eq_of_height_eq ?_ (liftPlane_apply_two _ _)
    rw [planeLift_apply, vertProj_liftPlane, hχ0]
  · refine (dist_triangle _ (planeLift (χ u) x) _).trans (add_le_add (hC₂ u hu _) ?_)
    rw [planeLift_apply, dist_liftPlane]
    exact hC₁ u _
  · change (fun x => V u (planeLift (χ u) x)) '' _ = _
    rw [← image_image (V u), hlift]
    refine (image_congr fun x hx => hVD u x (hcar x hx)).trans (image_id' _)
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    change V 1 (planeLift (χ 1) (b z)) ∈ _
    rw [hX1 z hz]
    refine ⟨overPoint_two _ _, ?_⟩
    rw [vertProj_overPoint]
    exact hχ1.subset (mem_image_of_mem _ hz)
  · obtain ⟨z, hz, h2⟩ := hχ1.superset hy.2
    refine ⟨b z, mem_image_of_mem b hz, (hX1 z hz).trans (eq_of_vertProj_eq_of_height_eq ?_ ?_)⟩
    · rw [vertProj_overPoint]
      exact h2
    · rw [overPoint_two, hy.1]

end FurtherProofs.DiscPair

end
