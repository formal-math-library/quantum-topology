/-
The image on the sphere of the class of a filling by parallel cores.
-/
import Canon.Lemmas.Lasagna.Decomposition.HasClass
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Lasagna.HandleClass.StrandSign
import Canon.Lemmas.SingularHomology.LoopSimplex

/-!
# Fillings by cores read on the sphere

Let a filling have one shrunk 0-handle as ball and its surface consist of the rays of a cable and
of points of the handles off their corners.  The reading of the `i`-th handle, shrunk until the
ball is collapsed, takes a value near the north pole once on each ray of the component, with the
sign opposite to its direction.  So it carries the class of the filling to `k⁻ i - k⁺ i` times
that of a fundamental cycle.

## Main results

* `Lasagna.IsHandleMaps.homologyMap_handleReading_of_rays`: the image of the class.
-/

open Set Metric Function Filter Topology Module AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

theorem norm_tubeGap_le_one (T : Knot.Tube L) (i : Fin m)
    (y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ‖tubeGap T i y‖ ≤ 1 := by
  unfold tubeGap
  split_ifs with h
  · rw [norm_smul, Circle.norm_coe, mul_one,
      Real.norm_of_nonneg (sub_nonneg.2 h.choose_spec.1)]
    exact sub_le_self _ (norm_nonneg _)
  · simp

/-- The reading shrunk by `c` collapses the ball of radius `r` when `1 ≤ c (1 - r)`. -/
theorem IsHandleMaps.handleReading_eq_northPole (h : IsHandleMaps o T g η) (i : Fin m) {c r : ℝ}
    (hc : 0 ≤ c) (hcr : 1 ≤ c * (1 - r)) (hr : r ∈ Icc (0 : ℝ) 1)
    {p : EuclideanSpace ℝ (Fin 4)} (hp : ‖p‖ ≤ 1) :
    handleReading T g η i c (g (r • p)) = northPole := by
  obtain ⟨y, hy⟩ : ∃ y : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1,
      p = ‖p‖ • (y : EuclideanSpace ℝ (Fin 4)) := by
    rcases eq_or_ne p 0 with h0 | h0
    · exact ⟨⟨EuclideanSpace.single 0 1, by simp⟩, by simp [h0]⟩
    · exact ⟨⟨‖p‖⁻¹ • p, by simp [norm_smul, h0]⟩,
        (smul_inv_smul₀ (norm_ne_zero_iff.2 h0) p).symm⟩
  set ρ := r * ‖p‖
  have hρr : ρ ≤ r := mul_le_of_le_one_right hr.1 hp
  have hρ : ρ ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg hr.1 (norm_nonneg _), hρr.trans hr.2⟩
  rw [show r • p = ρ • (y : EuclideanSpace ℝ (Fin 4)) by conv_lhs => rw [hy, smul_smul],
    h.handleReading_ball i c hρ, shrink, max_eq_right, zero_div, zero_smul, gapMap_zero]
  have h1 : c * (1 - r) ≤ c * (1 - ρ) := mul_le_mul_of_nonneg_left (by linarith) hc
  rw [abs_of_nonneg (mul_nonneg hc (sub_nonneg.2 hρ.2)), norm_smul, Real.norm_of_nonneg hρ.1]
  nlinarith [norm_tubeGap_le_one T i y, norm_nonneg (tubeGap T i y), hρ.1, hρ.2]

/-- A multiple of the class of a cycle. -/
theorem cycleClass_symm_zsmul {X : Type} [TopologicalSpace X] (N : ℤ) (z : singularChain X 2)
    (hz : singularChainBoundary X 2 z = 0) :
    cycleClass ℤ (singularChainComplexB ℤ X) 2
        ((singularChainLinearEquivFinsupp ℤ X 2).symm (N • z)) =
      N • cycleClass ℤ (singularChainComplexB ℤ X) 2
        ((singularChainLinearEquivFinsupp ℤ X 2).symm z) := by
  have h1 := isCycle_singularChainLinearEquivFinsupp_symm z hz
  have h2 := isCycle_singularChainLinearEquivFinsupp_symm (N • z) (by rw [map_zsmul, hz, smul_zero])
  rw [cycleClass_of_isCycle ℤ 2 _ h1, cycleClass_of_isCycle ℤ 2 _ h2]
  set u : LinearMap.ker ((singularChainComplexB ℤ X).sc 2).g.hom :=
    ⟨(singularChainLinearEquivFinsupp ℤ X 2).symm z, h1⟩ with hu
  refine (congrArg _ (congrArg _ (show _ = N • u from
    Subtype.ext (map_zsmul (singularChainLinearEquivFinsupp ℤ X 2).symm N z)))).trans ?_
  exact (congrArg _ (map_zsmul _ N u)).trans (map_zsmul _ N _)

variable [T2Space W] {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- **The class of a filling by cores, read by a handle.**  If the surface of a filling with the
ball `g (r B)` consists of the rays of the cable and of a compact set of points of the handles off
their corners, the reading of the `i`-th handle carries its class to `k⁻ i - k⁺ i` times the
class of the sphere. -/
theorem IsHandleMaps.homologyMap_handleReading_of_rays (h : IsHandleMaps o T g η)
    {o' : Manifold.Orientation (𝓡 2) S2}
    (ho' : ∀ u : ℂ, u ≠ 0 → ‖u‖ < 2 → planeOrientation.PreservesAt o' planeCollapse u)
    {μ : singularChain S2 2} (hμ : Manifold.IsFundamentalCycle o' μ)
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k} {r : ℝ}
    (hr : r ∈ Ioo (0 : ℝ) 1)
    (hball : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p))
    {D : Set W} (hDc : IsCompact D)
    (hD : ∀ x ∈ D, ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
      η i q = x ∧ (‖q.1‖ < 1 ∨ ‖q.2‖ < 1))
    (hcar : F.surface.carrier = strandRays T g k r ∪ D)
    {x : (singularHomologyB ℤ 2).obj (TopCat.of W)} (hx : F.HasClass x) (i : Fin m) :
    (HomologicalComplex.homologyMap (singularChainMap ℤ (h.handleReadingMap i 1)) 2).hom x =
      ((k.2 i : ℤ) - k.1 i) • cycleClass ℤ (singularChainComplexB ℤ S2) 2
        ((singularChainLinearEquivFinsupp ℤ S2 2).symm μ) := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S2 := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Nat.cast_one, ← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _ zero_le_one)
  have hD' : ∀ x ∈ D, ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1, η i q = x :=
    fun x hx => let ⟨i, q, hq, e, _⟩ := hD x hx; ⟨i, q, hq, e⟩
  obtain ⟨S, _, _, _, _, _, oS, j, z, d, hj, hinj, hrange, hfr, hz, hd, hcyc, rfl⟩ := hx
  change singularChainBoundary W 2 (singularChainPush 2 j z + d) = 0 at hcyc
  change (HomologicalComplex.homologyMap (singularChainMap ℤ (h.handleReadingMap i 1)) 2).hom
    (cycleClass ℤ _ 2 (complexChain (singularChainPush 2 j z + d))) = _
  have hrange' : range j = strandRays T g k r ∪ D := hrange.trans hcar
  set c := 1 / (1 - r)
  have hcr : c * (1 - r) = 1 := one_div_mul_cancel (by linarith [hr.2])
  have hc : 0 ≤ c := div_nonneg zero_le_one (by linarith [hr.2])
  set f : C(W, S2) := h.handleReadingMap i c with hf
  -- the value near the north pole
  set Di := D ∩ η i '' (closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1)
  have hK : IsClosed (f '' Di) :=
    ((hDc.inter (((isCompact_closedBall 0 1).prod (isCompact_closedBall 0 1)).image_of_continuousOn
      (h.continuousOn_handle i))).image f.continuous).isClosed
  have hnorth : northPole ∉ f '' Di := by
    rintro ⟨_, ⟨hy, q, hq, rfl⟩, e⟩
    obtain ⟨i', q', hq', e', hlt⟩ := hD _ hy
    obtain ⟨rfl, rfl⟩ := (h.handle_eq_handle_iff hq' hq).1 e'
    change handleReading T g η i' c (η i' q') = northPole at e
    rw [h.handleReading_handle i' c hq'] at e
    refine planeCollapse_ne_northPole ?_ e
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have h1 := mem_closedBall_zero_iff.1 hq'.1
    have h2 := mem_closedBall_zero_iff.1 hq'.2
    rcases hlt with hl | hl <;> nlinarith [norm_nonneg q'.2, norm_nonneg q'.1]
  have hg1 : ∀ᶠ R in 𝓝[<] (2 : ℝ), 1 < R :=
    eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds one_lt_two)
  have hg2 : ∀ᶠ R in 𝓝[<] (2 : ℝ), planeCollapse ((R : ℝ) : ℂ) ∈ (f '' Di)ᶜ := by
    refine eventually_nhdsWithin_of_eventually_nhds
      ((planeCollapse.continuous.comp Complex.continuous_ofReal).continuousAt.preimage_mem_nhds
        (hK.isOpen_compl.mem_nhds ?_))
    show planeCollapse ((2 : ℝ) : ℂ) ∉ f '' Di
    rwa [planeCollapse_of_two_le (by simp)]
  have hg3 : ∀ᶠ R in 𝓝[<] (2 : ℝ), ∀ a : Strand k, 1 + ‖a.point‖ < R :=
    eventually_all.2 fun a => eventually_nhdsWithin_of_eventually_nhds
      (eventually_gt_nhds (by linarith [(Strand.norm_point_lt a)]))
  obtain ⟨R, ⟨hR1, hRK, hRa⟩, hR2⟩ :=
    ((hg1.and (hg2.and hg3)).and self_mem_nhdsWithin).exists
  have hR2' : R < 2 := hR2
  have hRn : ‖(R : ℂ)‖ < 2 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hR1.le)]
    exact hR2'
  set q := planeCollapse (R : ℂ) with hq
  have hqN : q ≠ northPole := planeCollapse_ne_northPole hRn
  -- the points over it
  let ρ : Strand k → ℝ := fun a => (2 + c - R) / (1 - ‖a.point‖ + c)
  have hden : ∀ a : Strand k, 0 < 1 - ‖a.point‖ + c := fun a => by
    linarith [(Strand.norm_point_lt a)]
  have hρ : ∀ a, ρ a ∈ Ico r 1 := fun a => by
    refine ⟨(le_div_iff₀ (hden a)).2 ?_, (div_lt_one (hden a)).2 (by linarith [hRa a])⟩
    nlinarith [norm_nonneg a.point, (Strand.norm_point_lt a), hr.1, hr.2]
  have hρR : ∀ (a : Strand k) (σ : ℝ), shellRadius a.point c σ = R ↔ σ = ρ a := fun a σ => by
    show _ ↔ σ = (2 + c - R) / (1 - ‖a.point‖ + c)
    rw [eq_div_iff (hden a).ne', shellRadius]
    constructor <;> intro e <;> linarith
  let ι := {a : Strand k // a.1 = i}
  have hx : ∀ a : ι, g (ρ a.1 • (T a.1.1 (0, a.1.point) : EuclideanSpace ℝ (Fin 4))) ∈ range j :=
    fun a => hrange'.symm.subset (Or.inl ⟨a.1, 0, ρ a.1, ⟨(hρ a.1).1, (hρ a.1).2.le⟩, rfl⟩)
  choose xs hxs using hx
  have hIcc : ∀ a : Strand k, ρ a ∈ Icc (0 : ℝ) 1 := fun a =>
    ⟨hr.1.le.trans (hρ a).1, (hρ a).2.le⟩
  have hfx : ∀ a : ι, f.comp j (xs a) = q := by
    rintro ⟨a, rfl⟩
    show handleReading T g η a.1 c (j (xs ⟨a, rfl⟩)) = q
    rw [hxs, h.handleReading_cone a.1 hc (hIcc a) (Strand.norm_point_lt a).le]
    have hrad : 2 - ρ a * (1 - ‖a.point‖) + c * (1 - ρ a) = R := (hρR a (ρ a)).2 rfl
    rw [hrad, Circle.exp_zero, Circle.coe_one, Complex.real_smul, mul_one]
  have hxinj : Injective xs := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    have e1 := congrArg j e
    rw [hxs, hxs] at e1
    have e2 := h.injOn_ball (mem_closedBall_zero_iff.2 (IsHandleMaps.norm_smul_le_one (hIcc a) _))
      (mem_closedBall_zero_iff.2 (IsHandleMaps.norm_smul_le_one (hIcc b) _)) e1
    have e3 := congrArg norm e2
    simp only [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (hIcc _).1] at e3
    rw [← e3] at e2
    obtain ⟨hab, hp, -⟩ := T.injective (Subtype.ext (smul_right_injective _
      (hr.1.trans_le (hρ a).1).ne' e2))
    exact Subtype.ext (Strand.point_injective hab hp)
  have hpre : ∀ s, f.comp j s = q → s ∈ range xs := fun s hs => by
    change handleReading T g η i c (j s) = q at hs
    rcases hrange'.subset (mem_range_self s) with ⟨b, t, σ, hσ, hb⟩ | hsD
    · have hσ' : σ ∈ Icc (0 : ℝ) 1 := ⟨hr.1.le.trans hσ.1, hσ.2⟩
      rw [hb] at hs
      rcases eq_or_ne b.1 i with rfl | hbi
      · rw [h.handleReading_cone b.1 hc hσ' (Strand.norm_point_lt b).le] at hs
        have e := eq_of_planeCollapse_eq hRn (hs.trans hq)
        have hpos := shellRadius_pos (p := b.point) hc hσ'
        have en := congrArg norm e
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg
          (show 0 ≤ 2 - σ * (1 - ‖b.point‖) + c * (1 - σ) from hpos.le), Complex.norm_real,
          Real.norm_of_nonneg (zero_le_one.trans hR1.le)] at en
        obtain rfl : σ = ρ b := (hρR b σ).1 en
        rw [show 2 - ρ b * (1 - ‖b.point‖) + c * (1 - ρ b) = R from en, Complex.real_smul] at e
        have et : Circle.exp t = Circle.exp 0 := by
          rw [Circle.exp_zero]
          apply Circle.ext
          rw [Circle.coe_one]
          exact mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by linarith : R ≠ 0))
            (e.trans (mul_one _).symm)
        refine ⟨⟨b, rfl⟩, hinj ?_⟩
        rw [hxs, hb]
        congr 3
        exact T.apply_eq_iff.2 ⟨rfl, rfl, by
          obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 et.symm
          exact ⟨n, by linarith⟩⟩
      · refine absurd hs ?_
        rw [h.handleReading_ball i c hσ', tubeGap_apply_of_ne T hbi, smul_zero,
          shrink_zero_right, gapMap_zero]
        exact hqN.symm
    · obtain ⟨i', q', hq', e', -⟩ := hD _ hsD
      rcases eq_or_ne i' i with rfl | hne
      · exact absurd ⟨j s, ⟨hsD, q', hq', e'⟩, hs⟩ hRK
      · rw [← e', h.handleReading_handle_of_ne hne c hq'] at hs
        exact absurd hs hqN.symm
  -- they lie off the ball
  have hoff : ∀ y ∈ ⋃ l, (F.ball l).image, f y ≠ q := by
    intro y hy e
    obtain ⟨l, p, hp, rfl⟩ := mem_iUnion.1 hy
    obtain rfl : l = 0 := Subsingleton.elim _ _
    rw [hball p hp] at e
    exact hqN (e.symm.trans (h.handleReading_eq_northPole i hc hcr.ge ⟨hr.1.le, hr.2.le⟩
      (mem_closedBall_zero_iff.1 hp)))
  have hbd : MapsTo j ((𝓡∂ 2).boundary S) (⋃ l, (F.ball l).image) :=
    F.mapsTo_boundary_balls hj hinj (F.surface.injective_mfderiv_of_frames hfr) hrange
  have hint : ∀ a, (𝓡∂ 2).IsInteriorPoint (xs a) := fun a =>
    ((𝓡∂ 2).isInteriorPoint_or_isBoundaryPoint (xs a)).resolve_right fun hb =>
      hoff _ (hbd hb) (hfx a)
  have hzb : singularChainBoundary S 2 z ∈ singularChainsIn S (range xs)ᶜ (2 - 1) :=
    singularChainsIn_mono (fun s hs ⟨a, ha⟩ => hoff _ (hbd (ha ▸ hs)) (hfx a)) _ hz.2.1
  have hzx : ∀ a, Manifold.IsLocalCycleAt oS z (xs a) := fun a =>
    (Manifold.isFundamentalCycle_iff.1 hz).2.2 _ (hint a)
  let ε : ι → ℤ := fun a => if a.1.direction = 1 then -1 else 1
  have hray : ∀ a : ι, ContMDiffAt (𝓡∂ 2) (𝓡 2) ∞ (f.comp j) (xs a) ∧
      oS.PreservesAt (a.1.readOrientation o') (f.comp j) (xs a) := by
    rintro ⟨a, rfl⟩
    exact h.preservesAt_handleReading_ray ho' hr hball hD' hj hinj hfr hrange' a hc (hρ a)
      (((hρR a _).2 rfl).trans_lt hR2') (hxs _)
  have hε : ∀ a, ε a = 1 ∧ oS.PreservesAt o' (f.comp j) (xs a) ∨
      ε a = -1 ∧ oS.PreservesAt (-o') (f.comp j) (xs a) := fun a => by
    have := (hray a).2
    unfold Strand.readOrientation at this
    simp only [ε]
    split_ifs at this ⊢ with hdir
    · exact Or.inr ⟨rfl, this⟩
    · exact Or.inl ⟨rfl, this⟩
  have hlocal := Manifold.homologousRel_push_sum_signs (o := oS) (o' := o')
    finrank_euclideanSpace_fin finrank_euclideanSpace_fin hxinj hint hzb hzx (f.comp j)
    BoundarylessManifold.isInteriorPoint hfx hpre
    (fun a => (hray a).1.mdifferentiableAt (by simp)) hε (hμ.2.2 q BoundarylessManifold.isInteriorPoint)
  have hN : ∑ a, ε a = (k.2 i : ℤ) - k.1 i := by
    rw [← (Equiv.sigmaSubtype i).symm.sum_comp, Fintype.sum_sum_type]
    norm_num [ε, Strand.direction, Equiv.sigmaSubtype]
    ring
  rw [hN] at hlocal
  have hrel : HomologousRel {q}ᶜ (singularChainPush 2 f (singularChainPush 2 j z + d))
      (((k.2 i : ℤ) - k.1 i) • μ) := by
    rw [map_add, ← singularChainPush_comp]
    have := hlocal.add (HomologousRel.of_mem (singularChainPush_mem_singularChainsIn 2 f
      (S := ⋃ l, (F.ball l).image) (T := {q}ᶜ) hoff hd))
    rwa [add_zero] at this
  have hcyc' : singularChainBoundary S2 2 (singularChainPush 2 f (singularChainPush 2 j z + d))
      = 0 := by rw [singularChainBoundary_singularChainPush, hcyc, map_zero]
  obtain ⟨w, hw⟩ := hμ.cycleClass_eq_zsmul_of_homologousRel hcyc' hrel
  rw [homologyMap_singularChainMap_eq_of_homotopic ℤ (h.homotopic_handleReadingMap i 1 c),
    complexChain_eq, homologyMap_cycleClass_symm _ _ hcyc,
    (cycleClass_symm_eq_iff _ _ hcyc' (by rw [map_zsmul, hμ.boundary_eq_zero, smul_zero])).2
      ⟨w, hw⟩, cycleClass_symm_zsmul _ _ hμ.boundary_eq_zero]

end Lasagna

end
