/-
The coordinates of the cores on the second homology of a 2-handlebody.
-/
import Canon.Lasagna.HandleCoordinates
import Canon.Lemmas.Lasagna.Decomposition.Handlebody
import Canon.Lemmas.Lasagna.HandleClass.CoreClass
import Canon.Lemmas.Lasagna.TwoHandle.Cores
import Canon.Lemmas.Lasagna.TwoHandle.HandleChart
import Canon.Lemmas.Manifold.FundamentalCycleClosed

/-!
# The coordinates of the cores

The degrees of the readings of the handles are coordinates on `H₂(W; ℤ)`: they are `k⁺ - k⁻` on
every filling by parallel cores with these multiplicities, so their joint map is onto as soon as
each core has such a filling, and a map of `ℤᵐ` onto itself is one to one.

## Main results

* `Lasagna.IsHandleMaps.exists_coordinates`: the coordinates, on all fillings made of rays and of
  points of the handles off their corners.
* `Lasagna.IsHandleMaps.exists_isHandleCoordinates`: they are handle coordinates, and they count
  also the flat cores of a handle chart.
-/

open Set Metric Function Filter Topology Module AlgebraicTopology CategoryTheory
open scoped Manifold ContDiff

noncomputable section

namespace Lasagna

/-- A fundamental cycle of the sphere gives a coordinate of its second homology. -/
theorem exists_sphereDegree {o' : Manifold.Orientation (𝓡 2) S2} {μ : singularChain S2 2}
    (hμ : Manifold.IsFundamentalCycle o' μ) :
    ∃ ℓ : (singularChainComplexB ℤ S2).homology 2 →ₗ[ℤ] ℤ,
      ℓ (cycleClass ℤ (singularChainComplexB ℤ S2) 2
        ((singularChainLinearEquivFinsupp ℤ S2 2).symm μ)) = 1 := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : ConnectedSpace S2 := isConnected_iff_connectedSpace.1 (isConnected_sphere
    (by rw [← Nat.cast_one, ← finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) _
    zero_le_one)
  obtain ⟨f⟩ := nonempty_singularHomology_sphere_linearEquiv (R := ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (d := 2) (by norm_num)
  let e : (singularChainComplexB ℤ S2).homology 2 ≃ₗ[ℤ] ℤ := f.trans ULift.moduleEquiv
  set γ := cycleClass ℤ (singularChainComplexB ℤ S2) 2
    ((singularChainLinearEquivFinsupp ℤ S2 2).symm μ) with hγ
  obtain ⟨w, hw⟩ := (ModuleCat.epi_iff_surjective
    ((singularChainComplexB ℤ S2).homologyπ 2)).1 inferInstance (e.symm 1)
  obtain ⟨u, rfl⟩ : ∃ u : LinearMap.ker ((singularChainComplexB ℤ S2).sc 2).g.hom,
      ((singularChainComplexB ℤ S2).sc 2).moduleCatCyclesIso.inv.hom u = w :=
    ((singularChainComplexB ℤ S2).sc 2).moduleCatCyclesIso.symm.toLinearEquiv.surjective w
  set z := singularChainLinearEquivFinsupp ℤ S2 2 u.1
  have hu : cycleClass ℤ (singularChainComplexB ℤ S2) 2 u.1 = e.symm 1 := by
    exact (cycleClass_of_isCycle (K := singularChainComplexB ℤ S2) ℤ 2 u.1 u.2).trans hw
  have hz : singularChainBoundary S2 2 z = 0 := by
    have h1 := LinearMap.congr_fun
      (singularChainBoundary_comp_singularChainLinearEquivFinsupp (X := S2) 1) u.1
    have h2 : ((singularChainComplexB ℤ S2).d 2 1).hom u.1 = 0 :=
      (isCycle_succ_iff (K := singularChainComplexB ℤ S2) ℤ 1 u.1).1 u.2
    exact h1.trans ((congrArg (singularChainLinearEquivFinsupp ℤ S2 1) h2).trans (map_zero _))
  obtain ⟨n, v, hv⟩ := hμ.exists_boundary_eq_sub_zsmul hz
  have hn : e.symm 1 = n • γ := by
    have h1 := (cycleClass_symm_eq_iff _ _ hz
      (by rw [map_zsmul, hμ.boundary_eq_zero, smul_zero])).2 ⟨v, hv⟩
    rw [cycleClass_symm_zsmul n μ hμ.boundary_eq_zero, ← hγ] at h1
    exact (hu.symm.trans (congrArg (cycleClass ℤ (singularChainComplexB ℤ S2) 2)
      ((singularChainLinearEquivFinsupp ℤ S2 2).symm_apply_apply u.1).symm)).trans h1
  refine ⟨n • e.toLinearMap, ?_⟩
  rw [LinearMap.smul_apply, ← map_zsmul, ← hn]
  exact e.apply_symm_apply 1

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W} {T : Knot.Tube L}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

/-- The surface of the filling `F` has the ball `g (r B)` and consists of the rays of the cable
and of a compact set of points of the handles off their corners. -/
def IsRayFilling (T : Knot.Tube L) (g : EuclideanSpace ℝ (Fin 4) → W)
    (η : Fin m → ℂ × ℂ → W) {k : (Fin m → ℕ) × (Fin m → ℕ)}
    (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k) : Prop :=
  ∃ r ∈ Ioo (0 : ℝ) 1,
    (∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1, (F.ball 0).toFun p = g (r • p)) ∧
    ∃ D : Set W, IsCompact D ∧
      (∀ x ∈ D, ∃ i, ∃ q ∈ closedBall (0 : ℂ) 1 ×ˢ closedBall (0 : ℂ) 1,
        η i q = x ∧ (‖q.1‖ < 1 ∨ ‖q.2‖ < 1)) ∧
      F.surface.carrier = strandRays T g k r ∪ D

/-- **Coordinates of the cores.**  If every core, directed like its component, has a ray filling,
there is an isomorphism `H₂(W) ≅ ℤᵐ` which takes the class of every ray filling to `k⁺ - k⁻`. -/
theorem IsHandleMaps.exists_coordinates (h : IsHandleMaps o T g η)
    (hex : ∀ i : Fin m, ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W)
      fun _ : Fin 1 => cable T (Pi.single i 1, 0), IsRayFilling T g η F) :
    ∃ κ : (singularHomologyB ℤ 2).obj (TopCat.of W) ≃ₗ[ℤ] (Fin m → ℤ),
      ∀ (k : (Fin m → ℕ) × (Fin m → ℕ))
        (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k) x,
        IsRayFilling T g η F → F.HasClass x → κ x = fun i => (k.1 i : ℤ) - k.2 i := by
  classical
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨o', ho'⟩ := exists_collapseOrientation
  obtain ⟨μ, hμ⟩ := Manifold.exists_isFundamentalCycle_of_compactSpace o'
    (n := 2) finrank_euclideanSpace_fin
  obtain ⟨ℓ, hℓ⟩ := exists_sphereDegree hμ
  let κ₀ : (singularHomologyB ℤ 2).obj (TopCat.of W) →ₗ[ℤ] (Fin m → ℤ) :=
    LinearMap.pi fun i => -(ℓ.comp
      (HomologicalComplex.homologyMap (singularChainMap ℤ (h.handleReadingMap i 1)) 2).hom)
  have hκ₀ : ∀ (k : (Fin m → ℕ) × (Fin m → ℕ))
      (F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k) x,
      IsRayFilling T g η F → F.HasClass x → κ₀ x = fun i => (k.1 i : ℤ) - k.2 i := by
    rintro k F x ⟨r, hr, hball, D, hDc, hD, hcar⟩ hx
    funext i
    show -ℓ _ = _
    rw [h.homologyMap_handleReading_of_rays ho' hμ hr hball hDc hD hcar hx i, map_zsmul, hℓ,
      smul_eq_mul, mul_one, neg_sub]
  have hsurj : Surjective κ₀ := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← (Pi.basisFun ℤ (Fin m)).span_eq,
      Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    obtain ⟨F, hF⟩ := hex i
    obtain ⟨x, hx⟩ := F.exists_hasClass
    refine ⟨x, (hκ₀ _ F x hF hx).trans ?_⟩
    funext l
    rcases eq_or_ne l i with rfl | hl
    · simp [Pi.basisFun_apply]
    · simp [Pi.basisFun_apply, hl]
  obtain ⟨φ, hφ⟩ := id h
  obtain ⟨e⟩ := Kirby.nonempty_homologyTwo_twoHandlebody (o := o)
    (L := ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩)
    ⟨inferInstance, T, fun _ => rfl, φ, g, η, hφ⟩
  have hbij : Bijective κ₀ := by
    refine ⟨?_, hsurj⟩
    have hi := OrzechProperty.injective_of_surjective_endomorphism
      (κ₀.comp e.symm.toLinearMap) (hsurj.comp e.symm.surjective)
    intro x y hxy
    apply e.injective
    apply hi
    simpa using hxy
  exact ⟨LinearEquiv.ofBijective κ₀ hbij, hκ₀⟩

/-- A filling by parallel cores is a ray filling. -/
theorem IsHandleMaps.isRayFilling_of_isCoreFilling (h : IsHandleMaps o T g η)
    {k : (Fin m → ℕ) × (Fin m → ℕ)}
    {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hF : IsCoreFilling g η T F) : IsRayFilling T g η F := by
  obtain ⟨-, r, hr, hball, z, ⟨δ, hδ, hzc, -, hzd⟩, hcar⟩ := isCoreFilling_iff_of_empty.1 hF
  have hlt : ∀ a, ∀ w ∈ closedBall (0 : ℂ) 1, ‖z a w‖ < 1 := fun a w hw => by
    linarith [norm_le_insert' (z a w) a.point, hzd a w hw, hδ.2.1 a]
  refine ⟨r, hr, hball, {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)},
    ?_, ?_, hcar⟩
  · have : {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = η a.1 (w, z a w)} =
        ⋃ a : Strand k, (fun w => η a.1 (w, z a w)) '' closedBall (0 : ℂ) 1 := by
      ext x; simp [eq_comm]
    rw [this]
    exact isCompact_iUnion fun a => (isCompact_closedBall 0 1).image_of_continuousOn
      ((h.continuousOn_handle a.1).comp (continuousOn_id.prodMk (hzc a).1) fun w hw =>
        ⟨hw, mem_closedBall_zero_iff.2 (hlt a w hw).le⟩)
  · rintro _ ⟨a, w, hw, rfl⟩
    exact ⟨a.1, (w, z a w), ⟨hw, mem_closedBall_zero_iff.2 (hlt a w hw).le⟩, rfl,
      Or.inr (hlt a w hw)⟩

/-- The flat cores of a handle chart make a ray filling. -/
theorem HandleChart.isRayFilling_of_isCores (h : IsHandleMaps o T g η)
    (H : HandleChart o g η T) {k : (Fin m → ℕ) × (Fin m → ℕ)} {r : ℝ}
    {C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k}
    (hC : H.IsCores r C) : IsRayFilling T g η C := by
  obtain ⟨hr, hball, hcar, -, -⟩ := hC
  have hp : ∀ a : Strand k, ‖a.point‖ < 1 := fun a => (Strand.norm_point_lt a)
  have hdom : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 1 → (w, a.point) ∈ handleDomain := fun a w hw =>
    ⟨mem_ball_zero_iff.2 (hw.trans_lt one_lt_two), mem_ball_zero_iff.2 (hp a)⟩
  refine ⟨r, hr, hball, {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = H a.1 (w, a.point)},
    ?_, ?_, ?_⟩
  · have : {x | ∃ a : Strand k, ∃ w ∈ closedBall (0 : ℂ) 1, x = H a.1 (w, a.point)} =
        ⋃ a : Strand k, (fun w => H a.1 (w, a.point)) '' closedBall (0 : ℂ) 1 := by
      ext x; simp [eq_comm]
    rw [this]
    exact isCompact_iUnion fun a => (isCompact_closedBall 0 1).image_of_continuousOn fun w hw =>
      ((H.isLocalDiffeomorphAt' a.1 _ (hdom a w (mem_closedBall_zero_iff.1 hw))).contMDiffAt
        |>.continuousAt.comp (f := fun u : ℂ => (u, a.point)) (x := w)
          (continuousAt_id.prodMk continuousAt_const)).continuousWithinAt
  · rintro _ ⟨a, w, hw, rfl⟩
    have hw' := mem_closedBall_zero_iff.1 hw
    obtain ⟨q, hq, hqe⟩ := H.mem_handle' a.1 w a.point hw' (hp a)
    refine ⟨a.1, q, hq, hqe, ?_⟩
    by_contra hne
    simp only [not_or, not_lt] at hne
    have hq1 : ‖q.1‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hq.1) hne.1
    have hq2 : ‖q.2‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hq.2) hne.2
    rcases hw'.lt_or_eq with hlt | heq
    · -- a corner is a limit of points of the open 0-handle
      set x : EuclideanSpace ℝ (Fin 4) := ↑(T a.1 (Complex.arg q.1, q.2))
      have hx : g x = H a.1 (w, a.point) := by
        rw [← hqe]
        refine (h.ball_eq_handle_iff ?_ hq).2 ⟨hq1, rfl⟩
        exact (norm_eq_of_mem_sphere (T a.1 (Complex.arg q.1, q.2))).le
      obtain ⟨Φ, hmem, hΦ⟩ := H.isLocalDiffeomorphAt' a.1 _ (hdom a w hw')
      have hU : H a.1 '' ((ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∩ Φ.source) ∈ 𝓝 (g x) := by
        rw [hx]
        have he : H a.1 '' ((ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∩ Φ.source) =
            Φ '' ((ball (0 : ℂ) 1 ×ˢ ball (0 : ℂ) 1) ∩ Φ.source) :=
          image_congr fun y hy => hΦ hy.2
        rw [he, hΦ hmem]
        exact (Φ.toOpenPartialHomeomorph.isOpen_image_of_subset_source
          ((isOpen_ball.prod isOpen_ball).inter Φ.open_source) inter_subset_right).mem_nhds
          ⟨_, ⟨⟨mem_ball_zero_iff.2 hlt, mem_ball_zero_iff.2 (hp a)⟩, hmem⟩, rfl⟩
      have hlim : Tendsto (fun σ : ℝ => g (σ • x)) (𝓝[<] 1) (𝓝 (g x)) := by
        have hxb : ‖x‖ = 1 := norm_eq_of_mem_sphere _
        have h1 : Tendsto (fun σ : ℝ => σ • x) (𝓝[<] 1) (𝓝[closedBall 0 1] x) := by
          refine tendsto_nhdsWithin_iff.2 ⟨((continuous_id.smul continuous_const : Continuous fun σ : ℝ => σ • x).tendsto' 1 x
            (one_smul ℝ x)).mono_left nhdsWithin_le_nhds, ?_⟩
          filter_upwards [Ioo_mem_nhdsLT (zero_lt_one (α := ℝ))] with σ hσ
          rw [mem_closedBall_zero_iff, norm_smul, hxb, mul_one, Real.norm_of_nonneg hσ.1.le]
          exact hσ.2.le
        exact (h.continuousOn_ball x (mem_closedBall_zero_iff.2 hxb.le)).tendsto.comp h1
      obtain ⟨σ, hσU, hσ⟩ :=
        ((hlim.eventually hU).and (Ioo_mem_nhdsLT (zero_lt_one (α := ℝ)))).exists
      obtain ⟨y, ⟨hy, -⟩, he⟩ := hσU
      refine H.notMem_ball' a.1 y.1 y.2 (mem_ball_zero_iff.1 hy.1).le (mem_ball_zero_iff.1 hy.2)
        ⟨σ • x, ?_, he.symm⟩
      rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
        Real.norm_of_nonneg hσ.1.le]
      exact hσ.2
    · have e := (H.eq_radial' a.1 w a.point heq.ge (heq.trans_lt one_lt_two) (hp a))
      rw [heq, show (2 : ℝ) - 1 = 1 by norm_num, one_smul, ← hqe] at e
      have e' := ((h.ball_eq_handle_iff (norm_eq_of_mem_sphere _).le hq).1 e.symm).2
      have := (T.injective (Subtype.ext e')).2.1
      exact (hp a).ne (this ▸ hq2)
  · rw [hcar]
    ext x
    constructor
    · rintro ⟨a, w, hw, rfl⟩
      rcases le_or_gt ‖w‖ 1 with h1 | h1
      · exact Or.inr ⟨a, w, mem_closedBall_zero_iff.2 h1, rfl⟩
      · exact Or.inl ⟨a, Complex.arg w, 2 - ‖w‖, ⟨by linarith, by linarith⟩,
          H.eq_radial' a.1 w a.point h1.le (by linarith [hr.1]) (hp a)⟩
    · rintro (⟨a, t, ρ, hρ, rfl⟩ | ⟨a, w, hw, rfl⟩)
      · refine ⟨a, ((2 - ρ : ℝ) : ℂ) * (Circle.exp t : ℂ), ?_, ?_⟩
        · rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hρ.2])]
          linarith [hρ.1]
        · have hn : ‖((2 - ρ : ℝ) : ℂ) * (Circle.exp t : ℂ)‖ = 2 - ρ := by
            rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hρ.2])]
          rw [H.eq_radial' a.1 _ a.point (by rw [hn]; linarith [hρ.2])
            (by rw [hn]; linarith [hρ.1, hr.1]) (hp a), hn, sub_sub_cancel,
            Complex.arg_real_mul _ (by linarith [hρ.2]), T.apply_arg_exp]
      · exact ⟨a, w, (mem_closedBall_zero_iff.1 hw).trans (by linarith [hr.2]), rfl⟩

/-- **The coordinates of the handle cores.**  There are handle coordinates, and they count also
the flat cores of every handle chart. -/
theorem IsHandleMaps.exists_isHandleCoordinates (h : IsHandleMaps o T g η) :
    ∃ κ, IsHandleCoordinates o g η T κ ∧
      ∀ (H : HandleChart o g η T) (k : (Fin m → ℕ) × (Fin m → ℕ)) (r : ℝ)
        (C : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun _ : Fin 1 => cable T k) x,
        H.IsCores r C → C.HasClass x → κ x = fun i => (k.1 i : ℤ) - k.2 i := by
  have hex : ∀ k : (Fin m → ℕ) × (Fin m → ℕ),
      ∃ F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) (fun _ : Fin 1 => cable T k),
        IsCoreFilling g η T F := fun k =>
    let ⟨_, F, _, hF⟩ := h.exists_isCoreFilling k (r := 1 / 2) ⟨by norm_num, by norm_num⟩
    ⟨F, hF⟩
  obtain ⟨κ, hκ⟩ := h.exists_coordinates fun i =>
    let ⟨F, hF⟩ := hex _
    ⟨F, h.isRayFilling_of_isCoreFilling hF⟩
  refine ⟨κ, ⟨h, fun k => ?_,
      fun k F x hF hx => hκ k F x (h.isRayFilling_of_isCoreFilling hF) hx⟩,
    fun H k r C x hC hx => hκ k C x (H.isRayFilling_of_isCores h hC) hx⟩
  obtain ⟨F, hF⟩ := hex k
  exact ⟨F, hF, F.exists_hasClass⟩

end Lasagna

end
