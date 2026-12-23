/-
Half-open collars of the boundary that preserve a surface are official collars of the pair.
-/
import Canon.Geometry.Manifold.Euclidean.Boundary.Orientation.Embedding
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.DefectTQFT.Manifold.BoundaryInverseOn
import Canon.Lemmas.Links2.Manifold.ImmersionWithin
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.BoundaryDisc
import Canon.Published2.Collars.CollarOfPair

/-!
# Collars that preserve a surface

For a smooth 3-manifold `M` the proofs about surfaces in 3-manifolds use half-open collars
`c : ∂M × [0, 1) → M` of the boundary along which membership of a set `S` does not change, with a
smooth projection and a smooth height (`Canon.IsSurfaceCollar`).  The official collars of the pair
`(M, S)` are closed, of a width `ε` (`Published2.Collars.IsCollarOfPair`), and the boundary has
its smooth structure by the restricted charts of `M`.

## Main results

* `Published2.Links.Collar.exists_isSurfaceCollar_iff`: a map `c : ∂M × [0, 1) → M` is a half-open
  collar for `S` exactly when its restriction to `∂M × [0, ε]` is an official collar of the pair
  for every width `ε < 1`.
-/

noncomputable section

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

namespace Published2.Links.Collar

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

local instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) ((𝓡∂ 3).boundary M) :=
  BoundaryChart.boundaryChartedSpace 3 M

local instance : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary M) :=
  BoundaryChart.isManifold_boundary 3 M

/-- The inclusion of the boundary is an immersion. -/
theorem isImmersion_val :
    IsImmersion (𝓡 2) (𝓡∂ 3) ∞ (Subtype.val : (𝓡∂ 3).boundary M → M) :=
  BoundaryChart.isImmersion_subtypeVal _
    (BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M)

/-- The differential of the inclusion of the boundary inserts a zero as the first coordinate. -/
theorem hasMFDerivAt_val (x : (𝓡∂ 3).boundary M) :
    HasMFDerivAt (𝓡 2) (𝓡∂ 3) (Subtype.val : (𝓡∂ 3).boundary M → M) x
      (BoundaryChartChange.insertZeroL 3) :=
  BoundaryChart.hasMFDerivAt_subtypeVal _
    (BoundaryChart.chartsRestrict_boundaryChartedSpace 3 M) x

/-- The point of the half-open interval with the coordinate of a point of the half line. -/
def toIco (s : EuclideanHalfSpace 1) : Ico (0 : ℝ) 1 :=
  if h : halfLineCoord s < 1 then ⟨halfLineCoord s, halfLineCoord_nonneg s, h⟩
  else ⟨0, le_rfl, one_pos⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The points of the cylinder over `[0, 1)` form an open subset. -/
theorem eventually_lt {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (hp : halfLineCoord p.1 < 1) :
    ∀ᶠ q in 𝓝 p, halfLineCoord q.1 < 1 :=
  (isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const).mem_nhds hp

/-- The coordinate of a point of the half line below `1`. -/
theorem coe_toIco {s : EuclideanHalfSpace 1} (hs : halfLineCoord s < 1) :
    (toIco s : ℝ) = halfLineCoord s := by
  rw [toIco, dif_pos hs]

/-- The point of the half-open collar with the coordinates of a point of the half-open cylinder. -/
def toCollar (p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) :
    Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 :=
  (⟨p.2, Canon.manifoldBoundary_eq_boundary.ge p.2.2⟩, toIco p.1)

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The change from the half line to the half-open interval is continuous below `1`. -/
theorem continuousAt_toCollar {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M}
    (hp : halfLineCoord p.1 < 1) : ContinuousAt toCollar p := by
  refine ContinuousAt.prodMk
    ((continuous_subtype_val.comp continuous_snd).subtype_mk _).continuousAt
    (IsInducing.subtypeVal.continuousAt_iff.2 ?_)
  refine ((continuous_halfLineCoord.comp continuous_fst).continuousAt).congr ?_
  filter_upwards [eventually_lt hp] with q hq
  exact (coe_toIco hq).symm

/-- A half-open collar, read on the half line. -/
def cylinder (c : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M)
    (p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) : M :=
  c (toCollar p)

section Collar

variable {S : Set M} {c : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M} {ρ : M → M} {τ : M → ℝ}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The projection of the collar maps to the boundary. -/
theorem proj_mem (h : Canon.IsSurfaceCollar S c ρ τ) {z : M} (hz : z ∈ range c) :
    ρ z ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨p, rfl⟩ := hz
  rw [h.proj_apply, ← Canon.manifoldBoundary_eq_boundary]
  exact p.1.2

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The height of the collar is nonnegative. -/
theorem height_nonneg (h : Canon.IsSurfaceCollar S c ρ τ) {z : M} (hz : z ∈ range c) :
    0 ≤ τ z := by
  obtain ⟨p, rfl⟩ := hz
  rw [h.height_apply]
  exact p.2.2.1

/-- The coordinates of a point of a collar: its height and its projection to the boundary. -/
def coordinates (ρ : M → M) (τ : M → ℝ) (b : (𝓡∂ 3).boundary M) (z : M) :
    EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M :=
  haveI := Classical.propDecidable
  (halfLineMk (τ z), if h : ρ z ∈ (𝓡∂ 3).boundary M then ⟨ρ z, h⟩ else b)

/-- The coordinates are smooth on the collar. -/
theorem contMDiffOn_coordinates (h : Canon.IsSurfaceCollar S c ρ τ) (b : (𝓡∂ 3).boundary M) :
    ContMDiffOn (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ (coordinates ρ τ b) (range c) := by
  have h2 : ContMDiffOn (𝓡∂ 3) (𝓡∂ 3) ∞ (fun z => ((coordinates ρ τ b z).2 : M)) (range c) :=
    h.smooth_proj.congr fun z hz => by
      simp only [coordinates, dif_pos (proj_mem h hz)]
  refine ContMDiffOn.prodMk ?_ (contMDiffOn_of_comp_isImmersion isImmersion_val
    (IsInducing.subtypeVal.continuousOn_iff.2 h2.continuousOn) h2)
  rw [contMDiffOn_iff_halfLineCoord_comp]
  exact h.smooth_height.congr fun z hz => halfLineCoord_mk_of_nonneg (height_nonneg h hz)

/-- The coordinates have an injective differential on the collar. -/
theorem injective_mfderiv_coordinates (h : Canon.IsSurfaceCollar S c ρ τ)
    (b : (𝓡∂ 3).boundary M) {z : M} (hz : z ∈ range c) :
    Injective (mfderiv (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) (coordinates ρ τ b) z) := by
  have hn : range c ∈ 𝓝 z := h.isOpenEmbedding.isOpen_range.mem_nhds hz
  have hd : MDifferentiableAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) (coordinates ρ τ b) z :=
    ((contMDiffOn_coordinates h b).contMDiffAt hn).mdifferentiableAt (by simp)
  rw [injective_iff_map_eq_zero]
  intro v hv
  refine h.injective_mfderiv z hz v ?_ ?_
  · have h1 : ρ =ᶠ[𝓝 z] (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => (p.2 : M)) ∘
        coordinates ρ τ b := by
      filter_upwards [hn] with y hy
      simp only [coordinates, dif_pos (proj_mem h hy), comp_apply]
    have h2 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => (p.2 : M)) (coordinates ρ τ b z) :=
      ((isImmersion_val (M := M)).contMDiff.comp contMDiff_snd).mdifferentiableAt (by simp)
    rw [h1.mfderiv_eq, mfderiv_comp z h2 hd]
    show mfderiv _ _ _ _ (mfderiv _ _ _ _ v) = 0
    rw [hv, map_zero]
  · have h1 : τ =ᶠ[𝓝 z] (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord p.1) ∘
        coordinates ρ τ b := by
      filter_upwards [hn] with y hy
      exact (halfLineCoord_mk_of_nonneg (height_nonneg h hy)).symm
    have h2 : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord p.1)
        (coordinates ρ τ b z) :=
      ((contMDiff_halfLineCoord (n := ∞)).comp contMDiff_fst).mdifferentiableAt (by simp)
    rw [h1.mfderiv_eq, mfderiv_comp z h2 hd]
    show mfderiv _ _ _ _ (mfderiv _ _ _ _ v) = 0
    rw [hv, map_zero]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The coordinates of a point of the collar, given by its coordinates. -/
theorem coordinates_apply (h : Canon.IsSurfaceCollar S c ρ τ) (b : (𝓡∂ 3).boundary M)
    {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (hp : halfLineCoord p.1 < 1) :
    coordinates ρ τ b (cylinder c p) = p := by
  have h1 : ρ (cylinder c p) = p.2 := h.proj_apply _
  have h2 : τ (cylinder c p) = halfLineCoord p.1 := (h.height_apply _).trans (coe_toIco hp)
  refine Prod.ext ?_ (Subtype.ext ?_)
  · simp only [coordinates, h2, halfLineMk_coord]
  · simp only [coordinates, h1, Subtype.coe_prop, dite_true]

/-- The coordinates are a local diffeomorphism on the collar. -/
theorem isLocalDiffeomorphAt_coordinates (h : Canon.IsSurfaceCollar S c ρ τ)
    (b : (𝓡∂ 3).boundary M) {z : M} (hz : z ∈ range c) :
    IsLocalDiffeomorphAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ (coordinates ρ τ b) z := by
  have ho : IsOpen (range c) := h.isOpenEmbedding.isOpen_range
  set D := ProdOverHalfSpace.diffeomorph 2 (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) ∞ with hD
  have hs : ∀ y ∈ range c, ContMDiffAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ (coordinates ρ τ b) y :=
    fun y hy => (contMDiffOn_coordinates h b).contMDiffAt (ho.mem_nhds hy)
  refine D.isLocalDiffeomorphAt_diffeomorph_comp_iff.1
    (isLocalDiffeomorphAt_of_bijective_mfderiv_on ho hz
      (fun y hy => D.contMDiff.contMDiffAt.comp y (hs y hy)) ?_ fun y hy hyb => ?_)
  · have hi : Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (D ∘ coordinates ρ τ b) z) := by
      rw [mfderiv_comp z (D.contMDiff.mdifferentiableAt (by simp))
        ((hs z hz).mdifferentiableAt (by simp))]
      exact ((D.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
        (injective_mfderiv_coordinates h b hz)
    let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡∂ 3) (𝓡∂ 3) (D ∘ coordinates ρ τ b) z
    exact ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hi⟩
  · obtain ⟨q, rfl⟩ := hy
    have hq : q = (⟨c q, Canon.manifoldBoundary_eq_boundary.ge hyb⟩, ⟨0, by simp⟩) :=
      h.isOpenEmbedding.injective
        (h.apply_zero ⟨c q, Canon.manifoldBoundary_eq_boundary.ge hyb⟩).symm
    have h0 : τ (c q) = 0 := by
      rw [h.height_apply, hq]
    show D (coordinates ρ τ b (c q)) ∈ (𝓡∂ 3).boundary _
    rw [← D.image_boundary (by simp)]
    refine mem_image_of_mem _ ?_
    rw [ModelWithCorners.boundary_of_boundaryless_right]
    refine ⟨(mem_boundary_euclideanHalfSpace_iff _).2 ?_, mem_univ _⟩
    show halfLineCoord (halfLineMk (τ (c q))) = 0
    rw [h0, halfLineCoord_mk_of_nonneg le_rfl]

/-- The collar is a local diffeomorphism of the half-open cylinder. -/
theorem isLocalDiffeomorphAt_cylinder (h : Canon.IsSurfaceCollar S c ρ τ)
    {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (hp : halfLineCoord p.1 < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (cylinder c) p := by
  have hΘ := isLocalDiffeomorphAt_coordinates h p.2 (z := cylinder c p) (mem_range_self _)
  have hp' : coordinates ρ τ p.2 (cylinder c p) = p := coordinates_apply h p.2 hp
  have hc : ContinuousAt (cylinder c) p :=
    h.isOpenEmbedding.continuous.continuousAt.comp (continuousAt_toCollar hp)
  have hi := hΘ.localInverse_isLocalDiffeomorphAt
  rw [hp'] at hi
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq hi ?_
  filter_upwards [eventually_lt hp, hc (hΘ.localInverse.open_target.mem_nhds
    hΘ.localInverse_mem_target)] with q hq hq'
  conv_lhs => rw [← coordinates_apply h p.2 hq]
  exact hΘ.localInverse_left_inv hq'

end Collar

/-- The part of width `ε < 1` of a half-open collar, on the closed cylinder. -/
def closedPart (c : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M) {ε : ℝ} (hε : ε < 1)
    (p : Icc (0 : ℝ) ε × (𝓡∂ 3).boundary M) : M :=
  c (⟨p.2, Canon.manifoldBoundary_eq_boundary.ge p.2.2⟩,
    ⟨p.1, p.1.2.1, p.1.2.2.trans_lt hε⟩)

variable {S : Set M} {c : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1 → M}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The closed part of a collar, read on the half line. -/
theorem cylinder_mk {ε : ℝ} (hε : ε < 1) (p : Icc (0 : ℝ) ε × (𝓡∂ 3).boundary M) :
    cylinder c (halfLineMk p.1, p.2) = closedPart c hε p := by
  have h : toIco (halfLineMk (p.1 : ℝ)) = ⟨p.1, p.1.2.1, p.1.2.2.trans_lt hε⟩ := by
    refine Subtype.ext ?_
    rw [coe_toIco] <;> rw [halfLineCoord_mk_of_nonneg p.1.2.1]
    exact p.1.2.2.trans_lt hε
  simp only [cylinder, toCollar, h, closedPart]

/-- The closed parts of a half-open collar that preserves `S` are official collars of the pair. -/
theorem isCollarOfPair_closedPart {ρ : M → M} {τ : M → ℝ} (h : Canon.IsSurfaceCollar S c ρ τ)
    {ε : ℝ} [h0 : Fact (0 < ε)] (hε : ε < 1) :
    Collars.IsCollarOfPair (𝓡∂ 3) (𝓡 2) S ε (range (closedPart c hε)) (closedPart c hε) where
  contMDiff := by
    have h1 : ContMDiff ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
        fun p : Icc (0 : ℝ) ε × (𝓡∂ 3).boundary M => (halfLineMk (p.1 : ℝ), p.2) :=
      (contMDiff_halfLineMk_comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
        fun q => q.1.2.1).prodMk contMDiff_snd
    intro p
    have h2 : ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (cylinder c) (halfLineMk (p.1 : ℝ), p.2) :=
      (isLocalDiffeomorphAt_cylinder h (by
        rw [halfLineCoord_mk_of_nonneg p.1.2.1]
        exact p.1.2.2.trans_lt hε)).contMDiffAt
    exact (h2.comp p (h1 p)).congr_of_eventuallyEq
      (Eventually.of_forall fun q => (cylinder_mk hε q).symm)
  range_eq := rfl
  exists_inverse := by
    rintro ⟨b⟩
    have hsub : range (closedPart c hε) ⊆ range c := by
      rintro _ ⟨p, rfl⟩
      exact mem_range_self _
    refine ⟨fun z => (projIcc 0 ε h0.out.le (τ z), (coordinates ρ τ b z).2), ?_, fun p => ?_⟩
    · refine ContMDiffOn.prodMk ?_ (contMDiff_snd.comp_contMDiffOn
        ((contMDiffOn_coordinates h b).mono hsub))
      refine (contMDiffOn_projIcc (x := (0 : ℝ)) (y := ε) (n := ∞)).comp
        (h.smooth_height.mono hsub) ?_
      rintro _ ⟨p, rfl⟩
      show τ (c _) ∈ Icc 0 ε
      rw [h.height_apply]
      exact p.1.2
    · refine Prod.ext ?_ ?_
      · show projIcc 0 ε h0.out.le (τ (c _)) = p.1
        rw [h.height_apply, projIcc_val]
      · have := coordinates_apply h b (p := (halfLineMk (p.1 : ℝ), p.2)) (by
          rw [halfLineCoord_mk_of_nonneg p.1.2.1]
          exact p.1.2.2.trans_lt hε)
        rw [cylinder_mk hε] at this
        have h2 := congrArg Prod.snd this
        exact h2
  mem_nhdsSet := by
    rw [mem_nhdsSet_iff_forall]
    intro x hx
    have ho : IsOpen (c '' {p | (p.2 : ℝ) < ε}) := h.isOpenEmbedding.isOpenMap _
      (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const)
    refine mem_of_superset (ho.mem_nhds
      ⟨(⟨x, Canon.manifoldBoundary_eq_boundary.ge hx⟩, ⟨0, by simp⟩), h0.out, h.apply_zero _⟩) ?_
    rintro _ ⟨p, hp, rfl⟩
    exact ⟨(⟨p.2, p.2.2.1, hp.le⟩, ⟨p.1, Canon.manifoldBoundary_eq_boundary.le p.1.2⟩), rfl⟩
  apply_zero t x ht := by
    have h1 := h.apply_zero ⟨x, Canon.manifoldBoundary_eq_boundary.ge x.2⟩
    rw [← h1]
    exact congrArg (fun u => c (_, u)) (Subtype.ext ht)
  apply_mem_iff t x := h.mem_iff _

/-- If all its closed parts are collars of the pair, a half-open collar is smooth on the
cylinder. -/
theorem contMDiffAt_cylinder
    (h : ∀ (ε : ℝ) [Fact (0 < ε)] (hε : ε < 1),
      Collars.IsCollarOfPair (𝓡∂ 3) (𝓡 2) S ε (range (closedPart c hε)) (closedPart c hε))
    {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (hp : halfLineCoord p.1 < 1) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (cylinder c) p := by
  obtain ⟨ε, hpε, hε⟩ := exists_between hp
  have h0 : Fact (0 < ε) := ⟨(halfLineCoord_nonneg _).trans_lt hpε⟩
  have ho : IsOpen {q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M | halfLineCoord q.1 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have h1 : ContMDiffOn ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M =>
        (projIcc 0 ε h0.out.le (halfLineCoord q.1), q.2)) {q | halfLineCoord q.1 < ε} :=
    ((contMDiffOn_projIcc (x := (0 : ℝ)) (y := ε) (n := ∞)).comp
      (contMDiff_halfLineCoord.comp contMDiff_fst).contMDiffOn
      fun q hq => ⟨halfLineCoord_nonneg _, le_of_lt hq⟩).prodMk contMDiff_snd.contMDiffOn
  refine (((h ε hε).contMDiff.comp_contMDiffOn h1).contMDiffAt
    (ho.mem_nhds hpε)).congr_of_eventuallyEq ?_
  filter_upwards [ho.mem_nhds hpε] with q hq
  rw [comp_apply, ← cylinder_mk hε, projIcc_of_mem _ ⟨halfLineCoord_nonneg _, le_of_lt hq⟩]
  simp only [halfLineMk_coord]

/-- If all its closed parts are collars of the pair, a half-open collar has an injective
differential on the cylinder. -/
theorem injective_mfderiv_cylinder
    (h : ∀ (ε : ℝ) [Fact (0 < ε)] (hε : ε < 1),
      Collars.IsCollarOfPair (𝓡∂ 3) (𝓡 2) S ε (range (closedPart c hε)) (closedPart c hε))
    {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (hp : halfLineCoord p.1 < 1) :
    Injective (mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) (cylinder c) p) := by
  obtain ⟨ε, hpε, hε⟩ := exists_between hp
  have h0 : Fact (0 < ε) := ⟨(halfLineCoord_nonneg _).trans_lt hpε⟩
  have ho : IsOpen {q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M | halfLineCoord q.1 < ε} :=
    isOpen_lt (continuous_halfLineCoord.comp continuous_fst) continuous_const
  have hval : ∀ q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M, halfLineCoord q.1 < ε →
      closedPart c hε (projIcc 0 ε h0.out.le (halfLineCoord q.1), q.2) = cylinder c q := by
    intro q hq
    rw [← cylinder_mk hε, projIcc_of_mem _ ⟨halfLineCoord_nonneg _, le_of_lt hq⟩]
    simp only [halfLineMk_coord]
  obtain ⟨ψ, hψ, hinv⟩ := (h ε hε).exists_inverse ⟨p.2⟩
  have h1 : ContMDiffOn (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (fun z => (halfLineMk ((ψ z).1 : ℝ), (ψ z).2)) (range (closedPart c hε)) :=
    ((contMDiff_halfLineMk_comp (contMDiff_subtypeVal_Icc.comp contMDiff_fst)
      fun q => q.1.2.1).prodMk contMDiff_snd).comp_contMDiffOn hψ
  have hmem : ∀ q : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M, halfLineCoord q.1 < ε →
      cylinder c q ∈ range (closedPart c hε) := fun q hq => hval q hq ▸ mem_range_self _
  have h2 := ((h1 _ (hmem p hpε)).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have h3 := ((contMDiffAt_cylinder h hp).mdifferentiableAt
    (by simp)).hasMFDerivAt.hasMFDerivWithinAt (s := {q | halfLineCoord q.1 < ε})
  have h4 := (h2.comp p h3 hmem).hasMFDerivAt (ho.mem_nhds hpε)
  have h5 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) id p
      (ContinuousLinearMap.id ℝ _) := hasMFDerivAt_id p
  have h6 := hasMFDerivAt_unique h4 (h5.congr_of_eventuallyEq (by
    filter_upwards [ho.mem_nhds hpε] with q hq
    rw [comp_apply, ← hval q hq, hinv, projIcc_of_mem _ ⟨halfLineCoord_nonneg _, le_of_lt hq⟩]
    simp only [halfLineMk_coord, id]))
  refine injective_iff_map_eq_zero _ |>.2 fun v hv => ?_
  have h7 := DFunLike.congr_fun h6 v
  rw [ContinuousLinearMap.comp_apply, hv, map_zero] at h7
  exact h7.symm

/-- If all its closed parts are collars of the pair, a half-open collar is a local diffeomorphism
of the cylinder. -/
theorem isLocalDiffeomorphAt_cylinder_of_isCollarOfPair
    (h : ∀ (ε : ℝ) [Fact (0 < ε)] (hε : ε < 1),
      Collars.IsCollarOfPair (𝓡∂ 3) (𝓡 2) S ε (range (closedPart c hε)) (closedPart c hε))
    {p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M} (hp : halfLineCoord p.1 < 1) :
    IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (cylinder c) p := by
  set D := ProdOverHalfSpace.diffeomorph 2 (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) ∞ with hD
  have ho : IsOpen {y : ProdOverHalfSpace 2 (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) |
      halfLineCoord (D.symm y).1 < 1} :=
    isOpen_lt (continuous_halfLineCoord.comp (continuous_fst.comp D.symm.continuous))
      continuous_const
  have hs : ∀ y, halfLineCoord (D.symm y).1 < 1 →
      ContMDiffAt (𝓡∂ 3) (𝓡∂ 3) ∞ (cylinder c ∘ D.symm) y := fun y hy =>
    (contMDiffAt_cylinder h hy).comp y D.symm.contMDiff.contMDiffAt
  have hDp : D.symm (D p) = p := D.symm_apply_apply p
  have key : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ (cylinder c ∘ D.symm) (D p) := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv_on ho (by rwa [mem_ofPred_eq, hDp]) hs ?_
      fun y hy hyb => ?_
    · have hi : Injective (mfderiv (𝓡∂ 3) (𝓡∂ 3) (cylinder c ∘ D.symm) (D p)) := by
        rw [mfderiv_comp (D p) ((contMDiffAt_cylinder h (by rwa [hDp])).mdifferentiableAt (by simp))
          (D.symm.contMDiff.mdifferentiableAt (by simp))]
        exact (injective_mfderiv_cylinder h (by rwa [hDp])).comp
          ((D.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1
      let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
        mfderiv (𝓡∂ 3) (𝓡∂ 3) (cylinder c ∘ D.symm) (D p)
      exact ⟨hi, (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 hi⟩
    · have h3 : D.symm y ∈ ((𝓡∂ 1).prod (𝓡 2)).boundary
          (EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) := by
        rw [← D.symm.image_boundary (by simp)]
        exact mem_image_of_mem _ hyb
      rw [ModelWithCorners.boundary_of_boundaryless_right] at h3
      have h4 : halfLineCoord (D.symm y).1 = 0 := (mem_boundary_euclideanHalfSpace_iff _).1 h3.1
      have h5 : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
      have h6 := (h (1 / 2) (by norm_num)).apply_zero ⟨0, le_rfl, by norm_num⟩ (D.symm y).2 rfl
      rw [← cylinder_mk] at h6
      have h7 : ((halfLineMk 0, (D.symm y).2) : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M) =
          D.symm y := by
        rw [← h4, halfLineMk_coord]
      rw [h7] at h6
      show cylinder c (D.symm y) ∈ (𝓡∂ 3).boundary M
      rw [h6]
      exact (D.symm y).2.2
  have := D.isLocalDiffeomorphAt_comp_diffeomorph_iff.2 key
  have e : (cylinder c ∘ D.symm) ∘ D = cylinder c := by
    funext q
    simp
  rwa [e] at this

/-- If all its closed parts are collars of the pair, a half-open collar preserves `S` and has a
smooth projection and a smooth height. -/
theorem exists_isSurfaceCollar
    (h : ∀ (ε : ℝ) [Fact (0 < ε)] (hε : ε < 1),
      Collars.IsCollarOfPair (𝓡∂ 3) (𝓡 2) S ε (range (closedPart c hε)) (closedPart c hε)) :
    ∃ ρ τ, Canon.IsSurfaceCollar S c ρ τ := by
  -- the point of the half-open cylinder with the coordinates of a point of the collar
  let k (q : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1) :
      EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M :=
    (halfLineMk (q.2 : ℝ), ⟨q.1, Canon.manifoldBoundary_eq_boundary.le q.1.2⟩)
  have hkc : ∀ q, halfLineCoord (k q).1 = q.2 := fun q => halfLineCoord_mk_of_nonneg q.2.2.1
  have hk1 : ∀ q, halfLineCoord (k q).1 < 1 := fun q => (hkc q).trans_lt q.2.2.2
  have hk : ∀ q, toCollar (k q) = q := fun q =>
    Prod.ext rfl (Subtype.ext ((coe_toIco (hk1 q)).trans (hkc q)))
  have hck : ∀ q, cylinder c (k q) = c q := fun q => congrArg c (hk q)
  have hkcont : Continuous k := (continuous_halfLineMk.comp
    (continuous_subtype_val.comp continuous_snd)).prodMk
      ((continuous_subtype_val.comp continuous_fst).subtype_mk _)
  have hd : ∀ q, IsLocalDiffeomorphAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3) ∞ (cylinder c) (k q) :=
    fun q => isLocalDiffeomorphAt_cylinder_of_isCollarOfPair h (hk1 q)
  have hinj : Injective c := by
    intro q q' hq
    obtain ⟨ε, hε, hε1⟩ := exists_between (max_lt q.2.2.2 q'.2.2.2)
    have h0 : Fact (0 < ε) := ⟨(q.2.2.1.trans (le_max_left _ _)).trans_lt hε⟩
    have e : ∀ (r : Canon.manifoldBoundary 3 M × Ico (0 : ℝ) 1) (hr : (r.2 : ℝ) ≤ ε),
        closedPart c hε1 (⟨r.2, r.2.2.1, hr⟩,
          ⟨r.1, Canon.manifoldBoundary_eq_boundary.le r.1.2⟩) = c r := fun r hr => rfl
    rw [← e q ((le_max_left _ _).trans hε.le), ← e q' ((le_max_right _ _).trans hε.le)] at hq
    obtain ⟨ψ, -, hψ⟩ := (h ε hε1).exists_inverse
      ⟨⟨q.1, Canon.manifoldBoundary_eq_boundary.le q.1.2⟩⟩
    have h1 := (hψ _).symm.trans ((congrArg ψ hq).trans (hψ _))
    rw [Prod.ext_iff, Subtype.ext_iff, Subtype.ext_iff] at h1
    exact Prod.ext (Subtype.ext h1.2) (Subtype.ext h1.1)
  have hcont : Continuous c := by
    refine continuous_iff_continuousAt.2 fun q => ?_
    have h1 : ContinuousAt (cylinder c ∘ k) q :=
      ((hd q).contMDiffAt.continuousAt).comp hkcont.continuousAt
    exact h1.congr (Eventually.of_forall hck)
  have hopen : IsOpenMap c := by
    refine isOpenMap_iff_nhds_le.2 fun q V hV => ?_
    have h1 : toCollar ⁻¹' (c ⁻¹' V) ∈ 𝓝 (k q) :=
      continuousAt_toCollar (hk1 q) (by rwa [hk])
    obtain ⟨Φ, hq, hΦ⟩ := hd q
    have h2 : map (cylinder c) (𝓝 (k q)) = 𝓝 (cylinder c (k q)) := by
      rw [Filter.map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hq) hΦ), hΦ hq]
      exact Φ.toOpenPartialHomeomorph.map_nhds_eq hq
    rw [← hck, ← h2]
    exact h1
  set ρ : M → M := extend c (fun q => (q.1 : M)) id with hρdef
  set τ : M → ℝ := extend c (fun q => (q.2 : ℝ)) 0 with hτdef
  have hρ : ∀ q, ρ (c q) = q.1 := hinj.extend_apply _ _
  have hτ : ∀ q, τ (c q) = q.2 := hinj.extend_apply _ _
  -- near a point of the collar the coordinates are those of the local inverse of the cylinder
  have hloc : ∀ q, ∀ᶠ z in 𝓝 (c q), ρ z = ((hd q).localInverse z).2 ∧
      τ z = halfLineCoord ((hd q).localInverse z).1 := by
    intro q
    have h1 := (hd q).localInverse_eventuallyEq_right
    have h2 : ContinuousAt (hd q).localInverse (cylinder c (k q)) :=
      (hd q).localInverse_contMDiffAt.continuousAt
    have h3 : (hd q).localInverse (cylinder c (k q)) = k q :=
      (hd q).localInverse_left_inv (hd q).localInverse_mem_target
    have h4 := h2.eventually (h3.symm ▸ eventually_lt (hk1 q))
    rw [hck] at h1 h4
    filter_upwards [h1, h4] with z hz hz'
    have e : c (toCollar ((hd q).localInverse z)) = z := hz
    constructor
    · conv_lhs => rw [← e, hρ]
      rfl
    · conv_lhs => rw [← e, hτ]
      exact coe_toIco hz'
  have hli : ∀ q, ContMDiffAt (𝓡∂ 3) ((𝓡∂ 1).prod (𝓡 2)) ∞ (hd q).localInverse (c q) := fun q => by
    rw [← hck]
    exact (hd q).localInverse_contMDiffAt
  refine ⟨ρ, τ, IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen, ?_, ?_, hρ, hτ,
    fun a => ?_, ?_, ?_⟩
  · rintro _ ⟨q, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 := ((isImmersion_val (M := M)).contMDiff.comp contMDiff_snd).contMDiffAt.comp (c q)
      (hli q)
    exact h1.congr_of_eventuallyEq ((hloc q).mono fun z hz => hz.1)
  · rintro _ ⟨q, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 := ((contMDiff_halfLineCoord (n := ∞)).comp contMDiff_fst).contMDiffAt.comp (c q)
      (hli q)
    exact h1.congr_of_eventuallyEq ((hloc q).mono fun z hz => hz.2)
  · have h0 : Fact ((0 : ℝ) < 1 / 2) := ⟨by norm_num⟩
    exact (h (1 / 2) (by norm_num)).apply_zero ⟨0, le_rfl, by norm_num⟩
      ⟨a, Canon.manifoldBoundary_eq_boundary.le a.2⟩ rfl
  · intro q
    obtain ⟨ε, hε, hε1⟩ := exists_between q.2.2.2
    have h0 : Fact (0 < ε) := ⟨q.2.2.1.trans_lt hε⟩
    exact (h ε hε1).apply_mem_iff ⟨q.2, q.2.2.1, hε.le⟩
      ⟨q.1, Canon.manifoldBoundary_eq_boundary.le q.1.2⟩
  · rintro _ ⟨q, rfl⟩ v hv hv'
    have hρd : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) ρ (cylinder c (k q)) := by
      rw [hck]
      exact ((((isImmersion_val (M := M)).contMDiff.comp contMDiff_snd).contMDiffAt.comp (c q)
        (hli q)).congr_of_eventuallyEq ((hloc q).mono fun z hz => hz.1)).mdifferentiableAt (by simp)
    have hτd : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ) τ (cylinder c (k q)) := by
      rw [hck]
      exact ((((contMDiff_halfLineCoord (n := ∞)).comp contMDiff_fst).contMDiffAt.comp (c q)
        (hli q)).congr_of_eventuallyEq ((hloc q).mono fun z hz => hz.2)).mdifferentiableAt (by simp)
    have hfd := (hd q).contMDiffAt.mdifferentiableAt (by simp)
    obtain ⟨w, hw⟩ := ((hd q).bijective_mfderiv (by simp)).2 v
    rw [← hck] at hv hv'
    have e1 : mfderiv ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => (p.2 : M)) (k q) w = 0 := by
      have h1 : (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => (p.2 : M)) =ᶠ[𝓝 (k q)]
          ρ ∘ cylinder c := Eventually.of_forall fun p => (hρ (toCollar p)).symm
      rw [h1.mfderiv_eq, mfderiv_comp (k q) hρd hfd]
      show mfderiv _ _ _ _ (mfderiv _ _ _ _ w) = 0
      rw [hw]
      exact hv
    have e2 : mfderiv ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord p.1) (k q) w =
          (0 : ℝ) := by
      have h1 : (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord p.1) =ᶠ[𝓝 (k q)]
          τ ∘ cylinder c := by
        filter_upwards [eventually_lt (hk1 q)] with p hp
        exact ((hτ (toCollar p)).trans (coe_toIco hp)).symm
      rw [h1.mfderiv_eq, mfderiv_comp (k q) hτd hfd]
      show mfderiv _ _ _ _ (mfderiv _ _ _ _ w) = 0
      rw [hw]
      exact hv'
    have d1 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) (𝓡∂ 3)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => (p.2 : M)) (k q)
        ((BoundaryChartChange.insertZeroL 3).comp
          (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))) :=
      HasMFDerivAt.comp (k q) (hasMFDerivAt_val (k q).2) (hasMFDerivAt_snd (k q))
    have d2 : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 2)) 𝓘(ℝ)
        (fun p : EuclideanHalfSpace 1 × (𝓡∂ 3).boundary M => halfLineCoord p.1) (k q)
        ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 1)) (EuclideanSpace ℝ (Fin 2)))) :=
      HasMFDerivAt.comp (k q) (hasMFDerivAt_halfLineCoord (k q).1) (hasMFDerivAt_fst (k q))
    have e3 : BoundaryStatement.insertZero 3 w.2 = 0 :=
      (DFunLike.congr_fun d1.mfderiv w).symm.trans e1
    have e4 : (w.1 : EuclideanSpace ℝ (Fin 1)) 0 = 0 :=
      (DFunLike.congr_fun d2.mfderiv w).symm.trans e2
    have h2 : (w.2 : EuclideanSpace ℝ (Fin 2)) = 0 := by
      rw [← BoundaryChartChange.dropZero_insertZero (n := 3) w.2, e3]
      exact map_zero (BoundaryChartChange.dropZeroL 3)
    have h1 : (w.1 : EuclideanSpace ℝ (Fin 1)) = 0 := by
      ext i
      rw [Subsingleton.elim i 0]
      exact e4
    have h3 : w = 0 := Prod.ext h1 h2
    exact hw.symm.trans ((congrArg _ h3).trans (map_zero _))

/-- **Half-open and closed collars of a pair.**  For every smooth 3-manifold `M` with boundary,
every subset `S` of `M` and every map `c : ∂M × [0, 1) → M`: the map `c`, with some projection and
some height, is a `Canon.IsSurfaceCollar` for `S` exactly when for every `ε < 1` its restriction to
`∂M × [0, ε]` is a collar neighbourhood of the pair `(M, S)` of width `ε` in the official sense,
the boundary carrying the restricted charts of `M`.  The projection and the height are determined
by `c` on its image. -/
theorem exists_isSurfaceCollar_iff :
    (∃ ρ τ, Canon.IsSurfaceCollar S c ρ τ) ↔
      ∀ (ε : ℝ) [Fact (0 < ε)] (hε : ε < 1),
        Collars.IsCollarOfPair (𝓡∂ 3) (𝓡 2) S ε (range (closedPart c hε)) (closedPart c hε) :=
  ⟨fun ⟨_, _, h⟩ _ _ hε => isCollarOfPair_closedPart h hε, exists_isSurfaceCollar⟩

end Published2.Links.Collar
