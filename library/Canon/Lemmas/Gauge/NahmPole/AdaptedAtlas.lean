/-
Atlases adapted to a Nahm pole, with cut-off functions.
-/
import Canon.Gauge.NahmPole.EdgeSobolev
import Canon.Lemmas.Analysis.DiracSystem.OpenSet
import Canon.Lemmas.Gauge.NahmPole.AdaptedChart
import Mathlib.Topology.ShrinkingLemma

/-!
# Atlases adapted to a Nahm pole

On a compact manifold with a Nahm pole finitely many charts with the data of the boundary
condition cover the boundary, each by a compact box of coordinates.  For any positive bounds on
the normal coordinate in the boxes, the parts below the bounds and finitely many oriented charts
of the interior form an atlas, with cut-off functions equal to one on smaller sets that still
cover.

## Main definitions

* `KapustinWitten.IsPoleChart`: a chart with the data of the boundary condition.
* `KapustinWitten.PoleCover`: boxes in such charts covering the boundary.
* `KapustinWitten.AdaptedAtlas`: an atlas of such boxes and interior charts, with cut-offs.

## Main results

* `KapustinWitten.nonempty_poleCover`: pole covers exist.
* `KapustinWitten.PoleCover.nonempty_adaptedAtlas`: adapted atlases exist below any bounds.
* `KapustinWitten.AdaptedAtlas.region_eq`: the regions are open parts of the boxes.
-/

open Set Filter
open scoped Manifold ContDiff Bundle Matrix Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}

/-- The oriented product chart `φ` in the member `i` of the cover has the data of the boundary
condition with exponent `ε`: a gauge, a coframe and the two bounds. -/
def IsPoleChart (g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x))
    (o : Manifold.Orientation (𝓡∂ 4) W) (t : Fin 3 → 𝔸) (F : Fields P) (ε : ℝ)
    (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) : Prop :=
  ∃ (u v : Coord → 𝔸) (e : (Fin 3 → ℝ) → Matrix (Fin 3) (Fin 3) ℝ) (C : ℝ),
    (IsOrientedChart o φ ∧ IsProductChart g φ ∧ φ.source ⊆ P.baseSet i) ∧
    (ContDiffOn ℝ ∞ u (domain φ) ∧ ContDiffOn ℝ ∞ v (domain φ) ∧
      ∀ z ∈ domain φ, u z ∈ G ∧ v z ∈ G ∧ u z * v z = 1 ∧ v z * u z = 1) ∧
    ((∀ a b, ContDiffOn ℝ ∞ (fun x => e x a b) (Fin.init '' domain φ)) ∧
      ∀ z ∈ domain φ, 0 < (e (Fin.init z)).det ∧ (e (Fin.init z))ᵀ * e (Fin.init z) =
        (gram g φ z).submatrix Fin.castSucc Fin.castSucc) ∧
    ∀ z ∈ domain φ, 0 < z 3 → ∀ μ : Fin 4,
      ‖v z * F.connectionIn φ i z μ * u z +
          v z * fderiv ℝ u z (Pi.single μ 1)‖ ≤ C * z 3 ^ (ε - 1) ∧
      ‖v z * F.higgsIn φ i z μ * u z -
          (z 3)⁻¹ • (Fin.snoc (fun b => ∑ a, e (Fin.init z) a b • t a) 0 : Fin 4 → 𝔸) μ‖ ≤
        C * z 3 ^ (ε - 1)

variable {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → 𝔸} {F : Fields P}

/-- The boundary condition gives charts with its data around every boundary point. -/
theorem IsNahmPole.exists_isPoleChart (hpole : IsNahmPole g o t F) : ∃ ε : ℝ, 0 < ε ∧
    ∀ x ∈ (𝓡∂ 4).boundary W, ∃ φ i, x ∈ φ.source ∧ IsPoleChart g o t F ε φ i := by
  obtain ⟨-, ε, hε, -, h⟩ := hpole
  refine ⟨ε, hε, fun x hx => ?_⟩
  obtain ⟨φ, i, u, v, e, C, ⟨hxs, h1⟩, h2, h3, h4, -⟩ := h x hx
  exact ⟨φ, i, hxs, u, v, e, C, h1, h2, h3, h4⟩

theorem IsPoleChart.isOrientedChart {ε : ℝ} {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    {i : P.ι} (h : IsPoleChart g o t F ε φ i) : IsOrientedChart o φ :=
  let ⟨_, _, _, _, h1, _⟩ := h
  h1.1

theorem IsPoleChart.source_subset {ε : ℝ} {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    {i : P.ι} (h : IsPoleChart g o t F ε φ i) : φ.source ⊆ P.baseSet i :=
  let ⟨_, _, _, _, h1, _⟩ := h
  h1.2.2

variable (g o t F) in
/-- Finitely many charts with the data of the boundary condition and compact boxes of
coordinates in them whose interiors cover the boundary. -/
structure PoleCover where
  /-- The exponent. -/
  ε : ℝ
  /-- The exponent is positive. -/
  pos : 0 < ε
  /-- The number of charts. -/
  size : ℕ
  /-- The charts. -/
  chart : Fin size → OpenPartialHomeomorph W (EuclideanHalfSpace 4)
  /-- The trivialisations. -/
  triv : Fin size → P.ι
  /-- The boxes. -/
  box : Fin size → Set Coord
  /-- The charts have the data of the boundary condition. -/
  isPoleChart : ∀ j, IsPoleChart g o t F ε (chart j) (triv j)
  /-- The boxes are compact. -/
  isCompact_box : ∀ j, IsCompact (box j)
  /-- A box meets the half-space inside the coordinate set. -/
  box_subset : ∀ j, box j ∩ {z | 0 ≤ z 3} ⊆ domain (chart j)
  /-- The tangential coordinates of a box are those of points of the chart. -/
  init_box_subset : ∀ j, Fin.init '' box j ⊆ Fin.init '' domain (chart j)
  /-- The interiors of the boxes cover the boundary. -/
  exists_mem : ∀ x ∈ (𝓡∂ 4).boundary W, ∃ j,
    x ∈ (chart j).source ∧ coords (chart j) x ∈ interior (box j)

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- A point of a chart has a compact box round its coordinates. -/
theorem exists_box {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)} {x : W}
    (hx : x ∈ φ.source) : ∃ B : Set Coord, IsCompact B ∧ coords φ x ∈ interior B ∧
      B ∩ {z | 0 ≤ z 3} ⊆ domain φ ∧ Fin.init '' B ⊆ Fin.init '' domain φ := by
  obtain ⟨U, hU, hUe⟩ := exists_isOpen_domain_eq φ
  have hxd : coords φ x ∈ U ∩ {z | 0 ≤ z 3} := hUe ▸ coords_mem_domain hx
  let flat : Coord → Coord := fun z => Fin.snoc (Fin.init z) (max (z 3) 0)
  have hinit : ∀ z, Fin.init (flat z) = Fin.init z := fun z => Fin.init_snoc _ _
  have hlast : ∀ z, flat z 3 = max (z 3) 0 := fun z => Fin.snoc_last _ _
  have hflat : Continuous flat := by
    refine continuous_pi fun μ => ?_
    induction μ using Fin.lastCases with
    | last =>
      show Continuous fun z => flat z 3
      simp only [hlast]
      exact (continuous_apply (3 : Fin 4)).max continuous_const
    | cast a => simpa [flat, Fin.init] using continuous_apply a.castSucc
  have hself : flat (coords φ x) = coords φ x := by
    simp only [flat, max_eq_left (show (0 : ℝ) ≤ coords φ x 3 from hxd.2)]
    exact Fin.snoc_init_self (coords φ x)
  have hmem : coords φ x ∈ U ∩ flat ⁻¹' U := ⟨hxd.1, by rw [mem_preimage, hself]; exact hxd.1⟩
  obtain ⟨B, hB, hBU, hBc⟩ :=
    local_compact_nhds ((hU.inter (hU.preimage hflat)).mem_nhds hmem)
  refine ⟨B, hBc, mem_interior_iff_mem_nhds.2 hB, fun z hz => ?_, ?_⟩
  · rw [hUe]
    exact ⟨(hBU hz.1).1, hz.2⟩
  · rintro _ ⟨z, hz, rfl⟩
    refine ⟨flat z, ?_, hinit z⟩
    rw [hUe]
    exact ⟨(hBU hz).2, show 0 ≤ flat z 3 by rw [hlast]; exact le_max_right _ _⟩

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The coordinates of a chart are continuous on it. -/
theorem continuousOn_coords (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    ContinuousOn (coords φ) φ.source :=
  reorder.symm.continuous.comp_continuousOn
    ((φ.continuousOn_extend (I := 𝓡∂ 4)).mono φ.extend_source.ge)

omit [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W] in
/-- The parametrisation is continuous on the coordinate set. -/
theorem continuousOn_param (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) :
    ContinuousOn (param φ) (domain φ) :=
  φ.continuousOn_extend_symm.comp reorder.continuous.continuousOn fun _ hz => hz

/-- In a chart of the interior the normal coordinate is positive. -/
theorem domain_subset_pos
    {φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡∂ 4) ∞ W) (hsub : φ.source ⊆ (𝓡∂ 4).interior W) :
    domain φ ⊆ {z | 0 < z 3} := fun _ hz =>
  (param_mem_interior_iff hφ hz).1 (hsub (param_mem_source hz))

variable [CompactSpace W] [T2Space W]

omit [T2Space W] in
/-- A manifold with a Nahm pole has a pole cover. -/
theorem nonempty_poleCover (hpole : IsNahmPole g o t F) : Nonempty (PoleCover g o t F) := by
  obtain ⟨ε, hε, h⟩ := hpole.exists_isPoleChart
  choose φ i hx hφ using fun x : (𝓡∂ 4).boundary W => h x.1 x.2
  choose B hBc hxB hBd hBi using fun x : (𝓡∂ 4).boundary W => exists_box (hx x)
  have hbd : IsCompact ((𝓡∂ 4).boundary W) :=
    (ModelWithCorners.isClosed_boundary (n := ∞) (by simp)).isCompact
  obtain ⟨s, hs⟩ := hbd.elim_finite_subcover
    (fun x : (𝓡∂ 4).boundary W => (φ x).source ∩ coords (φ x) ⁻¹' interior (B x))
    (fun x => (continuousOn_coords _).isOpen_inter_preimage (φ x).open_source isOpen_interior)
    fun x hxb => mem_iUnion.2 ⟨⟨x, hxb⟩, hx ⟨x, hxb⟩, hxB ⟨x, hxb⟩⟩
  let el : Fin s.card → (𝓡∂ 4).boundary W := fun j => (s.equivFin.symm j).1
  refine ⟨⟨ε, hε, s.card, fun j => φ (el j), fun j => i (el j), fun j => B (el j),
    fun j => hφ _, fun j => hBc _, fun j => hBd _, fun j => hBi _, fun x hxb => ?_⟩⟩
  obtain ⟨a, has, ha⟩ := mem_iUnion₂.1 (hs hxb)
  refine ⟨s.equivFin ⟨a, has⟩, ?_⟩
  have ha' : el (s.equivFin ⟨a, has⟩) = a := by simp [el]
  rw [ha']
  exact ha

omit [CompactSpace W] [T2Space W] in
variable (o) in
/-- Round an interior point there is an oriented chart of the interior in a member of the cover
with a box round the point. -/
theorem exists_interior_box (P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G) {x : W}
    (hx : x ∈ (𝓡∂ 4).interior W) :
    ∃ (φ : OpenPartialHomeomorph W (EuclideanHalfSpace 4)) (i : P.ι) (B : Set Coord),
      IsOrientedChart o φ ∧ φ.source ⊆ P.baseSet i ∧ φ.source ⊆ (𝓡∂ 4).interior W ∧
        x ∈ φ.source ∧ IsCompact B ∧ coords φ x ∈ interior B ∧ B ⊆ domain φ := by
  obtain ⟨i, hi⟩ := P.exists_mem x
  have hU : (𝓡∂ 4).interior W ∩ P.baseSet i ∈ 𝓝 x :=
    ((ModelWithCorners.isOpen_interior (n := ∞) (by simp)).inter
      (P.isOpen_baseSet i)).mem_nhds ⟨hx, hi⟩
  obtain ⟨φ, hxφ, hφs, hφ⟩ := exists_isOrientedChart_subset o hU
  have hpos := domain_subset_pos hφ.1 fun y hy => (hφs hy).1
  have hopen : IsOpen (domain φ) :=
    inter_eq_left.2 hpos ▸ isOpen_domain_inter_pos φ
  obtain ⟨B, hB, hBd, hBc⟩ := local_compact_nhds (hopen.mem_nhds (coords_mem_domain hxφ))
  exact ⟨φ, i, B, hφ, fun y hy => (hφs hy).2, fun y hy => (hφs hy).1, hxφ, hBc,
    mem_interior_iff_mem_nhds.2 hB, hBd⟩

/-- An atlas whose charts are boxes of a pole cover below given bounds on the normal coordinate
and charts of the interior, with cut-off functions that are one on smaller sets still covering
the manifold. -/
structure AdaptedAtlas (Q : PoleCover g o t F) (δ : Fin Q.size → ℝ) where
  /-- The atlas. -/
  atlas : Atlas P o
  /-- Compact boxes of coordinates. -/
  box : Fin atlas.size → Set Coord
  /-- Open sets of coordinates in the boxes that give the cores. -/
  window : Fin atlas.size → Set Coord
  /-- The cut-off functions. -/
  cutoff : Fin atlas.size → Coord → ℝ
  /-- The smaller sets. -/
  smallCore : Fin atlas.size → Set W
  /-- The boxes are compact. -/
  isCompact_box : ∀ c, IsCompact (box c)
  /-- A box meets the half-space inside the coordinate set. -/
  box_subset : ∀ c, box c ∩ {z | 0 ≤ z 3} ⊆ domain (atlas.chart c)
  /-- The windows are open. -/
  isOpen_window : ∀ c, IsOpen (window c)
  /-- A window lies in the interior of its box. -/
  window_subset : ∀ c, window c ⊆ interior (box c)
  /-- The cores are given by the windows. -/
  core_eq : ∀ c, atlas.core c = (atlas.chart c).source ∩ coords (atlas.chart c) ⁻¹' window c
  /-- The cut-offs are smooth. -/
  contDiff_cutoff : ∀ c, ContDiff ℝ ∞ (cutoff c)
  /-- The cut-offs have compact support. -/
  hasCompactSupport_cutoff : ∀ c, HasCompactSupport (cutoff c)
  /-- The cut-offs are supported in the windows. -/
  tsupport_cutoff_subset : ∀ c, tsupport (cutoff c) ⊆ window c
  /-- The cut-offs take values in `[0, 1]`. -/
  cutoff_mem_Icc : ∀ c z, cutoff c z ∈ Icc (0 : ℝ) 1
  /-- The smaller sets are open. -/
  isOpen_smallCore : ∀ c, IsOpen (smallCore c)
  /-- The closure of a smaller set lies in its core. -/
  closure_smallCore_subset : ∀ c, closure (smallCore c) ⊆ atlas.core c
  /-- The smaller sets cover. -/
  exists_mem_smallCore : ∀ x, ∃ c, x ∈ smallCore c
  /-- A cut-off is one near the coordinates of its smaller set. -/
  cutoff_eq_one : ∀ c, ∀ x ∈ smallCore c,
    ∀ᶠ z in 𝓝 (coords (atlas.chart c) x), cutoff c z = 1
  /-- Every chart is one of the pole cover below its bound, or a chart of the interior. -/
  pole_or_interior : ∀ c,
    (∃ j, atlas.chart c = Q.chart j ∧ atlas.triv c = Q.triv j ∧ box c = Q.box j ∧
      window c ⊆ {z | z 3 < δ j}) ∨
    (box c ⊆ domain (atlas.chart c) ∧ (∀ z ∈ domain (atlas.chart c), 0 < z 3) ∧
      (atlas.chart c).source ⊆ (𝓡∂ 4).interior W ∧
      closure (atlas.core c) ⊆ (𝓡∂ 4).interior W)

/-- Below any positive bounds there is an adapted atlas. -/
theorem PoleCover.nonempty_adaptedAtlas (Q : PoleCover g o t F) (δ : Fin Q.size → ℝ)
    (hδ : ∀ j, 0 < δ j) : Nonempty (AdaptedAtlas Q δ) := by
  let win : Fin Q.size → Set Coord := fun j => interior (Q.box j) ∩ {z | z 3 < δ j}
  have hwin : ∀ j, IsOpen (win j) := fun j =>
    isOpen_interior.inter (isOpen_lt (continuous_apply 3) continuous_const)
  let near : Set W := ⋃ j, (Q.chart j).source ∩ coords (Q.chart j) ⁻¹' win j
  have hnear : IsOpen near := isOpen_iUnion fun j =>
    (continuousOn_coords _).isOpen_inter_preimage (Q.chart j).open_source (hwin j)
  have hint : nearᶜ ⊆ (𝓡∂ 4).interior W := by
    intro x hx
    by_contra hxi
    have hxb : x ∈ (𝓡∂ 4).boundary W := by
      rwa [← ModelWithCorners.compl_interior]
    obtain ⟨j, hxj, hxB⟩ := Q.exists_mem x hxb
    have h0 : coords (Q.chart j) x 3 = 0 := by
      refine le_antisymm (not_lt.1 fun h => hxi ?_) (nonneg_of_mem_domain (coords_mem_domain hxj))
      rw [← param_coords hxj]
      exact (param_mem_interior_iff (Q.isPoleChart j).isOrientedChart.1
        (coords_mem_domain hxj)).2 h
    exact hx (mem_iUnion.2 ⟨j, hxj, hxB, show coords (Q.chart j) x 3 < δ j from h0 ▸ hδ j⟩)
  choose φ i B hφ hφP hφI hxφ hBc hxB hBd using
    fun x : (nearᶜ : Set W) => exists_interior_box o P (hint x.2)
  obtain ⟨s, hs⟩ := hnear.isClosed_compl.isCompact.elim_finite_subcover
    (fun x : (nearᶜ : Set W) => (φ x).source ∩ coords (φ x) ⁻¹' interior (B x))
    (fun x => (continuousOn_coords _).isOpen_inter_preimage (φ x).open_source isOpen_interior)
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxφ ⟨x, hx⟩, hxB ⟨x, hx⟩⟩
  let kind : Fin (Fintype.card (Fin Q.size ⊕ ↥s)) → Fin Q.size ⊕ ↥s :=
    (Fintype.equivFin _).symm
  let ch := Sum.elim Q.chart (fun x : ↥s => φ x.1)
  let tr := Sum.elim Q.triv (fun x : ↥s => i x.1)
  let bx := Sum.elim Q.box (fun x : ↥s => B x.1)
  let wd := Sum.elim win (fun x : ↥s => interior (B x.1))
  have hor : ∀ a, IsOrientedChart o (ch a) := fun a => by
    rcases a with j | x
    exacts [(Q.isPoleChart j).isOrientedChart, hφ _]
  have hbx : ∀ a, IsCompact (bx a) := fun a => by
    rcases a with j | x
    exacts [Q.isCompact_box j, hBc _]
  have hbd : ∀ a, bx a ∩ {z | 0 ≤ z 3} ⊆ domain (ch a) := fun a => by
    rcases a with j | x
    exacts [Q.box_subset j, inter_subset_left.trans (hBd _)]
  have hwd : ∀ a, IsOpen (wd a) := fun a => by
    rcases a with j | x
    exacts [hwin j, isOpen_interior]
  have hwb : ∀ a, wd a ⊆ interior (bx a) := fun a => by
    rcases a with j | x
    exacts [inter_subset_left, subset_rfl]
  let core := fun c => (ch (kind c)).source ∩ coords (ch (kind c)) ⁻¹' wd (kind c)
  have hcore : ∀ c, IsOpen (core c) := fun c =>
    (continuousOn_coords _).isOpen_inter_preimage (ch _).open_source (hwd _)
  have hK : ∀ c, IsCompact (param (ch (kind c)) '' (bx (kind c) ∩ {z | 0 ≤ z 3})) := fun c =>
    ((hbx _).inter_right (isClosed_le continuous_const (continuous_apply 3))).image_of_continuousOn
      ((continuousOn_param _).mono (hbd _))
  have hcl : ∀ c, closure (core c) ⊆ param (ch (kind c)) '' (bx (kind c) ∩ {z | 0 ≤ z 3}) :=
    fun c => closure_minimal (fun x hx => ⟨coords (ch (kind c)) x,
      ⟨interior_subset (hwb _ hx.2), nonneg_of_mem_domain (coords_mem_domain hx.1)⟩,
      param_coords hx.1⟩) (hK c).isClosed
  have hcls : ∀ c, closure (core c) ⊆ (ch (kind c)).source := fun c x hx => by
    obtain ⟨z, hz, rfl⟩ := hcl c hx
    exact param_mem_source (hbd _ hz)
  have hcov : ∀ x, ∃ c, x ∈ core c := fun x => by
    have hex : ∃ a, x ∈ (ch a).source ∩ coords (ch a) ⁻¹' wd a := by
      by_cases hx : x ∈ near
      · obtain ⟨j, hj⟩ := mem_iUnion.1 hx
        exact ⟨.inl j, hj⟩
      · obtain ⟨a, has, ha⟩ := mem_iUnion₂.1 (hs hx)
        exact ⟨.inr ⟨a, has⟩, ha⟩
    obtain ⟨a, ha⟩ := hex
    refine ⟨Fintype.equivFin _ a, ?_⟩
    simpa only [core, kind, Equiv.symm_apply_apply] using ha
  obtain ⟨small, hsmallu, hsmallo, hsmallc⟩ := exists_iUnion_eq_closure_subset hcore
    (fun x => toFinite _) (eq_univ_of_forall fun x => mem_iUnion.2 (hcov x))
  have hA : ∀ c, IsCompact (coords (ch (kind c)) '' closure (small c)) := fun c =>
    isClosed_closure.isCompact.image_of_continuousOn
      ((continuousOn_coords _).mono ((hsmallc c).trans inter_subset_left))
  choose χ hχ hχc hχs hχr V hV hAV hVχ using fun c => DiracSystem.exists_cutoff (hA c)
    (hwd (kind c)) (image_subset_iff.2 ((hsmallc c).trans inter_subset_right))
  refine ⟨{
    atlas := {
      size := _
      chart := fun c => ch (kind c)
      triv := fun c => tr (kind c)
      core := core
      isOrientedChart := fun c => hor _
      source_subset := fun c => ?_
      isOpen_core := hcore
      isCompact_closure_core := fun c => (hK c).of_isClosed_subset isClosed_closure (hcl c)
      closure_core_subset := hcls
      exists_mem_core := hcov }
    box := fun c => bx (kind c)
    window := fun c => wd (kind c)
    cutoff := χ
    smallCore := small
    isCompact_box := fun c => hbx _
    box_subset := fun c => hbd _
    isOpen_window := fun c => hwd _
    window_subset := fun c => hwb _
    core_eq := fun c => rfl
    contDiff_cutoff := hχ
    hasCompactSupport_cutoff := hχc
    tsupport_cutoff_subset := hχs
    cutoff_mem_Icc := hχr
    isOpen_smallCore := hsmallo
    closure_smallCore_subset := hsmallc
    exists_mem_smallCore := fun x => mem_iUnion.1 (hsmallu ▸ mem_univ x)
    cutoff_eq_one := fun c x hx => eventually_of_mem
      ((hV c).mem_nhds (hAV c (mem_image_of_mem _ (subset_closure hx)))) (hVχ c)
    pole_or_interior := fun c => ?_ }⟩
  · show (ch (kind c)).source ⊆ P.baseSet (tr (kind c))
    rcases kind c with j | x
    · exact (Q.isPoleChart j).source_subset
    · exact hφP _
  · show (∃ j, ch (kind c) = Q.chart j ∧ tr (kind c) = Q.triv j ∧ bx (kind c) = Q.box j ∧
      wd (kind c) ⊆ {z | z 3 < δ j}) ∨ (bx (kind c) ⊆ domain (ch (kind c)) ∧
        (∀ z ∈ domain (ch (kind c)), 0 < z 3) ∧ (ch (kind c)).source ⊆ (𝓡∂ 4).interior W ∧
          closure (core c) ⊆ (𝓡∂ 4).interior W)
    rcases hk : kind c with j | x
    · exact .inl ⟨j, rfl, rfl, rfl, inter_subset_right⟩
    · refine .inr ⟨hBd _, fun z hz => domain_subset_pos (hφ _).1 (hφI _) hz, hφI _,
        (hcls c).trans ?_⟩
      rw [hk]
      exact hφI _

namespace AdaptedAtlas

omit [CompactSpace W] [T2Space W]
variable {Q : PoleCover g o t F} {δ : Fin Q.size → ℝ} (A : AdaptedAtlas Q δ)

/-- A point of a window in the half-space lies in the coordinate set. -/
theorem mem_domain_of_mem_window {c : Fin A.atlas.size} {z : Coord} (hz : z ∈ A.window c)
    (hz0 : 0 ≤ z 3) : z ∈ domain (A.atlas.chart c) :=
  A.box_subset c ⟨interior_subset (A.window_subset c hz), hz0⟩

/-- A point of a window in the half-space gives a point of the core. -/
theorem param_mem_core {c : Fin A.atlas.size} {z : Coord} (hz : z ∈ A.window c)
    (hz0 : 0 ≤ z 3) : param (A.atlas.chart c) z ∈ A.atlas.core c := by
  have hd := A.mem_domain_of_mem_window hz hz0
  rw [A.core_eq]
  exact ⟨param_mem_source hd, by rwa [mem_preimage, coords_param hd]⟩

/-- The region of a chart is the window above `y = 0`. -/
theorem region_eq (c : Fin A.atlas.size) : A.atlas.region c = A.window c ∩ {z | 0 < z 3} := by
  ext z
  refine ⟨fun hz => ⟨?_, hz.2⟩, fun hz => ⟨⟨A.mem_domain_of_mem_window hz.1 hz.2.le,
    A.param_mem_core hz.1 hz.2.le⟩, hz.2⟩⟩
  have h := hz.1.2
  rw [mem_preimage, A.core_eq] at h
  have h2 := h.2
  rwa [mem_preimage, coords_param hz.1.1] at h2

end AdaptedAtlas

end KapustinWitten

end
