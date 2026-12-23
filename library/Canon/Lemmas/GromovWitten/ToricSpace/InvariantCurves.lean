/-
The holomorphic curves in a toric threefold that its torus turns into themselves.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.Components
import Canon.Lemmas.GromovWitten.ToricSpace.FixedPoints
import Canon.Lemmas.TopologicalVertex.Gluing.Effective
import Mathlib.Geometry.Manifold.Complex

/-!
# Invariant curves in the toric threefold of a triangulation

Let `f` be a holomorphic map from a compact Riemann surface to the toric threefold, which the torus
that fixes the volume form turns into itself, up to automorphisms of the surface. A component of the
surface on which `f` is not constant is a sphere, and `f` is `z ↦ z ^ k` from it onto the compact
invariant curve of an interior side.

## Main definitions

* `GromovWitten.ToricTriangulation.InteriorSide.lineCoordinate`: the coordinate of such a curve.

## Main results

* `GromovWitten.ToricTriangulation.InteriorSide.mem_range_line_iff`: the invariant curve of a side
  is the intersection of two divisors.
* `GromovWitten.ToricTriangulation.exists_line_cover`: maps that the torus turns into themselves.
-/

open Filter Function Set OnePoint StableMappingClass.Moduli Topology
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.ToricTriangulation

open FixedMaps (turn turn_coe turn_infty)

variable {X : ToricTriangulation}

/-! ### Divisors -/

/-- In the chart of a triangle the divisor of a vertex is given by one coordinate. -/
theorem mem_piece_compl_iff {σ : Fin X.numTriangles} {x : X.ComplexPoints}
    (hx : x ∈ X.piece (range (X.vertex σ))) (i : Fin 3) :
    x ∈ X.piece {X.vertex σ i}ᶜ ↔ chart σ x i ≠ 0 := by
  obtain ⟨u, rfl⟩ : ∃ u, X.chartMap σ u = x := ⟨_, chartMap_chart hx⟩
  simp [chartMap_mem_piece, (X.vertex_injective σ).eq_iff]

/-- A point of the chart of a triangle that lies on the divisors of two points of the plane. -/
theorem exists_vertex_eq {τ : Fin X.numTriangles} {u : Fin 3 → ℂ} {p q : ℤ × ℤ} (hpq : p ≠ q)
    (hp : X.chartMap τ u ∉ X.piece {p}ᶜ) (hq : X.chartMap τ u ∉ X.piece {q}ᶜ) :
    ∃ l, u = Pi.single (l + 2) (u (l + 2)) ∧
      (X.vertex τ l = p ∧ X.vertex τ (l + 1) = q ∨ X.vertex τ l = q ∧ X.vertex τ (l + 1) = p) := by
  have hmem {p : ℤ × ℤ} (h : X.chartMap τ u ∉ X.piece {p}ᶜ) : ∃ i, X.vertex τ i = p ∧ u i = 0 := by
    simpa [chartMap_mem_piece] using h
  have hsingle {i : Fin 3} (h0 : u i = 0) (h1 : u (i + 1) = 0) :
      u = Pi.single (i + 2) (u (i + 2)) := by
    have hcases (i k : Fin 3) : k = i ∧ k ≠ i + 2 ∨ k = i + 1 ∧ k ≠ i + 2 ∨ k = i + 2 := by
      decide +revert
    funext k
    obtain ⟨rfl, hk⟩ | ⟨rfl, hk⟩ | rfl := hcases i k
    · rw [h0, Pi.single_eq_of_ne hk]
    · rw [h1, Pi.single_eq_of_ne hk]
    · rw [Pi.single_eq_same]
  obtain ⟨k, hk, hk0⟩ := hmem hp
  obtain ⟨l, hl, hl0⟩ := hmem hq
  obtain rfl | rfl := (by decide : ∀ k l : Fin 3, k ≠ l → l = k + 1 ∨ k = l + 1) k l
    fun h => hpq (hk.symm.trans ((congrArg _ h).trans hl))
  exacts [⟨k, hsingle hk0 hl0, .inl ⟨hk, hl⟩⟩, ⟨l, hsingle hl0 hk0, .inr ⟨hl, hk⟩⟩]

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : Y → X.ComplexPoints}

/-- The points near which a holomorphic map lies in a divisor form whole components. -/
theorem isClopen_setOf_eventually_notMem_piece [IsManifold 𝓘(ℂ) 1 Y]
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f) (p : ℤ × ℤ) :
    IsClopen {y | ∀ᶠ z in 𝓝 y, f z ∉ X.piece {p}ᶜ} := by
  refine ⟨isClosed_iff_frequently.2 fun y hy => by_contra fun hyp => ?_,
    isOpen_setOfPred_eventually_nhds⟩
  have h1 : ∃ᶠ z in 𝓝[≠] y, f z ∉ X.piece {p}ᶜ := by
    rw [frequently_nhdsWithin_iff]
    exact hy.mono fun z hz => ⟨hz.self_of_nhds, fun h => hyp (h ▸ hz)⟩
  have h2 : f y ∉ X.piece {p}ᶜ := fun h => by
    obtain ⟨z, hz, hz'⟩ := ((h1.filter_mono nhdsWithin_le_nhds).and_eventually
      (((isOpen_piece _).preimage hf.continuous).mem_nhds h)).exists
    exact hz hz'
  obtain ⟨τ, hτ⟩ := exists_mem_piece (f y)
  obtain ⟨i, rfl⟩ : p ∈ range (X.vertex τ) := by
    by_contra hp
    exact h2 (piece_mono (subset_compl_singleton_iff.2 hp) hτ)
  have hW : IsOpen (f ⁻¹' X.piece (range (X.vertex τ))) := (isOpen_piece _).preimage hf.continuous
  have hg : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (fun z => chart τ (f z) i)
      (f ⁻¹' X.piece (range (X.vertex τ))) := fun z hz =>
    (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).mdifferentiableAt).comp z
      ((mdifferentiableAt_chart hz).comp z (hf z))).mdifferentiableWithinAt
  refine hyp ?_
  filter_upwards [hW.mem_nhds hτ, RiemannSurface.eventually_eq_of_frequently hW hg hτ (c := 0)
    ((h1.and_eventually (mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hτ))).mono fun z hz => by
      simpa [mem_piece_compl_iff hz.2] using hz.1)] with z hz hz0
  rw [mem_piece_compl_iff hz, not_not, hz0]

end

/-! ### The invariant curves -/

namespace InteriorSide

variable (e : X.InteriorSide)

theorem line_coe (u : ℂ) :
    e.line u = X.chartMap e.source.1 (Pi.single (e.source.2 + 2) u) :=
  rfl

/-- The torus turns the invariant curve of a side. -/
theorem smul_line (s : X.Vertex → Circle) (q : OnePoint ℂ) :
    s • e.line q = e.line (turn (chartCharacter e.source.1 (e.source.2 + 2) s) q) := by
  have h (i j : Fin 3) (c : Fin 3 → ℂ) (u : ℂ) :
      c i * (Pi.single j u : Fin 3 → ℂ) i = (Pi.single j (c j * u) : Fin 3 → ℂ) i := by
    obtain rfl | hij := eq_or_ne i j <;> simp [*]
  induction q using OnePoint.rec with
  | infty => rw [turn_infty, line_infty, smul_fixedPoint]
  | coe u =>
    rw [turn_coe, line_coe, line_coe, smul_chartMap]
    exact congrArg _ (funext fun i => h i _ (fun i => chartCharacter e.source.1 i s) u)

/-- The torus that fixes the volume form turns the invariant curve by every angle. -/
theorem exists_turn_eq (c : Circle) :
    ∃ s ∈ X.volumeTorus, chartCharacter e.source.1 (e.source.2 + 2) s = c := by
  have hm : e.source.2 + 2 ≠ e.source.2 + 2 + 1 := by simp
  obtain ⟨s, hs, hc⟩ := exists_chartCharacter_eq e.source.1
    (c := Pi.mulSingle (e.source.2 + 2) c * Pi.mulSingle (e.source.2 + 2 + 1) c⁻¹)
    (by simp [Finset.prod_mul_distrib])
  exact ⟨s, hs, (hc _).trans (by simp [hm])⟩

theorem smul_mem_range_line_iff {s : X.Vertex → Circle} {x : X.ComplexPoints} :
    s • x ∈ range e.line ↔ x ∈ range e.line := by
  have h (s : X.Vertex → Circle) {x : X.ComplexPoints} (hx : x ∈ range e.line) :
      s • x ∈ range e.line := by
    obtain ⟨q, rfl⟩ := hx
    exact ⟨_, (e.smul_line s q).symm⟩
  exact ⟨fun hx => inv_smul_smul s x ▸ h s⁻¹ hx, h s⟩

/-- **The invariant curve of a side** is the intersection of the divisors of its vertices. -/
theorem mem_range_line_iff {x : X.ComplexPoints} :
    x ∈ range e.line ↔ x ∉ X.piece {e.start}ᶜ ∧ x ∉ X.piece {e.finish}ᶜ := by
  have hrot (i : Fin 3) : i ≠ i + 2 ∧ i + 1 ≠ i + 2 ∧ i ≠ i + 1 := by decide +revert
  have hmem {σ : Fin X.numTriangles} {u : Fin 3 → ℂ} {i : Fin 3} (h : u i = 0) :
      X.chartMap σ u ∉ X.piece {X.vertex σ i}ᶜ := fun h' => chartMap_mem_piece.1 h' i (by simp) h
  constructor
  · rintro ⟨q, rfl⟩
    induction q using OnePoint.rec with
    | infty =>
      rw [← e.vertex_target_succ, ← e.vertex_target]
      exact ⟨hmem rfl, hmem rfl⟩
    | coe u =>
      exact ⟨hmem (Pi.single_eq_of_ne (hrot _).1 _), hmem (Pi.single_eq_of_ne (hrot _).2.1 _)⟩
  · obtain ⟨τ, hτ⟩ := exists_mem_piece x
    obtain ⟨u, rfl⟩ : ∃ u, X.chartMap τ u = x := ⟨_, chartMap_chart hτ⟩
    rintro ⟨h1, h2⟩
    obtain ⟨l, hu, ⟨h3, h4⟩ | ⟨h3, h4⟩⟩ := exists_vertex_eq
      (fun h => (hrot _).2.2 (X.vertex_injective _ h)) h1 h2
    · have h5 := X.eq_of_vertex_eq (a := (τ, l)) (b := e.source) h3 h4
      exact ⟨(u (l + 2) : ℂ), by rw [line_coe, ← h5, ← hu]⟩
    · have h5 := X.eq_of_vertex_eq (a := (τ, l)) (b := e.target) (h3.trans e.vertex_target.symm)
        (h4.trans e.vertex_target_succ.symm)
      by_cases h0 : u (l + 2) = 0
      · exact ⟨∞, by rw [line_infty, fixedPoint, ← h5, hu, h0, Pi.single_zero]⟩
      · refine ⟨((u (l + 2))⁻¹ : ℂ), ?_⟩
        rw [line_coe, e.chartMap_single (inv_ne_zero h0), inv_inv, ← h5, ← hu]

/-- The **coordinate of an invariant curve**, with the value `∞` off the chart of its first
triangle. -/
def lineCoordinate (x : X.ComplexPoints) : OnePoint ℂ :=
  open Classical in
  if x ∈ X.piece (range (X.vertex e.source.1)) then (chart e.source.1 x (e.source.2 + 2) : ℂ)
  else ∞

theorem line_infty_notMem : e.line ∞ ∉ X.piece (range (X.vertex e.source.1)) := fun h =>
  chartMap_mem_piece.1 h (e.target.2 + 2) e.swap.apex_source_notMem rfl

theorem line_coe_mem (u : ℂ) : e.line u ∈ X.piece (range (X.vertex e.source.1)) :=
  range_chartMap (X := X) _ ▸ mem_range_self _

@[simp]
theorem lineCoordinate_line (q : OnePoint ℂ) : e.lineCoordinate (e.line q) = q := by
  induction q using OnePoint.rec with
  | infty => exact if_neg e.line_infty_notMem
  | coe u =>
    refine (if_pos (e.line_coe_mem u)).trans ?_
    rw [line_coe, chart_chartMap, Pi.single_eq_same]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {f : Y → X.ComplexPoints} {y : Y}

/-- The coordinate of a holomorphic map to an invariant curve is holomorphic. -/
theorem mdifferentiableAt_lineCoordinate
    (hf : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f y) (h : ∀ᶠ z in 𝓝 y, f z ∈ range e.line) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => e.lineCoordinate (f z)) y := by
  have hchart {σ : Fin X.numTriangles} (hσ : f y ∈ X.piece (range (X.vertex σ))) (i : Fin 3) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun z => ((chart σ (f z) i : ℂ) : OnePoint ℂ)) y :=
    (CFT.mdifferentiable_coe_onePoint _).comp y
      (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 3 => ℂ) i).mdifferentiableAt).comp y
        ((mdifferentiableAt_chart hσ).comp y hf))
  by_cases hy : f y ∈ X.piece (range (X.vertex e.source.1))
  · refine (hchart hy (e.source.2 + 2)).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((isOpen_piece _).mem_nhds hy)] with z hz
    exact if_pos hz
  · have hτ : f y ∈ X.piece (range (X.vertex e.target.1)) := by
      obtain ⟨q, hq⟩ := h.self_of_nhds
      induction q using OnePoint.rec with
      | infty => exact hq ▸ range_chartMap (X := X) _ ▸ mem_range_self _
      | coe u => exact (hy (hq ▸ e.line_coe_mem u)).elim
    have hinv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) sphereInv :=
      ComplementaryLemmas.Plumbing.mdifferentiable_of_finite sphereInvHomeomorph.continuous
        (finite_singleton 0) (g := fun z => z⁻¹) fun _ hz =>
          ⟨differentiableAt_inv hz, sphereInv_coe_of_ne hz⟩
    refine ((hinv _).comp y (hchart hτ (e.target.2 + 2))).congr_of_eventuallyEq ?_
    filter_upwards [hf.continuousAt.preimage_mem_nhds ((isOpen_piece _).mem_nhds hτ), h]
      with z hz ⟨q, hq⟩
    rw [comp_apply, ← hq, lineCoordinate_line]
    rw [mem_preimage, ← hq] at hz
    induction q using OnePoint.rec with
    | infty => simp [line_infty, fixedPoint]
    | coe u =>
      have hu : u ≠ 0 := fun hu => chartMap_mem_piece.1 hz (e.source.2 + 2)
        e.apex_source_notMem (by rw [hu, Pi.single_zero]; rfl)
      rw [line_coe, e.chartMap_single hu, chart_chartMap, Pi.single_eq_same,
        sphereInv_coe_of_ne (inv_ne_zero hu), inv_inv]

end InteriorSide

/-! ### Maps that the torus turns into themselves -/

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] [CompactSpace Y]
  {f : Y → X.ComplexPoints}

/-- If the image of a compact Riemann surface is invariant under the torus, then every component on
which the map is not constant is mapped to the invariant curve of an interior side. -/
theorem exists_side (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (h : ∀ s ∈ X.volumeTorus, ∀ y, s • f y ∈ range f) {x : Y}
    (hx : ∃ y ∈ connectedComponent x, f y ≠ f x) :
    ∃ e : X.InteriorSide, ∀ y ∈ connectedComponent x, f y ∈ range e.line := by
  have hcon : IsPreconnected (connectedComponent x) := isPreconnected_connectedComponent
  -- a point that is not fixed
  obtain ⟨y, hy, hyσ⟩ : ∃ y ∈ connectedComponent x, f y ∉ range X.fixedPoint := by
    by_contra! hfix
    obtain ⟨y, hy, hne⟩ := hx
    exact hne (hcon.constant_of_mapsTo (finite_range _).isDiscrete
      hf.continuous.continuousOn hfix hy mem_connectedComponent)
  obtain ⟨σ, hσ⟩ := exists_mem_piece (f y)
  obtain ⟨k, hk⟩ : ∃ k, chart σ (f y) k ≠ 0 := by
    by_contra! h0
    exact hyσ ⟨σ, (congrArg _ (funext h0).symm).trans (chartMap_chart hσ)⟩
  -- the other coordinates of its chart vanish on the component
  have key (j : Fin 3) (hj : j ≠ k) (z) (hz : z ∈ connectedComponent x) :
      f z ∉ X.piece {X.vertex σ j}ᶜ := by
    have h1 : y ∈ {y | ∀ᶠ z in 𝓝 y, f z ∉ X.piece {X.vertex σ j}ᶜ} := by
      have h2 := (chart σ).continuousAt (x := f y) (by rwa [chart_source])
      filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds ((isOpen_piece _).mem_nhds hσ),
        (((continuous_apply k).continuousAt.comp h2).comp hf.continuous.continuousAt).eventually_ne
          hk] with z hz hzk
      rw [mem_piece_compl_iff hz, not_not]
      exact (eq_zero_or_eq_zero_of_smul_mem_range hf h
        (chartMap_chart hz).symm hj).resolve_right hzk
    rw [connectedComponent_eq hy] at hz
    exact ((isClopen_setOf_eventually_notMem_piece hf _).connectedComponent_subset h1
      hz).self_of_nhds
  obtain ⟨h1, h2, h3⟩ := (by decide : ∀ k : Fin 3, k + 1 ≠ k ∧ k + 1 + 1 ≠ k ∧ k + 1 ≠ k + 1 + 1) k
  by_cases hadj : ∃ b, X.Adjacent (σ, k + 1) b
  · obtain ⟨b, hb⟩ := hadj
    exact ⟨⟨((σ, k + 1), b), hb⟩, fun z hz =>
      (InteriorSide.mem_range_line_iff _).2 ⟨key _ h1 z hz, key _ h2 z hz⟩⟩
  · -- otherwise the component is mapped to the chart
    have hall (z) (hz : z ∈ connectedComponent x) : f z ∈ X.piece (range (X.vertex σ)) := by
      obtain ⟨τ, hτ⟩ := exists_mem_piece (f z)
      have h4 := key _ h1 z hz
      have h5 := key _ h2 z hz
      rw [← chartMap_chart hτ] at h4 h5
      obtain ⟨l, -, ⟨h6, h7⟩ | ⟨h6, h7⟩⟩ := exists_vertex_eq
        (fun h => h3 (X.vertex_injective _ h)) h4 h5
      · obtain rfl : τ = σ := congrArg Prod.fst
          (X.eq_of_vertex_eq (a := (τ, l)) (b := (σ, k + 1)) h6 h7)
        exact hτ
      · exact (hadj ⟨(τ, l), h7.symm, h6.symm⟩).elim
    have := ChartedSpace.locallyConnectedSpace ℂ Y
    obtain ⟨z, hz, hne⟩ := hx
    have h4 := MDifferentiableOn.apply_eq_of_isPreconnected_isCompact_isOpen
      (f := fun z => chart σ (f z)) (fun z hz =>
        ((mdifferentiableAt_chart (hall z hz)).comp z (hf z)).mdifferentiableWithinAt) hcon
      isClosed_connectedComponent.isCompact isOpen_connectedComponent hz mem_connectedComponent
    exact (hne ((chart σ).injOn (by rw [chart_source]; exact hall z hz)
      (by rw [chart_source]; exact hall x mem_connectedComponent) h4)).elim

/-- **Maps that the torus turns into themselves**, up to automorphisms of the surface: a component
on which the map is not constant is a sphere, and the map is `z ↦ z ^ k` from it onto the invariant
curve of an interior side. -/
theorem exists_line_cover (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (h : ∀ s ∈ X.volumeTorus, ∃ b : RiemannSurface.Biholomorph Y Y,
      ∀ y, f (b.toEquiv y) = s • f y) {x : Y} (hx : ∃ y ∈ connectedComponent x, f y ≠ f x) :
    ∃ (e : X.InteriorSide) (k : ℕ), 0 < k ∧ ∃ j : OnePoint ℂ → Y, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) j ∧
      IsOpenEmbedding j ∧ range j = connectedComponent x ∧
        ∀ q, f (j q) = e.line (q.map (· ^ k)) := by
  classical
  have := ChartedSpace.locallyConnectedSpace ℂ Y
  obtain ⟨e, he⟩ := exists_side hf (fun s hs y => by
    obtain ⟨b, hb⟩ := h s hs
    exact ⟨_, hb y⟩) hx
  set g : Y → OnePoint ℂ := fun y =>
    if ∀ z ∈ connectedComponent y, f z ∈ range e.line then e.lineCoordinate (f y) else (0 : ℂ)
  have hg1 {y} (hy : ∀ z ∈ connectedComponent y, f z ∈ range e.line) :
      g y = e.lineCoordinate (f y) := if_pos hy
  have hgx (y) (hy : y ∈ connectedComponent x) : f y = e.line (g y) := by
    rw [hg1 (connectedComponent_eq hy ▸ he)]
    obtain ⟨q, hq⟩ := he y hy
    rw [← hq, e.lineCoordinate_line]
  have hg : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) g := fun y => by
    have hnear : ∀ᶠ z in 𝓝 y, connectedComponent z = connectedComponent y := by
      filter_upwards [isOpen_connectedComponent.mem_nhds mem_connectedComponent] with z hz
      exact (connectedComponent_eq hz).symm
    by_cases hy : ∀ z ∈ connectedComponent y, f z ∈ range e.line
    · refine (e.mdifferentiableAt_lineCoordinate (hf y) ?_).congr_of_eventuallyEq ?_
      · exact mem_of_superset (isOpen_connectedComponent.mem_nhds mem_connectedComponent) hy
      · filter_upwards [hnear] with z hz
        exact if_pos (hz ▸ hy)
    · refine (mdifferentiableAt_const (c := ((0 : ℂ) : OnePoint ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [hnear] with z hz
      exact if_neg (hz ▸ hy)
  have hturn (c : Circle) : ∃ b : RiemannSurface.Biholomorph Y Y,
      ∀ y, g (b.toEquiv y) = turn c (g y) := by
    obtain ⟨s, hs, hsc⟩ := e.exists_turn_eq c
    obtain ⟨b, hb⟩ := h s hs
    refine ⟨b, fun y => ?_⟩
    have hcc : connectedComponent (b.toEquiv y) = b.toEquiv '' connectedComponent y := by
      have h1 := (biholHomeomorph b).image_connectedComponentIn (mem_univ y)
      rw [connectedComponentIn_univ, image_univ, (biholHomeomorph b).range_coe,
        connectedComponentIn_univ] at h1
      exact h1.symm
    have hiff : (∀ z ∈ connectedComponent (b.toEquiv y), f z ∈ range e.line) ↔
        ∀ z ∈ connectedComponent y, f z ∈ range e.line := by
      rw [hcc, forall_mem_image]
      simp only [hb, e.smul_mem_range_line_iff]
    by_cases hy : ∀ z ∈ connectedComponent y, f z ∈ range e.line
    · rw [hg1 hy, hg1 (hiff.2 hy), hb]
      obtain ⟨q, hq⟩ := hy y mem_connectedComponent
      rw [← hq, e.smul_line, e.lineCoordinate_line, e.lineCoordinate_line, hsc]
    · rw [show g y = (0 : ℂ) from if_neg hy, show g (b.toEquiv y) = (0 : ℂ) from
        if_neg (hiff.not.2 hy), turn_coe, mul_zero]
  obtain ⟨k, hk, j, hj, hj', hr, hq⟩ := FixedMaps.exists_cover hg
    (fun _ => FixedMaps.exists_injOn_of_turn hg hturn) (x := x) (by
      obtain ⟨y, hy, hne⟩ := hx
      refine ⟨y, hy, fun hgy => hne ?_⟩
      rw [hgx y hy, hgx x mem_connectedComponent, hgy])
  exact ⟨e, k, hk, j, hj, hj', hr, fun q => by rw [hgx _ (hr ▸ mem_range_self q), hq]⟩

end GromovWitten.ToricTriangulation
