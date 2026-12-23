/-
The coloured edges in the coordinates of a piece are smooth and closed.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.ColourForms
import Canon.Lemmas.Manifold3.KKT.Stokes.FamilyPiece

/-!
# Coloured edges in a piece

At pairs of distinct points in the domain of a parallel section a component of a polar family is
smooth and closed.  So the coloured edges of a graph without loops are smooth and have vanishing
cyclic derivative at the separated configurations of a piece inside that domain.

## Main results

* `Gauge.AxelrodSinger.IsPolarFamily.contDiffAt_pieceColourForms`
* `Gauge.AxelrodSinger.IsPolarFamily.pieceColourForms_closed`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module Manifold Jacobi Jacobi.PointClusters
open scoped Manifold ContDiff Topology
open Manifold3.KKT (familyModel familyPull pieceBox pieceMap pieceMap_ne_of_separated)

noncomputable section

namespace Gauge.AxelrodSinger

/-- A linear map applied to the values commutes with the exterior derivative. -/
theorem extDeriv_clm_comp {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {V V' : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup V'] [NormedSpace ℝ V'] {k : ℕ}
    (L : V →L[ℝ] V') {θ : X → X [⋀^Fin k]→L[ℝ] V} {x : X} (hθ : DifferentiableAt ℝ θ x) :
    _root_.extDeriv (fun y => L.compContinuousAlternatingMap (θ y)) x =
      L.compContinuousAlternatingMap (_root_.extDeriv θ x) := by
  have h : fderiv ℝ (fun y => L.compContinuousAlternatingMap (θ y)) x =
      (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ X V V' (Fin k) L).comp
        (fderiv ℝ θ x) :=
    ((ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ X V V' (Fin k) L).hasFDerivAt.comp x
      hθ.hasFDerivAt).fderiv
  refine ContinuousAlternatingMap.ext fun v => ?_
  simp [_root_.extDeriv, h, ContinuousAlternatingMap.alternatizeUncurryFin_apply, map_sum]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {P : PrincipalBundle G M} [ChartedSpace H' P.E]
  [IsManifold I' ∞ P.E]
  {hP : P.IsSmooth (𝓡 3) I I'} {Θ : P.flatConnections I I' hP}
  {B : LinearMap.BilinForm ℝ E}
  {τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)}
  {Ω : ℝ → P.E → P.E → (ℝ × EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3))
    [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {ρ : ℝ × P.E → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] (E →L[ℝ] E →L[ℝ] ℝ)}
  {U : Set M} {s : M → P.E}

/-- A component of a polar family in a parallel section is smooth at pairs of distinct points. -/
theorem IsPolarFamily.contDiffOn_familyComponent (h : IsPolarFamily Θ B τ α Ω ρ)
    (hs : IsParallelSection Θ U s) (ξ ζ : E) (p₀ : ℝ × (M × M)) :
    ContDiffOn ℝ ∞ (formInChartB familyModel p₀ (familyComponent Ω s ξ ζ))
      ((extChartAt familyModel p₀).target ∩ (extChartAt familyModel p₀).symm ⁻¹'
        {z | z.2.1 ∈ U ∧ z.2.2 ∈ U ∧ z.2.1 ≠ z.2.2}) := by
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)
  exact (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ (ℝ × E3 × E3)
      (E →L[ℝ] E →L[ℝ] ℝ) ℝ (Fin 2) ev).contDiff.comp_contDiffOn (h.smooth U U s s hs hs p₀)

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
/-- The pairs of distinct points of an open set, with a parameter, form an open set. -/
theorem isOpen_parameterDistinctPairs [T2Space M] (hU : IsOpen U) :
    IsOpen {z : ℝ × (M × M) | z.2.1 ∈ U ∧ z.2.2 ∈ U ∧ z.2.1 ≠ z.2.2} :=
  (hU.preimage (continuous_fst.comp continuous_snd)).inter
    ((hU.preimage (continuous_snd.comp continuous_snd)).inter
      (isOpen_ne_fun (continuous_fst.comp continuous_snd) (continuous_snd.comp continuous_snd)))

omit [IsManifold (𝓡 3) ∞ M] in
/-- The trace of an open set in a chart at one of its points is a neighbourhood. -/
theorem chart_mem_nhds {S : Set (ℝ × (M × M))} (hS : IsOpen S) {p : ℝ × (M × M)} (hp : p ∈ S) :
    (extChartAt familyModel p).target ∩ (extChartAt familyModel p).symm ⁻¹' S ∈
      𝓝 (extChartAt familyModel p p) :=
  inter_mem ((isOpen_extChartAt_target p).mem_nhds (mem_extChartAt_target p))
    ((continuousAt_extChartAt_symm (I := familyModel) p).preimage_mem_nhds
      (hS.mem_nhds (by rwa [extChartAt_to_inv])))

/-- A component of a polar family in a parallel section is closed off the diagonal. -/
theorem IsPolarFamily.familyComponent_closed [T2Space M] (h : IsPolarFamily Θ B τ α Ω ρ)
    (hs : IsParallelSection Θ U s) (ξ ζ : E) {z : ℝ × (M × M)}
    (hz : z ∈ {z : ℝ × (M × M) | z.2.1 ∈ U ∧ z.2.2 ∈ U ∧ z.2.1 ≠ z.2.2}) :
    Manifold.extDeriv familyModel (familyComponent Ω s ξ ζ) z = 0 := by
  let ev : (E →L[ℝ] E →L[ℝ] ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.apply ℝ ℝ ζ).comp (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) ξ)
  have hd : DifferentiableAt ℝ (Manifold.formInChartB (V := E →L[ℝ] E →L[ℝ] ℝ) (k := 2)
      familyModel z (familySectionForm Ω s s)) (extChartAt familyModel z z) :=
    ((h.smooth U U s s hs hs z).contDiffAt
      (chart_mem_nhds (isOpen_parameterDistinctPairs hs.1) hz)).differentiableAt (by simp)
  have h0 := h.closed U U s s hs hs z hz.1 hz.2.1 hz.2.2
  have hc := extDeriv_clm_comp ev hd
  simp only [Manifold.extDeriv, ModelWithCorners.range_eq_univ, extDerivWithin_univ] at h0 ⊢
  refine (Eq.trans ?_ (hc.trans (congrArg _ h0))).trans (ContinuousAlternatingMap.ext fun v => ?_)
  · rfl
  · exact map_zero ev

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {X Y : W → M} {w : ℝ × W}
  [T2Space M]

/-- The pull-back of a component by two smooth points apart in the domain of the section is
smooth, and closed. -/
theorem IsPolarFamily.familyPull_component (h : IsPolarFamily Θ B τ α Ω ρ)
    (hs : IsParallelSection Θ U s) (ξ ζ : E)
    (hev : ∀ᶠ v in 𝓝 w.2, ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ X v ∧ ContMDiffAt 𝓘(ℝ, W) (𝓡 3) ∞ Y v)
    (hX : X w.2 ∈ U) (hY : Y w.2 ∈ U) (hne : X w.2 ≠ Y w.2) :
    ContDiffAt ℝ ∞ (familyPull (familyComponent Ω s ξ ζ) X Y) w ∧
      _root_.extDeriv (familyPull (familyComponent Ω s ξ ζ) X Y) w = 0 := by
  let F : ℝ × W → ℝ × (M × M) := fun v => (v.1, X v.2, Y v.2)
  have hFev : ∀ᶠ v in 𝓝 w, ContMDiffAt 𝓘(ℝ, ℝ × W) familyModel ∞ F v := by
    filter_upwards [continuous_snd.continuousAt.eventually hev] with v hv
    exact contDiff_fst.contMDiff.contMDiffAt.prodMk
      ((hv.1.comp v contDiff_snd.contMDiff.contMDiffAt).prodMk
        (hv.2.comp v contDiff_snd.contMDiff.contMDiffAt))
  have hmem : F w ∈ {z : ℝ × (M × M) | z.2.1 ∈ U ∧ z.2.2 ∈ U ∧ z.2.1 ≠ z.2.2} := ⟨hX, hY, hne⟩
  have hopen := isOpen_parameterDistinctPairs (M := M) hs.1
  refine ⟨contDiffAt_pullback hopen (h.contDiffOn_familyComponent hs ξ ζ) hFev hmem, ?_⟩
  have hpull := extDeriv_pullback_apply (η := familyComponent Ω s ξ ζ) hFev
    ((((h.contDiffOn_familyComponent hs ξ ζ (F w)).contDiffAt
      (chart_mem_nhds hopen hmem)).differentiableAt (by simp)).differentiableWithinAt)
  have hzero : Manifold.pullback 𝓘(ℝ, ℝ × W) familyModel F
      (Manifold.extDeriv familyModel (familyComponent Ω s ξ ζ)) w = 0 := by
    unfold Manifold.pullback
    rw [h.familyComponent_closed hs ξ ζ hmem]
    ext v
    rfl
  rw [hzero] at hpull
  rw [← Manifold.extDeriv_self]
  exact hpull

omit [T2Space M] in
/-- A point of a piece moves smoothly near a configuration of the piece. -/
theorem eventually_contMDiffAt_piece {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {f₀ : E3 → M}
    {r ε : ℝ} {z : Fin m → M} (he : IsEndParametrisation o f₀) (hr : r ≤ 1)
    (hε : IsRadius f₀ r z ε) {x : Fin m → E3} (hx : x ∈ pieceBox f₀ z ε) (v : Fin m) :
    ∀ᶠ y in 𝓝 x, ContMDiffAt 𝓘(ℝ, Fin m → E3) (𝓡 3) ∞ (fun y => pieceMap f₀ z y v) y := by
  filter_upwards [(Manifold3.KKT.isOpen_pieceBox f₀ z ε).mem_nhds hx] with y hy
  exact (Manifold3.KKT.contMDiffAt_placeMap_ball he hr hε v
    (Manifold3.KKT.mem_closedBall_of_mem_pieceBox hy v)).comp y
      (contDiff_apply ℝ E3 v).contMDiff.contMDiffAt

variable {m : ℕ} {o : Manifold.Orientation (𝓡 3) M} {f₀ : E3 → M} {r ε : ℝ} {z : Fin m → M}
  {κ : Type*} {b : κ → E} {D : Jacobi.Diagram (Fin m) Empty}
  (he : IsEndParametrisation o f₀) (hr : r ≤ 1) (hε : IsRadius f₀ r z ε)
  (hzU : ∀ v, ∀ u ∈ Metric.closedBall (placeCentre f₀ (z v)) ε, placeMap f₀ (z v) u ∈ U)
  (hD : D.HasNoLoop) (h : IsPolarFamily Θ B τ α Ω ρ) (hs : IsParallelSection Θ U s)
  (c : Fin m × Fin 3 → κ) (t : ℝ) {x : Fin m → E3} (hx : x ∈ pieceBox f₀ z ε)
  (hsep : x ∈ Manifold3.KKT.separatedSet (place f₀ z)) (a : Fin m × Fin 3)
include he hr hε hzU hD h hs hx hsep

/-- **The coloured edges are smooth at separated configurations.** -/
theorem IsPolarFamily.contDiffAt_pieceColourForms :
    ContDiffAt ℝ ∞ (pieceColourForms Ω b D s f₀ z c a) (t, x) := by
  have hball := Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx
  exact (IsBoundedLinearMap.contDiff (𝕜 := ℝ) (E := (ℝ × (Fin m → E3)) [⋀^Fin 2]→L[ℝ] ℝ)
      (F := (ℝ × (Fin m → E3)) →L[ℝ] (ℝ × (Fin m → E3)) →L[ℝ] ℝ)
      Manifold3.KKT.isBoundedLinearMap_twoFormBilin).contDiffAt.comp (t, x)
    (h.familyPull_component (X := fun x => pieceMap f₀ z x a.1)
      (Y := fun x => pieceMap f₀ z x (D.slotPair a).1) (w := ((t, x) : ℝ × (Fin m → E3))) hs _ _
      (eventually_contMDiffAt_piece he hr hε hx a.1 |>.and
        (eventually_contMDiffAt_piece he hr hε hx (D.slotPair a).1))
      (hzU _ _ (hball _)) (hzU _ _ (hball _))
      (pieceMap_ne_of_separated he hr hε (fun _ _ => Iff.rfl) hball hsep (slot_ends_ne hD a)).1).1

/-- **The coloured edges are closed.** -/
theorem IsPolarFamily.pieceColourForms_closed (u v w : ℝ × (Fin m → E3)) :
    fderiv ℝ (pieceColourForms Ω b D s f₀ z c a) (t, x) u v w +
      fderiv ℝ (pieceColourForms Ω b D s f₀ z c a) (t, x) v w u +
        fderiv ℝ (pieceColourForms Ω b D s f₀ z c a) (t, x) w u v = 0 := by
  have hball := Manifold3.KKT.mem_closedBall_of_mem_pieceBox hx
  obtain ⟨h1, h2⟩ := h.familyPull_component (X := fun x => pieceMap f₀ z x a.1)
    (Y := fun x => pieceMap f₀ z x (D.slotPair a).1) (w := ((t, x) : ℝ × (Fin m → E3))) hs
    (b (c a)) (b (c (D.slotPair a)))
    ((eventually_contMDiffAt_piece he hr hε hx a.1).and
      (eventually_contMDiffAt_piece he hr hε hx (D.slotPair a).1))
    (hzU _ _ (hball _)) (hzU _ _ (hball _))
    (pieceMap_ne_of_separated he hr hε (fun _ _ => Iff.rfl) hball hsep (slot_ends_ne hD a)).1
  exact Manifold3.KKT.cyclic_fderiv_twoFormBilin (h1.differentiableAt (by simp)) h2 u v w

end Gauge.AxelrodSinger

end
