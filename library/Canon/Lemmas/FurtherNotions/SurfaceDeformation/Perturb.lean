/-
Diagrams over a surface whose parts are taken from different times of a deformation.
-/
import Canon.Lemmas.FurtherNotions.SurfaceDeformation.Data
import Canon.Lemmas.RibbonGraph.Surface.Diagram
import Canon.Lemmas.RibbonGraph.Surface.Generic.Push
import Canon.Lemmas.RibbonGraph.Surface.RibbonPatch
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Hybrids of the diagrams of a deformation

A map into `M × ℝ`, for a surface `M`, is read in a chart of `M` as a map into space. This is
smooth where the map is, and its derivative is the differential `RibbonGraphB.spaceDeriv`, read in
the chart.

Let curves, framings and squares on a coloured ribbon graph form a ribbon diagram over a surface
at every time. Near one time the parts of the diagram can be given times of their own: a time for
every coupon, and for every ribbon a time that changes slowly along it, is the time of the coupon
near an end attached to a coupon, and is constant near a free end. The result is a ribbon diagram
again, because being embedded is an open condition and near the ends the curves are those of one
diagram.

## Main definitions

* `FurtherNotions.SurfaceDeformation.chartCoord`: a map into `M × ℝ` read in a chart.

## Main results

* `FurtherNotions.SurfaceDeformation.fderiv_chartCoord`: its derivative.
* `FurtherNotions.SurfaceDeformation.contDiffOn_mapDeriv_chart`: smooth vectors along a map are smooth
  in a chart.
* `FurtherNotions.SurfaceDeformation.exists_diagram_reclock`: all times close to one time.
-/

open FurtherNotions
open Set Function Bundle RibbonGraphB CategoryTheory MonoidalCategory Filter TopologicalSpace
open RibbonGraphB.SurfaceDiagram
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace FurtherNotions.SurfaceDeformation

/-! ### Maps read in a chart -/

section

/-- The lift of an injective map of the plane to space is injective. -/
theorem liftPlane_injective_of_injective {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : Injective L) :
    Injective (liftPlane L) := by
  intro u v h
  simp only [liftPlane_apply] at h
  have h1 : L (u.1, u.2.1) = L (v.1, v.2.1) :=
    Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.1) h)
  have h2 := hL h1
  exact Prod.ext (congrArg Prod.fst h2 :)
    (Prod.ext (congrArg Prod.snd h2 :) (congrArg (fun z => z.2.2) h))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M] {E F : Type*}

/-- A map into `M × ℝ` with the point of the surface read in the chart around `x`. -/
def chartCoord (x : M) (f : E → M × ℝ) (z : E) : ℝ × ℝ × ℝ :=
  ((chartAt (ℝ × ℝ) x (f z).1).1, (chartAt (ℝ × ℝ) x (f z).1).2, (f z).2)

/-- Two points of `M × ℝ` over a chart with the same coordinates are equal. -/
theorem eq_of_chartCoord_eq {x : M} {f : E → M × ℝ} {g : F → M × ℝ} {z : E} {w : F}
    (hz : (f z).1 ∈ (chartAt (ℝ × ℝ) x).source) (hw : (g w).1 ∈ (chartAt (ℝ × ℝ) x).source)
    (h : chartCoord x f z = chartCoord x g w) : f z = g w :=
  Prod.ext ((chartAt (ℝ × ℝ) x).injOn hz hw
    (Prod.ext (congrArg Prod.fst h :) (congrArg (fun v => v.2.1) h :)))
    (congrArg (fun v => v.2.2) h :)

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-- The derivative of a chart is injective at the points of its domain. -/
theorem mapDeriv_chart_injective {x p : M} (hp : p ∈ (chartAt (ℝ × ℝ) x).source) :
    Injective (mapDeriv (chartAt (ℝ × ℝ) x) p) :=
  liftPlane_injective_of_injective
    ((mdifferentiable_chart (I := 𝓘(ℝ, ℝ × ℝ)) x).mfderiv_injective hp)

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinates of a smooth map are smooth. -/
theorem contDiffAt_chartCoord {f : E → M × ℝ} {x : M} {z : E}
    (hf : ContMDiffAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f z)
    (hz : (f z).1 ∈ (chartAt (ℝ × ℝ) x).source) : ContDiffAt ℝ ∞ (chartCoord x f) z := by
  have h1 : ContDiffAt ℝ ∞ (fun z => chartAt (ℝ × ℝ) x (f z).1) z :=
    contMDiffAt_iff_contDiffAt.1 (((contMDiffOn_chart (x := x)).contMDiffAt
      ((chartAt (ℝ × ℝ) x).open_source.mem_nhds hz)).comp z hf.fst)
  exact h1.fst.prodMk (h1.snd.prodMk (contMDiffAt_iff_contDiffAt.1 hf.snd))

/-- The derivative of the coordinates is the differential, read in the chart. -/
theorem fderiv_chartCoord {f : E → M × ℝ} {x : M} {z : E}
    (hf : MDifferentiableAt 𝓘(ℝ, E) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) f z)
    (hz : (f z).1 ∈ (chartAt (ℝ × ℝ) x).source) (w : E) :
    fderiv ℝ (chartCoord x f) z w =
      mapDeriv (chartAt (ℝ × ℝ) x) (f z).1 (spaceDeriv f z w) := by
  have hc := (mdifferentiable_chart (I := 𝓘(ℝ, ℝ × ℝ)) x).mdifferentiableAt hz
  have h1 : DifferentiableAt ℝ (fun z => chartAt (ℝ × ℝ) x (f z).1) z :=
    mdifferentiableAt_iff_differentiableAt.1 (hc.comp z hf.fst)
  have h2 : DifferentiableAt ℝ (fun z => (f z).2) z :=
    mdifferentiableAt_iff_differentiableAt.1 hf.snd
  have hd : DifferentiableAt ℝ (chartCoord x f) z := h1.fst.prodMk (h1.snd.prodMk h2)
  exact (spaceDeriv_plane hd w).symm.trans
    (spaceDeriv_map (f := chartAt (ℝ × ℝ) x) (g := f) hc hf.fst w)

/-- Read in a chart of the surface, smooth vectors along a map into `M × ℝ` are smooth. -/
theorem contDiffOn_mapDeriv_chart {f : E → M × ℝ} {n : E → ℝ × ℝ × ℝ}
    (hn : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun z =>
      (⟨(f z).1, ((n z).1, (n z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
    (hn3 : ContDiff ℝ ∞ fun z => (n z).2.2) (x : M) :
    ContDiffOn ℝ ∞ (fun z => mapDeriv (chartAt (ℝ × ℝ) x) (f z).1 (n z))
      ((fun z => (f z).1) ⁻¹' (chartAt (ℝ × ℝ) x).source) := by
  set c := chartAt (ℝ × ℝ) x with hc
  have h1 := (contMDiffOn_chart (I := 𝓘(ℝ, ℝ × ℝ)) (n := ∞)
    (x := x)).contMDiffOn_tangentMapWithin (m := ∞) le_rfl c.open_source.uniqueMDiffOn
  have h2 : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × ℝ).tangent ∞
      (fun z => tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) c ⟨(f z).1, ((n z).1, (n z).2.1)⟩)
      ((fun z => (f z).1) ⁻¹' c.source) := by
    refine (h1.comp hn.contMDiffOn fun z hz => hz).congr fun z hz => ?_
    exact (tangentMapWithin_eq_tangentMap (c.open_source.uniqueMDiffWithinAt hz)
      ((mdifferentiable_chart x).mdifferentiableAt hz)).symm
  have h3 := contMDiffOn_iff_contDiffOn.1 ((contMDiff_snd_tangentBundle_modelSpace (ℝ × ℝ)
    𝓘(ℝ, ℝ × ℝ)).comp_contMDiffOn h2)
  exact h3.fst.prodMk (h3.snd.prodMk hn3.contDiffOn)

end

section

/-- An injective linear map keeps and reflects the independence of two vectors. -/
theorem linearIndependent_map_iff {L : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ} (hL : Injective L)
    (a b : ℝ × ℝ × ℝ) : LinearIndependent ℝ ![L a, L b] ↔ LinearIndependent ℝ ![a, b] := by
  have e : ∀ s t : ℝ, s • L a + t • L b = 0 ↔ s • a + t • b = 0 := fun s t => by
    rw [← map_smul, ← map_smul, ← map_add, map_eq_zero_iff L hL]
  simp only [LinearIndependent.pair_iff, e]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-- The curve `s ↦ f (T s, s)` has the velocity of `f` in the direction `(T' s, 1)`. -/
theorem spaceDeriv_reclock {f : ℝ × ℝ → M × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f) {T : ℝ → ℝ} {s : ℝ}
    (hT : DifferentiableAt ℝ T s) :
    spaceDeriv (fun s => f (T s, s)) s 1 = spaceDeriv f (T s, s) (deriv T s, 1) :=
  spaceDeriv_comp (P := f) (g := fun s : ℝ => (T s, s)) (x := s)
    (hf.mdifferentiableAt (by simp)) (hT.hasFDerivAt.prodMk (hasFDerivAt_id s)) 1

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M]

/-! ### Slow changes of the time -/

/-- Near a point at which the vectors `n` are independent of the velocities of the curves
`f (t, ·)` they are independent of the velocity of `f` in all directions close to those of the
curves, and one linear function of the coordinates grows in all these directions. -/
theorem exists_pos_independent {f : ℝ × ℝ → M × ℝ} {n : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f)
    (hn : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun z =>
      (⟨(f z).1, ((n z).1, (n z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
    (hn3 : ContDiff ℝ ∞ fun z => (n z).2.2) {t₀ s₀ : ℝ}
    (h : LinearIndependent ℝ ![spaceDeriv (fun s => f (t₀, s)) s₀ 1, n (t₀, s₀)]) :
    ∃ (x : M) (l : ℝ × ℝ × ℝ →L[ℝ] ℝ), ∃ ε > 0, ∀ t s u : ℝ, |t - t₀| < ε → |s - s₀| < ε →
      |u| < ε → (f (t, s)).1 ∈ (chartAt (ℝ × ℝ) x).source ∧
        LinearIndependent ℝ ![spaceDeriv f (t, s) (u, 1), n (t, s)] ∧
          0 < l (fderiv ℝ (chartCoord x f) (t, s) (u, 1)) := by
  set x := (f (t₀, s₀)).1 with hx
  have hJ : IsOpen ((fun z => (f z).1) ⁻¹' (chartAt (ℝ × ℝ) x).source) :=
    (chartAt (ℝ × ℝ) x).open_source.preimage (continuous_fst.comp hf.continuous)
  have h₀J : (t₀, s₀) ∈ (fun z => (f z).1) ⁻¹' (chartAt (ℝ × ℝ) x).source :=
    mem_chart_source _ _
  set a : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ := fun w => fderiv ℝ (chartCoord x f) w.1 (w.2, 1) with ha
  set b : (ℝ × ℝ) × ℝ → ℝ × ℝ × ℝ :=
    fun w => mapDeriv (chartAt (ℝ × ℝ) x) (f w.1).1 (n w.1) with hb
  have hab : ∀ w : (ℝ × ℝ) × ℝ, (f w.1).1 ∈ (chartAt (ℝ × ℝ) x).source →
      (LinearIndependent ℝ ![a w, b w] ↔
        LinearIndependent ℝ ![spaceDeriv f w.1 (w.2, 1), n w.1]) := fun w hw => by
    show LinearIndependent ℝ ![fderiv ℝ (chartCoord x f) w.1 (w.2, 1), b w] ↔ _
    rw [fderiv_chartCoord (hf.mdifferentiableAt (by simp)) hw]
    exact linearIndependent_map_iff (mapDeriv_chart_injective hw) _ _
  have e : spaceDeriv (fun s => f (t₀, s)) s₀ 1 = spaceDeriv f (t₀, s₀) (0, 1) := by
    have := spaceDeriv_reclock hf (T := fun _ => t₀) (s := s₀) (differentiableAt_const _)
    rwa [deriv_const] at this
  rw [e] at h
  have h₀ : LinearIndependent ℝ ![a ((t₀, s₀), 0), b ((t₀, s₀), 0)] :=
    (hab ((t₀, s₀), 0) h₀J).2 h
  obtain ⟨l, -, hl⟩ := exists_dual_vector ℝ (a ((t₀, s₀), 0))
    (norm_ne_zero_iff.2 (h₀.ne_zero 0))
  have hfst : Tendsto Prod.fst (𝓝 ((t₀, s₀), (0 : ℝ))) (𝓝 (t₀, s₀)) := continuousAt_fst
  have hac : ContinuousAt a ((t₀, s₀), 0) := by
    have h1 := ((contDiffAt_chartCoord hf.contMDiffAt h₀J).fderiv_right (m := 0)
      (by simp)).continuousAt
    exact ContinuousAt.clm_apply (h1.tendsto.comp hfst)
      (continuousAt_snd.prodMk continuousAt_const)
  have hbc : ContinuousAt b ((t₀, s₀), 0) :=
    ((contDiffOn_mapDeriv_chart hn hn3 x).continuousOn.continuousAt
      (hJ.mem_nhds h₀J)).tendsto.comp hfst
  have h1 : ∀ᶠ w : (ℝ × ℝ) × ℝ in 𝓝 ((t₀, s₀), 0),
      (f w.1).1 ∈ (chartAt (ℝ × ℝ) x).source :=
    continuousAt_fst.eventually (hJ.mem_nhds h₀J)
  have h2 : ∀ᶠ w in 𝓝 ((t₀, s₀), (0 : ℝ)), LinearIndependent ℝ ![a w, b w] := by
    have hc : ContinuousAt (fun w => ![a w, b w]) ((t₀, s₀), (0 : ℝ)) := by
      refine continuousAt_pi.2 fun i => ?_
      fin_cases i
      · exact hac
      · exact hbc
    exact hc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h₀)
  have h3 : ∀ᶠ w in 𝓝 ((t₀, s₀), (0 : ℝ)), 0 < l (a w) := by
    refine (l.continuous.continuousAt.comp hac).eventually (lt_mem_nhds ?_)
    show 0 < l (a ((t₀, s₀), 0))
    rw [hl]
    simpa using h₀.ne_zero 0
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (h1.and (h2.and h3))
  refine ⟨x, l, ε, hε, fun t s u ht hs hu => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball (y := ((t, s), u)) (by
    simp only [Prod.dist_eq, Real.dist_eq, sub_zero, max_lt_iff]
    exact ⟨⟨ht, hs⟩, hu⟩)
  exact ⟨h1, (hab ((t, s), u) h1).1 h2, h3⟩

/-- **Framed curves stay immersed under slow changes of the time.** Let `f (t, s)` be a smooth
family of curves with vectors `n (t, s)` along them, independent of the velocity at the time `t₀`
and the parameters `s ∈ [0, 1]`. If `T` is a function close to `t₀` with small derivative, the
vectors are independent of the velocity of the curve `s ↦ f (T s, s)`, and this curve is injective
on short intervals. -/
theorem exists_pos_immersed {f : ℝ × ℝ → M × ℝ} {n : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ f)
    (hn : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun z =>
      (⟨(f z).1, ((n z).1, (n z).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M))
    (hn3 : ContDiff ℝ ∞ fun z => (n z).2.2) {t₀ : ℝ}
    (h : ∀ s ∈ Icc (0 : ℝ) 1,
      LinearIndependent ℝ ![spaceDeriv (fun s => f (t₀, s)) s 1, n (t₀, s)]) :
    ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ → ℝ, Differentiable ℝ T →
      (∀ s ∈ Icc (-1 : ℝ) 2, |T s - t₀| < ε ∧ |deriv T s| < ε) → ∀ s ∈ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![spaceDeriv (fun s => f (T s, s)) s 1, n (T s, s)] ∧
          ∀ s', |s' - s| < ε → f (T s', s') = f (T s, s) → s' = s := by
  suffices H : ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ → ℝ, Differentiable ℝ T →
      (∀ s ∈ Icc (-1 : ℝ) 2, |T s - t₀| < ε ∧ |deriv T s| < ε) → ∀ s ∈ Icc (0 : ℝ) 1 ∩ Icc 0 1,
        LinearIndependent ℝ ![spaceDeriv (fun s => f (T s, s)) s 1, n (T s, s)] ∧
          ∀ s', |s' - s| < ε → f (T s', s') = f (T s, s) → s' = s by
    simpa only [inter_self] using H
  refine isCompact_Icc.induction_on (p := fun S : Set ℝ => ∃ ε ∈ Ioo (0 : ℝ) 1, ∀ T : ℝ → ℝ,
    Differentiable ℝ T → (∀ s ∈ Icc (-1 : ℝ) 2, |T s - t₀| < ε ∧ |deriv T s| < ε) →
      ∀ s ∈ S ∩ Icc (0 : ℝ) 1,
        LinearIndependent ℝ ![spaceDeriv (fun s => f (T s, s)) s 1, n (T s, s)] ∧
          ∀ s', |s' - s| < ε → f (T s', s') = f (T s, s) → s' = s) ?_ ?_ ?_ ?_
  · exact ⟨1 / 2, by norm_num, fun _ _ _ s hs => absurd hs.1 (notMem_empty s)⟩
  · rintro S S' hS ⟨ε, hε, H⟩
    exact ⟨ε, hε, fun T hT hT' s hs => H T hT hT' s ⟨hS hs.1, hs.2⟩⟩
  · rintro S S' ⟨ε, hε, H⟩ ⟨ε', hε', H'⟩
    refine ⟨min ε ε', ⟨lt_min hε.1 hε'.1, (min_le_left _ _).trans_lt hε.2⟩, ?_⟩
    rintro T hT hT' s ⟨hs | hs, hs01⟩
    · obtain ⟨h1, h2⟩ := H T hT (fun s hs => ⟨(hT' s hs).1.trans_le (min_le_left _ _),
        (hT' s hs).2.trans_le (min_le_left _ _)⟩) s ⟨hs, hs01⟩
      exact ⟨h1, fun s' hs' => h2 s' (hs'.trans_le (min_le_left _ _))⟩
    · obtain ⟨h1, h2⟩ := H' T hT (fun s hs => ⟨(hT' s hs).1.trans_le (min_le_right _ _),
        (hT' s hs).2.trans_le (min_le_right _ _)⟩) s ⟨hs, hs01⟩
      exact ⟨h1, fun s' hs' => h2 s' (hs'.trans_le (min_le_right _ _))⟩
  intro s₀ hs₀
  obtain ⟨x, l, ε, hε, key⟩ := exists_pos_independent hf hn hn3 (h s₀ hs₀)
  set η := min (ε / 2) (1 / 2) with hη
  have hη0 : 0 < η := lt_min (by linarith) (by norm_num)
  have hηε : 2 * η ≤ ε := by linarith [min_le_left (ε / 2) (1 / 2 : ℝ)]
  have hη1 : η ≤ 1 / 2 := min_le_right _ _
  refine ⟨Metric.ball s₀ η, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hη0), η,
    ⟨hη0, by linarith⟩, fun T hT hT' s hs => ?_⟩
  have hs1 : |s - s₀| < η := by simpa [Real.dist_eq] using hs.1
  have hnear : ∀ r ∈ Ioo (s₀ - 2 * η) (s₀ + 2 * η),
      (f (T r, r)).1 ∈ (chartAt (ℝ × ℝ) x).source ∧
        LinearIndependent ℝ ![spaceDeriv f (T r, r) (deriv T r, 1), n (T r, r)] ∧
          0 < l (fderiv ℝ (chartCoord x f) (T r, r) (deriv T r, 1)) := by
    intro r hr
    have hr' : r ∈ Icc (-1 : ℝ) 2 := ⟨by linarith [hr.1, hs₀.1], by linarith [hr.2, hs₀.2]⟩
    refine key _ _ _ ((hT' r hr').1.trans_le (by linarith)) ?_
      ((hT' r hr').2.trans_le (by linarith))
    rw [abs_lt]
    constructor <;> linarith [hr.1, hr.2]
  have hsI : s ∈ Ioo (s₀ - 2 * η) (s₀ + 2 * η) := by
    rw [abs_lt] at hs1
    constructor <;> linarith [hs1.1, hs1.2]
  refine ⟨spaceDeriv_reclock hf hT.differentiableAt ▸ (hnear s hsI).2.1, fun s' hs' heq => ?_⟩
  have hsI' : s' ∈ Ioo (s₀ - 2 * η) (s₀ + 2 * η) := by
    rw [abs_lt] at hs1 hs'
    constructor <;> linarith [hs1.1, hs1.2, hs'.1, hs'.2]
  have hd : ∀ r ∈ Ioo (s₀ - 2 * η) (s₀ + 2 * η), HasDerivAt (fun r => l (chartCoord x f (T r, r)))
      (l (fderiv ℝ (chartCoord x f) (T r, r) (deriv T r, 1))) r := by
    intro r hr
    have h1 : HasDerivAt (fun r : ℝ => (T r, r)) (deriv T r, 1) r :=
      hT.differentiableAt.hasDerivAt.prodMk (hasDerivAt_id r)
    have h2 : DifferentiableAt ℝ (chartCoord x f) (T r, r) :=
      (contDiffAt_chartCoord hf.contMDiffAt (hnear r hr).1).differentiableAt (by simp)
    exact l.hasFDerivAt.comp_hasDerivAt r
      (HasFDerivAt.comp_hasDerivAt (f := fun r => (T r, r)) r h2.hasFDerivAt h1)
  have hmono : StrictMonoOn (fun r => l (chartCoord x f (T r, r)))
      (Ioo (s₀ - 2 * η) (s₀ + 2 * η)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun r hr => (hd r hr).continuousAt.continuousWithinAt) fun r hr => ?_
    rw [interior_Ioo] at hr
    rw [(hd r hr).deriv]
    exact (hnear r hr).2.2
  refine hmono.injOn hsI' hsI ?_
  simp only [chartCoord, heq]

/-! ### Hybrids -/

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [IsOrientedAtlas M] [T2Space M] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
  {Γ : RibbonGraphB} {x : Γ.Colouring C} {γ : Fin Γ.ribbons → ℝ × ℝ → M × ℝ}
  {ν : Fin Γ.ribbons → ℝ × ℝ → ℝ × ℝ × ℝ} {κ : Fin Γ.coupons → ℝ × ℝ × ℝ → M × ℝ}

/-- In a deformation through diagrams the free ends of the ribbons do not move. -/
theorem strand_free_end (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t)
    {b : Fin Γ.ribbons × Bool} (hb : Γ.IsFree b) (t t' : ℝ) :
    γ b.1 (t, level b.2) = γ b.1 (t', level b.2) := by
  set F : Set (M × ℝ) := ⋃ top : Bool,
    (fun a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool => ((a.1.proj, level top) : M × ℝ)) ''
      (if top then B else A).pts with hF
  have hfin : F.Finite := finite_iUnion fun top => Set.Finite.image _ (if top then B else A).finite
  have hmaps : MapsTo (fun t => γ b.1 (t, level b.2)) univ F := by
    intro t _
    obtain ⟨top, a, ha, -, -, h⟩ := (ofData _ (hS t)).free_end b hb
    exact mem_iUnion.2 ⟨top, a, ha, h.1.symm⟩
  have hc : Continuous fun t : ℝ => γ b.1 (t, level b.2) := by
    have h := hs.strand b.1
    rw [univ_prod_univ] at h
    have h1 : Continuous fun p => γ b.1 p :=
      (contMDiffOn_univ.1 h.1).continuous.prodMk (contDiffOn_univ.1 h.2).continuous
    exact h1.comp (continuous_id.prodMk continuous_const)
  exact isPreconnected_univ.constant_of_mapsTo hfin.isDiscrete hc.continuousOn hmaps (mem_univ t)
    (mem_univ t')

/-- **Small changes of the times.** Let curves `γ`, framings `ν` and squares `κ` form a diagram on
the coloured graph `Γ` at every time. Give every coupon `c` a time `τ c` and every point of a
ribbon `r` a time `T r s`, all close to one time `t₀`, with `T r` changing slowly, equal to `τ c`
near an end attached to `c`, and constant near a free end. Then the curves, framings and squares
at these times form a diagram again. -/
theorem exists_diagram_reclock (hs : IsSmoothFamily univ γ ν κ)
    (hS : ∀ t, ∃ S : SurfaceDiagram U A B, S.data = dataAt x γ ν κ t) (t₀ : ℝ) {w : ℝ}
    (hw : 0 < w) :
    ∃ δ > 0, ∀ (T : Fin Γ.ribbons → ℝ → ℝ) (τ : Fin Γ.coupons → ℝ),
      (∀ r, ContDiff ℝ ∞ (T r)) → (∀ r, Γ.annular r = true → Periodic (T r) 1) →
      (∀ r, ∀ s ∈ Icc (-1 : ℝ) 2, |T r s - t₀| < δ ∧ |deriv (T r) s| < δ) →
      (∀ c, |τ c - t₀| < δ) →
      (∀ c top, ∀ b ∈ Γ.legs c top, ∀ s, |s - level b.2| < w → T b.1 s = τ c) →
      (∀ b, Γ.IsFree b → ∀ s, |s - level b.2| < w → T b.1 s = T b.1 (level b.2)) →
      ∃ S : SurfaceDiagram U A B, S.data = ⟨Γ, x, fun r s => γ r (T r s, s),
        fun r s => ν r (T r s, s), fun c q => κ c (τ c, q)⟩ := by
  -- the family, and its diagrams
  let D : ℝ → SurfaceDiagram U A B := fun t => ofData _ (hS t)
  have hγ1 : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun p => (γ r p).1 := fun r => by
    have h := (hs.strand r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have hγ2 : ∀ r, ContDiff ℝ ∞ fun p => (γ r p).2 := fun r => by
    have h := (hs.strand r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have hν1 : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun p =>
      (⟨(γ r p).1, ((ν r p).1, (ν r p).2.1)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) := fun r => by
    have h := (hs.framing r).1
    rwa [univ_prod_univ, contMDiffOn_univ] at h
  have hν2 : ∀ r, ContDiff ℝ ∞ fun p => (ν r p).2.2 := fun r => by
    have h := (hs.framing r).2
    rwa [univ_prod_univ, contDiffOn_univ] at h
  have hκ : ∀ c, Continuous (κ c) := fun c => by
    have h := hs.plaque c
    rw [univ_prod_univ, contMDiffOn_univ, contDiffOn_univ] at h
    exact h.1.continuous.prodMk h.2.continuous
  have hγ : ∀ r, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (γ r) := fun r =>
    (hγ1 r).prodMk (hγ2 r).contMDiff
  have hγc : ∀ r, Continuous (γ r) := fun r => (hγ r).continuous
  -- curves stay immersed and framed, and injective on short intervals
  have himm := fun r => exists_pos_immersed (hγ r) (hν1 r) (hν2 r) (t₀ := t₀)
    fun s hs' => (D t₀).framing_independent r s hs'
  choose ε hε himm using himm
  -- points that stay apart
  have hapart : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {f : ℝ × X → M × ℝ}
      {g : ℝ × Y → M × ℝ}, Continuous f → Continuous g → ∀ {K : Set (X × Y)}, IsCompact K →
      (∀ z ∈ K, f (t₀, z.1) ≠ g (t₀, z.2)) →
        ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀), ∀ z ∈ K, f (p.1, z.1) ≠ g (p.2, z.2) := by
    intro X Y _ _ f g hf hg K hK h
    refine hK.eventually_forall_of_forall_eventually fun z hz => ?_
    have h1 : Continuous fun q : (ℝ × ℝ) × X × Y => f (q.1.1, q.2.1) := by fun_prop
    have h2 : Continuous fun q : (ℝ × ℝ) × X × Y => g (q.1.2, q.2.2) := by fun_prop
    exact (isOpen_ne_fun h1 h2).mem_nhds (h z hz)
  have hsq : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have E1 : ∀ r r', ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀), ∀ z : ℝ × ℝ, z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 →
      (r = r' → ε r ≤ |z.1 - z.2| ∧ (Γ.annular r = true → |z.1 - z.2| ≤ 1 - ε r)) →
        γ r (p.1, z.1) ≠ γ r' (p.2, z.2) := by
    intro r r'
    have hK : IsClosed {z : ℝ × ℝ | r = r' → ε r ≤ |z.1 - z.2| ∧
        (Γ.annular r = true → |z.1 - z.2| ≤ 1 - ε r)} := by
      have h0 : Continuous fun z : ℝ × ℝ => |z.1 - z.2| := by fun_prop
      have e : {z : ℝ × ℝ | r = r' → ε r ≤ |z.1 - z.2| ∧
          (Γ.annular r = true → |z.1 - z.2| ≤ 1 - ε r)} =
          ⋂ _ : r = r', {z : ℝ × ℝ | ε r ≤ |z.1 - z.2|} ∩
            ⋂ _ : Γ.annular r = true, {z : ℝ × ℝ | |z.1 - z.2| ≤ 1 - ε r} := by
        ext z
        simp
      rw [e]
      exact isClosed_iInter fun _ => (isClosed_le continuous_const h0).inter
        (isClosed_iInter fun _ => isClosed_le h0 continuous_const)
    have h := hapart (hγc r) (hγc r') ((hI.prod hI).inter_right hK) fun z hz h => by
      obtain ⟨rfl, h2⟩ := (D t₀).strand_injective r r' z.1 z.2 hz.1.1 hz.1.2 h
      obtain ⟨h3, h4⟩ := hz.2 rfl
      rcases h2 with h2 | ⟨h2, h5⟩
      · rw [h2, sub_self, abs_zero] at h3
        exact absurd h3 (not_le.2 (hε r).1)
      · have := h4 h2
        linarith [(hε r).1]
    exact h.mono fun p hp z hz hz' => hp z ⟨hz, hz'⟩
  have E2 : ∀ c c', c ≠ c' → ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀), ∀ z ∈ unitSquare ×ˢ unitSquare,
      κ c (p.1, z.1) ≠ κ c' (p.2, z.2) := fun c c' hc => by
    refine hapart (hκ c) (hκ c') (hsq.prod hsq) fun z hz h => hc ?_
    exact ((D t₀).plaque_injective c c' z.1 z.2 hz.1 hz.2 h).1
  have E3 : ∀ r c, ∀ᶠ p : ℝ × ℝ in 𝓝 (t₀, t₀), ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ unitSquare,
      (∀ e top, (r, e) ∈ Γ.legs c top → w ≤ |z.1 - level e|) →
        γ r (p.1, z.1) ≠ κ c (p.2, z.2) := by
    intro r c
    have hK : IsClosed {z : ℝ × ℝ × ℝ | ∀ e top, (r, e) ∈ Γ.legs c top → w ≤ |z.1 - level e|} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun e => isClosed_iInter fun top => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    have h := hapart (hγc r) (hκ c) ((hI.prod hsq).inter_right hK) fun z hz h => by
      obtain ⟨e, top, he, h1, -⟩ := (D t₀).strand_plaque r c z.1 z.2 hz.1.1 hz.1.2 h
      have := hz.2 e top he
      rw [h1, sub_self, abs_zero] at this
      exact absurd this (not_le.2 hw)
    exact h.mono fun p hp z hz hz' => hp z ⟨hz, hz'⟩
  have E4 : ∀ r, ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0 : ℝ) 1, (∀ e, Γ.IsFree (r, e) → w ≤ |s - level e|) →
      (γ r (t, s)).1 ∈ U ∧ (γ r (t, s)).2 ∈ Ioo (0 : ℝ) 1 := by
    intro r
    have hK : IsClosed {s : ℝ | ∀ e, Γ.IsFree (r, e) → w ≤ |s - level e|} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun e => isClosed_iInter fun _ =>
        isClosed_le continuous_const (by fun_prop)
    have h : ∀ᶠ t in 𝓝 t₀, ∀ s ∈ Icc (0 : ℝ) 1 ∩ {s : ℝ | ∀ e, Γ.IsFree (r, e) → w ≤ |s - level e|},
        (γ r (t, s)).1 ∈ U ∧ (γ r (t, s)).2 ∈ Ioo (0 : ℝ) 1 := by
      refine (hI.inter_right hK).eventually_forall_of_forall_eventually fun s hs' => ?_
      have hm := (D t₀).strand_mem r s hs'.1 fun e he h1 => by
        have := hs'.2 e he
        rw [h1, sub_self, abs_zero] at this
        exact absurd this (not_le.2 hw)
      exact (hγc r).continuousAt.eventually ((U.isOpen.prod isOpen_Ioo).mem_nhds hm)
    exact h.mono fun t ht s hs' h' => ht s ⟨hs', h'⟩
  -- one bound for all
  obtain ⟨δ₁, hδ₁, H₁⟩ := Metric.eventually_nhds_iff.1
    ((eventually_all.2 fun r => eventually_all.2 fun r' => E1 r r').and
      ((eventually_all.2 fun c => eventually_all.2 fun c' => eventually_all.2 (E2 c c')).and
        (eventually_all.2 fun r => eventually_all.2 fun c => E3 r c)))
  obtain ⟨δ₂, hδ₂, H₂⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 fun r => E4 r)
  obtain ⟨δ₃, hδ₃, hδ₃0⟩ : ∃ δ : ℝ, (∀ r, δ ≤ ε r) ∧ 0 < δ :=
    ((eventually_all.2 fun r => eventually_nhdsWithin_of_eventually_nhds
      (eventually_le_nhds (hε r).1)).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  refine ⟨min (min δ₁ δ₂) δ₃, lt_min (lt_min hδ₁ hδ₂) hδ₃0, ?_⟩
  intro T τ hTs hTp hT hτ hleg hfree
  have hT1 : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, |T r s - t₀| < δ₁ := fun r s hs' =>
    (hT r s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).1.trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
  have hT2 : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, |T r s - t₀| < δ₂ := fun r s hs' =>
    (hT r s ⟨by linarith [hs'.1], by linarith [hs'.2]⟩).1.trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
  have hτ1 : ∀ c, |τ c - t₀| < δ₁ := fun c => (hτ c).trans_le
    ((min_le_left _ _).trans (min_le_left _ _))
  have hclose : ∀ a b : ℝ, |a - t₀| < δ₁ → |b - t₀| < δ₁ → dist (a, b) (t₀, t₀) < δ₁ := by
    intro a b ha hb
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    exact max_lt ha hb
  have himm' := fun r => himm r (T r) ((hTs r).differentiable (by simp)) fun s hs' =>
    ⟨(hT r s hs').1.trans_le ((min_le_right _ _).trans (hδ₃ r)),
      (hT r s hs').2.trans_le ((min_le_right _ _).trans (hδ₃ r))⟩
  have hper : ∀ r, Γ.annular r = true → Periodic (fun s => γ r (T r s, s)) 1 ∧
      Periodic (fun s => ν r (T r s, s)) 1 := fun r hr => by
    constructor <;> intro s
    · show γ r (T r (s + 1), s + 1) = _
      rw [hTp r hr s]
      exact ((D (T r s)).annular_periodic r hr).1 s
    · show ν r (T r (s + 1), s + 1) = _
      rw [hTp r hr s]
      exact ((D (T r s)).annular_periodic r hr).2 s
  have hpair : ∀ r, ContDiff ℝ ∞ fun s => (T r s, s) := fun r => (hTs r).prodMk contDiff_id
  -- near an attached end the curves are those of one diagram
  have hnear : ∀ c top, ∀ b ∈ Γ.legs c top, ∀ᶠ s in 𝓝 (level b.2), T b.1 s = τ c := by
    intro c top b hb
    filter_upwards [Metric.ball_mem_nhds (level b.2) hw] with s hs'
    exact hleg c top b hb s (by rwa [Metric.mem_ball, Real.dist_eq] at hs')
  refine ⟨{
    graph := Γ
    colouring := x
    strand := fun r s => γ r (T r s, s)
    framing := fun r s => ν r (T r s, s)
    plaque := fun c q => κ c (τ c, q)
    boundary_covered := fun top a ha => ?_
    plaque_upward := fun c q hq => (D (τ c)).plaque_upward c q hq
    strand_contMDiff := fun r => ⟨(hγ1 r).comp (hpair r).contMDiff, (hγ2 r).comp (hpair r)⟩
    framing_contMDiff := fun r => ⟨(hν1 r).comp (hpair r).contMDiff, (hν2 r).comp (hpair r)⟩
    plaque_contMDiff := fun c => (D (τ c)).plaque_contMDiff c
    framing_independent := fun r s hs' => (himm' r s hs').1
    plaque_immersion := fun c q hq => (D (τ c)).plaque_immersion c q hq
    annular_periodic := hper
    strand_injective := fun r r' s s' hs1 hs2 h => ?_
    plaque_injective := fun c c' q q' hq hq' h => ?_
    strand_plaque := fun r c s q hs' hq h => ?_
    legs_attached := fun c top => ?_
    strand_mem := fun r s hs' h => ?_
    plaque_mem := fun c q hq => (D (τ c)).plaque_mem c q hq
    free_end := fun b hb => ?_ }, rfl⟩
  · obtain ⟨b, hb, e⟩ := (D t₀).boundary_covered top a ha
    exact ⟨b, hb, (strand_free_end hs hS hb _ _).trans e⟩
  · by_cases hr : r = r'
    · subst hr
      refine ⟨rfl, ?_⟩
      by_contra hne
      push Not at hne
      refine (H₁ (hclose (T r s) (T r s') (hT1 r s hs1) (hT1 r s' hs2))).1 r r (s, s') ⟨hs1, hs2⟩
        (fun _ => ⟨?_, fun ha => ?_⟩) h
      · by_contra hlt
        rw [not_le, abs_sub_comm] at hlt
        exact hne.1 ((himm' r s hs1).2 s' hlt h.symm).symm
      · by_contra hlt
        rw [not_le] at hlt
        have hp : ∀ u, γ r (T r (u - 1), u - 1) = γ r (T r u, u) := fun u =>
          (hper r ha).1.sub_eq u
        rcases abs_cases (s - s') with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · have h3 := (himm' r s' hs2).2 (s - 1) (by
            rw [abs_lt]
            constructor <;> linarith [(hε r).1, (hε r).2, hs1.1, hs1.2, hs2.1, hs2.2])
            ((hp s).trans h)
          exact hne.2 ha (by rw [h1]; linarith)
        · have h3 := (himm' r s hs1).2 (s' - 1) (by
            rw [abs_lt]
            constructor <;> linarith [(hε r).1, (hε r).2, hs1.1, hs1.2, hs2.1, hs2.2])
            ((hp s').trans h.symm)
          exact hne.2 ha (by rw [h1]; linarith)
    · exact absurd h ((H₁ (hclose (T r s) (T r' s') (hT1 r s hs1) (hT1 r' s' hs2))).1 r r' (s, s')
        ⟨hs1, hs2⟩ fun h => absurd h hr)
  · by_cases hc : c = c'
    · subst hc
      exact (D (τ c)).plaque_injective c c q q' hq hq' h
    · exact absurd h ((H₁ (hclose (τ c) (τ c') (hτ1 c) (hτ1 c'))).2.1 c c' hc (q, q') ⟨hq, hq'⟩)
  · by_cases hfar : ∀ e top, (r, e) ∈ Γ.legs c top → w ≤ |s - level e|
    · exact absurd h ((H₁ (hclose (T r s) (τ c) (hT1 r s hs') (hτ1 c))).2.2 r c (s, q)
        ⟨hs', hq⟩ hfar)
    · push Not at hfar
      obtain ⟨e, top, he, hlt⟩ := hfar
      rw [hleg c top (r, e) he s hlt] at h
      exact (D (τ c)).strand_plaque r c s q hs' hq h
  · obtain ⟨xs, h1, h2, h3⟩ := (D (τ c)).legs_attached c top
    refine ⟨xs, h1, h2, ((List.forall₂_and_left (p := fun b => b ∈ Γ.legs c top) _ _).2
      ⟨fun _ h => h, h3⟩).imp ?_⟩
    rintro b y ⟨hb, h4, ⟨u, v, hv, h5⟩, h6⟩
    have e : (fun s => γ b.1 (T b.1 s, s)) =ᶠ[𝓝 (level b.2)] fun s => γ b.1 (τ c, s) :=
      (hnear c top b hb).mono fun s hs' => by simp only [hs']
    have e' : ν b.1 (T b.1 (level b.2), level b.2) = ν b.1 (τ c, level b.2) := by
      rw [(hnear c top b hb).self_of_nhds]
    refine ⟨e.eq_of_nhds.trans h4, ⟨u, v, hv, ?_⟩, ?_⟩
    · rw [spaceDeriv_congr e]
      exact h5
    · show 0 < det3 _ _ (ν b.1 (T b.1 (level b.2), level b.2))
      rw [e']
      exact h6
  · by_cases hfar : ∀ e, Γ.IsFree (r, e) → w ≤ |s - level e|
    · exact H₂ (by rw [Real.dist_eq]; exact hT2 r s hs') r s hs' hfar
    · push Not at hfar
      obtain ⟨e, he, hlt⟩ := hfar
      exact (D (T r s)).strand_mem r s hs' h
  · obtain ⟨top, a, ha, h1, h2, h3⟩ := (D (T b.1 (level b.2))).free_end b hb
    refine ⟨top, a, ha, h1, h2, h3.1, h3.2.1, ?_⟩
    filter_upwards [h3.2.2, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds (level b.2) hw)]
      with s hs1 hs2
    have e : T b.1 s = T b.1 (level b.2) :=
      hfree b hb s (by rwa [Metric.mem_ball, Real.dist_eq] at hs2)
    show (γ b.1 (T b.1 s, s)).1 = _ ∧ ν b.1 (T b.1 s, s) = _
    rw [e]
    exact hs1

end

end FurtherNotions.SurfaceDeformation

end
