import Canon.Bridge.Proofs.Skein.Ribbon.FigureRows
import Canon.Lemmas.Links2.RibbonSlices.Part
import Canon.Lemmas.RibbonGraph.MovingPoints
import Canon.Published2.ColouredRibbonGraph.Blackboard
import Canon.Published2.FramedBraid
import Mathlib.Analysis.Calculus.Darboux
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Graphs over the height and framed braids

The proofs describe some figures by graphs over the height: `HasGraphs F e X Y` says that the figure
`F` consists of the curves `t ↦ (X i t, Y i t, t)` for `t` from `0` to `1`, with the colours and
directions `e i` and with normals that point along the first coordinate.  Officially these are the
ribbons of framed braids with the blackboard framing, seen from large first coordinate.

The two agree for all figures `F` and all `e`, `X` and `Y`.  The graphs may leave the cube, and they
are vertical at their ends, but perhaps not near them; therefore the braids are drawn in a larger
cube, of which `F` shows the part between the heights `0` and `1`.  The graphs may also cross;
therefore each of them is a braid by itself.  Graphs that never meet form one braid.  In the figure
of a ribbon diagram no larger cube is needed: the graphs are the ribbons of the diagram.

## Main definitions

* `Published2.Links.RibbonGraph.IsRibbonOver`: a ribbon of a diagram, drawn in a larger cube, is a
  given graph over the height.
* `Published2.Links.RibbonGraph.middle`: the part between the heights `0` and `1` of a diagram that
  is drawn in a larger cube.
* `Published2.Links.RibbonGraph.blackboard`: a figure with the blackboard framing in place of its
  own.

## Main statements

* `Published2.Links.RibbonGraph.exists_hasGraphs_iff`: what `HasGraphs F e X Y` says about framed
  braids, for all figures `F` and all `e`, `X` and `Y`.
* `Published2.Links.RibbonGraph.hasGraphs_iff_exists_isBraid`: the same for graphs that never meet,
  which form one braid.
* `Published2.Links.RibbonGraph.hasGraphs_figure_iff`: the same for the figure of a diagram, which
  then is a braid with the given graphs as its ribbons.
* `Published2.Links.RibbonGraph.existsUnique_isRibbonOver`: every ribbon of a braid is exactly one
  graph.
* `Published2.Links.RibbonGraph.isBraid_iff_exists_hasGraphs`: what it says about graphs that a
  diagram is a braid.
-/

open CategoryTheory RibbonGraphB Set Published2.ColouredRibbonGraph Published2.FramedBraid
open Published2.RibbonSlices RibbonSkein.OtherBridge
open scoped ContDiff Topology

universe v u

namespace Published2.Links.RibbonGraph

/-! ### Curves that move strictly up or down -/

section Curve

variable {γ : ℝ → ℝ × ℝ × ℝ}

/-- The height along a smooth curve has a derivative. -/
private theorem hasDerivAt_height (hγ : ContDiff ℝ ∞ γ) (s : ℝ) :
    HasDerivAt (fun s ↦ (γ s).2.2) (deriv γ s).2.2 s :=
  ((hγ.differentiable (by simp)).differentiableAt.hasDerivAt).snd.snd

/-- The height along a curve that moves strictly up or down has a continuous inverse. -/
private theorem exists_inverse (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, (deriv γ s).2.2 ≠ 0)
    (hm : MapsTo (fun s ↦ (γ s).2.2) (Icc 0 1) (Icc 0 1))
    (hl : ∀ top : Bool, ∃ e : Bool, (γ (level e)).2.2 = level top) :
    ∃ g : ℝ → ℝ, Continuous g ∧ (∀ t, g t ∈ Icc (0 : ℝ) 1) ∧
      (∀ t ∈ Icc (0 : ℝ) 1, (γ (g t)).2.2 = t) ∧ (∀ s ∈ Icc (0 : ℝ) 1, g (γ s).2.2 = s) ∧
      (∀ t ≤ 0, g t = g 0) ∧ ∀ t, 1 ≤ t → g t = g 1 := by
  have hc : Continuous fun s ↦ (γ s).2.2 := hγ.continuous.snd.snd
  have hi : InjOn (fun s ↦ (γ s).2.2) (Icc 0 1) := by
    rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (0 : ℝ) 1)
      (fun s _ ↦ (hasDerivAt_height hγ s).hasDerivWithinAt) h0 with h | h
    · exact (strictAntiOn_of_deriv_neg (convex_Icc 0 1) hc.continuousOn fun s hs ↦ by
        rw [(hasDerivAt_height hγ s).deriv]; exact h s (interior_subset hs)).injOn
    · exact (strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc.continuousOn fun s hs ↦ by
        rw [(hasDerivAt_height hγ s).deriv]; exact h s (interior_subset hs)).injOn
  have hs : SurjOn (fun s ↦ (γ s).2.2) (Icc 0 1) (Icc 0 1) := by
    intro t ht
    obtain ⟨e, he⟩ := hl false
    obtain ⟨e', he'⟩ := hl true
    have ht' : t ∈ uIcc (γ (level e)).2.2 (γ (level e')).2.2 := by
      rw [he, he', level_false, level_true, uIcc_of_le zero_le_one]
      exact ht
    obtain ⟨s, hs, hst⟩ := intermediate_value_uIcc (f := fun s ↦ (γ s).2.2) hc.continuousOn ht'
    exact ⟨s, (convex_Icc 0 1).ordConnected.uIcc_subset (level_mem_Icc e) (level_mem_Icc e') hs,
      hst⟩
  let E : Icc (0 : ℝ) 1 ≃ Icc (0 : ℝ) 1 := BijOn.equiv _ ⟨hm, hi, hs⟩
  have hE : Continuous E := Continuous.subtype_mk (hc.comp continuous_subtype_val) _
  let H : Icc (0 : ℝ) 1 ≃ₜ Icc (0 : ℝ) 1 := hE.homeoOfEquivCompactToT2
  refine ⟨fun t ↦ H.symm (projIcc 0 1 zero_le_one t),
    continuous_subtype_val.comp (H.symm.continuous.comp continuous_projIcc),
    fun t ↦ Subtype.coe_prop _, fun t ht ↦ ?_, fun s hs ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · beta_reduce
    rw [projIcc_of_mem _ ht]
    exact congrArg Subtype.val (H.apply_symm_apply ⟨t, ht⟩)
  · beta_reduce
    rw [projIcc_of_mem _ (hm hs)]
    exact congrArg Subtype.val (H.symm_apply_apply ⟨s, hs⟩)
  · simp only [projIcc_of_le_left _ ht, projIcc_left]
  · simp only [projIcc_of_right_le _ ht, projIcc_right]

/-- A smooth function of the parameter that rests near the ends is a flat path over the height. -/
private theorem isFlatPath_comp (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, (deriv γ s).2.2 ≠ 0)
    (hl : ∀ top : Bool, ∃ e : Bool, (γ (level e)).2.2 = level top) {g : ℝ → ℝ}
    (hg : Continuous g) (hg1 : ∀ t, g t ∈ Icc (0 : ℝ) 1)
    (hg2 : ∀ t ∈ Icc (0 : ℝ) 1, (γ (g t)).2.2 = t) (hg3 : ∀ s ∈ Icc (0 : ℝ) 1, g (γ s).2.2 = s)
    (hg4 : ∀ t ≤ 0, g t = g 0) (hg5 : ∀ t, 1 ≤ t → g t = g 1) {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ e, ∃ c, ∀ᶠ s in 𝓝[Icc 0 1] (level e), f s = c) : IsFlatPath (f ∘ g) where
  low t ht := congrArg f (hg4 t ht)
  high t ht := congrArg f (hg5 t ht)
  contDiff := by
    have hend : ∀ t (top : Bool), g t = g (level top) → ContDiffAt ℝ ∞ (f ∘ g) t := by
      intro t top ht
      obtain ⟨e, he⟩ := hl top
      rw [← he, hg3 _ (level_mem_Icc e)] at ht
      obtain ⟨c, hc⟩ := hf' e
      have : Filter.Tendsto g (𝓝 t) (𝓝[Icc 0 1] (level e)) :=
        tendsto_nhdsWithin_iff.2 ⟨ht ▸ hg.continuousAt, Filter.Eventually.of_forall hg1⟩
      exact contDiffAt_const.congr_of_eventuallyEq (this.eventually hc)
    refine contDiff_iff_contDiffAt.2 fun t ↦ ?_
    rcases le_or_gt t 0 with ht | ht
    · exact hend t false (by rw [hg4 t ht, level_false])
    rcases le_or_gt 1 t with ht' | ht'
    · exact hend t true (by rw [hg5 t ht', level_true])
    have hd := (hasDerivAt_height hγ (g t)).hasFDerivAt_equiv (h0 _ (hg1 t))
    have hh : ContDiffAt ℝ ∞ (fun s ↦ (γ s).2.2) (g t) := hγ.snd.snd.contDiffAt
    have h1 := hh.to_localInverse hd (by simp)
    rw [hg2 t ⟨ht.le, ht'.le⟩] at h1
    refine hf.contDiffAt.comp t (h1.congr_of_eventuallyEq ?_)
    have h2 := (hh.hasStrictFDerivAt' hd (by simp)).eventually_left_inverse
    filter_upwards [hg.continuousAt.eventually h2, Ioo_mem_nhds ht ht'] with t' h3 h4
    rw [← h3, hg2 t' ⟨h4.1.le, h4.2.le⟩]
    rfl

/-- A curve that moves strictly up or down, and vertically near its ends, is a graph over the
height. -/
private theorem exists_graph (hγ : ContDiff ℝ ∞ γ)
    (h0 : ∀ s ∈ Icc (0 : ℝ) 1, (deriv γ s).2.2 ≠ 0)
    (hm : MapsTo (fun s ↦ (γ s).2.2) (Icc 0 1) (Icc 0 1))
    (hl : ∀ top : Bool, ∃ e : Bool, (γ (level e)).2.2 = level top)
    (hv : ∀ e, ∃ p : ℝ × ℝ, ∀ᶠ s in 𝓝[Icc 0 1] (level e), (γ s).1 = p.1 ∧ (γ s).2.1 = p.2) :
    (fun s ↦ (γ s).2.2) '' Icc 0 1 = Icc 0 1 ∧ ∃ X Y : ℝ → ℝ, IsFlatPath X ∧ IsFlatPath Y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, γ s = graphCurve X Y (γ s).2.2 := by
  obtain ⟨g, hg, hg1, hg2, hg3, hg4, hg5⟩ := exists_inverse hγ h0 hm hl
  exact ⟨hm.image_subset.antisymm fun t ht ↦ ⟨g t, hg1 t, hg2 t ht⟩,
    (fun s ↦ (γ s).1) ∘ g, (fun s ↦ (γ s).2.1) ∘ g,
    isFlatPath_comp hγ h0 hl hg hg1 hg2 hg3 hg4 hg5 hγ.fst fun e ↦
      (hv e).imp' Prod.fst fun _ h ↦ h.mono fun _ h ↦ h.1,
    isFlatPath_comp hγ h0 hl hg hg1 hg2 hg3 hg4 hg5 hγ.snd.fst fun e ↦
      (hv e).imp' Prod.snd fun _ h ↦ h.mono fun _ h ↦ h.2,
    fun s hs ↦ by simp only [graphCurve, Function.comp_apply, hg3 s hs]⟩

/-- The cores of a curve that runs along a graph over the height, strictly up or down. -/
private theorem arcCores_eq_graph {C : Type u} (hγ : ContDiff ℝ ∞ γ) {X Y : ℝ → ℝ}
    (hX : ContDiff ℝ ∞ X) (hY : ContDiff ℝ ∞ Y) {up : Bool}
    (hup : ∀ s ∈ Icc (0 : ℝ) 1, 0 < outward up * (deriv γ s).2.2)
    (h : ∀ s ∈ Icc (0 : ℝ) 1, γ s = graphCurve X Y (γ s).2.2) (σ : ℝ) (V : C) :
    arcCores γ (Icc 0 1) σ V =
      arcCores (graphCurve X Y) ((fun s ↦ (γ s).2.2) '' Icc 0 1) (σ * outward up) V := by
  refine arcCores_reparam (φ := fun s ↦ (γ s).2.2) (ε := outward up) (fun s hs ↦
    ⟨h s hs, outward up * (deriv γ s).2.2, hup s hs, ?_⟩) σ V
  have h1 : outward up * (deriv γ s).2.2 * outward up = (deriv γ s).2.2 := by
    cases up <;> simp [outward]
  rw [h1]
  have h2 := HasDerivAt.scomp (h := fun s ↦ (γ s).2.2) s
    ((contDiff_graphCurve hX hY).differentiable (by simp) _).hasDerivAt (hasDerivAt_height hγ s)
  exact (uniqueDiffOn_Icc_zero_one s hs).eq_deriv _
    (hγ.differentiable (by simp) s).hasDerivAt.hasDerivWithinAt
    (h2.hasDerivWithinAt.congr h (h s hs))

end Curve

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C} {D : Diagram A B}

/-! ### The ribbons of a braid -/

/-- The map of space that enlarges the cube `[0, 1]³` about its centre by the factor `R`. -/
noncomputable def enlarge (R : ℝ) : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ :=
  AffineMap.homothety (1 / 2, 1 / 2, 1 / 2) R

/-- The ribbon `r` of the diagram `D`, drawn in the cube enlarged by the factor `R`, **is the graph
over the height** with the coordinates `X` and `Y`, which are at rest below the height `0` and above
the height `1`.  It has the end `e`, that is, its colour and its direction, which is `true` for
upwards. -/
structure IsRibbonOver (R : ℝ) (D : Diagram A B) (r : Fin D.graph.ribbons) (e : C × Bool)
    (X Y : ℝ → ℝ) : Prop where
  colour : D.colouring.ribbon r = e.1
  direction : e.2 = true ↔
    0 < outward (D.graph.dir r) * ((D.strand r 1).2.2 - (D.strand r 0).2.2)
  exists_eq : ∀ s ∈ Icc (0 : ℝ) 1, ∃ t, enlarge R (D.strand r s) = (X t, Y t, t)
  low : ∀ t ≤ 0, X t = X 0 ∧ Y t = Y 0
  high : ∀ t, 1 ≤ t → X t = X 1 ∧ Y t = Y 1

/-- The enlarged cube in coordinates. -/
theorem enlarge_apply (R : ℝ) (p : ℝ × ℝ × ℝ) : enlarge R p =
    (1 / 2 + R * (p.1 - 1 / 2), 1 / 2 + R * (p.2.1 - 1 / 2), 1 / 2 + R * (p.2.2 - 1 / 2)) := by
  simp [enlarge, AffineMap.homothety_apply, Prod.ext_iff, add_comm]

/-- Enlarging by the factor `1` changes nothing. -/
theorem enlarge_one : enlarge 1 = id := by
  simp [enlarge, AffineMap.homothety_one]

/-- Enlarging is smooth. -/
theorem contDiff_enlarge (R : ℝ) : ContDiff ℝ ∞ (enlarge R) := by
  rw [show enlarge R = fun p ↦ _ from funext (enlarge_apply R)]
  fun_prop

/-- Enlarging multiplies vectors by the factor. -/
theorem fderiv_enlarge (R : ℝ) (p v : ℝ × ℝ × ℝ) : fderiv ℝ (enlarge R) p v = R • v := by
  have h : HasFDerivAt (enlarge R) (R • ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ)) p :=
    (((hasFDerivAt_id p).sub_const ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ)).const_smul R).add_const
      ((1 / 2, 1 / 2, 1 / 2) : ℝ × ℝ × ℝ)
  rw [h.fderiv]
  rfl

/-- Along a ribbon of a braid the height grows strictly or falls strictly. -/
private theorem exists_up (h : IsBraid D) (r : Fin D.graph.ribbons) :
    ∃ up : Bool, (∀ s ∈ Icc (0 : ℝ) 1, 0 < outward up * (deriv (D.strand r) s).2.2) ∧
      0 < outward up * ((D.strand r 1).2.2 - (D.strand r 0).2.2) := by
  have hd := hasDerivAt_height (D.strand_contDiff r)
  have hc : ContinuousOn (fun s ↦ (D.strand r s).2.2) (Icc 0 1) :=
    (D.strand_contDiff r).continuous.snd.snd.continuousOn
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (convex_Icc (0 : ℝ) 1)
    (fun s _ ↦ (hd s).hasDerivWithinAt) (h.deriv_ne_zero r) with h | h
  · have := strictAntiOn_of_deriv_neg (convex_Icc 0 1) hc (fun s hs ↦ by
      rw [(hd s).deriv]; exact h s (interior_subset hs)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_lt_one
    exact ⟨false, fun s hs ↦ by simpa [outward] using h s hs, by simpa [outward] using this⟩
  · have := strictMonoOn_of_deriv_pos (convex_Icc 0 1) hc (fun s hs ↦ by
      rw [(hd s).deriv]; exact h s (interior_subset hs)) (left_mem_Icc.2 zero_le_one)
      (right_mem_Icc.2 zero_le_one) zero_lt_one
    exact ⟨true, fun s hs ↦ by simpa [outward] using h s hs, by simpa [outward] using this⟩

/-- The ribbons of a braid are graphs over the height. -/
private theorem exists_coordinates (h : IsBraid D) (r : Fin D.graph.ribbons) :
    (fun s ↦ (D.strand r s).2.2) '' Icc 0 1 = Icc 0 1 ∧ ∃ X Y : ℝ → ℝ, IsFlatPath X ∧
      IsFlatPath Y ∧ ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = graphCurve X Y (D.strand r s).2.2 := by
  have hfree : ∀ b, D.graph.IsFree b := fun b ↦
    ⟨h.annular_eq_false _, fun c ↦ (Fin.cast h.coupons_eq_zero c).elim0⟩
  have hend : ∀ e, ∃ top, (D.strand r (level e)).2.2 = level top := fun e ↦ by
    obtain ⟨t, a, -, -, -, h1, -⟩ := D.free_end (r, e) (hfree _)
    exact ⟨t, by rw [h1]⟩
  refine exists_graph (D.strand_contDiff r) (h.deriv_ne_zero r) (fun s hs ↦ ?_) ?_ fun e ↦ ?_
  · by_cases hs' : ∃ e, s = level e
    · obtain ⟨e, rfl⟩ := hs'
      obtain ⟨t, ht⟩ := hend e
      exact mem_of_eq_of_mem ht (level_mem_Icc t)
    · exact Ioo_subset_Icc_self
        (D.strand_mem_openCube r s hs fun e _ he ↦ hs' ⟨e, he⟩).2
  · obtain ⟨t, ht⟩ := hend false
    obtain ⟨t', ht'⟩ := hend true
    have hne : t ≠ t' := by
      rintro rfl
      obtain ⟨up, -, hup⟩ := exists_up h r
      rw [level_false] at ht
      rw [level_true] at ht'
      simp [ht, ht'] at hup
    intro top
    cases top <;> cases t <;> cases t' <;>
      first | exact absurd rfl hne | exact ⟨_, ht⟩ | exact ⟨_, ht'⟩
  · obtain ⟨t, a, -, -, -, -, -, h1⟩ := D.free_end (r, e) (hfree _)
    exact ⟨a.1, h1.mono fun s hs ↦ ⟨hs.1, hs.2.1⟩⟩

/-- The coordinates of a graph that is a ribbon of a braid, in the coordinates of the ribbon. -/
private theorem IsRibbonOver.eq_coordinates {R : ℝ} (hR : 1 ≤ R) {r : Fin D.graph.ribbons}
    {e : C × Bool} {X Y X' Y' : ℝ → ℝ} (hr : IsRibbonOver R D r e X Y)
    (himage : (fun s ↦ (D.strand r s).2.2) '' Icc 0 1 = Icc 0 1) (hX' : IsFlatPath X')
    (hY' : IsFlatPath Y')
    (hg : ∀ s ∈ Icc (0 : ℝ) 1, D.strand r s = graphCurve X' Y' (D.strand r s).2.2) (t : ℝ) :
    X t = 1 / 2 + R * (X' (1 / 2 + (t - 1 / 2) / R) - 1 / 2) ∧
      Y t = 1 / 2 + R * (Y' (1 / 2 + (t - 1 / 2) / R) - 1 / 2) := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  have hmid : ∀ h ∈ Icc (0 : ℝ) 1, X (1 / 2 + R * (h - 1 / 2)) = 1 / 2 + R * (X' h - 1 / 2) ∧
      Y (1 / 2 + R * (h - 1 / 2)) = 1 / 2 + R * (Y' h - 1 / 2) := fun h hh ↦ by
    obtain ⟨s, hs, rfl⟩ := himage.superset hh
    obtain ⟨t, ht⟩ := hr.exists_eq s hs
    rw [enlarge_apply] at ht
    obtain ⟨h1, h2, rfl⟩ : _ = X t ∧ _ = Y t ∧ _ = t := by simpa only [Prod.mk.injEq] using ht
    rw [← h1, ← h2]
    have h3 := hg s hs
    exact ⟨by rw [congrArg Prod.fst h3]; rfl, by rw [congrArg (fun p ↦ p.2.1) h3]; rfl⟩
  obtain ⟨h, rfl⟩ : ∃ h, t = 1 / 2 + R * (h - 1 / 2) :=
    ⟨1 / 2 + (t - 1 / 2) / R, by field_simp; ring⟩
  rw [add_sub_cancel_left, mul_div_cancel_left₀ _ hR0.ne', add_sub_cancel]
  rcases lt_or_ge h 0 with h0 | h0
  · have h1 := hmid 0 (left_mem_Icc.2 zero_le_one)
    have h2 := hr.low (1 / 2 + R * (0 - 1 / 2)) (by linarith)
    have h3 := hr.low (1 / 2 + R * (h - 1 / 2)) (by nlinarith)
    rwa [h3.1, h3.2, hX'.low h h0.le, hY'.low h h0.le, ← h2.1, ← h2.2]
  rcases lt_or_ge 1 h with h1 | h1
  · have h2 := hmid 1 (right_mem_Icc.2 zero_le_one)
    have h3 := hr.high (1 / 2 + R * (1 - 1 / 2)) (by linarith)
    have h4 := hr.high (1 / 2 + R * (h - 1 / 2)) (by nlinarith)
    rwa [h4.1, h4.2, hX'.high h h1.le, hY'.high h h1.le, ← h3.1, ← h3.2]
  · exact hmid h ⟨h0, h1⟩

/-- A ribbon whose first end is below or above its other end, according to `up`, is directed upwards
exactly when its direction is `up`. -/
private theorem direction_iff {d d' up : Bool} {x : ℝ} (hx : 0 < outward up * x) :
    (d' = true ↔ 0 < outward d * x) ↔ d' = (d == up) := by
  cases up <;> cases d <;> cases d' <;> simp [outward] at hx ⊢ <;> linarith

/-- A graph that is a ribbon of a braid in an enlarged cube has smooth coordinates, and its cores
are those of the enlarged ribbon. -/
private theorem IsRibbonOver.arcCores_eq {R : ℝ} (hR : 1 ≤ R) (h : IsBraid D)
    {r : Fin D.graph.ribbons} {e : C × Bool} {X Y : ℝ → ℝ} (hr : IsRibbonOver R D r e X Y) :
    IsFlatPath X ∧ IsFlatPath Y ∧ mapCore (enlarge R) '' arcCores (D.strand r) (Icc 0 1)
      (outward (D.graph.dir r)) (D.colouring.ribbon r) =
        arcCores (graphCurve X Y) (Icc (1 / 2 - R / 2) (1 / 2 + R / 2)) (outward e.2) e.1 := by
  have hR0 : 0 < R := zero_lt_one.trans_le hR
  obtain ⟨himage, X', Y', hX', hY', hg⟩ := exists_coordinates h r
  obtain ⟨up, hup, hup'⟩ := exists_up h r
  have hXY := hr.eq_coordinates hR himage hX' hY' hg
  have hsmooth : ∀ {P Q : ℝ → ℝ}, ContDiff ℝ ∞ P →
      (∀ t, Q t = 1 / 2 + R * (P (1 / 2 + (t - 1 / 2) / R) - 1 / 2)) → ContDiff ℝ ∞ Q :=
    fun hP hQ ↦ by
      rw [funext hQ]
      exact contDiff_const.add (contDiff_const.mul ((hP.comp (contDiff_const.add
        ((contDiff_id.sub contDiff_const).div_const R))).sub contDiff_const))
  have hX := hsmooth hX'.contDiff fun t ↦ (hXY t).1
  have hY := hsmooth hY'.contDiff fun t ↦ (hXY t).2
  refine ⟨⟨hX, fun t ht ↦ (hr.low t ht).1, fun t ht ↦ (hr.high t ht).1⟩,
    ⟨hY, fun t ht ↦ (hr.low t ht).2, fun t ht ↦ (hr.high t ht).2⟩, ?_⟩
  have hγ := (D.strand_contDiff r).differentiable (by simp)
  have hd : ∀ s, deriv (enlarge R ∘ D.strand r) s = R • deriv (D.strand r) s := fun s ↦ by
    rw [← fderiv_enlarge R (D.strand r s),
      fderiv_comp_deriv s ((contDiff_enlarge R).differentiable (by simp) _) (hγ s)]
  have hheight : (fun s ↦ ((enlarge R ∘ D.strand r) s).2.2) '' Icc 0 1 =
      Icc (1 / 2 - R / 2) (1 / 2 + R / 2) := by
    rw [show (fun s ↦ ((enlarge R ∘ D.strand r) s).2.2) =
        (fun t ↦ R * t + (1 / 2 - R / 2)) ∘ fun s ↦ (D.strand r s).2.2 from funext fun s ↦ by
      simp only [Function.comp_apply, enlarge_apply]; ring, image_comp, himage,
      image_affine_Icc' hR0]
    congr 1 <;> ring
  have hdir : outward (D.graph.dir r) * outward up = outward e.2 := by
    rw [(direction_iff hup').1 hr.direction]
    cases D.graph.dir r <;> cases up <;> simp [outward]
  rw [image_mapCore_arcCores ((contDiff_enlarge R).differentiable (by simp)) hγ,
    arcCores_eq_graph (up := up) ((contDiff_enlarge R).comp (D.strand_contDiff r)) hX hY
      (fun s hs ↦ ?_) fun s hs ↦ ?_, hheight, hdir, hr.colour]
  · rw [hd]
    have := mul_pos hR0 (hup s hs)
    simp only [Prod.smul_snd, smul_eq_mul]
    linarith
  · obtain ⟨t, ht⟩ := hr.exists_eq s hs
    simp only [Function.comp_apply, ht, graphCurve]

/-- **Every ribbon of a braid is exactly one graph over the height.** -/
theorem existsUnique_isRibbonOver (h : IsBraid D) (r : Fin D.graph.ribbons) :
    ∃! d : (C × Bool) × (ℝ → ℝ) × (ℝ → ℝ), IsRibbonOver 1 D r d.1 d.2.1 d.2.2 := by
  obtain ⟨himage, X, Y, hX, hY, hg⟩ := exists_coordinates h r
  obtain ⟨up, -, hup⟩ := exists_up h r
  refine ⟨((D.colouring.ribbon r, D.graph.dir r == up), X, Y), ⟨rfl, (direction_iff hup).2 rfl,
    fun s hs ↦ ⟨_, by rw [enlarge_one]; exact hg s hs⟩, fun t ht ↦ ⟨hX.low t ht, hY.low t ht⟩,
      fun t ht ↦ ⟨hX.high t ht, hY.high t ht⟩⟩, ?_⟩
  rintro ⟨⟨V, d⟩, X', Y'⟩ h'
  have h1 := h'.eq_coordinates le_rfl himage hX hY hg
  exact Prod.ext (Prod.ext h'.colour.symm ((direction_iff hup).1 h'.direction))
    (Prod.ext (funext fun t ↦ (h1 t).1.trans (by ring_nf))
      (funext fun t ↦ (h1 t).2.trans (by ring_nf)))

/-! ### Figures of diagrams -/

/-- The cores of the figure of a diagram are those of its ribbons. -/
private theorem figureCores_figure (D : Diagram A B) :
    figureCores D.figure = ⋃ r, arcCores (D.strand r) (Icc 0 1) (outward (D.graph.dir r))
      (D.colouring.ribbon r) := by
  ext w
  simp only [figureCores, mem_image, mem_iUnion]
  constructor
  · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨r, s, hs, a, ha, rfl⟩
  · rintro ⟨r, s, hs, a, ha, rfl⟩
    exact ⟨_, ⟨r, s, hs, a, ha, 1, one_pos, 0, rfl⟩, rfl⟩

/-- The figure `F` with the **blackboard framing** for the viewer in the direction `(1, 0, 0)` in
place of its own framing. -/
def blackboard (F : Figure C) : Figure C :=
  ({z | (z.1, z.2.1, z.2.2.2) ∈ figureCores F ∧
    ∃ a > (0 : ℝ), ∃ b : ℝ, z.2.2.1 = a • (1, 0, 0) + b • z.2.1}, F.2)

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- Another framing does not change the cores. -/
theorem figureCores_blackboard (F : Figure C) : figureCores (blackboard F) = figureCores F := by
  refine Subset.antisymm ?_ fun w hw ↦ ?_
  · rintro _ ⟨z, hz, rfl⟩
    exact hz.1
  · exact ⟨(w.1, w.2.1, (1, 0, 0), w.2.2), ⟨hw, 1, one_pos, 0, by simp⟩, rfl⟩

variable {n : ℕ} {e : Fin n → C × Bool} {X Y : Fin n → ℝ → ℝ}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure consists of graphs exactly when it has the blackboard framing and the figure with all
normals of this framing consists of the graphs. -/
theorem hasGraphs_iff_blackboard {F : Figure C} : HasGraphs F e X Y ↔
    HasGraphs (blackboard F) e X Y ∧ IsBlackboardFramed (1, 0, 0) F :=
  ⟨fun h ↦ ⟨⟨h.flatX, h.flatY, (figureCores_blackboard F).trans h.cores, fun _ hz ↦ hz.2,
    h.coupons⟩, h.framed⟩, fun h ↦ ⟨h.1.flatX, h.1.flatY,
      (figureCores_blackboard F).symm.trans h.1.cores, h.2, h.1.coupons⟩⟩

/-- A diagram whose figure consists of graphs over the height is a framed braid. -/
private theorem isBraid_of_hasGraphs (h : HasGraphs (blackboard D.figure) e X Y) : IsBraid D := by
  have hd : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, (deriv (D.strand r) s).2.2 ≠ 0 := by
    intro r s hs h0
    have h1 : (D.strand r s, (1 * outward (D.graph.dir r)) • deriv (D.strand r) s,
        D.colouring.ribbon r) ∈ figureCores (blackboard D.figure) := by
      rw [figureCores_blackboard, figureCores_figure]
      exact mem_iUnion.2 ⟨r, s, hs, 1, one_pos, rfl⟩
    rw [h.cores] at h1
    obtain ⟨i, t, ht, a, ha, h2⟩ := mem_iUnion.1 h1
    have h3 := congrArg (fun w : Core C ↦ w.2.1.2.2) h2
    rw [(hasDerivAt_graphCurve ((h.flatX i).contDiff.differentiable (by simp) t)
      ((h.flatY i).contDiff.differentiable (by simp) t)).deriv] at h3
    have h4 : outward (e i).2 ≠ 0 := by cases (e i).2 <;> simp [outward]
    simp [h0, ha.ne', h4] at h3
  refine ⟨?_, fun r ↦ ?_, hd⟩
  · by_contra h0
    exact (range_eq_empty_iff.1 h.coupons).elim ⟨0, Nat.pos_of_ne_zero h0⟩
  · by_contra hr
    have hp := (D.annular_periodic r (by simpa using hr)).1 0
    obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero (f := fun s ↦ (D.strand r s).2.2) zero_lt_one
      (D.strand_contDiff r).continuous.snd.snd.continuousOn (by rw [← hp, zero_add])
      fun s _ ↦ hasDerivAt_height (D.strand_contDiff r) s
    exact hd r c ⟨hc.1.le, hc.2.le⟩ h0

/-- Each of the graphs of which a figure of a diagram consists lies on one ribbon. -/
private theorem exists_ribbon (h : HasGraphs (blackboard D.figure) e X Y) (i : Fin n) :
    ∃ r, ∀ t ∈ Icc (0 : ℝ) 1, graphCurve (X i) (Y i) t ∈ D.strand r '' Icc 0 1 := by
  have hc := h.cores
  rw [figureCores_blackboard, figureCores_figure] at hc
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, ∃ r, graphCurve (X i) (Y i) t ∈ D.strand r '' Icc 0 1 :=
    fun t ht ↦ by
      obtain ⟨r, s, hs, _, _, h1⟩ := mem_iUnion.1 (hc.superset
        (mem_iUnion.2 ⟨i, t, ht, 1, one_pos, rfl⟩))
      exact ⟨r, s, hs, (congrArg Prod.fst h1).symm⟩
  have hclosed : ∀ r, IsClosed (D.strand r '' Icc 0 1) := fun r ↦
    (isCompact_Icc.image (D.strand_contDiff r).continuous).isClosed
  obtain ⟨r, hr⟩ := hmem 0 (left_mem_Icc.2 zero_le_one)
  refine ⟨r, fun t ht ↦ ?_⟩
  have hG : _root_.IsPreconnected (graphCurve (X i) (Y i) '' Icc 0 1) := isPreconnected_Icc.image _
    (contDiff_graphCurve (h.flatX i).contDiff (h.flatY i).contDiff).continuous.continuousOn
  have hdisj : ∀ p r', p ∈ D.strand r '' Icc 0 1 → p ∈ D.strand r' '' Icc 0 1 → r' = r := by
    rintro _ r' ⟨s, hs, rfl⟩ ⟨s', hs', h1⟩
    exact (D.strand_injective _ _ _ _ hs' hs h1).1
  have hcover : graphCurve (X i) (Y i) '' Icc 0 1 ⊆
      D.strand r '' Icc 0 1 ∪ ⋃ r' : {r' // r' ≠ r}, D.strand r' '' Icc 0 1 := by
    rintro _ ⟨t', ht', rfl⟩
    obtain ⟨r', hr'⟩ := hmem t' ht'
    by_cases h1 : r' = r
    · exact Or.inl (h1 ▸ hr')
    · exact Or.inr (mem_iUnion.2 ⟨⟨r', h1⟩, hr'⟩)
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hG _ _ (hclosed r)
    (isClosed_iUnion_of_finite fun r' : {r' // r' ≠ r} ↦ hclosed r') hcover
    (eq_empty_of_forall_notMem fun p ⟨_, hp, hp'⟩ ↦
      (mem_iUnion.1 hp').elim fun r' hr' ↦ r'.2 (hdisj _ _ hp hr')) with h1 | h1
  · exact h1 (mem_image_of_mem _ ht)
  · obtain ⟨r', hr'⟩ := mem_iUnion.1 (h1 (mem_image_of_mem _ (left_mem_Icc.2 zero_le_one)))
    exact absurd (hdisj _ _ hr hr') r'.2

/-- **Graphs over the height in the figure of a diagram**, with the blackboard framing in place of
its own: the diagram is a braid, and the graphs are its ribbons, numbered by `σ`. -/
theorem hasGraphs_blackboard_figure_iff : HasGraphs (blackboard D.figure) e X Y ↔ IsBraid D ∧
    ∃ σ : Fin n → Fin D.graph.ribbons, σ.Surjective ∧
      ∀ i, IsRibbonOver 1 D (σ i) (e i) (X i) (Y i) := by
  constructor
  · intro h
    have hD := isBraid_of_hasGraphs h
    choose σ hσ using exists_ribbon h
    have hc := h.cores
    rw [figureCores_blackboard, figureCores_figure] at hc
    refine ⟨hD, σ, fun r ↦ ?_, fun i ↦ ?_⟩
    · obtain ⟨i, t, ht, _, _, h2⟩ := mem_iUnion.1 (hc.subset
        (mem_iUnion.2 ⟨r, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, rfl⟩))
      obtain ⟨s, hs, h3⟩ := hσ i t ht
      exact ⟨i, (D.strand_injective _ _ _ _ hs (left_mem_Icc.2 zero_le_one)
        (h3.trans (congrArg Prod.fst h2).symm)).1⟩
    obtain ⟨himage, X', Y', -, -, hg⟩ := exists_coordinates hD (σ i)
    obtain ⟨r, s, hs, a, ha, h2⟩ := mem_iUnion.1 (hc.superset
      (mem_iUnion.2 ⟨i, 0, left_mem_Icc.2 zero_le_one, 1, one_pos, rfl⟩))
    obtain ⟨s', hs', h3⟩ := hσ i 0 (left_mem_Icc.2 zero_le_one)
    obtain rfl : r = σ i :=
      (D.strand_injective _ _ _ _ hs hs' ((congrArg Prod.fst h2).symm.trans h3.symm)).1
    refine ⟨(congrArg (fun w : Core C ↦ w.2.2) h2).symm, ?_, fun s hs ↦ ?_,
      fun t ht ↦ ⟨(h.flatX i).low t ht, (h.flatY i).low t ht⟩,
      fun t ht ↦ ⟨(h.flatX i).high t ht, (h.flatY i).high t ht⟩⟩
    · obtain ⟨up, hup, hup'⟩ := exists_up hD (σ i)
      have h4 := congrArg (fun w : Core C ↦ w.2.1.2.2) h2
      rw [(hasDerivAt_graphCurve ((h.flatX i).contDiff.differentiable (by simp) 0)
        ((h.flatY i).contDiff.differentiable (by simp) 0)).deriv] at h4
      have h5 := hup s hs
      have h6 := mul_pos ha h5
      simp only [one_mul, Prod.smul_snd, smul_eq_mul, mul_one] at h4
      refine (direction_iff hup').2 ?_
      revert h4 h6
      cases (e i).2 <;> cases D.graph.dir (σ i) <;> cases up <;> simp [outward] <;> intros <;>
        linarith
    · obtain ⟨s', hs', h4⟩ := hσ i _ (himage.subset (mem_image_of_mem _ hs))
      have h5 : (D.strand (σ i) s').2.2 = (D.strand (σ i) s).2.2 := by rw [h4]; rfl
      exact ⟨_, by rw [enlarge_one, id, hg s hs, ← h5, ← hg s' hs', h4]; rfl⟩
  · rintro ⟨hD, σ, hσ, h⟩
    have hr := fun i ↦ (h i).arcCores_eq le_rfl hD
    refine ⟨fun i ↦ (hr i).1, fun i ↦ (hr i).2.1, ?_, fun _ hz ↦ hz.2, ?_⟩
    · rw [figureCores_blackboard, figureCores_figure, ← hσ.iUnion_comp]
      refine iUnion_congr fun i ↦ ?_
      have h2 := (hr i).2.2
      rw [enlarge_one] at h2
      have h3 : (mapCore id : Core C → Core C) = id := funext fun w ↦ by simp [mapCore]
      rw [h3, image_id] at h2
      rw [h2]
      norm_num
    · exact range_eq_empty_iff.2 ⟨fun c ↦ (Fin.cast hD.coupons_eq_zero c).elim0⟩

/-- **Graphs over the height in the figure of a diagram.**  The figure of a ribbon diagram `D` over
the square consists of the graphs over the height with the coordinates `X i` and `Y i` and the ends
`e i` if and only if `D` is a framed braid with the blackboard framing, seen from large first
coordinate, and the graphs are the ribbons of `D`.  The map `σ`, which says which graph is which
ribbon, is onto; a ribbon may be listed more than once. -/
theorem hasGraphs_figure_iff : HasGraphs D.figure e X Y ↔
    IsBraid D ∧ IsBlackboardFramed (1, 0, 0) D.figure ∧ ∃ σ : Fin n → Fin D.graph.ribbons,
      σ.Surjective ∧ ∀ i, IsRibbonOver 1 D (σ i) (e i) (X i) (Y i) := by
  rw [hasGraphs_iff_blackboard, hasGraphs_blackboard_figure_iff, and_assoc]
  exact and_congr_right fun _ ↦ and_comm

/-- **Framed braids in terms of graphs over the height.**  A ribbon diagram over the square is a
framed braid if and only if its figure, with the blackboard framing in place of its own, consists of
graphs over the height. -/
theorem isBraid_iff_exists_hasGraphs : IsBraid D ↔
    ∃ (n : ℕ) (e : Fin n → C × Bool) (X Y : Fin n → ℝ → ℝ),
      HasGraphs (blackboard D.figure) e X Y := by
  refine ⟨fun h ↦ ?_, fun ⟨_, _, _, _, h⟩ ↦ isBraid_of_hasGraphs h⟩
  choose d hd using fun r ↦ (existsUnique_isRibbonOver h r).exists
  exact ⟨_, fun r ↦ (d r).1, fun r ↦ (d r).2.1, fun r ↦ (d r).2.2,
    hasGraphs_blackboard_figure_iff.2 ⟨h, id, Function.surjective_id, hd⟩⟩

/-! ### All figures -/

/-- A flat path is bounded. -/
private theorem exists_abs_le {P : ℝ → ℝ} (hP : IsFlatPath P) : ∃ M, ∀ t, |P t - 1 / 2| ≤ M := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1)
    (f := fun t ↦ P t - 1 / 2) (hP.contDiff.continuous.sub continuous_const).continuousOn
  refine ⟨M, fun t ↦ ?_⟩
  rcases le_total t 0 with ht | ht
  · rw [hP.low t ht]
    exact hM 0 (left_mem_Icc.2 zero_le_one)
  rcases le_total 1 t with ht' | ht'
  · rw [hP.high t ht']
    exact hM 1 (right_mem_Icc.2 zero_le_one)
  · exact hM t ⟨ht, ht'⟩

/-- Finitely many graphs over the height lie in a large cube. -/
private theorem exists_bound (hX : ∀ i, IsFlatPath (X i)) (hY : ∀ i, IsFlatPath (Y i)) :
    ∃ R : ℝ, 1 < R ∧ ∀ i t, |X i t - 1 / 2| < R / 2 ∧ |Y i t - 1 / 2| < R / 2 := by
  choose M hM using fun i ↦ exists_abs_le (hX i)
  choose M' hM' using fun i ↦ exists_abs_le (hY i)
  obtain ⟨N, hN⟩ := (Set.finite_range fun i ↦ max (M i) (M' i)).bddAbove
  have hN' : ∀ i, M i ≤ N ∧ M' i ≤ N := fun i ↦ max_le_iff.1 (hN (mem_range_self i))
  refine ⟨2 * max N 0 + 2, by linarith [le_max_right N 0], fun i t ↦
    ⟨by linarith [hM i t, (hN' i).1, le_max_left N 0],
      by linarith [hM' i t, (hN' i).2, le_max_left N 0]⟩⟩

/-- Points that move in an enlarged cube, at rest below the height `0` and above the height `1`,
seen in the cube. -/
private noncomputable def movingPoints {R : ℝ} (hR : 1 < R) (e : Fin n → C × Bool)
    (hX : ∀ i, IsFlatPath (X i)) (hY : ∀ i, IsFlatPath (Y i))
    (hb : ∀ i t, |X i t - 1 / 2| < R / 2 ∧ |Y i t - 1 / 2| < R / 2)
    (hi : ∀ t, Function.Injective fun i ↦ (X i t, Y i t)) : MovingPoints (Fin n) C where
  pos i t := (1 / 2 + (X i (1 / 2 + R * (t - 1 / 2)) - 1 / 2) / R,
    1 / 2 + (Y i (1 / 2 + R * (t - 1 / 2)) - 1 / 2) / R)
  frame _ _ := (1, 0)
  colour i := (e i).1
  dir i := (e i).2
  pos_contDiff i := by
    have h : ContDiff ℝ ∞ fun t : ℝ ↦ 1 / 2 + R * (t - 1 / 2) := by fun_prop
    exact (contDiff_const.add ((((hX i).contDiff.comp h).sub contDiff_const).div_const R)).prodMk
      (contDiff_const.add ((((hY i).contDiff.comp h).sub contDiff_const).div_const R))
  frame_contDiff _ := contDiff_const
  pos_mem i t := by
    have hR0 : 0 < R := zero_lt_one.trans hR
    have h : ∀ x : ℝ, |x| < R / 2 → 1 / 2 + x / R ∈ Ioo (0 : ℝ) 1 := fun x hx ↦ by
      have h1 : |x / R| < 1 / 2 := by
        rw [abs_div, abs_of_pos hR0, div_lt_iff₀ hR0]
        linarith
      exact ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩
    exact ⟨h _ (hb i _).1, h _ (hb i _).2⟩
  frame_ne_zero _ _ := by simp
  pos_injective i j t h := by
    have hR0 : R ≠ 0 := (zero_lt_one.trans hR).ne'
    refine hi (1 / 2 + R * (t - 1 / 2)) ?_
    simpa [div_left_inj' hR0] using h
  const_near := by
    have hR0 : 0 < R := zero_lt_one.trans hR
    have h1 : R * (1 / R) = 1 := mul_one_div_cancel hR0.ne'
    refine ⟨(1 - 1 / R) / 2, by have := (div_lt_one hR0).2 hR; linarith, fun i t ↦
      ⟨fun ht ↦ ?_, fun ht ↦ ?_⟩⟩
    · have h2 : 1 / 2 + R * (t - 1 / 2) ≤ 0 := by nlinarith
      have h3 : 1 / 2 + R * (0 - 1 / 2) ≤ 0 := by linarith
      exact ⟨by rw [(hX i).low _ h2, (hY i).low _ h2, (hX i).low _ h3, (hY i).low _ h3], rfl⟩
    · have h2 : 1 ≤ 1 / 2 + R * (t - 1 / 2) := by nlinarith
      have h3 : 1 ≤ 1 / 2 + R * (1 - 1 / 2) := by linarith
      exact ⟨by rw [(hX i).high _ h2, (hY i).high _ h2, (hX i).high _ h3, (hY i).high _ h3], rfl⟩

/-- Graphs over the height that never meet are, in a large cube, the ribbons of a braid with the
blackboard framing. -/
private theorem exists_braid {R : ℝ} (hR : 1 < R) (e : Fin n → C × Bool)
    (hX : ∀ i, IsFlatPath (X i)) (hY : ∀ i, IsFlatPath (Y i))
    (hb : ∀ i t, |X i t - 1 / 2| < R / 2 ∧ |Y i t - 1 / 2| < R / 2)
    (hi : ∀ t, Function.Injective fun i ↦ (X i t, Y i t)) :
    ∃ (A B : Boundary C) (D : Diagram A B), IsBraid D ∧ IsBlackboardFramed (1, 0, 0) D.figure ∧
      ∃ σ : Fin n ≃ Fin D.graph.ribbons, ∀ i, IsRibbonOver R D (σ i) (e i) (X i) (Y i) := by
  have hR0 : 0 < R := zero_lt_one.trans hR
  let W := movingPoints hR e hX hY hb hi
  refine ⟨_, _, W.diagram, ⟨rfl, fun _ ↦ rfl, fun r s _ ↦ ?_⟩, ?_, Equiv.refl _, fun i ↦
    ⟨rfl, ?_, fun s _ ↦ ⟨1 / 2 + R * (s - 1 / 2), ?_⟩,
      fun t ht ↦ ⟨(hX i).low t ht, (hY i).low t ht⟩,
      fun t ht ↦ ⟨(hX i).high t ht, (hY i).high t ht⟩⟩⟩
  · exact (congrArg (fun v : ℝ × ℝ × ℝ ↦ v.2.2) (W.deriv_curve r s)).trans_ne one_ne_zero
  · rintro _ ⟨r, s, -, a, ha, b, hb, c, rfl⟩
    have ho : a * outward (W.diagram.graph.dir r) ≠ 0 :=
      mul_ne_zero ha.ne' (by cases W.diagram.graph.dir r <;> simp [outward])
    refine ⟨b, hb, c / (a * outward (W.diagram.graph.dir r)), ?_⟩
    show _ = _ + (c / _) • (a * _) • deriv (W.diagram.strand r) s
    rw [smul_smul, div_mul_cancel₀ _ ho]
    rfl
  · show (e i).2 = true ↔ 0 < outward (e i).2 * ((1 : ℝ) - 0)
    cases (e i).2 <;> simp [outward]
  · rw [enlarge_apply]
    have h : ∀ x : ℝ, 1 / 2 + R * (1 / 2 + (x - 1 / 2) / R - 1 / 2) = x := fun x ↦ by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hR0.ne', add_sub_cancel]
    exact Prod.ext (h _) (Prod.ext (h _) rfl)

/-- What the diagram `D`, drawn in the cube enlarged by the factor `R`, shows between the heights
`0` and `1`. -/
noncomputable def middle (R : ℝ) (D : Diagram A B) : Figure C :=
  part (D.figure.map (enlarge R)) {p | p.2.2 ∈ Icc 0 1}

/-- The graphs of a braid in an enlarged cube. -/
private theorem hasGraphs_middle {R : ℝ} (hR : 1 ≤ R) (h : IsBraid D)
    (hF : IsBlackboardFramed (1, 0, 0) D.figure) {σ : Fin n → Fin D.graph.ribbons}
    (hσ : σ.Surjective) (hr : ∀ i, IsRibbonOver R D (σ i) (e i) (X i) (Y i)) :
    HasGraphs (middle R D) e X Y := by
  have hr' := fun i ↦ (hr i).arcCores_eq hR h
  refine ⟨fun i ↦ (hr' i).1, fun i ↦ (hr' i).2.1, ?_, fun z hz ↦ IsFramedByFirst.map hF
    (fun p ↦ ⟨R, zero_lt_one.trans_le hR, fderiv_enlarge R p _⟩) z hz.1, ?_⟩
  · have h1 : figureCores (D.figure.map (enlarge R)) = ⋃ i, arcCores (graphCurve (X i) (Y i))
        (Icc (1 / 2 - R / 2) (1 / 2 + R / 2)) (outward (e i).2) (e i).1 := by
      rw [figureCores_map, figureCores_figure, image_iUnion, ← hσ.iUnion_comp]
      exact iUnion_congr fun i ↦ (hr' i).2.2
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨i, t, -, a, ha, h2⟩ := mem_iUnion.1 (h1.subset ⟨z, hz.1, rfl⟩)
      refine mem_iUnion.2 ⟨i, t, ?_, a, ha, h2⟩
      have h3 := hz.2
      rwa [show z.1 = graphCurve (X i) (Y i) t from congrArg (fun w : Core C ↦ w.1) h2] at h3
    · intro hw
      obtain ⟨i, t, ht, a, ha, rfl⟩ := mem_iUnion.1 hw
      obtain ⟨z, hz, h2⟩ := h1.superset
        (mem_iUnion.2 ⟨i, t, ⟨by linarith [ht.1], by linarith [ht.2]⟩, a, ha, rfl⟩)
      refine ⟨z, ⟨hz, ?_⟩, h2⟩
      rw [show z.1 = graphCurve (X i) (Y i) t from congrArg (fun w : Core C ↦ w.1) h2]
      exact ht
  · have h1 : D.figure.2 = ∅ :=
      range_eq_empty_iff.2 ⟨fun c ↦ (Fin.cast h.coupons_eq_zero c).elim0⟩
    simp [middle, part, Figure.map, h1]

/-- The ribbons of the figure of a diagram have all their normals. -/
private theorem add_mem_figure {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C}
    (hz : z ∈ D.figure.1) {x : ℝ} (hx : 0 < x) (y : ℝ) :
    (z.1, z.2.1, x • z.2.2.1 + y • z.2.1, z.2.2.2) ∈ D.figure.1 := by
  obtain ⟨r, s, hs, a, ha, b, hb, c, rfl⟩ := hz
  refine ⟨r, s, hs, a, ha, x * b, mul_pos hx hb, x * c + y * (a * outward (D.graph.dir r)), ?_⟩
  simp only [smul_add, smul_smul, add_smul, add_assoc]

/-- Diagrams with the blackboard framing have all normals of this framing. -/
private theorem blackboard_middle {R : ℝ} (hR : 0 < R)
    (hF : IsBlackboardFramed (1, 0, 0) D.figure) : blackboard (middle R D) = middle R D := by
  have hframed := IsFramedByFirst.map hF fun p ↦ ⟨R, hR, fderiv_enlarge R p _⟩
  refine Prod.ext (Subset.antisymm ?_ fun z hz ↦ ⟨⟨z, hz, rfl⟩, hframed z hz.1⟩) rfl
  rintro ⟨p, τ, ν, V⟩ ⟨⟨_, ⟨⟨z, hz, rfl⟩, hp⟩, h1⟩, a, ha, b, h2⟩
  obtain ⟨a', ha', b', h3⟩ := hF z hz
  obtain ⟨rfl, rfl, rfl⟩ : enlarge R z.1 = p ∧ fderiv ℝ (enlarge R) z.1 z.2.1 = τ ∧
      z.2.2.2 = V := by
    simpa using h1
  have hx : 0 < a / (R * a') := div_pos ha (mul_pos hR ha')
  refine ⟨⟨_, add_mem_figure hz hx (b - a / (R * a') * b'), ?_⟩, hp⟩
  simp only [Prod.mk.injEq, true_and, and_true]
  dsimp only at h2
  rw [h2, h3, fderiv_enlarge, fderiv_enlarge]
  match_scalars <;> field_simp
  ring

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- A figure that consists of graphs over the height is determined by the graphs, up to missing
normals. -/
private theorem blackboard_eq {F G : Figure C} (hF : HasGraphs F e X Y) (hG : HasGraphs G e X Y) :
    blackboard F = blackboard G :=
  Prod.ext (by simp only [blackboard, hF.cores, hG.cores]) (hF.coupons.trans hG.coupons.symm)

/-- **Graphs over the height that never meet are the ribbons of one framed braid.**  If the graphs
with the coordinates `X i` and `Y i` never meet, a figure `F` consists of them, with the ends `e i`,
if and only if it has the blackboard framing, seen from large first coordinate, and it shows, up to
missing normals, what a framed braid `D` with this framing, drawn in an enlarged cube, shows between
the heights `0` and `1`, where the ribbons of `D` are the given graphs. -/
theorem hasGraphs_iff_exists_isBraid {F : Figure C}
    (hi : ∀ t, Function.Injective fun i ↦ (X i t, Y i t)) :
    HasGraphs F e X Y ↔ IsBlackboardFramed (1, 0, 0) F ∧
      ∃ R ≥ 1, ∃ (A B : Boundary C) (D : Diagram A B),
        IsBraid D ∧ IsBlackboardFramed (1, 0, 0) D.figure ∧ blackboard F = middle R D ∧
          ∃ σ : Fin n ≃ Fin D.graph.ribbons, ∀ i, IsRibbonOver R D (σ i) (e i) (X i) (Y i) := by
  rw [hasGraphs_iff_blackboard, and_comm]
  refine and_congr_right fun hF ↦ ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨R, hR, hb⟩ := exists_bound h.flatX h.flatY
    obtain ⟨A, B, D, hD, hD', σ, hσ⟩ := exists_braid hR e h.flatX h.flatY hb hi
    exact ⟨R, hR.le, A, B, D, hD, hD', (blackboard_eq (hasGraphs_iff_blackboard.2 ⟨h, hF⟩)
      (hasGraphs_middle hR.le hD hD' σ.surjective hσ)).trans
        (blackboard_middle (zero_lt_one.trans hR) hD'), σ, hσ⟩
  · rintro ⟨R, hR, A, B, D, hD, hD', h, σ, hσ⟩
    rw [h]
    exact hasGraphs_middle hR hD hD' σ.surjective hσ

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The union of figures with one graph each. -/
private theorem hasGraphs_iSup {G : Fin n → Figure C}
    (h : ∀ i, HasGraphs (G i) (fun _ : Fin 1 ↦ e i) (fun _ ↦ X i) fun _ ↦ Y i) :
    HasGraphs (⨆ i, G i) e X Y where
  flatX i := (h i).flatX 0
  flatY i := (h i).flatY 0
  cores := by
    rw [figureCores_iSup]
    exact iUnion_congr fun i ↦ (h i).cores.trans (iUnion_const _)
  framed := .iSup fun i ↦ (h i).framed
  coupons := by
    rw [Prod.snd_iSup]
    exact iSup_eq_bot.2 fun i ↦ (h i).coupons

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The blackboard framing of a union. -/
private theorem blackboard_iSup (G : Fin n → Figure C) :
    blackboard (⨆ i, G i) = ⨆ i, blackboard (G i) := by
  refine Prod.ext ?_ (by rw [Prod.snd_iSup]; exact Prod.snd_iSup ..)
  rw [Prod.fst_iSup]
  ext z
  simp only [blackboard, figureCores_iSup, mem_iUnion, iSup_eq_iUnion, mem_ofPred_eq,
    exists_and_right]

/-- **Graphs over the height are ribbons of framed braids.**  A figure `F` consists of the graphs
with the coordinates `X i` and `Y i` and the ends `e i` if and only if it has the blackboard
framing, seen from large first coordinate, and it shows, up to missing normals, what framed braids
`D i` with this framing, drawn in an enlarged cube, show between the heights `0` and `1`, where
`D i` has a single ribbon, which is the graph number `i`.  As graphs may cross, the braids `D i`
need not form one braid; see `hasGraphs_iff_exists_isBraid`. -/
theorem exists_hasGraphs_iff {F : Figure C} : HasGraphs F e X Y ↔ IsBlackboardFramed (1, 0, 0) F ∧
    ∃ R ≥ 1, ∃ (A B : Fin n → Boundary C) (D : ∀ i, Diagram (A i) (B i)),
      (∀ i, IsBraid (D i) ∧ IsBlackboardFramed (1, 0, 0) (D i).figure ∧ (D i).graph.ribbons = 1 ∧
        ∀ r, IsRibbonOver R (D i) r (e i) (X i) (Y i)) ∧
      blackboard F = ⨆ i, middle R (D i) := by
  have key : ∀ {R : ℝ} {A B : Fin n → Boundary C} {D : ∀ i, Diagram (A i) (B i)}, 1 ≤ R →
      (∀ i, IsBraid (D i) ∧ IsBlackboardFramed (1, 0, 0) (D i).figure ∧ (D i).graph.ribbons = 1 ∧
        ∀ r, IsRibbonOver R (D i) r (e i) (X i) (Y i)) → HasGraphs (⨆ i, middle R (D i)) e X Y :=
    fun hR h ↦ hasGraphs_iSup fun i ↦ hasGraphs_middle (σ := finCongr (h i).2.2.1.symm) hR (h i).1
      (h i).2.1 (Equiv.surjective _) fun _ ↦ (h i).2.2.2 _
  rw [hasGraphs_iff_blackboard, and_comm]
  refine and_congr_right fun hF ↦ ⟨fun h ↦ ?_, fun ⟨R, hR, A, B, D, hD, h⟩ ↦ h ▸ key hR hD⟩
  obtain ⟨R, hR, hb⟩ := exists_bound h.flatX h.flatY
  choose A B D hD hD' σ hσ using fun i ↦ exists_braid (C := C) (n := 1) hR (fun _ ↦ e i)
    (fun _ ↦ h.flatX i) (fun _ ↦ h.flatY i) (fun _ ↦ hb i) fun _ _ _ _ ↦ Subsingleton.elim _ _
  have h1 : ∀ i, (D i).graph.ribbons = 1 ∧ ∀ r, IsRibbonOver R (D i) r (e i) (X i) (Y i) :=
    fun i ↦ ⟨(Fin.equiv_iff_eq.1 ⟨σ i⟩).symm, fun r ↦ (σ i).apply_symm_apply r ▸ hσ i _⟩
  have h2 := fun i ↦ And.intro (hD i) (And.intro (hD' i) (h1 i))
  refine ⟨R, hR.le, A, B, D, h2, (blackboard_eq (hasGraphs_iff_blackboard.2 ⟨h, hF⟩)
    (key hR.le h2)).trans ((blackboard_iSup _).trans ?_)⟩
  exact iSup_congr fun i ↦ blackboard_middle (zero_lt_one.trans hR) (hD' i)

end Published2.Links.RibbonGraph
