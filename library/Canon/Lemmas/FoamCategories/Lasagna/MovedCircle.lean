/-
The drawn circle moved along the first axis.
-/
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.FoamCategories.Lasagna.CircleHomology

/-!
# The drawn circle moved sideways

The drawn circle of `FoamCat.DrawnExamples` is moved along the first axis, diagram, chart and link
together.  Moved by `-5` it lies on the left of the plane `x₀ = 0` and moved by `5` on the right.

## Main definition and result

* `FoamCat.MovedCircle.drawn a`: the circle moved by `a`.
* `FoamCat.MovedCircle.isPlainCircle`: its diagram is one circle without crossings.
-/

open GlFoam hiding circleChart
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat.MovedCircle

open DrawnCurves

variable (a : ℝ)

/-- The diamond moved. -/
abbrev diagram : DrawnDiagram where
  numEdges := 4
  tail e := corner e + (a, 0)
  head e := corner (e + 1) + (a, 0)
  colour _ := 1
  colour_pos _ := one_pos
  tail_ne_head e := by simpa using (diamond true 1 one_pos).tail_ne_head e
  existsUnique_next e := by simpa using (diamond true 1 one_pos).existsUnique_next e
  existsUnique_prev e := by simpa using (diamond true 1 one_pos).existsUnique_prev e
  colour_next _ _ _ := rfl
  numCrossings := 0
  overEdge := Fin.elim0
  underEdge := Fin.elim0
  crossing_injective x := x.elim (fun c => c.elim0) fun c => c.elim0
  crosses c := c.elim0
  meet e e' h _ := by
    rintro x ⟨hx, hx'⟩
    have key : ∀ p q : ℝ × ℝ, x ∈ segment ℝ (p + (a, 0)) (q + (a, 0)) →
        x - (a, 0) ∈ segment ℝ p q := by
      intro p q hpq
      rw [← mem_segment_translate ℝ (a, 0)]
      simpa [add_comm] using hpq
    have h0 := (diamond true 1 one_pos).meet e e' h (fun c => c.elim0)
      ⟨by simpa using key _ _ hx, by simpa using key _ _ hx'⟩
    simpa [sub_eq_iff_eq_add] using h0
  quad_edge c := c.elim0
  quad_quad c := c.elim0

/-- The round circle moved. -/
def link : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1 :=
  Knot.Link.ofContDiff (fun _ t => Knot.unknotCurve t + !₂[a, 0, 0])
    (fun _ => Knot.contDiff_unknotCurve.add contDiff_const)
    (fun _ t => by simp [Knot.periodic_unknotCurve t])
    (fun _ t => by simpa using Knot.deriv_unknotCurve_ne_zero t)
    fun i j _ _ h => ⟨Subsingleton.elim i j, Knot.unknotCurve_injective (add_right_cancel h)⟩

theorem link_apply (i : Fin 1) (t : ℝ) : link a i t = Knot.unknot i t + !₂[a, 0, 0] := rfl

/-- The points of the moved circle are near `a`. -/
theorem abs_sub_le {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ (link a).carrier) : |x 0 - a| ≤ 1 := by
  obtain ⟨i, t, rfl⟩ := Knot.Link.mem_carrier.1 hx
  show |Knot.unknotCurve t 0 + a - a| ≤ 1
  simp [Knot.unknotCurve, Real.abs_cos_le_one]

/-- The plane circle moved. -/
def plane : Diagram.PlaneDiagram 1 where
  toFun i t := Diagram.Example.roundPlane i t + !₂[a, 0]
  contDiff' i := (Diagram.Example.roundPlane.contDiff i).add contDiff_const
  periodic' i t := by simp [(Diagram.Example.roundPlane.periodic i) t]
  deriv_ne_zero' i t := by simpa using Diagram.Example.roundPlane.deriv_ne_zero i t
  transversal' i j _ _ h hne := absurd
    ⟨Subsingleton.elim i j, Diagram.roundCurve_injective (add_right_cancel h)⟩ hne
  no_triple' i j _ _ _ _ h _ :=
    Or.inl ⟨Subsingleton.elim i j, Diagram.roundCurve_injective (add_right_cancel h)⟩
  IsOver _ _ := False
  isOver_periodic' _ _ := Iff.rfl
  isOver_crossing' _ _ h := h.elim
  isOver_xor' i j _ _ h hne := absurd
    ⟨Subsingleton.elim i j, Diagram.roundCurve_injective (add_right_cancel h)⟩ hne

/-- The chart moved with the diagram. -/
def chart : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) :=
  (Homeomorph.addRight (-(a, 0))).trans (circleChart.trans (Homeomorph.addRight (a, 0)))

/-- The moved diamond is drawn on the moved circle. -/
theorem draws : Draws (diagram a) (link a) (chart a) := by
  obtain ⟨⟨ψ, hψ⟩, -, -⟩ := DrawnExamples.draws_circle 1 one_pos
  have hlift : ∀ x, planeProj (x + !₂[a, 0, 0]) = planeProj x + (a, 0) := fun x => by
    simp [planeProj]
  refine ⟨⟨⟨fun t => (Homeomorph.addRight (-(a, 0))).trans ((ψ.toFun t).trans
      (Homeomorph.addRight (a, 0))), ?_, fun x => ?_⟩, fun x => ?_⟩,
    ⟨plane a, ?_, ?_⟩, fun _ => 0, circleParam, fun e => ⟨(continuous_circleParam e).continuousOn,
      (strictMono_circleParam e).strictMonoOn _, fun s hs => ?_⟩, fun e e' h => ?_, fun i θ => ?_,
    fun c => c.elim0⟩
  · simp only [Homeomorph.trans_apply, Homeomorph.coe_addRight]
    exact (ψ.2.1.comp (continuous_fst.prodMk (continuous_snd.add continuous_const))).add
      continuous_const
  · show ψ.1 0 (x + -(a, 0)) + (a, 0) = x
    rw [ψ.2.2]
    abel
  · show ψ.toFun 1 (x + -(a, 0)) + (a, 0) = circleChart (x + -(a, 0)) + (a, 0)
    rw [hψ]
  · intro i t
    have h := Diagram.Example.roundPlane_isProjectionOf_unknot.1 i t
    show Diagram.Example.roundPlane i t + !₂[a, 0] = _
    rw [h, link_apply]
    ext b
    fin_cases b <;> simp [Diagram.vertProj]
  · intro i j s t h hne
    exact absurd ⟨Subsingleton.elim i j, Diagram.roundCurve_injective (add_right_cancel h)⟩ hne
  · rw [link_apply, hlift]
    show planeProj (Knot.unknot 0 (circleParam e s)) + (a, 0) =
      circleChart (AffineMap.lineMap (corner e + (a, 0)) (corner (e + 1) + (a, 0)) s + -((a, 0) : ℝ × ℝ)) + (a, 0)
    have hl : AffineMap.lineMap (corner e + (a, 0)) (corner (e + 1) + (a, 0)) s + -(a, 0) =
        AffineMap.lineMap (corner e) (corner (e + 1)) s := by
      simp only [AffineMap.lineMap_apply_module, smul_add]
      module
    rw [hl]
    exact congrArg (· + (a, 0)) (unknot_circleParam 1 one_pos 0 e hs)
  · rw [link_apply, link_apply,
      unknot_circleParam_next 1 one_pos 0 0 e e' (add_right_cancel h)]
  · obtain ⟨e, s, hs, h⟩ := exists_unknot_circleParam i 0 θ
    exact ⟨e, s, hs, by rw [link_apply, link_apply, h]⟩

/-- The drawn circle moved by `a` along the first axis. -/
def drawn : DrawnLink where
  diagram := diagram a
  uncoloured _ := rfl
  apart _ _ _ := .inl fun c => c.elim0
  numComponents := 1
  link := link a
  chart := chart a
  draws := draws a

/-- The diagram is one circle without crossings. -/
theorem isPlainCircle : IsPlainCircle (drawn a).diagram :=
  ⟨rfl, fun _ => rfl, fun e e' => (IsPlainCircle.diamond.reaches e e').lift id fun _ _ h =>
    congrArg (· + (a, 0)) h, ⟨(0 : Fin 4)⟩⟩

end FoamCat.MovedCircle

end
