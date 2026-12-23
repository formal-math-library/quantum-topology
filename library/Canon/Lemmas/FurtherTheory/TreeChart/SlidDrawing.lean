/-
Drawn links moved sideways.
-/
import Canon.Lemmas.Knot.Cobordism.GeneralPosition
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.TranslatedLink

/-!
# Drawn links moved sideways

A link is moved along the first axis of space, and its diagram is moved in its plane.

## Main definitions

* `FurtherTheory.TreeChart.slidLink L u`: the link `L` moved by `-u` along the first axis.
* `FurtherTheory.TreeChart.slidDrawing X v u`: the drawn link moved so, its diagram moved by `v`.
-/

open Knot GlFoam FoamCat
open FurtherProofs.LasagnaAlgebra (shiftPlane translatedLink)
open scoped ContDiff Manifold

noncomputable section

namespace FurtherTheory.TreeChart

/-! ## The motion of a link -/

section Link

variable {n : ℕ} (L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n)

/-- The link moved by `-u` along the first axis. -/
def slidLink (u : ℝ) : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n :=
  Link.ofContDiff (fun i t => L i t - EuclideanSpace.single 0 u)
    (fun i => (L.contDiff i).sub contDiff_const)
    (fun i t => congrArg (· - EuclideanSpace.single 0 u) (L.periodic i t))
    (fun i t => by
      rw [deriv_sub_const]
      exact L.deriv_ne_zero i t)
    fun i j s t h => L.injective (sub_left_injective h)

/-- The points of the moved link are moved points. -/
theorem slidLink_apply (u : ℝ) (i : Fin n) (t : ℝ) :
    slidLink L u i t = L i t - EuclideanSpace.single 0 u := rfl

/-- The points of the moved link. -/
theorem mem_carrier_slidLink {u : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ (slidLink L u).carrier ↔ x + EuclideanSpace.single 0 u ∈ L.carrier := by
  simp only [Link.mem_carrier, slidLink_apply, sub_eq_iff_eq_add]

/-- The motion keeps general position. -/
theorem exists_isProjectionOf_slidLink (u : ℝ)
    (h : ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf L) :
    ∃ P : Diagram.PlaneDiagram n, P.IsProjectionOf (slidLink L u) := by
  rw [Diagram.exists_isProjectionOf_iff L (fun i t => Diagram.vertProj (L i t))
    fun _ _ => rfl] at h
  have e : ∀ i t, Diagram.vertProj (slidLink L u i t) =
      Diagram.vertProj (L i t) - EuclideanSpace.single 0 u := fun i t => by
    ext j
    fin_cases j <;> simp [slidLink_apply, Diagram.vertProj]
  rw [Diagram.exists_isProjectionOf_iff (slidLink L u) _ e]
  simpa only [deriv_sub_const, sub_left_inj] using h

/-- A diagram of a link is one of the moved link. -/
theorem draws_slidLink {D : DrawnDiagram} {h : (ℝ × ℝ) ≃ₜ (ℝ × ℝ)} (hd : Draws D L h) (u : ℝ) :
    Draws D (slidLink L u) (h.trans (Homeomorph.addLeft (-u, 0))) := by
  obtain ⟨⟨ψ, hψ⟩, hP, comp, w, hw, hnext, hcov, hover⟩ := hd
  refine ⟨⟨⟨fun t => (ψ.toFun t).trans (Homeomorph.addLeft (-(t * u), 0)), ?_, fun x => ?_⟩,
    fun x => ?_⟩, exists_isProjectionOf_slidLink L u hP, comp, w,
    fun e => ⟨(hw e).1, (hw e).2.1, fun s hs => ?_⟩, fun e e' he => ?_, fun i θ => ?_,
    fun c s hs s' hs' hss => ?_⟩
  · have hc : Continuous fun p : ℝ × (ℝ × ℝ) => ((-(p.1 * u), 0) : ℝ × ℝ) := by fun_prop
    exact hc.add ψ.2.1
  · show ((-(0 * u), 0) : ℝ × ℝ) + ψ.toFun 0 x = x
    rw [zero_mul, neg_zero, Prod.mk_zero_zero, zero_add]
    exact ψ.2.2 x
  · show ((-(1 * u), 0) : ℝ × ℝ) + ψ.toFun 1 x = (-u, 0) + h x
    rw [one_mul, hψ]
  · show planeProj (L (comp e) (w e s) - EuclideanSpace.single 0 u) = (-u, 0) + h _
    rw [← (hw e).2.2 s hs]
    refine Prod.ext ?_ ?_ <;> simp [planeProj]
    ring
  · exact congrArg (· - EuclideanSpace.single 0 u) (hnext e e' he)
  · obtain ⟨e, s, hs, h⟩ := hcov i θ
    exact ⟨e, s, hs, congrArg (· - EuclideanSpace.single 0 u) h⟩
  · rw [slidLink_apply, slidLink_apply]
    simpa using hover c s hs s' hs' hss

end Link

/-! ## The motion of a drawn link -/

/-- The drawn link moved by `-u` along the first axis of space, its diagram moved by `v`. -/
def slidDrawing (X : DrawnLink) (v : ℝ × ℝ) (u : ℝ) : DrawnLink where
  diagram := (shiftPlane v).diagram X.diagram
  uncoloured := X.uncoloured
  apart := (translatedLink X v).apart
  numComponents := X.numComponents
  link := slidLink X.link u
  chart := (translatedLink X v).chart.trans (Homeomorph.addLeft (-u, 0))
  draws := draws_slidLink X.link (translatedLink X v).draws u

end FurtherTheory.TreeChart

end
