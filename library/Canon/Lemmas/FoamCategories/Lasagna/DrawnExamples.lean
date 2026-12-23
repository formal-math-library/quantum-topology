/-
The drawn circle, the drawn positive curl and the empty drawn link.
-/
import Canon.FoamCategories.Lasagna.DrawnLink
import Canon.Lemmas.FoamCategories.Lasagna.DrawnCurves
import Canon.Lemmas.Diagram.PlaneTrefoil
import Canon.Lemmas.LinkPoly.FoamEvaluation.EmptyWebPart

/-!
# Examples of drawn links

* `FoamCat.DrawnExamples.circle`: the diamond on the plane circle.
* `FoamCat.DrawnExamples.curl`: the curl of writhe one on the kinked unknot, at any height.
* `FoamCat.DrawnExamples.empty`: the empty link.
-/

open Real GlFoam
open scoped Manifold ContDiff

noncomputable section

namespace FoamCat.DrawnExamples

open DrawnCurves

/-- The link without components. -/
def noKnot : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 0 :=
  Knot.Link.ofContDiff (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    fun i => i.elim0

/-- The plane diagram without curves. -/
def noPlane : Diagram.PlaneDiagram 0 where
  toFun i := i.elim0
  contDiff' i := i.elim0
  periodic' i := i.elim0
  deriv_ne_zero' i := i.elim0
  transversal' i := i.elim0
  no_triple' i := i.elim0
  IsOver i := i.elim0
  isOver_periodic' i := i.elim0
  isOver_crossing' i := i.elim0
  isOver_xor' i := i.elim0

/-- The anticlockwise diamond is drawn on the unknot. -/
theorem draws_circle (k : ℕ) (hk : 0 < k) :
    Draws (diamond true k hk) Knot.unknot circleChart :=
  ⟨⟨_, fun _ => rfl⟩, ⟨_, Diagram.Example.roundPlane_isProjectionOf_unknot⟩, fun _ => 0,
    circleParam, fun e => ⟨(continuous_circleParam e).continuousOn,
      (strictMono_circleParam e).strictMonoOn _, fun _ hs => unknot_circleParam k hk 0 e hs⟩,
    fun e e' h => unknot_circleParam_next k hk 0 0 e e' h,
    fun i θ => exists_unknot_circleParam i 0 θ, fun c => c.elim0⟩

/-- The curl of writhe one is drawn on the kinked unknot. -/
theorem draws_curl (a : ℝ) : Draws (Witness.curl true 1 one_pos) (Knot.kinkKnot a) curlChart :=
  ⟨⟨_, fun _ => rfl⟩, ⟨_, DrawnCurves.kinkPlane_isProjectionOf a⟩, fun _ => 0, curlParam,
    fun e => ⟨(continuous_curlParam e).continuousOn, (strictMono_curlParam e).strictMonoOn _,
      fun _ hs => kinkKnot_curlParam a true 0 e hs⟩,
    fun e e' h => kinkKnot_curlParam_next a true 0 0 e e' h,
    fun i θ => exists_kinkKnot_curlParam a i 0 θ,
    fun c s hs s' hs' h => by
      obtain ⟨rfl, rfl⟩ := curl_crossing true h
      exact kinkKnot_crossing a 0 0⟩

/-- The curl has plain segments next to both segments of its crossing. -/
theorem crossingsApart_curl (pos : Bool) : CrossingsApart (Witness.curl pos 1 one_pos) := by
  intro e e' h
  cases pos <;> fin_cases e <;> fin_cases e' <;>
    simp [Prod.ext_iff, DrawnDiagram.IsPlain] at h ⊢

/-- The round circle as a drawn link. -/
def circle : DrawnLink where
  diagram := diamond true 1 one_pos
  uncoloured _ := rfl
  apart _ _ _ := .inl fun c => c.elim0
  numComponents := 1
  link := Knot.unknot
  chart := circleChart
  draws := draws_circle 1 one_pos

/-- The unknot with one positive kink as a drawn link. -/
def curl : DrawnLink where
  diagram := Witness.curl true 1 one_pos
  uncoloured _ := rfl
  apart := crossingsApart_curl true
  numComponents := 1
  link := Knot.kinkKnot 0
  chart := curlChart
  draws := draws_curl 0

/-- The empty drawn link. -/
def empty : DrawnLink where
  diagram := Witness.emptyDiagram
  uncoloured e := e.elim0
  apart e := e.elim0
  numComponents := 0
  link := noKnot
  chart := Homeomorph.refl _
  draws := ⟨⟨PlaneIsotopy.refl, fun _ => rfl⟩, ⟨noPlane, fun i => i.elim0, fun i => i.elim0⟩,
    fun e => e.elim0, fun e => e.elim0, fun e => e.elim0, fun e => e.elim0,
    fun i => i.elim0, fun c => c.elim0⟩

end FoamCat.DrawnExamples

end
