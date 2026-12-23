/-
Handles on the parallels of cables as dots on labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.LinkDots
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.HandleValue

/-!
# Handles on parallels

A cylinder over a cable with a handle on a parallel acts on the classes of labelled states as twice
the dot at a point of this parallel, up to one scalar that is not zero.

## Main results

* `KhRTwo.exists_linkClass_handle`: if the parallel has a horizontal stretch.
-/

noncomputable section

open CategoryTheory FoamCat FoamCat.KirbyColour
open Canon.LinkHomology
open Lasagna (IsVerticalLink SphereLink copyRadius)
open scoped Manifold DirectSum

namespace KhRTwo

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p)}
  {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L} {m : Fin n → ℕ}

/-- **Handles on a parallel** act on classes as twice the dot at a point of the parallel, up to one
scalar that is not zero.  The parallel has a horizontal stretch. -/
theorem exists_linkClass_handle (hA : A.IsKhRTwo) (he : ActsByMovies e)
    {X : DrawnLink} (hK : IsVerticalLink (framedCable T m) X.link)
    {D : Diagram.PlaneDiagram X.numComponents} (hD : D.IsProjectionOf X.link) {a : Parallel m}
    {i : Fin X.numComponents} (hi : ∀ t, ∃ s, X.link i s = T a.1 (t, (copyRadius a.2 : ℂ)))
    {s r : ℝ} (hr : 0 < r) (hs : ∀ t, |t - s| < r → X.link i t 2 = X.link i s 2)
    {q : MarkedPoint (mirrorDrawn X).diagram.toUnorientedDiagram}
    (hq : pointComponent (mirrorDrawn X) q = i) :
    ∃ c : kˣ, ∀ S (E : Lasagna.Diagram (fun _ : Unit => framedCable T m) (framedCable T m)),
      IsHandledCylinder T m a S → E.IsShellOver S →
        ∀ p p' (v : A.space (framedCable T m) p) (w : A.space (framedCable T m) p'),
          IsShellImage E v ((2 : k) • w) → linkClass e X hK p' w =
            (c : k) • pointClassMap k (mirrorDrawn X) q (linkClass e X hK p v) := by
  obtain ⟨x, hx, hval⟩ := exists_isHandleValue hA
  obtain ⟨F, I, hb, hI, hF, h0⟩ := exists_parallelDotting T a
  obtain ⟨c, hc⟩ := exists_linkClass_dotMap (e := e) hA hx he hK hD hr hs hq (C := I)
    (ρ := 1 / 2) (by constructor <;> norm_num) (fun p _ => levelRadius_one_zero ▸ hb p)
    (carrier_straight hI) hF (by
      obtain ⟨⟨u, t⟩, -, h⟩ := h0
      obtain ⟨s, hs⟩ := hi t
      refine ⟨_, levelRadius_pos 1 (straightCurve 1 a u).1, s, h.symm.trans ?_⟩
      show _ • (Knot.stereoInv (T a.1 (t, (copyRadius a.2 : ℂ))) : EuclideanSpace ℝ (Fin 4)) =
        _ • (Knot.stereoInv (X.link i s) : EuclideanSpace ℝ (Fin 4))
      rw [hs])
  refine ⟨c, fun S E hS hE p p' v w hvw => hc p p' v w ?_⟩
  have h := LinearMap.congr_fun (totalMap_eq_parallelDot_of_handle A (hA.ignoresFraming _) x 2 hval
    hS hE) (DirectSum.of (fun d => A.space (framedCable T m) d) p v)
  rw [← dotMap_eq_parallelDot A hb hI hF h0, Lasagna.Theory.totalMap_of, hvw,
    LinearMap.smul_apply, DirectSum.of_smul] at h
  exact smul_right_injective _ (two_ne_zero (α := k)) h.symm

end KhRTwo

end
