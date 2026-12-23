/-
Handles on the parallels of drawn cables as dots on labelled states.
-/
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.CableSetting
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.DrawnArcs
import Canon.Lemmas.FoamCategories.Kirby.KhovanovCables.Proofs.HandleDots
import Canon.Lemmas.FurtherNotions.Models.CableDots.Handle.Existence

/-!
# Handles on drawn cables

In a drawn cable of a framed link over its diagram every parallel has a horizontal stretch.  So a
handle on a parallel acts on the classes of labelled states as twice the dot at any point of this
parallel in the diagram, up to one scalar that is not zero.

## Main results

* `FoamCat.CableSetting.exists_linkClass_handle`: the maps of handles.
-/

noncomputable section

open CategoryTheory FoamCat.KirbyColour KhRTwo
open Canon.LinkHomology
open Lasagna (IsVerticalLink SphereLink copyRadius)
open scoped Manifold

/-- A marked point over a point of a component lies on this component. -/
theorem KhRTwo.IsOver.pointComponent_eq {Z : Canon.DrawnDiagram}
    {q : MarkedPoint Z.diagram.toUnorientedDiagram} {i : Fin Z.link.numComponents} {u : ℝ}
    (h : IsOver Z q (Z.link.shadow i u)) : pointComponent Z q = i := by
  obtain ⟨p, hp, hs, hd⟩ := h.exists_liesOn
  exact hp.fst_eq_pointComponent.symm.trans (by_contra fun hne => hd
    (isDoublePoint_iff_exists_ne.2 ⟨i, u, hs.symm, fun e => hne (Z.link.eq_imp _ _ _ _ e).1.symm⟩))

namespace FoamCat.CableSetting

variable {r : ℕ} {T : FramedTangle r [] []} (S : CableSetting T) {m : Fin r → ℕ}

/-- **Every parallel has a horizontal stretch.** -/
theorem exists_horizontal {x : Parallel m → ℝ} (hx : ArePlaces x)
    (l : Fin (Fintype.card (Parallel m))) : ∃ s, ∃ ρ > 0, ∀ t, |t - s| < ρ →
      (S.cable hx).link l t 2 = (S.cable hx).link l s 2 := by
  set a := (Fintype.equivFin (Parallel m)).symm l
  obtain ⟨d, hd, -, v, hv, h⟩ := S.flat a.1
  set p := S.strands.place (S.marking.point a.1) - S.window / 4
  have hheight : ∀ t, (S.cable hx).link l t 2 = -S.link a.1 (parallelSign a.2 * t) 2 := fun t => by
    have h : S.link.mirror a.1 (parallelSign a.2 * t) 2 = -S.link a.1 (parallelSign a.2 * t) 2 :=
      congrArg (· 2) (Knot.mirrorMap_apply _)
    show S.tube a.1 (parallelSign a.2 * t, (x a : ℂ)) 2 = _
    rw [S.isRibbon.2, ← h]
    simp [Knot.besidePoint, Lasagna.CableBraid.Winding.tubeOffset]
  have hs := parallelSign_mul_self a.2
  have key : ∀ t, |t - parallelSign a.2 * p| < d →
      S.link a.1 (parallelSign a.2 * t) 2 = S.link a.1 p 2 := fun t ht => by
    have hu : |parallelSign a.2 * t - p| ≤ d := by
      rw [show parallelSign a.2 * t - p = parallelSign a.2 * (t - parallelSign a.2 * p) by
        linear_combination p * hs, abs_mul, show |parallelSign a.2| = 1 by simp [parallelSign],
        one_mul]
      exact ht.le
    rw [← add_sub_cancel p (parallelSign a.2 * t), h _ hu]
    simp [hv]
  refine ⟨parallelSign a.2 * p, d, hd, fun t ht => ?_⟩
  rw [hheight, hheight, key t ht, key _ (by simpa using hd)]

variable {k : Type} [Field k] [CharZero k] {A : Lasagna.Theory.{0} k 2}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link → ∀ p,
    A.space K p ≃ₗ[k] KhR.part 2 k X.diagram (framedDegree 2 X p)}

/-- **Handles on a parallel of a drawn cable** act on classes as twice the dot at any point of the
parallel in the diagram, up to one scalar that is not zero. -/
theorem exists_linkClass_handle (hA : A.IsKhRTwo) (he : ActsByMovies e) {a : Parallel m} {θ : ℝ}
    {q : MarkedPoint (mirrorDrawn (S.cable
      (arePlaces_copyRadius (m := m)))).diagram.toUnorientedDiagram}
    (hq : IsOver (mirrorDrawn (S.cable arePlaces_copyRadius)) q
      (planePoint (S.tube a.1 (θ, (copyRadius a.2 : ℂ))))) :
    ∃ c : kˣ, ∀ p p' (v : A.space (framedCable S.tube m) p) (w : A.space (framedCable S.tube m) p'),
      IsImageUnder (IsHandledCylinder S.tube m a) v (w + w) →
        linkClass e (S.cable arePlaces_copyRadius) (S.isVerticalLink_cable m) p' w =
          (c : k) • pointClassMap k (mirrorDrawn (S.cable arePlaces_copyRadius)) q
            (linkClass e (S.cable arePlaces_copyRadius) (S.isVerticalLink_cable m) p v) := by
  obtain ⟨D, hD⟩ := S.exists_isProjectionOf_cable (arePlaces_copyRadius (m := m))
  obtain ⟨s, ρ, hρ, hs⟩ := S.exists_horizontal (arePlaces_copyRadius (m := m))
    (Fintype.equivFin (Parallel m) a)
  have hpoint : ∀ t, (S.cable (arePlaces_copyRadius (m := m))).link
      (Fintype.equivFin (Parallel m) a) (parallelSign a.2 * t) =
        S.tube a.1 (t, (copyRadius a.2 : ℂ)) := fun t => by
    show S.tube ((Fintype.equivFin _).symm (Fintype.equivFin _ a)).1 _ = _
    rw [Equiv.symm_apply_apply, ← mul_assoc, parallelSign_mul_self, one_mul]
  have hq' : IsOver (mirrorDrawn (S.cable arePlaces_copyRadius)) q
      (planePoint ((S.cable (arePlaces_copyRadius (m := m))).link (Fintype.equivFin (Parallel m) a)
        (2 * Real.pi * (parallelSign a.2 * θ / (2 * Real.pi))))) := by
    rwa [mul_div_cancel₀ _ Real.two_pi_pos.ne', hpoint]
  obtain ⟨c, hc⟩ := KhRTwo.exists_linkClass_handle (e := e) hA he (S.isVerticalLink_cable m) hD
    (fun t => ⟨_, hpoint t⟩) hρ hs hq'.pointComponent_eq
  obtain ⟨R, E, hR, hE, -⟩ := exists_isHandledCylinder_shell S.tube m a
  exact ⟨c, fun p p' v w h => hc R E hR hE p p' v w (by rw [two_smul]; exact h R hR E hE)⟩

end FoamCat.CableSetting

end
