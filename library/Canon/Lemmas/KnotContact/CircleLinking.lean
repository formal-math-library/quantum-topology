/-
Curves that avoid the flat disc of the round circle do not link it.
-/
import Canon.Knot.Standard
import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking

/-!
# Linking with the round circle

`KnotContact.lk_circle_eq_zero`: a closed curve disjoint from the flat disc has linking number
zero with the round circle.
-/

noncomputable section

namespace KnotContact

open Knot
open scoped Manifold ContDiff

/-- A closed curve that avoids the flat disc spanned by the round circle does not link it. -/
theorem lk_circle_eq_zero {B : ℝ → EuclideanSpace ℝ (Fin 3)} (hB : ContDiff ℝ 2 B)
    (hpB : Function.Periodic B (2 * Real.pi))
    (hne : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ s t, (1 - u) • unknot 0 s ≠ B t) :
    lk (unknot 0) B = 0 := by
  have h2 : ContDiff ℝ 2 (unknot 0) := (unknot.contDiff 0).of_le (by norm_cast)
  set H := fun (u s : ℝ) => (1 - u) • unknot 0 s with hH'
  have hH : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2 :=
    (contDiff_const.sub contDiff_fst).smul (h2.comp contDiff_snd)
  have key := linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := H) (g₂ := fun _ => B) hH
    (hB.comp contDiff_snd) (fun u s => by simp [H, unknot.periodic 0 s]) (fun _ t => hpB t)
    (u := 0) (u' := 1)
    (fun v hv s t => hne v (by rwa [Set.uIcc_of_le zero_le_one] at hv) s t)
  have hconst : linkingIntegral (fun _ => (0 : EuclideanSpace ℝ (Fin 3))) B = 0 :=
    GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => coords3 (B t)) (coords3 0)
  rw [show H 0 = unknot 0 from funext fun s => by simp [H],
    show H 1 = fun _ => (0 : EuclideanSpace ℝ (Fin 3)) from funext fun s => by simp [H],
    hconst] at key
  rw [lk, integral_det_eq_linkingIntegral]
  exact Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0) (by rw [key]; simp)

end KnotContact

end
