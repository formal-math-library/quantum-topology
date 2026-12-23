/-
The vertical normal field of a knot in a horizontal plane.
-/
import Canon.Knot.PairLinkingNumber
import Canon.Lemmas.Analysis.GaussLinking.CubeLinking
import Canon.Lemmas.Knot.GaussFormula
import Canon.Lemmas.Knot.LinkingJump
import Canon.Lemmas.Knot.LinkingNumber
import Canon.KnotContact.DiscWeight
import Canon.Lemmas.KnotContact.Oval

/-!
# Knots in a horizontal plane

* `KnotContact.isSeifertNormal_of_horizontal`: the vertical field is their Seifert framing.
-/

open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- The vertical field is a Seifert framing of a knot in the plane `z = 0`. -/
theorem isSeifertNormal_of_horizontal {K : SpaceKnot} (h : ∀ t, K 0 t 2 = 0) :
    IsSeifertNormal K fun _ => (!₂[0, 0, 1] : Space) where
  contDiff := contDiff_const
  periodic _ := rfl
  norm_eq_one _ := norm_vec_eq_one (by ring)
  inner_deriv s := by
    have hd : HasDerivAt (fun t => ⟪(!₂[0, 0, 1] : Space), K 0 t⟫)
        ⟪(!₂[0, 0, 1] : Space), deriv (K 0) s⟫ s :=
      (innerSL ℝ (!₂[0, 0, 1] : Space)).hasFDerivAt.comp_hasDerivAt s
        ((K.contDiff 0).differentiable (by simp) s).hasDerivAt
    rw [show (fun t => ⟪(!₂[0, 0, 1] : Space), K 0 t⟫) = fun _ => 0 from funext fun t => by
      simp [PiLp.inner_apply, Fin.sum_univ_three, h t]] at hd
    exact hd.unique (hasDerivAt_const s 0)
  lk_eq_zero := by
    refine ⟨1, one_pos, fun ε hε => ?_⟩
    have h2 : ContDiff ℝ 2 (K 0) := (K.contDiff 0).of_le (by norm_cast)
    set B := fun s => K 0 s + ε • (!₂[0, 0, 1] : Space)
    set H := fun (u s : ℝ) => (1 - u) • K 0 s + u • K 0 0
    have hH : ContDiff ℝ 2 fun p : ℝ × ℝ => H p.1 p.2 :=
      ((contDiff_const.sub contDiff_fst).smul (h2.comp contDiff_snd)).add
        (contDiff_fst.smul contDiff_const)
    have key := Knot.linkingIntegral_eq_of_disjoint_on_uIcc (g₁ := H) (g₂ := fun _ => B) hH
      ((h2.add (g := fun _ => ε • (!₂[0, 0, 1] : Space)) contDiff_const).comp contDiff_snd)
      (fun u s => by simp [H, K.periodic 0 s]) (fun _ t => by simp [B, K.periodic 0 t])
      (u := 0) (u' := 1) fun u _ s t e => by
        have e2 := congrArg (fun v : Space => v 2) e
        simp [H, B, h] at e2
        linarith [hε.1]
    have hconst : Knot.linkingIntegral (fun _ => K 0 0) B = 0 :=
      GaussLinking.gaussLinking_const_left (2 * Real.pi) (fun t => Knot.coords3 (B t))
        (Knot.coords3 (K 0 0))
    rw [show H 0 = K 0 from funext fun s => by simp [H],
      show H 1 = fun _ => K 0 0 from funext fun s => by simp [H], hconst] at key
    rw [Knot.lk, Knot.integral_det_eq_linkingIntegral]
    exact Knot.Link.curveLinkingNumber_eq_of_linkingIntegral_eq (m := 0) (by rw [key]; simp)

end KnotContact

end
