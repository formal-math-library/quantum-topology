import Canon.Knot.LinkingNumber
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bridge.Proofs.Knot.Link
import Canon.Topology.ThreeManifold.Moise.Proofs.Smooth.Family

/-!
# Linking numbers of curves of period `2π` and of loops of period one

The Gauss integral `Canon.gaussLinkingIntegral` of loops of period one and the Gauss integral
`Knot.linkingIntegral` of curves of period `2π` differ by the factor `4π` after the change of
parameter `t ↦ 2πt`. So the linking numbers `Canon.linkingNumber` and `Canon.Link.linkingNumber`
agree with `Knot.curveLinkingNumber`, `Knot.Link.linkingNumber` and, through the inverse
stereographic projection, `Knot.Link.sphereLinkingNumber`; the linking matrices agree too.
-/

noncomputable section

open scoped Manifold ContDiff

open Real Set Function

namespace FurtherProofs.DInvariant.Knot

open _root_.Knot

/-- The mixed product of three vectors is the triple product of their coordinates. -/
theorem det_of_ofLp_eq_det3 (a b c : EuclideanSpace ℝ (Fin 3)) :
    (Matrix.of ![a.ofLp, b.ofLp, c.ofLp]).det =
      GaussLinking.det3 (coords3 a) (coords3 b) (coords3 c) := by
  simp [GaussLinking.det3, coords3_apply, Matrix.det_fin_three]
  ring

/-- The Euclidean length is the square root of the coordinate scalar square. -/
theorem norm_eq_sqrt_dot3 (d : EuclideanSpace ℝ (Fin 3)) :
    ‖d‖ = Real.sqrt (GaussLinking.dot3 (coords3 d) (coords3 d)) := by
  rw [EuclideanSpace.norm_eq]
  simp [GaussLinking.dot3, coords3_apply, Fin.sum_univ_three, sq]

/-- The coordinates of the velocity of a curve are the velocity of its coordinates. -/
theorem deriv_coords3_comp_of_differentiableAt {α : ℝ → EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h : DifferentiableAt ℝ α t) :
    deriv (fun u => coords3 (α u)) t = coords3 (deriv α t) :=
  (coords3.hasFDerivAt.comp_hasDerivAt t h.hasDerivAt).deriv

/-- Two disjoint closed curves of period `2π` give disjoint loops of period one. -/
theorem areDisjointLoops_comp_two_pi {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β)
    (pα : Periodic α (2 * π)) (pβ : Periodic β (2 * π)) (hne : ∀ s t, α s ≠ β t) :
    Canon.AreDisjointLoops (fun t => α (2 * π * t)) (fun t => β (2 * π * t)) where
  contDiff_left := hα.comp (contDiff_const.mul contDiff_id)
  contDiff_right := hβ.comp (contDiff_const.mul contDiff_id)
  periodic_left t := by simp only [mul_add, mul_one]; exact pα _
  periodic_right t := by simp only [mul_add, mul_one]; exact pβ _
  apply_ne _ _ := hne _ _

/-- The Gauss integral of two loops of period one obtained from disjoint curves of period `2π` is
their Gauss linking integral divided by `4π`. -/
theorem gaussLinkingIntegral_comp_two_pi {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (pα : Periodic α (2 * π)) (pβ : Periodic β (2 * π))
    (hne : ∀ s t, α s ≠ β t) :
    Canon.gaussLinkingIntegral (fun t => α (2 * π * t)) (fun t => β (2 * π * t)) =
      linkingIntegral α β / (4 * π) := by
  have hD := areDisjointLoops_comp_two_pi hα hβ pα pβ hne
  set G : ℝ → ℝ → ℝ := fun s t =>
    GaussLinking.gaussIntegrand (deriv (fun u => coords3 (α u)) s)
      (deriv (fun u => coords3 (β u)) t) (coords3 (α s) - coords3 (β t))
  have hint : ∀ s t : ℝ,
      (Matrix.of ![(deriv (fun u => β (2 * π * u)) t).ofLp,
          (deriv (fun u => α (2 * π * u)) s).ofLp, (β (2 * π * t) - α (2 * π * s)).ofLp]).det /
          ‖β (2 * π * t) - α (2 * π * s)‖ ^ 3 =
        (2 * π) * ((2 * π) * G (2 * π * s) (2 * π * t)) := by
    intro s t
    rw [Link.deriv_curve_comp_const_mul, Link.deriv_curve_comp_const_mul, det_of_ofLp_eq_det3,
      norm_sub_rev, norm_eq_sqrt_dot3, map_smul, map_smul, map_sub, map_sub,
      ← deriv_coords3_comp_of_differentiableAt (hα.differentiable (by norm_num) _),
      ← deriv_coords3_comp_of_differentiableAt (hβ.differentiable (by norm_num) _)]
    simp only [G, GaussLinking.gaussIntegrand, GaussLinking.det3, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul]
    ring
  rw [← Canon.gaussLinkingIntegral_comm hD, Canon.gaussLinkingIntegral]
  simp only [hint, intervalIntegral.integral_const_mul]
  have hc : ∀ s, (2 * π) * ∫ t in (0 : ℝ)..1, G (2 * π * s) (2 * π * t) =
      ∫ t in (0 : ℝ)..2 * π, G (2 * π * s) t := fun s => by
    rw [intervalIntegral.mul_integral_comp_mul_left (c := 2 * π) (f := G (2 * π * s))]
    simp
  rw [← intervalIntegral.integral_const_mul (2 * π)
    (fun x => ∫ t in (0 : ℝ)..1, G (2 * π * x) (2 * π * t))]
  simp only [hc]
  rw [intervalIntegral.mul_integral_comp_mul_left (c := 2 * π)
    (f := fun s => ∫ t in (0 : ℝ)..2 * π, G s t)]
  simp [linkingIntegral, GaussLinking.gaussLinking, G, div_eq_inv_mul]

/-- The linking number of two loops of period one obtained from disjoint curves of period `2π` is
the linking number of these curves. -/
theorem linkingNumber_comp_two_pi {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ 1 α)
    (hβ : ContDiff ℝ 1 β) (pα : Periodic α (2 * π)) (pβ : Periodic β (2 * π))
    (hne : ∀ s t, α s ≠ β t)
    (h : Canon.AreDisjointLoops (fun t => α (2 * π * t)) (fun t => β (2 * π * t))) :
    Canon.linkingNumber h = curveLinkingNumber α β := by
  rw [Canon.linkingNumber, gaussLinkingIntegral_comp_two_pi hα hβ pα pβ hne, curveLinkingNumber]

end FurtherProofs.DInvariant.Knot
