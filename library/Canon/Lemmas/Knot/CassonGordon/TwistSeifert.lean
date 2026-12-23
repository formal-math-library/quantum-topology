/-
The Seifert matrix of the edge of the twisted bands.
-/
import Canon.Lemmas.Knot.CassonGordon.TwistLinking
import Canon.Lemmas.Knot.CassonGordon.TwistCrossings
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Knot.SeifertOpenTransport

/-!
# A Seifert matrix of the twisted bands

The twist carries the two plumbed bands to a Seifert surface of the twisted edge, and fixes the
two core circles.  In their basis the Seifert form has the matrix with rows `-1, -1` and `0, n`.

## Main results

* `Knot.TwistModel.isSeifertMatrix_twistedKnot`: that matrix is a Seifert matrix of the knot.
-/

open scoped Manifold ContDiff Topology
open Real Set Filter

noncomputable section

namespace Knot.TwistModel

/-- The two core circles, the one in the plane `y = 0` first. -/
def coreCircle (i : Fin 2) : ℝ → EuclideanSpace ℝ (Fin 3) := ![sideCircle, bottomCircle] i

theorem contDiff_coreCircle (i : Fin 2) : ContDiff ℝ ∞ (coreCircle i) := by
  fin_cases i
  · exact contDiff_sideCircle
  · exact contDiff_bottomCircle

theorem periodic_coreCircle (i : Fin 2) : Function.Periodic (coreCircle i) (2 * π) := by
  fin_cases i
  · exact periodic_sideCircle
  · exact periodic_bottomCircle

theorem twist_coreCircle (a b : ℤ) (i : Fin 2) (t : ℝ) :
    twist a b (coreCircle i t) = coreCircle i t := by
  fin_cases i
  · exact twist_sideCircle a b t
  · exact twist_bottomCircle a b t

/-- The linking integrals of the core circles with their twisted push-offs. -/
theorem linkingIntegral_coreCircle (n : ℤ) {δ : ℝ} (h0 : 0 < δ) (h1 : δ < 1 / 10) (i j : Fin 2) :
    linkingIntegral (coreCircle i)
        (fun t => twist n (-1) (coreCircle j t + δ • normal (coreCircle j t))) =
      4 * π * ((!![-1, -1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ) i j : ℝ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [coreCircle, Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      sideCircle_add_smul, bottomCircle_add_smul, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_fin_one]
  · rw [linkingIntegral_side_side h0 h1]; simp
  · rw [linkingIntegral_side_bottom h0 h1]; simp
  · rw [linkingIntegral_bottom_side h0 h1]; simp
  · rw [linkingIntegral_bottom_bottom h0 h1]

/-- **The Seifert matrix of the twisted edge** in the basis of the two core circles. -/
theorem isSeifertMatrix_twistedKnot (n : ℤ) :
    IsSeifertMatrix (twistedKnot n) (!![-1, -1; 0, n] : Matrix (Fin 2) (Fin 2) ℤ) := by
  have hU := isOpen_twistDomain
  have hhU : MapsTo (twist n (-1)) twistDomain twistDomain := fun p hp => twist_mem n (-1) hp
  have hgU : MapsTo (twist (-n) 1) twistDomain twistDomain := fun p hp => twist_mem (-n) 1 hp
  have hgh : LeftInvOn (twist (-n) 1) (twist n (-1)) twistDomain :=
    fun p _ => twist_neg_twist n (-1) p
  have hhg : LeftInvOn (twist n (-1)) (twist (-n) 1) twistDomain := fun p _ => by
    have := twist_neg_twist (-n) 1 p
    rwa [neg_neg] at this
  have hh := contDiffOn_twist n (-1)
  have hg := contDiffOn_twist (-n) 1
  have hFU := surface_subset_twistDomain
  obtain ⟨ν', hF', hpos⟩ := IsSeifertMatrix.IsOrientedSurface.exists_image hU hhU hgU hgh hhg hh
    hg (fun p hp => det_twist_pos n (-1) hp) (L' := twistedKnot n)
    (fun _ _ => rfl) isOrientedSurface hFU
  obtain ⟨x₀, a, b, ha0, ha1, hb⟩ := exists_basis_surface
  have ha : ∀ i t, (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)) = coreCircle i t := by
    intro i t
    fin_cases i
    · exact ha0 t
    · exact ha1 t
  have hαF : ∀ i t, coreCircle i t ∈ surface := fun i t => ha i t ▸ (a i (Circle.exp t)).2
  have himg : ∀ y : twist n (-1) '' surface, twist (-n) 1 y ∈ surface := fun y => by
    obtain ⟨x, hx, hxy⟩ := y.2
    rw [← hxy, hgh (hFU hx)]
    exact hx
  let e : surface ≃ₜ twist n (-1) '' surface :=
    { toFun := fun x => ⟨twist n (-1) x, mem_image_of_mem _ x.2⟩
      invFun := fun y => ⟨twist (-n) 1 y, himg y⟩
      left_inv := fun x => Subtype.ext (hgh (hFU x.2))
      right_inv := fun y => by
        obtain ⟨x, hx, hxy⟩ := y.2
        exact Subtype.ext (by show twist n (-1) (twist (-n) 1 y) = y; rw [← hxy, hgh (hFU hx)])
      continuous_toFun :=
        (hh.continuousOn.comp_continuous continuous_subtype_val fun x => hFU x.2).subtype_mk _
      continuous_invFun :=
        (hg.continuousOn.comp_continuous continuous_subtype_val fun y => by
          obtain ⟨x, hx, hxy⟩ := y.2
          rw [← hxy]
          exact hhU (hFU hx)).subtype_mk himg }
  obtain ⟨b', hb'⟩ := FundamentalGroup.exists_basis_of_homeomorph e b a hb
  refine ⟨twist n (-1) '' surface, ν', hF', e x₀,
    fun i => (e : C(surface, twist n (-1) '' surface)).comp (a i), b', fun i => ?_, hb', ?_⟩
  · show ContDiff ℝ ∞ fun t => twist n (-1) (a i (Circle.exp t))
    simp only [ha, twist_coreCircle]
    exact contDiff_coreCircle i
  show IsSeifertMatrix.OfCurves ν' (fun i t => twist n (-1) (a i (Circle.exp t))) _
  simp only [ha, twist_coreCircle]
  obtain ⟨Φ, hΦ, hΦe⟩ :=
    exists_contDiff_eventuallyEq hU isCompact_surface.isClosed hFU hh
  obtain ⟨W, hW, hFW, hΦW⟩ := mem_nhdsSet_iff_exists.1 hΦe
  obtain ⟨r, hr, hthick⟩ := isCompact_surface.exists_thickening_subset_open hW hFW
  have hΦα : ∀ i t, Φ (coreCircle i t) = coreCircle i t := fun i t =>
    (hΦW (hFW (hαF i t))).trans (twist_coreCircle n (-1) i t)
  have hK : ∀ i j, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      linkingIntegral (fun s => Φ (coreCircle i s))
          (fun t => Φ (coreCircle j t) + ε • ν' (Φ (coreCircle j t))) =
        linkingIntegral (fun s => Φ (coreCircle i s))
          (fun t => Φ (coreCircle j t + δ • normal (coreCircle j t))) := fun i j =>
    eventually_linkingIntegral_image_pushOff_eq hΦ isCompact_surface
      (image_congr fun x hx => (hΦW (hFW hx)).symm) hF'.2.1 hF'.2.2.1 contDiff_normal
      hF'.2.2.2.1 (fun p hp => norm_normal hp.1) hF'.2.2.2.2.1
      (fun γ w hγ hd => (hF'.2.2.2.2.2 γ w hγ hd).1)
      (fun p hp => by
        rw [hΦW (hFW hp), Filter.EventuallyEq.fderiv_eq (f₁ := Φ) (f := twist n (-1))
          (by filter_upwards [hW.mem_nhds (hFW hp)] with y hy using hΦW hy)]
        exact hpos p hp)
      (contDiff_coreCircle i) (contDiff_coreCircle j) (periodic_coreCircle i)
      (periodic_coreCircle j) (hαF i) (hαF j)
  filter_upwards [Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun j => hK i j]
    with ε hε i j
  obtain ⟨δ, hδ, hδr⟩ :=
    ((hε i j).and (Ioo_mem_nhdsGT (show (0 : ℝ) < min r (1 / 10) by positivity))).exists
  have hmove : ∀ t, Φ (coreCircle j t + δ • normal (coreCircle j t)) =
      twist n (-1) (coreCircle j t + δ • normal (coreCircle j t)) := fun t => by
    refine hΦW (hthick (Metric.mem_thickening_iff.2 ⟨coreCircle j t, hαF j t, ?_⟩))
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, norm_normal (hαF j t).1, mul_one,
      Real.norm_eq_abs, abs_of_pos hδr.1]
    exact hδr.2.trans_le (min_le_left _ _)
  simp only [hΦα, hmove] at hδ
  refine (Link.curveLinkingNumber_eq_of_linkingIntegral_eq ?_).symm
  rw [show IsSeifertMatrix.pushOff ν' ε (coreCircle j) =
    fun t => coreCircle j t + ε • ν' (coreCircle j t) from rfl, hδ]
  exact linkingIntegral_coreCircle n hδr.1 (hδr.2.trans_le (min_le_right _ _)) i j

end Knot.TwistModel
