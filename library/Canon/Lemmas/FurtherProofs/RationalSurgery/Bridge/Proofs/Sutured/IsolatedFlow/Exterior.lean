/-
The exterior of a surface as the outside of a tube of a knot of the sphere.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Closing.Basic
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Meridian
import Canon.Lemmas.FurtherProofs.RationalSurgery.Bridge.Proofs.Clasper.Surgery

/-!
# The outside of the tube of a surface

The adapted tube of a surface, read with period `2π` along the knot, is an orientation preserving
tube of a parametrisation of the knot in the sphere, and the exterior with two meridians as
sutures is its outside in the form in which a side flow is closed up.

## Main results

* `Canon.Sutured.IsSurfaceExterior.exists_isExteriorSide`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.Canon.Sutured.IsSurfaceExterior

open _root_.Canon _root_.Canon.Sutured
open FurtherProofs.RationalSurgery

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ}

/-- The tube of a surface is an oriented tube of a parametrisation of the knot, and the exterior
with two meridians as sutures is the outside of it. -/
theorem exists_isExteriorSide (hX : IsSurfaceExterior F τ E φ) :
    ∃ (L : _root_.Knot.Link (𝓡 3) SphereThree 1) (T : _root_.Knot.Tube L),
      L.carrier = K.1.sphereImage ∧ T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w))) ∧
      ∀ E₁ : Piece SphereThree, E₁.height = E.height →
        (∀ z, ∀ w : ℂ, ‖w‖ < 2 → E₁.sign (toSphereThree (τ (z, w))) = -2 * (z : ℂ).re) →
        IsExteriorSide (M := { carrier := SphereThree,
                               orientation := ManifoldOrientation.sphere 3 })
          T 1 E₁.height fun x => E₁.sign x / 2 := by
  set f : Circle × ℂ → SphereThree := toSphereThree ∘ τ
  have hf := hX.isSeifertFramedTube.1
  have htubes : IsFramedLinkTubes (Manifold.sphereOrientation 3).toOther fun _ : Fin 1 => f :=
    { tube := fun _ => by
        rw [Manifold.toOther_sphereOrientation]
        exact ⟨hf.isOpenEmbedding, hf.isLocalDiffeomorph, rfl, hf.orientation⟩
      disjoint := fun i j hij => absurd (Subsingleton.elim i j) hij
      finite := inferInstance }
  obtain ⟨L, T, hT, hTf, -⟩ := htubes.exists_tube
  have happ : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = f (Circle.exp t, w) := fun t w =>
    congrFun (hTf 0) (t, w)
  refine ⟨L, T, ?_, hT, happ, fun E₁ hh hs => ?_⟩
  · rw [← hf.range_core]
    ext x
    simp only [_root_.Knot.Link.carrier, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      obtain rfl : i = 0 := Subsingleton.elim i 0
      exact ⟨Circle.exp t, ((happ t 0).symm.trans (T.core 0 t))⟩
    · rintro ⟨z, rfl⟩
      obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
      exact ⟨0, t, ((T.core 0 t).symm.trans (happ t 0))⟩
  -- the formulas of the open tube of radius two hold on its closure
  have hcl : ∀ (u : SphereThree → ℝ), Continuous u → ∀ (g : ℂ → ℝ), Continuous g → ∀ z,
      (∀ w : ℂ, ‖w‖ < 2 → u (f (z, w)) = g w) → ∀ w : ℂ, ‖w‖ ≤ 2 → u (f (z, w)) = g w :=
    fun u hu g hg z h w hw => by
      have hsub : closure (ball (0 : ℂ) 2) ⊆ {v | u (f (z, v)) = g v} :=
        closure_minimal (fun v hv => h v (mem_ball_zero_iff.1 hv))
          (isClosed_eq (hu.comp (hf.isOpenEmbedding.continuous.comp (by fun_prop))) hg)
      exact hsub (by rw [closure_ball _ two_ne_zero]; exact mem_closedBall_zero_iff.2 hw)
  refine ⟨one_pos, hh ▸ E.isCompactSide.contMDiff, ?_, fun t w hw => ?_, fun t w hw => ?_,
    fun x hx => ?_⟩
  · exact E₁.contMDiff_sign.div_const 2
  · rw [happ, hh]
    rw [mul_one] at hw
    simpa using hcl _ E.isCompactSide.contMDiff.continuous (fun v => ‖v‖ ^ 2 - 1) (by fun_prop) _
      (hX.height_tube _) w hw
  · rw [mul_one] at hw
    show E₁.sign (T.toFun 0 (t, w)) / 2 = _
    rw [happ, hcl _ E₁.contMDiff_sign.continuous (fun _ => -2 * (Circle.exp t : ℂ).re)
      continuous_const _ (hs _) w hw, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
    ring
  · rw [hh]
    refine (hX.height_pos_iff x).2 ?_
    rintro ⟨⟨z, w⟩, ⟨-, hw⟩, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact hx t w (mem_closedBall_zero_iff.1 hw) (happ t w)

end FurtherProofs.RationalSurgery.Canon.Sutured.IsSurfaceExterior

end
