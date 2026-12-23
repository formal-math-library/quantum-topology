/-
Surgery on marked closed 3-manifolds with a trivial second surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.Surgered
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Ungraded
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Narrow

/-!
# Surgery with a trivial second surface

A closed 3-manifold with a surface and a curve is changed by a surgery on a knot off both.  The
surface may be given by any map to the circle whose real part is not positive along the knot.

## Main results

* `InstantonKnot.Marked.exists_surgery`: the surgered manifold.
-/

open scoped Manifold ContDiff
open Set Function Topology Knot Clasper InstantonFloer.Admissible

noncomputable section

namespace FurtherProofs.InstantonKnot.Marked

open PropertyP (narrow narrowAngle)

/-- **Surgery on a knot off the surface and the curve**, with the trivial second surface. -/
theorem exists_surgery (A : Marked) {K : Link (𝓡 3) A.Y 1} (T : Tube K)
    (hT : T.PreservesOrientation A.orientation) (hs : ∀ p, (A.surface (T 0 p)).re ≤ 0)
    (hcurve : Disjoint A.curve (solidTorus (T 0))) :
    ∃ (B : Marked) (f : A.Y → B.Y) (ν : ℝ × ℂ → B.Y) (h : A.Y → ℝ),
      IsFramedSurgery A.orientation (fun _ : Unit => T 0) B.orientation f (fun _ => ν) ∧
        Continuous h ∧
          (∀ y ∉ range (K 0), B.surface (f y) = A.surface y * Complex.exp (h y * Complex.I)) ∧
            (∀ y, B.grading y = -1) ∧ B.curve = f '' A.curve := by
  let θ : A.Y → ℂ := fun y => narrow 1 (A.surface y)
  have hnear : ∀ y, θ y = 1 → A.surface y = 1 ∧ θ =ᶠ[𝓝 y] A.surface := fun y hy => by
    have h1 : A.surface y = 1 := PropertyP.eq_one_of_exp_narrowAngle (c := 1) (t := 1)
      (A.norm_surface y) (by norm_num) (by simpa [θ, narrow] using hy)
    refine ⟨h1, ?_⟩
    have h2 : narrowAngle 1 =ᶠ[𝓝 (A.surface y)] 0 :=
      PropertyP.narrowAngle_eventuallyEq (by simp [h1]) (by simp [h1])
    filter_upwards [A.contMDiff_surface.continuous.continuousAt.eventually h2] with x hx
    simp only [θ, narrow, hx]
    simp
  have hone : ∀ y, θ y = 1 ↔ A.surface y = 1 := fun y => ⟨fun hy => (hnear y hy).1, fun hy => by
    have h2 : narrowAngle 1 (1 : ℂ) = 0 :=
      (PropertyP.narrowAngle_eventuallyEq (by simp) (by simp)).self_of_nhds
    simp [θ, narrow, hy, h2]⟩
  have hform : ∀ y, θ y = 1 →
      Manifold.angularForm (𝓡 3) θ y = Manifold.angularForm (𝓡 3) A.surface y := fun y hy => by
    obtain ⟨-, h2⟩ := hnear y hy
    simp only [Manifold.angularForm, h2.mfderiv_eq, h2.self_of_nhds]
    rfl
  let A₁ : Marked :=
    { A with
      surface := θ
      contMDiff_surface := PropertyP.contDiff_narrow.contMDiff.comp A.contMDiff_surface
      norm_surface := fun y => PropertyP.norm_narrow.trans (A.norm_surface y)
      regular_surface := fun y hy => hform y hy ▸ A.regular_surface y ((hone y).1 hy)
      isTransverseCurve := by
        obtain ⟨n, c, h1, h2, h3, h4⟩ := A.isTransverseCurve
        exact ⟨n, c, h1, h2, h3, fun k t => ⟨(h4 k t).1, fun h5 => by
          rw [hform _ h5]
          exact (h4 k t).2 ((hone _).1 h5)⟩⟩
      odd_ncard := by
        simp only [hone]
        exact A.odd_ncard }
  obtain ⟨B, f, ν, h1, h2, -, h3, -⟩ := A₁.ungraded.exists_isSurgery T hT
    (fun p _ => PropertyP.narrow_eq_neg_one (A.norm_surface _) (by linarith [hs p]))
    ⟨fun _ => Real.pi, continuous_const, fun _ => rfl, fun _ => Complex.exp_pi_mul_I.symm⟩ hcurve
    False
  refine ⟨B.ungraded, f, ν, fun y => narrowAngle 1 (A.surface y), h1.isFramedSurgery, ?_,
    fun y hy => (h2 y hy).trans (mul_comm _ _), fun _ => rfl, ?_⟩
  · exact PropertyP.contDiff_narrowAngle.continuous.comp A.contMDiff_surface.continuous
  · exact h3.trans (by simp [A₁, ungraded])

end FurtherProofs.InstantonKnot.Marked
