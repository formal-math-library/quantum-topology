/-
The positive side of a curve in an oriented surface, in the proofs and in the library.
-/
import Canon.Bridge.Proofs.Manifold.SmoothOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Canon.Other.Proofs.Skein.Torus.Orientation
import Canon.Published2.CurveSide

/-!
# The positive side of a curve

In the proofs a tangent vector points to the positive side of a simple closed curve if the linear
map of the plane that sends the standard basis to the velocity and this vector preserves
orientation.  With the standard orientation of the plane this is
`Published2.CurveSide.PointsLeft`.  With the other orientation of the plane it is the same notion
for the reversed surface.
-/

open scoped Manifold ContDiff
open Module Canon

namespace Published2.Links.PositiveSide

/-- A linear map of the oriented plane to a vector space preserves orientation if and only if the
images of the standard basis vectors form a positively oriented basis. -/
theorem preservesOrientation_plane_iff {F : Type*} [AddCommGroup F] [Module ℝ F]
    [FiniteDimensional ℝ F] (A : (ℝ × ℝ) →ₗ[ℝ] F) (o : Orientation ℝ F (Fin (finrank ℝ F))) :
    PreservesOrientation A Skein.Torus.planeOrientation o ↔
      ∃ (h : 2 = finrank ℝ F) (b : Basis (Fin 2) ℝ F),
        (b.reindex (finCongr h)).orientation = o ∧ b 0 = A (1, 0) ∧ b 1 = A (0, 1) := by
  have key (e : (ℝ × ℝ) ≃ₗ[ℝ] F) (h : 2 = finrank ℝ F) :
      Orientation.reindex ℝ F (finCongr e.finrank_eq)
        (Orientation.map (Fin (finrank ℝ (ℝ × ℝ))) e Skein.Torus.planeOrientation) =
        (((Basis.finTwoProd ℝ).map e).reindex (finCongr h)).orientation := by
    rw [Skein.Torus.planeOrientation, ← Basis.orientation_map, ← Basis.orientation_reindex]
    congr 1
    ext i
    simp
  rw [preservesOrientation_iff_exists_linearEquiv]
  constructor
  · rintro ⟨e, he, ho⟩
    have h : 2 = finrank ℝ F := by rw [← e.finrank_eq]; simp
    exact ⟨h, (Basis.finTwoProd ℝ).map e, (key e h).symm.trans ho, by simp [he], by simp [he]⟩
  · rintro ⟨h, b, rfl, h0, h1⟩
    let e : (ℝ × ℝ) ≃ₗ[ℝ] F := (Basis.finTwoProd ℝ).equiv b (Equiv.refl _)
    have he : (Basis.finTwoProd ℝ).map e = b := by
      rw [Basis.map_equiv]
      exact b.reindex_refl
    refine ⟨e, LinearMap.congr_fun ((Basis.finTwoProd ℝ).ext fun i => ?_ : e.toLinearMap = A),
      (key e h).trans (by rw [he])⟩
    rw [LinearEquiv.coe_coe, ← Basis.map_apply, he]
    fin_cases i
    · simpa using h0
    · simpa using h1

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- **The positive side of a curve.**  Let `γ` be a simple closed curve in a surface with the
orientation `o`, and give the plane its standard orientation.  Then a tangent vector points to the
positive side of `γ` in the sense of the proofs if and only if it points to the left side in the
sense of `Published2.CurveSide.PointsLeft`. -/
theorem isPositiveSide_iff (γ : SimpleClosedCurve 𝓘(ℝ, E) M) (o : Manifold.Orientation 𝓘(ℝ, E) M)
    (t : ℝ) (v : E) :
    γ.IsPositiveSide o.toOther Skein.Torus.planeOrientation t v ↔
      CurveSide.PointsLeft o γ t v := by
  let o' : Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun (γ t)
  refine (preservesOrientation_plane_iff (γ.frameLinear t v).toLinearMap o').trans ?_
  have h0 : γ.frameLinear t v (1, 0) = γ.velocity t := by simp [SimpleClosedCurve.frameLinear_apply]
  have h1 : γ.frameLinear t v (0, 1) = v := by simp [SimpleClosedCurve.frameLinear_apply]
  rw [ContinuousLinearMap.coe_coe, h0, h1]
  rfl

/-- With the opposite orientation of the plane, the positive side of a curve in the sense of the
proofs is the left side for the opposite orientation of the surface. -/
theorem isPositiveSide_neg_iff (γ : SimpleClosedCurve 𝓘(ℝ, E) M)
    (o : Manifold.Orientation 𝓘(ℝ, E) M) (t : ℝ) (v : E) :
    γ.IsPositiveSide o.toOther (-Skein.Torus.planeOrientation) t v ↔
      CurveSide.PointsLeft (-o) γ t v := by
  rw [← isPositiveSide_iff]
  let o' : Orientation ℝ E (Fin (finrank ℝ E)) := o.toFun (γ t)
  have h := preservesOrientation_neg_iff (A := (γ.frameLinear t v).toLinearMap)
    (o := Skein.Torus.planeOrientation) (o' := -o')
  rwa [neg_neg o'] at h

end Published2.Links.PositiveSide
