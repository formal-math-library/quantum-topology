/-
A compact surface with an area form that is not Hausdorff.
-/
import Canon.Lemmas.Geometry.Manifold.LoopGroup.PlaneRotation
import Canon.Lemmas.Manifold.DoubledPoint
import Canon.Lemmas.Manifold.FlatTorus

/-!
# The torus with a doubled point

The two-torus with one point doubled is a compact smooth manifold, short of the Hausdorff axiom, and
the area form of the torus is a closed nondegenerate two-form on it.

## Main results

* `FurtherNotions.LoopGroup.DoubledTorus`: the torus with a doubled point.
* `FurtherNotions.LoopGroup.doubledArea`: its area form.
-/

open LieGroup.PlaneRotation
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LoopGroup

/-- The two-torus with the unit doubled. -/
abbrev DoubledTorus : Type := DoubledPoint (Manifold.FlatTorus 2) 0

/-- The area form of the torus, on the torus with a doubled point. -/
def doubledArea : (x : DoubledTorus) → TangentSpace (𝓡 2) x [⋀^Fin 2]→L[ℝ] ℝ :=
  Manifold.pullback (𝓡 2) (𝓡 2) (DoubledPoint.proj : DoubledTorus → Manifold.FlatTorus 2)
    fun _ => area 1 0

/-- The area form of the torus with a doubled point is smooth. -/
theorem isSmoothForm_doubledArea : Manifold.IsSmoothForm (𝓡 2) doubledArea :=
  ((Manifold.FlatTorus.isSmoothForm_iff _).2 contDiff_const).pullback
    (DoubledPoint.contMDiff_proj (𝓡 2))

/-- The area form of the torus with a doubled point is closed. -/
theorem extDeriv_doubledArea : Manifold.extDeriv (𝓡 2) doubledArea = 0 :=
  funext fun _ => threeForm_eq 0 _ _

/-- The area form of the torus with a doubled point is nondegenerate. -/
theorem eq_zero_of_doubledArea (x : DoubledTorus) (v : TangentSpace (𝓡 2) x)
    (h : ∀ w, doubledArea x ![v, w] = 0) : v = 0 := by
  refine eq_zero_of_area one_ne_zero 0 v fun w => (Eq.trans ?_ (h w))
  refine Eq.trans ?_ (Manifold.pullback_apply _ _ x ![v, w]).symm
  rw [(DoubledPoint.hasMFDerivAt_proj (𝓡 2) x).mfderiv]
  exact congrArg (area 1 0) (funext fun i => by fin_cases i <;> rfl)

/-- The torus with a doubled point is not Hausdorff. -/
theorem not_t2Space_doubledTorus : ¬T2Space DoubledTorus := DoubledPoint.not_t2Space fun h => by
  have hu := (IsClopen.preimage ⟨isClosed_singleton, h⟩ Manifold.FlatTorus.continuous_proj).eq_univ
    ⟨0, Manifold.FlatTorus.proj_zero⟩
  have hx : Manifold.FlatTorus.proj (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 0 :=
    Set.eq_univ_iff_forall.1 hu _
  rw [← Manifold.FlatTorus.proj_zero, Manifold.FlatTorus.proj_eq_proj_iff] at hx
  obtain ⟨n, hn⟩ := hx 0
  have h2 : (-1 : ℝ) = 2 * n := by
    rw [← hn]
    simp
  have h3 : (-1 : ℤ) = 2 * n := mod_cast h2
  lia

end FurtherNotions.LoopGroup
