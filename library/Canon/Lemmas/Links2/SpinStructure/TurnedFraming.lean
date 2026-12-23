/-
A framing turned along a map to the circle.
-/
import Canon.Lemmas.Links2.SpinStructure.FramingClass
import Canon.Lemmas.Manifold.FrameRotation

/-!
# Turned framings

A framing `s` of an oriented manifold and a map `u` from the manifold to the unit circle give
another framing: at the point `x` the frame `s x`, turned in one of its planes by the angle of `u
x`.  Along a loop on which `u` has degree one the two framings give different spin structures.

## Main definitions and results

* `Published2.SpinStructure.turnedFraming s i j h u`: the turned framing.
* `Published2.SpinStructure.turnedFraming_apply`: the value of its spin structure on the frames of
  `s`.
-/

open scoped Manifold
open Module Manifold

noncomputable section

namespace Published2.SpinStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

/-- Turning a frame in the plane of two of its vectors and turning it back. -/
theorem rotationLoop_rotationLoop (p : OrientedFrameBundle o) (i j : Fin (finrank ℝ E)) (h : i ≠ j)
    (z : Circle) :
    OrientedFrameBundle.rotationLoop (OrientedFrameBundle.rotationLoop p i j h z) j i h.symm z =
      p := by
  refine OrientedFrameBundle.eq_of_forall_vec_eq _ _ rfl fun k => ?_
  have hz : (z : ℂ).re * (z : ℂ).re + (z : ℂ).im * (z : ℂ).im = 1 := by
    have h1 := Circle.normSq_coe z
    rwa [Complex.normSq_apply] at h1
  have key : ∀ (a b : ℝ) (v w : E), a * a + b * b = 1 →
      a • (-b • v + a • w) + b • (a • v + b • w) = w ∧
        -b • (-b • v + a • w) + a • (a • v + b • w) = v := fun a b v w hab => by
    constructor
    · have h2 : a • (-b • v + a • w) + b • (a • v + b • w) = (a * a + b * b) • w := by module
      rw [h2, hab, one_smul]
    · have h2 : -b • (-b • v + a • w) + a • (a • v + b • w) = (a * a + b * b) • v := by module
      rw [h2, hab, one_smul]
  change
    (OrientedFrameBundle.rotatedVec (OrientedFrameBundle.rotationLoop p i j h z) j i z k : E) = _
  have hi : ((OrientedFrameBundle.rotationLoop p i j h z).vec i : E) =
      (z : ℂ).re • (p.vec i : E) + (z : ℂ).im • (p.vec j : E) := if_pos rfl
  have hj : ((OrientedFrameBundle.rotationLoop p i j h z).vec j : E) =
      -(z : ℂ).im • (p.vec i : E) + (z : ℂ).re • (p.vec j : E) := (if_neg h.symm).trans (if_pos rfl)
  by_cases hkj : k = j
  · subst hkj
    refine (if_pos rfl).trans ?_
    refine Eq.trans ?_ (key _ _ (p.vec i) (p.vec k) hz).1
    exact congrArg₂ (fun v w : E => (z : ℂ).re • v + (z : ℂ).im • w) hj hi
  · by_cases hki : k = i
    · subst hki
      refine (if_neg hkj).trans ((if_pos rfl).trans ?_)
      refine Eq.trans ?_ (key _ _ (p.vec k) (p.vec j) hz).2
      exact congrArg₂ (fun v w : E => -(z : ℂ).im • v + (z : ℂ).re • w) hj hi
    · exact (if_neg hkj).trans ((if_neg hki).trans ((if_neg hki).trans (if_neg hkj)))

/-- A continuous family `s` of frames, such as a framing, turned at every parameter `x` in the plane
of the vectors with the numbers `i` and `j` by the angle of `u x`. -/
def turnedFraming {X : Type*} [TopologicalSpace X] (s : C(X, OrientedFrameBundle o))
    (i j : Fin (finrank ℝ E)) (h : i ≠ j) (u : C(X, Circle)) : C(X, OrientedFrameBundle o) :=
  (OrientedFrameBundle.rotateMap i j h).comp (s.prodMk u)

/-- The turned framing is a framing. -/
theorem proj_turnedFraming {s : C(M, OrientedFrameBundle o)}
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) {i j : Fin (finrank ℝ E)} (h : i ≠ j)
    (u : C(M, Circle)) (x : M) : OrientedFrameBundle.proj (turnedFraming s i j h u x) = x :=
  hs x

/-- Along a closed curve `ℓ` on which `u` runs once around the circle, the spin structure of the
turned framing is `-1` on the frames of the framing. -/
theorem turnedFraming_apply [ConnectedSpace M] {s : C(M, OrientedFrameBundle o)}
    (hs : ∀ x, OrientedFrameBundle.proj (s x) = x) {p₀ : OrientedFrameBundle o}
    {i j : Fin (finrank ℝ E)} (h : i ≠ j) {u : C(M, Circle)} {σ : SpinStructureB o p₀}
    (hσ : ∀ (γ : C(Circle, M)) (g : FundamentalGroup _ p₀),
      FundamentalGroup.RepresentsLoop g ((turnedFraming s i j h u).comp γ) → σ.1 g = 1)
    (ℓ : C(Circle, M)) (hu : ∀ z, u (ℓ z) = z) {g : FundamentalGroup (OrientedFrameBundle o) p₀}
    (hg : FundamentalGroup.RepresentsLoop g (s.comp ℓ)) : σ.1 g = -1 := by
  refine framing_apply_turned (proj_turnedFraming hs h u) hσ h.symm ℓ (fun z => ?_) hg
  refine (rotationLoop_rotationLoop (s (ℓ z)) i j h z).symm.trans ?_
  change _ = OrientedFrameBundle.rotationLoop
    (OrientedFrameBundle.rotationLoop (s (ℓ z)) i j h (u (ℓ z))) j i h.symm z
  rw [hu]

end Published2.SpinStructure
