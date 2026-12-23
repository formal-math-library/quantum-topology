/-
The diagrams with analytic data of the three-sphere and of the lens spaces `L(p, 1)`.
-/
import Canon.Lemmas.FurtherTheory.LensDegree.LensHeegaard
import Canon.Lemmas.FurtherTheory.LensDegree.StraightDiagram
import Canon.Lemmas.FurtherTheory.TwoHandle.FramedUnknotCurves

/-!
# The diagrams of a surgery on the unknot

On the torus of two angles the circles `y = 0` and `x = 0` are a diagram of the three-sphere, and
the circles `y = 0` and `y = -p x + π / 2` are one of the lens space `L(p, 1)`, with the orientation
that the projection of the sphere preserves.  Both have analytic data and the basepoint `(π, π)`.

## Main definitions

* `FloerAnalysis.LensDiagram.sphereDiagram`: the diagram of the three-sphere.
* `FloerAnalysis.LensDiagram.lensDiagram`: the diagram of `L(p, 1)`.
-/

open scoped Manifold ContDiff
open Set Function Metric HeegaardFloer Manifold3

noncomputable section

namespace FloerAnalysis.LensDiagram

open FramedUnknot

attribute [local instance] finrank_real_complexPlane_eq_three_add_one

/-! ### The circles -/

/-- The circle `y = 0` is straight. -/
theorem isStraight_curveA (i : Fin 1) : IsStraight (curveA i) 1 :=
  ⟨0, fun θ => by simp [curveA, TorusCircles.meridianCurve, AngleTorus.proj]⟩

/-- The circle `x = 0` is straight. -/
theorem isStraight_curveB (i : Fin 1) : IsStraight (curveB i) Complex.I :=
  ⟨0, fun θ => by simp [curveB, TorusCircles.longitudeCurve, AngleTorus.proj]⟩

/-- The circle `y = m x + π / 2` is straight. -/
theorem isStraight_curveC (m : ℤ) (i : Fin 1) : IsStraight (curveC m i) (1 + m * Complex.I) := by
  refine ⟨(Real.pi / 2 : ℝ) * Complex.I, fun θ => ?_⟩
  refine (TorusCircles.graphCurve_exp (framing_exp m) i θ).trans (congrArg AngleTorus.proj ?_)
  rw [Complex.real_smul]
  push_cast
  ring

/-- The circle `y = 0` is simple. -/
theorem injective_curveA (i : Fin 1) : Injective (curveA i) := fun _ _ h => congrArg Prod.fst h

/-- The circle `x = 0` is simple. -/
theorem injective_curveB (i : Fin 1) : Injective (curveB i) := fun _ _ h => congrArg Prod.snd h

/-- The circle `y = m x + π / 2` is simple. -/
theorem injective_curveC (m : ℤ) (i : Fin 1) : Injective (curveC m i) :=
  fun _ _ h => congrArg Prod.fst h

/-! ### The lens space -/

section Lens

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {p : ℕ} {q s : ℤ}
  {f : sphere (0 : EuclideanSpace ℂ (Fin 2)) 1 → M} {o : Manifold.Orientation (𝓡 3) M}

/-- The Heegaard torus over the plane. -/
theorem inclusion_lensMap (h : IsPlaneCollar o (lowerBody f) (upperBody f) (lensMap f p s))
    (w : ℂ) : inclusion (lensMap f p s) (AngleTorus.proj w) = f (LensTorus.sphereTorusPoint
      (Circle.exp (w.re + s / p * w.im)) (Circle.exp (1 / p * w.im))) := by
  rw [h.inclusion_proj, lensMap, ← coordSphere_symm_anglePoint]
  rfl

/-- The points of a circle on which the second angle is zero. -/
theorem range_curveA (h : IsPlaneCollar o (lowerBody f) (upperBody f) (lensMap f p s))
    (i : Fin 1) : range (inclusion (lensMap f p s) ∘ curveA i) =
      range fun u => f (LensTorus.sphereTorusPoint u 1) := by
  refine congrArg range (funext fun u => ?_)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have e : curveA i (Circle.exp θ) = AngleTorus.proj (θ : ℂ) := by
    simp [curveA, TorusCircles.meridianCurve, AngleTorus.proj]
  rw [comp_apply, e, inclusion_lensMap h]
  simp

/-- The points of the circle of slope `-s p`, where `s = ±1`: the first coordinate is fixed. -/
theorem range_curveC (hp : 0 < p) (hs : s * s = 1)
    (hK : IsPlaneCollar o (lowerBody f) (upperBody f) (lensMap f p s)) {m : ℤ} (hm : m = -(s * p))
    (i : Fin 1) : range (inclusion (lensMap f p s) ∘ curveC m i) =
      range fun u => f (LensTorus.sphereTorusPoint (Circle.exp (s * (Real.pi / (2 * p)))) u) := by
  have hp' : (p : ℝ) ≠ 0 := by positivity
  have hs' : (s * s : ℝ) = 1 := by exact_mod_cast hs
  have e : ∀ θ : ℝ, (inclusion (lensMap f p s) ∘ curveC m i) (Circle.exp θ) =
      f (LensTorus.sphereTorusPoint (Circle.exp (s * (Real.pi / (2 * p))))
        (Circle.exp (Real.pi / (2 * p) - s * θ))) := fun θ => by
    rw [comp_apply, curveC, TorusCircles.graphCurve_exp (framing_exp _), inclusion_lensMap hK, hm]
    congr 3
    · simp
      field_simp
      linear_combination -2 * θ * p * hs'
    · simp
      field_simp
      ring
  ext y
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨_, (e θ).symm⟩
  · rintro ⟨u, rfl⟩
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
    exact ⟨Circle.exp (s * (Real.pi / (2 * p) - θ)), (e _).trans (by
      rw [← mul_assoc, hs', one_mul, sub_sub_cancel])⟩

/-- The circles of the diagram of a lens space `L(p, ±1)` form a Heegaard diagram. -/
theorem isHeegaardDiagram_of_unit (h : IsLensSpaceProjection (𝓡 3) p s f) (hp : 0 < p)
    (hs : s * s = 1) (hK : IsPlaneCollar o (lowerBody f) (upperBody f) (lensMap f p s)) {m : ℤ}
    (hm : m = -(s * p)) :
    IsHeegaardDiagram 1 (lowerBody f) (upperBody f) (fun i => inclusion (lensMap f p s) ∘ curveA i)
      fun i => inclusion (lensMap f p s) ∘ curveC m i := by
  have hS := hK.isSurfaceComplexStructure
  have hemb : ∀ {γ : Circle → AngleTorus} {w : ℂ}, IsStraight γ w → Injective γ →
      Topology.IsEmbedding (inclusion (lensMap f p s) ∘ γ) := fun hγ hi =>
    ((hS.contMDiff.continuous.comp hγ.continuous).isClosedEmbedding
      (hS.isEmbedding.injective.comp hi)).isEmbedding
  exact isHeegaardDiagram_of_range h hp (fun i => hemb (isStraight_curveA i) (injective_curveA i))
    (fun i => hemb (isStraight_curveC _ i) (injective_curveC _ i)) (range_curveA hK)
    (range_curveC hp hs hK hm)

/-- The circles of the diagram of a lens space form a Heegaard diagram. -/
theorem isHeegaardDiagram_lens (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (hK : IsPlaneCollar o (lowerBody f) (upperBody f) (lensMap f p 1)) :
    IsHeegaardDiagram 1 (lowerBody f) (upperBody f) (fun i => inclusion (lensMap f p 1) ∘ curveA i)
      fun i => inclusion (lensMap f p 1) ∘ curveC (-p) i :=
  isHeegaardDiagram_of_unit h hp rfl hK (by simp)

/-- **The diagram of the lens space** `L(p, 1)` of genus one with analytic data. -/
def lensDiagram (h : IsLensSpaceProjection (𝓡 3) p 1 f) (hp : 0 < p)
    (ho : (Manifold.sphereOrientation 3).Preserves o (f ∘ coordSphere.symm)) :
    AnalyticDiagram o :=
  (isPlaneCollar_lensMap (s := 1) h hp rfl ho).straightDiagram isStraight_curveA
    (isStraight_curveC (-p)) injective_curveA (injective_curveC (-p))
    (by simpa using hp.ne') (isHeegaardDiagram_lens h hp (isPlaneCollar_lensMap h hp (by rfl) ho))
    (z := point) (fun h => h.elim attaching_curveA.2.2.2 (attaching_curveC (-p)).2.2.2)

end Lens

/-! ### The three-sphere -/

/-- The coordinates of the three-sphere are a projection onto `L(1, 1)`. -/
theorem isLensSpaceProjection_coordSphere : IsLensSpaceProjection (𝓡 3) 1 1 coordSphere :=
  ⟨coordSphere.isLocalDiffeomorph, coordSphere.toEquiv.surjective, fun _ _ =>
    ⟨fun h => congrArg _ (coordSphere.toEquiv.injective h), fun h => congrArg coordSphere
      (LensSpace.mk_injective_of_exp_eq_one (by simp) 1 h)⟩⟩

/-- The coordinates preserve the orientation of the sphere. -/
theorem preserves_coordSphere : (Manifold.sphereOrientation 3).Preserves
    (Manifold.sphereOrientation 3) (coordSphere ∘ coordSphere.symm) := by
  rw [show ⇑coordSphere ∘ ⇑coordSphere.symm = id from funext coordSphere.toEquiv.apply_symm_apply]
  exact Manifold.Orientation.preservesAt_id _

/-- The collar of the Clifford torus over the plane. -/
theorem isPlaneCollar_sphere : IsPlaneCollar (Manifold.sphereOrientation 3) (lowerBody coordSphere)
    (upperBody coordSphere) (lensMap coordSphere 1 0) :=
  isPlaneCollar_lensMap isLensSpaceProjection_coordSphere one_pos (by simp [Int.modEq_one])
    preserves_coordSphere

/-- The two angles zero on the Clifford torus form a Heegaard diagram. -/
theorem isHeegaardDiagram_sphere : IsHeegaardDiagram 1 (lowerBody coordSphere)
    (upperBody coordSphere) (fun i => inclusion (lensMap coordSphere 1 0) ∘ curveA i)
      fun i => inclusion (lensMap coordSphere 1 0) ∘ curveB i := by
  have hK := isPlaneCollar_sphere
  have hS := hK.isSurfaceComplexStructure
  have hemb : ∀ {γ : Circle → AngleTorus} {w : ℂ}, IsStraight γ w → Injective γ →
      Topology.IsEmbedding (inclusion (lensMap coordSphere 1 0) ∘ γ) := fun hγ hi =>
    ((hS.contMDiff.continuous.comp hγ.continuous).isClosedEmbedding
      (hS.isEmbedding.injective.comp hi)).isEmbedding
  refine isHeegaardDiagram_of_range isLensSpaceProjection_coordSphere one_pos (c := 1)
    (fun i => hemb (isStraight_curveA i) (injective_curveA i))
    (fun i => hemb (isStraight_curveB i) (injective_curveB i)) (range_curveA hK) fun i => ?_
  refine congrArg range (funext fun u => ?_)
  obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
  have e : curveB i (Circle.exp θ) = AngleTorus.proj (θ * Complex.I) := by
    simp [curveB, TorusCircles.longitudeCurve, AngleTorus.proj]
  rw [comp_apply, e, inclusion_lensMap hK]
  simp

/-- **The diagram of the three-sphere** of genus one with analytic data. -/
def sphereDiagram : AnalyticDiagram (Manifold.sphereOrientation 3) :=
  isPlaneCollar_sphere.straightDiagram isStraight_curveA isStraight_curveB injective_curveA
    injective_curveB (by simp) isHeegaardDiagram_sphere (z := point)
    fun h => h.elim attaching_curveA.2.2.2 attaching_curveB.2.2.2

end FloerAnalysis.LensDiagram

end
