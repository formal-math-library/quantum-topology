/-
The one counted triangle of the finger move of the meridian.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.Count
import Canon.Lemmas.HeegaardFloer.Conjugation.Triangle

/-!
# A count of triangles for a move of the lower circle

The exchange of the two angles is antiholomorphic, so it turns the triangle of the finger move of
the longitude into one of the finger move of the meridian, with the finger in the first place, the
crossing of the finger and the meridian in the first corner and the crossing of the meridian and
the longitude in the middle one.  For the complex structure, its own conjugate, the count is one
at level difference zero and zero at all others.

## Main definitions

* `FloerTheory.FingerTriangle.lowerThetaCorner`, `lowerVCorner`: the outer corners.

## Main results

* `FloerTheory.FingerTriangle.triangleLevelCount_lowerFinger`: the count.
* `FloerTheory.FingerTriangle.eq_lowerVCorner`: the finger and the longitude cross once.
-/

open scoped Manifold ContDiff Real Topology
open Set Metric Filter HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps

noncomputable section

namespace FloerTheory.FingerTriangle

/-- The crossing of the finger of the meridian and the meridian at the angle `π / 2`. -/
def lowerThetaCorner : SymmetricProductSpace AngleTorus 1 :=
  single (AngleTorus.mk (Circle.exp (π / 2)) (Circle.exp π))

/-- The crossing of the finger of the meridian and the longitude. -/
def lowerVCorner : SymmetricProductSpace AngleTorus 1 :=
  single (AngleTorus.mk (Circle.exp π) (Circle.exp (π - 1)))

/-- The exchange of the angles is antiholomorphic. -/
theorem isAntiBiholomorphic_swap : IsAntiBiholomorphic swap.toHomeomorph := by
  have h : ∀ p v, surfaceDeriv swapFun p v = Complex.I * (starRingEnd ℂ) v := fun p v =>
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (isChartLinear_swapFun.mfderiv_eq p)
  refine ⟨⟨isChartLinear_swapFun.contMDiff, fun p v => ?_⟩, fun p a b hab => ?_⟩
  · show surfaceDeriv swapFun p (Complex.I * v) = -(Complex.I * surfaceDeriv swapFun p v)
    rw [h, h, map_mul, Complex.conj_I]
    ring
  · exact star_injective (R := ℂ)
      (mul_left_cancel₀ Complex.I_ne_zero (((h p a).symm.trans hab).trans (h p b)))

/-- The exchange on points of the first symmetric product. -/
theorem symHomeomorph_single (q : AngleTorus) :
    symHomeomorph swap.toHomeomorph 1 (single q) = single (swap q) :=
  symHomeomorph_mk _ _

/-- The triples of circles that the exchange carries into one another. -/
theorem isConjugateTriangleCurves_swap :
    IsConjugateTriangleCurves swap.toHomeomorph (range ∘ lowerCircle) (range ∘ upperCircle)
      (range ∘ finger) (range ∘ finger') (range ∘ lowerCircle) (range ∘ upperCircle) := by
  refine ⟨isAntiBiholomorphic_swap, ⟨Equiv.refl _, fun k => ?_⟩, ⟨Equiv.refl _, fun k => ?_⟩,
    ⟨Equiv.refl _, fun k => ?_⟩,
    fun k => (isCompact_range (isCurveFamily_lower.continuous k)).isClosed,
    fun k => (isCompact_range (isCurveFamily_upper.continuous k)).isClosed,
    fun k => (isCompact_range (isCurveFamily_finger.continuous k)).isClosed,
    isCurveFamily_lower.disjoint, isCurveFamily_upper.disjoint, isCurveFamily_finger.disjoint⟩
  · exact range_comp swap (finger k)
  · exact (congrArg range (funext fun u => rfl : lowerCircle k = swap ∘ upperCircle k)).trans
      (range_comp _ _)
  · exact (congrArg range (funext fun u => rfl : upperCircle k = swap ∘ lowerCircle k)).trans
      (range_comp _ _)

/-- **The count**: for the complex structure it is one at level difference zero and zero at
all others. -/
theorem triangleLevelCount_lowerFinger (n : ℤ) :
    triangleLevelCount (range ∘ finger') (range ∘ lowerCircle) (range ∘ upperCircle) (swap point)
      (fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))
      lowerThetaCorner xCorner lowerVCorner n = if n = 0 then 1 else 0 := by
  have hH := isConjugateTriangleCurves_swap
  have hsq : ∀ (z : SymmetricProductSpace AngleTorus 1) (e : Fin 1 → ℂ),
      complexStructure (SymmetricProductSpace AngleTorus 1) z
        (complexStructure (SymmetricProductSpace AngleTorus 1) z e) = -e := fun _ e => by
    refine Eq.trans (b := Complex.I • Complex.I • e) rfl ?_
    rw [smul_smul, Complex.I_mul_I, neg_smul, one_smul]
  have h := triangleLevelCount_eq hH point
    (K := fun _ => complexStructure (SymmetricProductSpace AngleTorus 1))
    (fun _ _ q e => hsq q e) xCorner thetaCorner vCorner n
  rw [show conjTriangleFamily hH.anti (fun _ => complexStructure
      (SymmetricProductSpace AngleTorus 1)) = fun _ => complexStructure
      (SymmetricProductSpace AngleTorus 1) from
    funext fun _ => conjField_complexStructure hH.anti] at h
  rw [thetaCorner, xCorner, vCorner, symHomeomorph_single, symHomeomorph_single,
    symHomeomorph_single] at h
  exact h.trans (triangleLevelCount_finger n)

/-- The finger of the meridian and the longitude cross once. -/
theorem eq_lowerVCorner {p : SymmetricProductSpace AngleTorus 1}
    (hp : p ∈ torus (range ∘ finger') ∩ torus (range ∘ upperCircle)) : p = lowerVCorner := by
  obtain ⟨hA, -, hC⟩ := isConjugateTriangleCurves_swap.image_torus_eq
  rw [← hA, ← hC] at hp
  obtain ⟨⟨a, ha, rfl⟩, b, hb, he⟩ := hp
  obtain rfl := (symHomeomorph swap.toHomeomorph 1).injective he
  rw [eq_vCorner ⟨hb, ha⟩]
  exact symHomeomorph_single _

end FloerTheory.FingerTriangle

end
