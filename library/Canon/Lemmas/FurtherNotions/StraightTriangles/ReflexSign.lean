/-
The triangle with a reflex corner has no sign.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.TorusTriple
import Canon.Lemmas.FurtherNotions.StraightTriangles.Reflex
import Canon.Lemmas.FurtherNotions.TriangleIndex.SignedIndex

/-!
# A holomorphic triangle without a sign

The complex structure is a tamed family for any three circles of the torus, because in one complex
dimension the tangent line of a curve is isotropic for every form.  So the triangle with a reflex
corner, whose class has index one, is not counted: no coherent system gives it a sign.

## Main results

* `FurtherNotions.StraightTriangles.isTamedTriangleFamily_complexStructure`: the family is tamed.
* `FurtherNotions.StraightTriangles.exists_not_hasTriangleSign`: the triangle has no sign.
-/

open scoped Manifold ContDiff Real
open Set Metric Complex HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open FarFloer.Signs (IsTamedTriangleFamily)
open FloerAnalysis.Orientation (IsTamingForm standardForm isTamingForm_standardForm)
open FloerAnalysis.ScaledTriangle FloerAnalysis.TorusTriple FloerAnalysis.TriangleModel

noncomputable section

namespace FurtherNotions.StraightTriangles

/-- In one complex dimension all taming forms vanish on the same pairs of vectors. -/
theorem standardForm_eq_zero {β : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] ℝ} (hβ : IsTamingForm β)
    {v w : Fin 1 → ℂ} (h : β v w = 0) : standardForm 1 v w = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : v 0 ≠ 0 := fun e => hv (funext fun k => by rw [Subsingleton.elim k 0, e]; rfl)
  obtain ⟨a, b, hw⟩ : ∃ a b : ℝ, w = a • v + b • (I • v) := by
    refine ⟨(w 0 / v 0).re, (w 0 / v 0).im, funext fun k => ?_⟩
    rw [Subsingleton.elim k 0]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, real_smul]
    rw [← mul_assoc, ← add_mul, re_add_im, div_mul_cancel₀ _ hv0]
  have hself : ∀ {γ : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) →L[ℝ] ℝ}, IsTamingForm γ →
      γ v w = b * γ v (I • v) := fun {γ} hγ => by
    have : γ v v = 0 := by linarith [hγ.skew v v]
    rw [hw, map_add, map_smul, map_smul, this, smul_zero, zero_add, smul_eq_mul]
  rw [hself hβ] at h
  rw [hself (isTamingForm_standardForm 1), (mul_eq_zero.1 h).resolve_right (hβ.pos v hv).ne',
    zero_mul]

/-- The complex structure is a tamed family for three circles of the torus. -/
theorem isTamedTriangleFamily_complexStructure {a b c : Fin 1 → Circle → AngleTorus}
    (ha : IsCurveFamily a) (hb : IsCurveFamily b) (hc : IsCurveFamily c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    IsTamedTriangleFamily (d := 1) (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      fun _ => complexStructure (SymmetricProductSpace AngleTorus 1) where
  contDiffOn x₀ := (((isAlmostComplexPath_iff_contDiffOn_coefficients.1
    (FarFloer.ContactIndependence.TorusTriple.isTamedPath ha hb has hbs).1).2 x₀).comp
      (f := fun p : (ℝ × ℝ) × (Fin 1 → ℂ) => ((0 : ℝ), p.2))
      (contDiff_const.prodMk contDiff_snd).contDiffOn fun p hp => ⟨by simp, hp.2⟩).congr
        fun _ _ => rfl
  sq _ _ q w := (FarFloer.ContactIndependence.TorusTriple.isTamedPath ha hb has hbs).1.1 0 (by simp)
    q w
  tamed q := by
    refine ⟨standardForm 1, isTamingForm_standardForm 1,
      fun _ _ w hw => (isTamingForm_standardForm 1).pos w hw, fun T hT hq u hu w hw => ?_⟩
    obtain ⟨β, hβ, -, h1, h2⟩ :=
      (FarFloer.ContactIndependence.TorusTriple.isTamedPath ha hb has hbs).2 q
    obtain ⟨γ, hγ, -, -, h3⟩ :=
      (FarFloer.ContactIndependence.TorusTriple.isTamedPath ha hc has hcs).2 q
    rcases hT with rfl | rfl | rfl
    exacts [standardForm_eq_zero hβ (h1 hq u hu w hw), standardForm_eq_zero hβ (h2 hq u hu w hw),
      standardForm_eq_zero hγ (h3 hq u hu w hw)]
  static := ⟨1, le_rfl, fun _ _ _ _ => ⟨rfl, rfl, rfl⟩⟩

/-- **A holomorphic triangle without a sign.** The triangle that covers three quarters of the unit
disc lies in a class of index one, so no system gives it a sign. -/
theorem exists_not_hasTriangleSign :
    ∃ (x : ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveB)))
      (y : ↥(torus (range ∘ curveB) ∩ torus (range ∘ roundCurve)))
      (v : ↥(torus (range ∘ curveA) ∩ torus (range ∘ roundCurve)))
      (ψ : TriangleClass (torus (range ∘ curveA)) (torus (range ∘ curveB))
        (torus (range ∘ roundCurve)) x.1 y.1 v.1)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace AngleTorus 1)),
      u ∈ triangleModuli 𝓘(ℝ, Fin 1 → ℂ) (fun _ => complexStructure _) ψ ∧
      IsTriangleIndex (range ∘ curveA) (range ∘ curveB) (range ∘ roundCurve) ψ 1 ∧
      ∀ (𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)))
        (oab : CoherentOrientation 𝒥ab (torus (range ∘ curveA)) (torus (range ∘ curveB)))
        (obc : CoherentOrientation 𝒥bc (torus (range ∘ curveB)) (torus (range ∘ roundCurve)))
        (oac : CoherentOrientation 𝒥ac (torus (range ∘ curveA)) (torus (range ∘ roundCurve)))
        (Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1))
        (𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace AngleTorus 1)))
        (G : Set ↥(torus (range ∘ curveA) ∩ torus (range ∘ curveB)))
        (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (ε : ℤ),
          ¬ o.HasTriangleSign (fun _ => complexStructure _) ψ u ε := by
  obtain ⟨u, hu, hW, hol⟩ := exists_reflexTriangle
  have hindex := isTriangleIndex_one hu hW
  have hsmooth : ∀ i : Fin 3, ∀ k : Fin 1, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ =>
      curve i (Circle.exp θ) := fun i _ => (isSmoothEmbedding_curve i).contMDiff.comp
    contMDiff_circleExp
  obtain ⟨hx, hy, hv⟩ := corners_mem (Quot.mk _ ⟨u, hW⟩ : TriangleClass (torus (range ∘ curveA))
    (torus (range ∘ curveB)) (torus (range ∘ roundCurve)) (torusPt 0) (torusPt (-I)) (torusPt 1))
  refine ⟨⟨_, hx⟩, ⟨_, hy⟩, ⟨_, hv⟩, _, u, ⟨hW, rfl, hol.1, hol.2⟩, hindex,
    fun 𝒥ab 𝒥bc 𝒥ac oab obc oac Jab Jbc Jac 𝒦 G o ε h => ?_⟩
  have h0 := TriangleIndex.isTriangleIndex_zero_of_hasTriangleSign (isCurveFamily_curves 1)
    (isCurveFamily_curves 0) isCurveFamily_roundCurve (crosses_curves (by decide))
    crosses_roundCurve.2 crosses_roundCurve.1 (hsmooth 1) (hsmooth 0) contMDiff_roundCurve
    (FarFloer.Signs.torus_inter_inter_eq_empty one_pos no_common_point) o
    (isTamedTriangleFamily_complexStructure (isCurveFamily_curves 1) (isCurveFamily_curves 0)
      isCurveFamily_roundCurve (hsmooth 1) (hsmooth 0) contMDiff_roundCurve) h
  exact zero_ne_one ((Polygon.existsUnique_isTriangleIndex (isCurveFamily_curves 1)
    (isCurveFamily_curves 0) isCurveFamily_roundCurve (crosses_curves (by decide))
    crosses_roundCurve.2 crosses_roundCurve.1 _).unique h0 hindex)

end FurtherNotions.StraightTriangles
