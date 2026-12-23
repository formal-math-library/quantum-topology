import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.NearlySymmetric
import Canon.Lemmas.FloerAnalysis.Stab.ScaledPath
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRegularity
import Canon.Lemmas.Links2.HolomorphicPolygon.StripCoordinates

/-!
# Tamed families over the triangle and families of nearly symmetric structures

`FarFloer.Signs.IsTamedTriangleFamily` is a wide class of families of almost complex structures over
the triangle: at every point one form has to tame all the members, and near the vertices the members
must not depend on the time of the end. The official families `FloerAnalysis.IsTriangleFamily`
consist of nearly symmetric structures on a symmetric product for given data, and are given paths
near the vertices. The official ones are exactly the tamed ones with nearly symmetric members.

## Main results

* `Published2.Links.HolomorphicTriangle.exists_isTriangleFamily_iff`: the comparison.
-/

open scoped Manifold ContDiff Real
open Set HeegaardFloer HeegaardFloer.CurveFamily HeegaardFloer.PathCoefficients
open FloerAnalysis hiding triangleStrip
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint add_one_ne_zero
  halfPlanePoint_cornerPoint)

noncomputable section

namespace Published2.Links.HolomorphicTriangle

/-- Every point of the closed disc without `±i` is the point of its strip coordinates. -/
theorem stripPoint_stripInv {z : ℂ} (hz : ‖z‖ ≤ 1) (h : z ≠ -Complex.I) (h' : z ≠ Complex.I) :
    HeegaardFloer.stripPoint ((stripInv z).re, (stripInv z).im) = z := by
  rw [FloerAnalysis.Orientation.stripPoint_eq_stripMap, Complex.re_add_im,
    stripMap_stripInv_of_ne hz h h']

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {B : Set S} {V : Set (SymmetricProductSpace S d)}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)} {a b c : Fin d → Circle → S}

/-- **Tamed families with nearly symmetric members.** For three families of smooth circles and data
`(B, V, g)`, a family over the triangle is an official family of nearly symmetric structures, with
some paths at the vertices and some corner size, exactly when it is tamed for the three tori and all
its members are nearly symmetric for the data. -/
theorem exists_isTriangleFamily_iff (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (has : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => a k (Circle.exp θ))
    (hbs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => b k (Circle.exp θ))
    (hcs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => c k (Circle.exp θ)) :
    (∃ Jab Jbc Jac T,
        IsTriangleFamily (range ∘ a) (range ∘ b) (range ∘ c) B V g Jab Jbc Jac T K) ↔
      IsTamedTriangleFamily (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) K ∧
        ∀ z ∈ puncturedTriangle, IsNearlySymmetric (range ∘ a) (range ∘ b) B V g (K z) ∧
          IsNearlySymmetric (range ∘ b) (range ∘ c) B V g (K z) := by
  refine ⟨fun ⟨_, _, _, _, h⟩ =>
    ⟨isTamedTriangleFamily_of_isTriangleFamily ha hb hc has hbs hcs h, h.2.1⟩, fun ⟨h, hn⟩ => ?_⟩
  have hmem : ∀ z ∈ puncturedTriangle, ‖z‖ ≤ 1 ∧ z ≠ -Complex.I ∧ z ≠ -1 ∧ z ≠ Complex.I :=
    fun z hz => ⟨by simpa using hz.1, fun e => hz.2 (by simp [e]), fun e => hz.2 (by simp [e]),
      fun e => hz.2 (by simp [e])⟩
  obtain ⟨R, hR, hs⟩ := h.static
  refine ⟨fun s => K (HeegaardFloer.stripPoint (s, -R)),
    fun s => K (HeegaardFloer.stripPoint (cornerPoint (s, -R))),
    fun s => K (HeegaardFloer.stripPoint (s, R)), R,
    Scaling.contMDiffOn_of_coefficients_param fun x₀ => ?_, hn, fun z hz hT => ?_,
    fun z hz hT => ?_, fun z hz hT => ?_⟩
  · refine ((h.contDiffOn x₀).comp
      (f := fun q : ℂ × (Fin d → ℂ) => (((stripInv q.1).re, (stripInv q.1).im), q.2))
      ((contDiffOn_stripInv.comp contDiff_fst.contDiffOn fun q hq =>
        ⟨(hmem _ hq.1).1, (hmem _ hq.1).2.1, (hmem _ hq.1).2.2.2⟩).prodMk
          contDiff_snd.contDiffOn) fun q hq => ⟨?_, hq.2⟩).congr fun q hq => ?_
    · obtain ⟨h1, h2, h3, h4⟩ := hmem _ hq.1
      refine ⟨⟨re_stripInv_mem h1 h2 h4, mem_univ _⟩, fun e => h3 ?_⟩
      have e' : ((stripInv q.1).re, (stripInv q.1).im) = (0 : ℝ × ℝ) := e
      rw [← stripPoint_stripInv h1 h2 h4, e', FloerAnalysis.Orientation.stripPoint_eq_stripMap]
      simpa using stripMap_zero_eq
    · obtain ⟨h1, h2, -, h4⟩ := hmem _ hq.1
      simp only [Function.comp_apply, stripPoint_stripInv h1 h2 h4]
  · obtain ⟨h1, h2, -, h4⟩ := hmem z hz
    have hr := re_stripInv_mem h1 h2 h4
    rw [← stripMap_stripInv_of_ne h1 h2 h4, stripMap_mem_incomingEnd_iff hr] at hT
    have e := (hs _ hr _ hT.le).1
    rw [stripPoint_stripInv h1 h2 h4] at e
    rw [e, show stripCoordinate z = (stripInv z).re from (re_stripInv z).symm]
  · obtain ⟨h1, -, h3, -⟩ := hmem z hz
    have g1 : ‖Complex.I * z‖ ≤ 1 := by simpa using h1
    have g2 : Complex.I * z ≠ -Complex.I := fun e => h3 (mul_left_cancel₀ Complex.I_ne_zero (by
      rw [e, mul_neg_one]))
    have g4 : Complex.I * z ≠ Complex.I := fun e => by
      rw [e] at hT
      have hT' : Real.exp (π * R) * ‖1 - Complex.I * Complex.I‖ < ‖1 + Complex.I * Complex.I‖ := hT
      rw [Complex.I_mul_I, add_neg_cancel, norm_zero] at hT'
      exact absurd hT' (not_lt.2 (by positivity))
    have hr := re_stripInv_mem g1 g2 g4
    rw [← stripMap_stripInv_of_ne g1 g2 g4, stripMap_mem_incomingEnd_iff hr] at hT
    have h0 : (((stripInv (Complex.I * z)).re, (stripInv (Complex.I * z)).im) : ℝ × ℝ).2 < 0 :=
      hT.trans (by linarith)
    have e := (hs _ hr _ hT.le).2.2
    rw [stripPoint_eq_of_halfPlanePoint (add_one_ne_zero h0) (halfPlanePoint_cornerPoint h0),
      stripPoint_stripInv g1 g2 g4, ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul] at e
    rw [e, show stripCoordinate (Complex.I * z) = (stripInv (Complex.I * z)).re from
      (re_stripInv _).symm]
  · obtain ⟨h1, h2, -, h4⟩ := hmem z hz
    have hr := re_stripInv_mem h1 h2 h4
    rw [← stripMap_stripInv_of_ne h1 h2 h4, stripMap_mem_outgoingEnd_iff hr] at hT
    have e := (hs _ hr (-(stripInv z).im) (by linarith)).2.1
    rw [neg_neg, stripPoint_stripInv h1 h2 h4] at e
    rw [e, show stripCoordinate z = (stripInv z).re from (re_stripInv z).symm]

end Published2.Links.HolomorphicTriangle
