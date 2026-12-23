import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopTorsion
import Canon.Lemmas.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopValue
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Proofs.OfDegree.Handles
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.TwoHandles.Proofs.TopBands

/-!
# The law of two-handles

In a triple subordinate to a framed link of `n` components the top generator of the meridians and
framings has torsion, so each other pair of their circles is a circle and its translate and the
degree of this generator is `(d - n) / 2`.  A degree with the classes, diffeomorphism and duality
laws and the law of triangles therefore changes along a class of triangles by the degree of the
map of the link.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.two_mul_eq_of_twoHandleTriple`: the value at
  the top generator.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.hasTwoHandleLaw`: the law of two-handles. -/

open Set Function Manifold3 HeegaardFloer FloerAnalysis

open FloerAnalysis.Isotopy (IsDiagramFamily withCircles isDiagramFamily_lower isDiagramFamily_upper)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

variable {δ : PointedDegree}

/-- **The value at the top of a subordinate pair** with torsion. -/
theorem two_mul_eq_of_twoHandleTriple
    (hclasses : ∀ (E : PointedDiagram), E.k = 1 → ∀ (x y : E.Generator) (m : ℤ),
      IsTorsionAt E x → E.HasDegreeDifference x y m → δ E x - δ E y = m)
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hdual : ∀ (E : PointedDiagram), E.k = 1 → ∀ x : (Duality.dual E).Generator,
      IsTorsionAt E (Duality.dualGenerator E x) →
        δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x))
    {B : PointedDiagram} (hk : B.k = 1) {a : Fin B.d → Circle → B.Surface} (m : Fin B.k) {n : ℕ}
    (h : IsTwoHandleTriple a B.lower B.upper (B.w m) n) {θ : B.Generator}
    (htop : IsTopIntersectionPoint (range ∘ B.lower) (range ∘ B.upper) (B.w m) θ.1)
    (ht : IsTorsionAt B θ) : 2 * δ B θ = (B.d : ℚ) - (n : ℚ) := by
  obtain ⟨σ, L, rfl, hne, honce, hband⟩ := exists_bands_of_isTorsionAt hk m h.2 ht
  exact two_mul_eq_top hclasses hdiffeo hdual hk σ L hne honce hband htop ht

/-- **The law of two-handles** from the law of triangles. -/
theorem hasTwoHandleLaw
    (hclasses : ∀ (E : PointedDiagram), E.k = 1 → ∀ (x y : E.Generator) (m : ℤ),
      IsTorsionAt E x → E.HasDegreeDifference x y m → δ E x - δ E y = m)
    (hdiffeo : ∀ (E E' : PointedDiagram) (e : E.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E'.Surface),
      E.k = 1 → E.IsPointedDiffeomorphism E' e → ∀ (h : E'.d = E.d) (x : E.Generator)
        (y : E'.Generator) (q : Fin E.d → E.Surface), x.1 = SymmetricProductSpace.mk q →
        y.1 = SymmetricProductSpace.mk (fun i => e (q (Fin.cast h i))) → IsTorsionAt E x →
        δ E' y = δ E x)
    (hdual : ∀ (E : PointedDiagram), E.k = 1 → ∀ x : (Duality.dual E).Generator,
      IsTorsionAt E (Duality.dualGenerator E x) →
        δ (Duality.dual E) x = -δ E (Duality.dualGenerator E x))
    (htriangle : ∀ (D : PointedDiagram) {a b c : Fin D.d → Circle → D.Surface}
      (ha : IsDiagramFamily D a) (hb : IsDiagramFamily D b) (hc : IsDiagramFamily D c)
      (hab : CurveFamily.Crosses a b) (hbc : CurveFamily.Crosses b c)
      (hac : CurveFamily.Crosses a c) (m : Fin D.k) (x : (withCircles ha hb hab).Generator)
      (θ : (withCircles hb hc hbc).Generator) (y : (withCircles ha hc hac).Generator)
      (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x.1 θ.1 y.1)
      (F : ℤ) (q : ℚ) (σ : ℤ), D.k = 1 → IsPointedTriple a b c (D.w m) →
      IsTorsionAt (withCircles ha hb hab) x → IsTorsionAt (withCircles hb hc hbc) θ →
      IsTorsionAt (withCircles ha hc hac) y → HasShiftedIndex (D.w m) ψ F →
      HasTriangleChernSquare (D.w m) ψ q → IsTripleSignature a b c (D.w m) σ →
      δ (withCircles ha hc hac) y - δ (withCircles ha hb hab) x =
        δ (withCircles hb hc hbc) θ - (D.d : ℚ) / 2 - F + (q - 3 * σ) / 4) :
    HasTwoHandleLaw δ := by
  intro E c hc hx m n x y θ ψ r F hk htx hty hT htop hF hshift
  obtain ⟨-, q, σ, hq, hσ, rfl⟩ := hshift
  have hbc : CurveFamily.Crosses E.upper c := fun i l s t h =>
    SmallTranslate.crosses_of_isTransversePair hT.1.2.2.2.2.2.2.1 i l s t h
  let θ' : (withCircles (isDiagramFamily_upper E) hc hbc).Generator := ⟨θ, htop.1⟩
  have htθ : IsTorsionAt (withCircles (isDiagramFamily_upper E) hc hbc) θ' :=
    isTorsionAt_of_chernSquare (B := withCircles (isDiagramFamily_upper E) hc hbc) hk E.d_pos m
      (n := n) hT hq
  have htwo : 2 * δ (withCircles (isDiagramFamily_upper E) hc hbc) θ' = (E.d : ℚ) - (n : ℚ) :=
    two_mul_eq_of_twoHandleTriple hclasses hdiffeo hdual
      (B := withCircles (isDiagramFamily_upper E) hc hbc) hk m hT htop htθ
  have key := htriangle E (isDiagramFamily_lower E) (isDiagramFamily_upper E) hc E.transverse hbc hx
    m x θ' y ψ F q σ hk hT.1 htx htθ hty hF hq hσ
  refine key.trans ?_
  rw [triangleDegree, show δ (withCircles (isDiagramFamily_upper E) hc hbc) θ' =
    ((E.d : ℚ) - (n : ℚ)) / 2 by linarith]
  ring

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
