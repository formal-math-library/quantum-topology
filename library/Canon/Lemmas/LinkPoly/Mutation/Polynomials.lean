/-
The HOMFLY-PT and Kauffman polynomials of a link as values computed by switching crossings.
-/
import Canon.Homfly.Polynomial
import Canon.Knot.KauffmanPolynomial
import Canon.Lemmas.Diagram.Presents
import Canon.Lemmas.Diagram.PresentsComponents
import Canon.Lemmas.Homfly.LinkInvariant
import Canon.Lemmas.Homfly.PolynomialValues
import Canon.Lemmas.LinkPoly.HomflyExistence
import Canon.Lemmas.LinkPoly.KauffmanChain
import Canon.Lemmas.LinkPoly.KauffmanUnique
import Canon.Lemmas.Reidemeister.Assembly

/-!
# The polynomials as values of diagram codes

On every diagram of a link the HOMFLY-PT and Kauffman polynomials are the values computed by
switching crossings towards stacked diagrams, the latter with the power of `a` of the writhe.

## Main statements

* `Homfly.polynomial_eq_homflyValue`: the HOMFLY-PT polynomial.
* `Knot.Link.kauffmanPolynomial_eq_value`: the Kauffman polynomial.
-/

open scoped Manifold
open LaurentPolynomial LinkPoly

namespace Homfly

/-- **The HOMFLY-PT polynomial is the value computed on any diagram.** -/
theorem polynomial_eq_homflyValue {δ : LaurentPolynomial (LaurentPolynomial ℤ)}
    (hδ : T 1 * δ = ((laurentV⁻¹ : (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) :
      LaurentPolynomial (LaurentPolynomial ℤ)) - ((laurentV⁻¹⁻¹ :
        (LaurentPolynomial (LaurentPolynomial ℤ))ˣ) : LaurentPolynomial (LaurentPolynomial ℤ)))
    {n : ℕ} (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
    {D : Diagram.PD} {o : D.Orientation} (h : D.IsDiagramOfSphere o L) :
    polynomial L = Descent.homflyValue laurentV⁻¹ (T 1) δ ⟨D, o⟩ := by
  obtain ⟨P, hP, hval⟩ := exists_isHomflyPolynomial_of_isHomflyPT (isUnit_T 1).isRegular.left
    (Descent.isHomflyPT_homflyValue laurentV⁻¹ (T 1) δ hδ)
  rw [← hval n L ⟨D, o⟩ h]
  exact congrFun (congrFun (polynomial_isHomflyPolynomial.ext hP) n) L

end Homfly

namespace Knot

namespace Link

/-- **The Kauffman polynomial is the value computed on any diagram of an isotopic link**, times
`a` to minus the writhe. -/
theorem kauffmanPolynomial_eq_value {δ : ℤ[T;T⁻¹][T;T⁻¹]}
    (hδ : T 1 * (δ + 1) = (kauffmanA : ℤ[T;T⁻¹][T;T⁻¹]) +
      ((kauffmanA⁻¹ : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]))
    {n : ℕ} (hn : n ≠ 0) {L M : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}
    (hLM : L.toSphere.IsotopicB M.toSphere) {D : Diagram.PD} {o : D.Orientation}
    (h : D.IsDiagramOf o M) :
    L.kauffmanPolynomial =
      ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
        KauffmanDescent.value (-1) kauffmanA (T 1) δ D := by
  have hD : D.IsDiagramOf o L := h.of_isotopic (isotopic_toSphere_iff.1 hLM).symm
  have hΛ := isKauffmanLambda_value kauffmanA (T 1) δ hδ
  suffices key : ∀ (E : Diagram.PD) (oE : E.Orientation) (Λ₀ : Diagram.PD → ℤ[T;T⁻¹][T;T⁻¹]),
      E.IsDiagramOf oE L → IsKauffmanLambda kauffmanA (T 1) Λ₀ →
      ((kauffmanA ^ (-E.writhe oE) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) * Λ₀ E =
        ((kauffmanA ^ (-D.writhe o) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
          KauffmanDescent.value (-1) kauffmanA (T 1) δ D by
    unfold kauffmanPolynomial
    rw [if_neg hn]
    exact key _ _ _ (Diagram.PD.exists_isDiagramOf_link L).choose_spec.choose_spec
      exists_isKauffmanLambda_kauffmanA.choose_spec
  intro E oE Λ₀ hE hΛ₀
  have hpos : 0 < E.numCrossings + E.loops := by
    by_contra hc
    have hk := hE.numComponents_eq
    rw [(Diagram.PD.numComponents_eq_zero_iff _).2 ⟨by omega, by omega⟩] at hk
    exact hn hk.symm
  rw [hΛ₀.eq_of_isPlanar (isUnit_T 1).isRegular.left hΛ E hE.isPlanar hpos]
  have key := eq_of_planarChain_of_regular (a := kauffmanA)
    (F := fun X =>
      ((kauffmanA ^ (-X.1.writhe X.2) : (ℤ[T;T⁻¹][T;T⁻¹])ˣ) : ℤ[T;T⁻¹][T;T⁻¹]) *
      KauffmanDescent.value (-1) kauffmanA (T 1) δ X.1) hΛ.planarForm.1 hΛ.planarForm.2.2.1
    hΛ.planarForm.2.2.2.1 (fun _ _ _ => rfl) (hE.planarChain hD)
  exact key

end Link

end Knot
