/-
The HOMFLY polynomial of reversed links.
-/
import Canon.Lemmas.Homfly.PolynomialSkein
import Canon.Lemmas.Knot.SphereDiagramReverse
import Canon.Lemmas.Knot.StandardSymmetries
import Canon.Lemmas.SkeinInduction.Unique

/-!
# The HOMFLY polynomial of reversed links

Reversing all components of a link changes none of the signs of a diagram, so the HOMFLY
polynomial of the reversed link satisfies the same skein relation.

## Main result

* `Homfly.polynomial_reverse`: a link and its reverse have one polynomial.
-/

open scoped Manifold
open LaurentPolynomial Knot

namespace Homfly

open Diagram in
/-- Reversing the directions in a skein triple of diagrams gives a skein triple. -/
private theorem isSkeinTriple_reversed {P M Z : Σ D : PD, D.Orientation}
    (h : PD.IsSkeinTriple P M Z) :
    ∃ (oP : P.1.Orientation) (oM : M.1.Orientation) (oZ : Z.1.Orientation),
      (∀ d, oP.out d = !P.2.out d) ∧ (∀ d, oM.out d = !M.2.out d) ∧
        (∀ d, oZ.out d = !Z.2.out d) ∧ PD.IsSkeinTriple ⟨P.1, oP⟩ ⟨M.1, oM⟩ ⟨Z.1, oZ⟩ := by
  obtain ⟨D, o⟩ := P
  obtain ⟨c, hs, rfl, o', ho', rfl⟩ := h
  let rev : ∀ {E : PD}, E.Orientation → E.Orientation := fun {E} w =>
    ⟨fun d => !w.out d, fun d => congrArg (!·) (w.out_edge d), fun d => congrArg (!·) (w.out_opp d),
      fun i => !w.loopDir i⟩
  have key : ∀ p q : Bool, ((!p) == (!q)) = (p == q) := by decide
  have hb : D.orientedState (rev o) c = D.orientedState o c := by
    rw [PD.orientedState_apply, PD.orientedState_apply]
    exact congrArg (· == D.oddOver c) (key _ _)
  have hsign : D.sign (rev o) c = 1 :=
    (congrArg (fun p : Bool => if (p != D.oddOver c) = true then (1 : ℤ) else -1) (key _ _)).trans
      hs
  refine ⟨rev o, (rev o).crossingChange c, rev o', fun _ => rfl, fun _ => rfl, fun _ => rfl, c,
    hsign, rfl, ?_⟩
  show ∃ o'' : (D.resolve c (D.orientedState (rev o) c)).Orientation,
    (rev o).IsInduced c (D.orientedState (rev o) c) o'' ∧
      (⟨D.resolve c (D.orientedState o c), rev o'⟩ : Σ D : PD, D.Orientation) = ⟨_, o''⟩
  rw [hb]
  exact ⟨rev o', ⟨fun x => congrArg (!·) (ho'.1 x),
    fun i hi hi' => congrArg (!·) (ho'.2.1 i hi hi'), fun j hj => congrArg (!·) (ho'.2.2 j hj)⟩,
    rfl⟩

/-- Isotopic links have the same HOMFLY polynomial. -/
theorem polynomial_eq_of_isotopic {n : ℕ}
    {K K' : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    (h : K.IsotopicB K') : polynomial K = polynomial K' :=
  polynomial_eq_of_equivalent h.equivalent

/-- **Reversal.**  A link and the link with all components reversed have one HOMFLY polynomial. -/
theorem polynomial_reverse {n : ℕ}
    (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ) :
    polynomial K.reverse = polynomial K := by
  refine Knot.skein_induction_toSphere (Q := fun n K => polynomial K.reverse = polynomial K)
    (fun n K K' h => ?_) (fun n => ?_) (fun n m Kp Km K0 hT h0 => ?_) n K
  · show polynomial K.reverse = polynomial K ↔ polynomial K'.reverse = polynomial K'
    rw [polynomial_eq_of_isotopic h, polynomial_eq_of_isotopic h.reverse]
  · show polynomial (unlink (n + 1)).toSphere.reverse = polynomial (unlink (n + 1)).toSphere
    rw [← Knot.Link.toSphere_reverse]
    exact (polynomial_eq_of_isotopic (unlink_isotopic_reverse (n + 1)).toSphere).symm
  · obtain ⟨P, M, Z, ht, hP, hM, hZ⟩ := hT
    obtain ⟨oP, oM, oZ, eP, eM, eZ, ht'⟩ := isSkeinTriple_reversed ht
    have h1 := polynomial_skein_diagram (n := n) (m := m) ⟨P, M, Z, ht, hP, hM, hZ⟩
    have h2 := polynomial_skein_diagram (n := n) (m := m)
      ⟨⟨P.1, oP⟩, ⟨M.1, oM⟩, ⟨Z.1, oZ⟩, ht', hP.reverse eP, hM.reverse eM, hZ.reverse eZ⟩
    have h0' : polynomial K0.reverse = polynomial K0 := h0
    rw [h0', ← h1] at h2
    show polynomial Kp.reverse = polynomial Kp ↔ polynomial Km.reverse = polynomial Km
    constructor <;> intro hk <;> rw [hk] at h2
    · exact ((isUnit_T 1).map C).mul_left_cancel (sub_right_injective h2)
    · exact ((isUnit_T (-1)).map C).mul_left_cancel (sub_left_injective h2)

end Homfly
