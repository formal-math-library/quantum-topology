/-
From a HOMFLY-PT function on oriented diagrams to a HOMFLY polynomial of oriented links.
-/
import Canon.Homfly.Invariant
import Canon.Lemmas.Homfly.DiagramInvariant
import Canon.Lemmas.Knot.SkeinTriple.LinkSkein
import Canon.Lemmas.SkeinInduction.KinkBall

/-!
# From diagrams to links: the HOMFLY polynomial

A function on oriented diagrams that satisfies the HOMFLY-PT relations (`LinkPoly.IsHomflyPT`)
gives a function on the oriented links of the 3-sphere, its value on each diagram of the link
(`Homfly.exists_linkFunction_of_isHomflyPT`).  That function is a HOMFLY polynomial in the sense
of `Homfly.IsHomflyPolynomial`, whose skein relation is imposed on the skein triples in the balls
of the 3-sphere: such a triple has diagrams that form a skein triple of diagrams
(`Knot.IsSkeinTriple.isLinkSkeinTriple`).  A HOMFLY polynomial is determined by its parameters:
by skein induction along triples in balls every link is reduced to trivial links, which the curl
relation handles.

## Main results

* `Homfly.exists_isHomflyPolynomial_of_isHomflyPT`: a HOMFLY-PT function on diagrams gives a
  HOMFLY polynomial of links, whose value on a link is the value of the function on each of its
  diagrams.
* `Homfly.IsHomflyPolynomial.ext`: two HOMFLY polynomials with the same parameters are equal.
* `Homfly.IsHomflyPolynomial.linkSkein`: a HOMFLY polynomial satisfies the skein relation on the
  skein triples of links through diagrams.
-/

open scoped Manifold

namespace Homfly

variable {R : Type*} [CommRing R]

/-- A function on oriented links with at least one component whose value on each link is the
value, on every diagram of the link, of a function on oriented diagrams that satisfies the
HOMFLY-PT relations with `z` not a zero divisor, is a HOMFLY polynomial with the same
parameters. -/
theorem isHomflyPolynomial_of_isHomflyPT {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F)
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
      (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D) :
    IsHomflyPolynomial a z P :=
  ⟨fun _ _ _ hK => apply_eq_of_equivalent_of_forall_isDiagramOfSphere hP hK,
    apply_unknot_of_isHomflyPT hF hP,
    fun _ _ _ _ _ hT => linkSkein_of_isHomflyPT hF hP hT.isLinkSkeinTriple, hz⟩

/-- **A HOMFLY-PT function on diagrams gives a HOMFLY polynomial of links.**  If a function `F`
on oriented diagrams satisfies the HOMFLY-PT relations with the parameters `a` and `z`, and `z` is
not a zero divisor, then there is a HOMFLY polynomial of oriented links of the 3-sphere with the same parameters whose value on
a link is the value of `F` on each diagram of the link. -/
theorem exists_isHomflyPolynomial_of_isHomflyPT {a : Rˣ} {z : R} (hz : IsLeftRegular z)
    {F : (Σ D : Diagram.PD, D.Orientation) → R} (hF : LinkPoly.IsHomflyPT a z F) :
    ∃ P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R,
      IsHomflyPolynomial a z P ∧
        ∀ (n : ℕ) (K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ)
          (D : Σ D : Diagram.PD, D.Orientation), D.1.IsDiagramOfSphere D.2 K → P n K = F D := by
  obtain ⟨P, hP⟩ := exists_linkFunction_of_isHomflyPT hF
  exact ⟨P, isHomflyPolynomial_of_isHomflyPT hz hF hP, hP⟩

/-- **The curl relation.**  A HOMFLY polynomial `P` with parameters `a` and `z` satisfies
`z P(Oₙ₊₂) = (a - a⁻¹) P(Oₙ₊₁)` on the trivial links `Oₖ` with `k` components: the skein relation
of the kink triple in a ball, whose members are two trivial links with `n + 1` components and a
trivial link with `n + 2` components. -/
theorem IsHomflyPolynomial.unlink_succ {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (hP : IsHomflyPolynomial a z P) (n : ℕ) :
    z * P (n + 1) (Knot.unlink (n + 2)).toSphere =
      ((a : R) - ((a⁻¹ : Rˣ) : R)) * P n (Knot.unlink (n + 1)).toSphere := by
  obtain ⟨Kp, Km, K0, hT, hp, hm, h0⟩ := Knot.exists_isSkeinTriple_unlink_ball n
  have e := hP.2.2.1 n (n + 1) Kp.toSphere Km.toSphere K0.toSphere hT.toSphere
  rw [hP.1 n _ _ (Knot.Link.isotopic_toSphere_iff.2 hp).equivalent,
    hP.1 n _ _ (Knot.Link.isotopic_toSphere_iff.2 hm).equivalent,
    hP.1 (n + 1) _ _ (Knot.Link.isotopic_toSphere_iff.2 h0).equivalent] at e
  rw [← e]
  ring

/-- **Uniqueness of the HOMFLY polynomial.**  Two HOMFLY polynomials with the same parameters
`a` and `z` are equal, since `z` is not a zero divisor: by skein induction along skein triples in
balls every link is reduced to trivial links by crossing changes, and the skein relation
determines the value on one of the two links of a crossing change from the values on the other
one and on the smoothing. -/
theorem IsHomflyPolynomial.ext {a : Rˣ} {z : R}
    {P P' : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (h : IsHomflyPolynomial a z P) (h' : IsHomflyPolynomial a z P') : P = P' := by
  funext n K
  exact Knot.skein_unique_ball_toSphere a.isUnit a⁻¹.isUnit h.2.2.2
    (fun n K K' hK => h.1 n K K' hK.equivalent) (fun n K K' hK => h'.1 n K K' hK.equivalent)
    h.2.2.1 h'.2.2.1 (h.2.1.trans h'.2.1.symm) n K

/-- **The skein relation through diagrams.**  A HOMFLY polynomial with parameters `a` and `z`
satisfies `a P(L₊) - a⁻¹ P(L₋) = z P(L₀)` also on the triples of links which have diagrams that
form a skein triple of diagrams: it is the function given by the HOMFLY-PT function on
diagrams. -/
theorem IsHomflyPolynomial.linkSkein {a : Rˣ} {z : R}
    {P : (n : ℕ) → Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ → R}
    (h : IsHomflyPolynomial a z P) {n m : ℕ}
    {Kp Km : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ}
    {K0 : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (hT : Diagram.IsLinkSkeinTriple Kp Km K0) :
    (a : R) * P n Kp - ((a⁻¹ : Rˣ) : R) * P n Km = z * P m K0 := by
  have hδ : z * P 1 (Knot.unlink 2).toSphere = (a : R) - ((a⁻¹ : Rˣ) : R) := by
    rw [h.unlink_succ 0, Knot.unlink_one_eq_unknot, h.2.1, mul_one]
  obtain ⟨F, hF⟩ := LinkPoly.exists_isHomflyPT a z (P 1 (Knot.unlink 2).toSphere) hδ
  obtain ⟨P', hP', hval⟩ := exists_isHomflyPolynomial_of_isHomflyPT h.2.2.2 hF
  obtain rfl : P = P' := h.ext hP'
  exact linkSkein_of_isHomflyPT hF hval hT

end Homfly
