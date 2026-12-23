import Canon.Bridge.Proofs.Diagram.OfLinkDiagram
import Canon.Lemmas.LinkPoly.HomflyPolynomialLaws
import Canon.Lemmas.LinkPoly.HomflyUnique
import Canon.Lemmas.LinkPoly.SkeinModels
import Canon.Lemmas.Links3.Proofs.Diagram.OrientedMoves
import Canon.Lemmas.Links3.Proofs.Diagram.SkeinTriple
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.Moves

/-!
# The skein value of a diagram code is the HOMFLY-PT polynomial

The value `Canon.LinkDiagram.skeinValue` of a code is found from the order in which the crossings
are passed; its parameters are a unit `v`, an element `z` and the values of the trivial links. On
planar codes it satisfies the relations of the HOMFLY-PT polynomial, so it is the official
polynomial `LinkPoly.homflyPT`, evaluated at `a = v⁻¹` and `z`.

## Main results

* `Published3.Links.SkeinValue.isHomflyPT_skeinValue`: the skein value satisfies the official
  relations, in every ring.
* `Published3.Links.SkeinValue.skeinValue_eq`: for a unit `z` it is the official polynomial
  evaluated at `a = v⁻¹` and `z`.
* `Published3.Links.SkeinValue.skeinValue_eq_homflyPT`: with the two variables as parameters it is
  the official polynomial itself.
-/

open Canon Diagram LinkPoly LaurentPolynomial

namespace Published3.Links.SkeinValue

variable {R : Type*} [CommRing R]

section Relations

variable {v : Rˣ} {z : R} {g : ℕ → R}
  (hg : ∀ c, 1 ≤ c → z * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

/-- The skein value of official codes satisfies the skein relation. -/
theorem homflySkein_skeinValue :
    HomflySkein v⁻¹ z fun X => (X.1.toLinkDiagram X.2).skeinValue hg := by
  intro X Y Z _ h
  obtain ⟨c, hc, hm, h₀⟩ := SkeinTriple.isSkeinTriple_toLinkDiagram h
  have hZ := Z.1.toLinkDiagram_isPlanar Z.2
  beta_reduce
  rw [LinkDiagram.skeinValue_eq_of_isIso hg hm (Y.1.toLinkDiagram_isPlanar Y.2),
    LinkDiagram.skeinValue_eq_of_isIso hg h₀ hZ, inv_inv]
  exact LinkDiagram.skeinValue_skein hg _ c (X.1.toLinkDiagram_isPlanar X.2)
    (h₀.toUnoriented.isPlanar_iff.1 hZ) hc

/-- **The skein value satisfies the relations of the HOMFLY-PT polynomial**, in every ring and for
all parameters for which the unknot has the value `1`. -/
theorem isHomflyPT_skeinValue (h₁ : g 1 = 1) :
    IsHomflyPT v⁻¹ z fun X => (X.1.toLinkDiagram X.2).skeinValue hg where
  invariant X _ _ _ h := (LinkDiagram.skeinValue_eq_of_reidemeisterEquiv hg
    (OrientedMoves.reidemeisterEquiv_of_step h)).2 (X.1.toLinkDiagram_isPlanar X.2)
  unknot X h₀ hl := by
    rw [LinkDiagram.skeinValue_of_numCrossings_eq_zero hg h₀, PD.toLinkDiagram_numFreeCircles, hl,
      h₁]
  skein := homflySkein_skeinValue hg

end Relations

section Values

/-- The official polynomial evaluated at two units satisfies the relations of the HOMFLY-PT
polynomial with these units as parameters. -/
theorem isHomflyPT_eval₂ (a z : Rˣ) :
    IsHomflyPT a (z : R) fun X => eval₂ (eval₂ (Int.castRingHom R) a) z (homflyPT X.1 X.2) := by
  have hu : C (T 1 : LaurentPolynomial ℤ) * C (T (-1)) = 1 := by rw [← map_mul, ← T_add]; simp
  have h := (isHomflyPT_homflyPT (a := ⟨C (T 1), C (T (-1)), hu, (mul_comm _ _).trans hu⟩) rfl).map
    (eval₂ (eval₂ (Int.castRingHom R) a) z)
  convert h
  · ext
    simp
  · simp

variable {v z : Rˣ} {g : ℕ → R}
  (hg : ∀ c, 1 ≤ c → (z : R) * g (c + 1) = ((↑v⁻¹ : R) - v) * g c)

/-- The skein value of an official code with a component is its polynomial evaluated at
`a = v⁻¹` and `z`, times the value of the unknot. -/
theorem skeinValue_toLinkDiagram (P : PD) (o : P.Orientation) (h : 0 < P.numCrossings + P.loops) :
    (P.toLinkDiagram o).skeinValue hg =
      g 1 * eval₂ (eval₂ (Int.castRingHom R) v⁻¹) z (homflyPT P o) := by
  have hR := isHomflyPT_eval₂ v⁻¹ z
  refine sub_eq_zero.1 (eq_zero_of_isPlanar_of_skein z.isUnit.isRegular.left (a := v⁻¹)
    (Q := fun X => (X.1.toLinkDiagram X.2).skeinValue hg -
      g 1 * eval₂ (eval₂ (Int.castRingHom R) v⁻¹) z (homflyPT X.1 X.2)) (fun X Y _ _ hm => ?_)
        (fun X h₀ hl => ?_) (fun X Y Z _ ht => ?_) P o P.isPlanar h)
  · have hq : (X.1.toLinkDiagram X.2).ReidemeisterEquiv (Y.1.toLinkDiagram Y.2) :=
      hm.elim (fun h => OrientedMoves.reidemeisterEquiv_of_step (.inl h)) fun ⟨_, h⟩ =>
        .rel _ _ (.inr (OrientedMoves.reidemeisterStep_of_isOrientedMove h))
    rw [(LinkDiagram.skeinValue_eq_of_reidemeisterEquiv hg hq).2 (X.1.toLinkDiagram_isPlanar X.2),
      hR.eq_of_step hm]
  · rw [hR.unknot X h₀ hl, LinkDiagram.skeinValue_of_numCrossings_eq_zero hg h₀, mul_one,
      PD.toLinkDiagram_numFreeCircles, hl, sub_self]
  · linear_combination
      homflySkein_skeinValue hg X Y Z Fact.out ht - g 1 * hR.skein X Y Z Fact.out ht

/-- **The skein value is the HOMFLY-PT polynomial**: on every planar code with a component the
skein value is the official polynomial of the same diagram, evaluated at `a = v⁻¹` and `z`, times
the value `g 1` of the unknot. The value of the empty code is the free parameter `g 0`. -/
theorem skeinValue_eq (D : LinkDiagram) (hD : D.IsPlanar)
    (h : 0 < D.numCrossings + D.numFreeCircles) : D.skeinValue hg =
      g 1 * eval₂ (eval₂ (Int.castRingHom R) v⁻¹) z
        (homflyPT (PD.ofUnoriented D.toUnorientedDiagram hD) (PD.ofLinkOrientation D hD)) :=
  (LinkDiagram.skeinValue_eq_of_isIso hg (D.isIso_toLinkDiagram_ofUnoriented hD)
    (PD.toLinkDiagram_isPlanar _ _)).symm.trans (skeinValue_toLinkDiagram hg _ _ h)

end Values

/-- **With the two variables as parameters** the skein value of a planar code with a component is
its official polynomial. -/
theorem skeinValue_eq_homflyPT {v : ℤ[T;T⁻¹][T;T⁻¹]ˣ} (hv : (↑v⁻¹ : ℤ[T;T⁻¹][T;T⁻¹]) = C (T 1))
    {g : ℕ → ℤ[T;T⁻¹][T;T⁻¹]} (h₁ : g 1 = 1) (hg : ∀ c, 1 ≤ c →
      T 1 * g (c + 1) = ((↑v⁻¹ : ℤ[T;T⁻¹][T;T⁻¹]) - (v : ℤ[T;T⁻¹][T;T⁻¹])) * g c)
    (D : LinkDiagram) (hD : D.IsPlanar) (h : 0 < D.numCrossings + D.numFreeCircles) :
    D.skeinValue hg =
      homflyPT (PD.ofUnoriented D.toUnorientedDiagram hD) (PD.ofLinkOrientation D hD) :=
  (LinkDiagram.skeinValue_eq_of_isIso hg (D.isIso_toLinkDiagram_ofUnoriented hD)
    (PD.toLinkDiagram_isPlanar _ _)).symm.trans ((isHomflyPT_skeinValue hg h₁).eq_of_isPlanar
      (isUnit_T 1).isRegular.left (isHomflyPT_homflyPT hv) _ _ (PD.isPlanar _) h)

end Published3.Links.SkeinValue
