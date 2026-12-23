/-
Left classes of spliced classes.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleStability

/-!
# Left classes

A left class of a class of a multi-diagram is a class of a second diagram with the same
multiplicities at given test points and at most its index.  Left classes of discs and of a
triangle splice to a left class of the spliced triangle, multiplicities and indices being additive.

## Main definitions

* `FloerTheory.BorderedUniqueness.IsLeftDisc`, `FloerTheory.BorderedUniqueness.IsLeftTriangle`.

## Main results

* `FloerTheory.BorderedUniqueness.isLeftTriangle_spliceFirst`, `isLeftTriangle_spliceSecond`,
  `isLeftTriangle_spliceThird`: the splices.
-/

open scoped Manifold ContDiff Topology
open Set Metric HeegaardFloer FarFloer.Based
open FloerAnalysis hiding MultiDiagram MultiAnalyticData

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {N N' : ℕ} {D : MultiDiagram N} {DL : MultiDiagram N'} {K : ℕ}

/-- A disc class of the second diagram with the multiplicities at the test points of one of the
first and at most its index. -/
def IsLeftDisc (pD : Fin K → D.Surface) (pL : Fin K → DL.Surface) {a b : Fin N} {a' b' : Fin N'}
    {g g' : D.Generator a b} (φ : D.DiscClass g g') {gL g'L : DL.Generator a' b'}
    (χ : DL.DiscClass gL g'L) : Prop :=
  (∀ o n, HasClassMultiplicity SymmetricProductSpace.mk (range ∘ D.curve a) (range ∘ D.curve b)
      (pD o) φ n →
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ DL.curve a') (range ∘ DL.curve b')
      (pL o) χ n) ∧
    ∀ μ ν, IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve b) φ μ →
      IsMaslovIndex (range ∘ DL.curve a') (range ∘ DL.curve b') χ ν → ν ≤ μ

/-- A triangle class of the second diagram with the multiplicities at the test points of one of the
first and at most its index. -/
def IsLeftTriangle (pD : Fin K → D.Surface) (pL : Fin K → DL.Surface) {i j l : Fin N}
    {i' j' l' : Fin N'} {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
    (c : D.TriClass x y v) {xL : DL.Generator i' j'} {yL : DL.Generator j' l'}
    {vL : DL.Generator i' l'} (χ : DL.TriClass xL yL vL) : Prop :=
  (∀ o n, IsTriangleMultiplicity (pD o) c n → IsTriangleMultiplicity (pL o) χ n) ∧
    ∀ μ ν, IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) c μ →
      IsTriangleIndex (range ∘ DL.curve i') (range ∘ DL.curve j') (range ∘ DL.curve l') χ ν →
        ν ≤ μ

variable {pD : Fin K → D.Surface} {pL : Fin K → DL.Surface} {i j l : Fin N} {i' j' l' : Fin N'}
  (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hij' : i' ≠ j') (hjl' : j' ≠ l') (hil' : i' ≠ l')
  (hpD : ∀ o, pD o ∉ ⋃ a, familySet D.curve a) (hpL : ∀ o, pL o ∉ ⋃ a, familySet DL.curve a)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l}
  {xL : DL.Generator i' j'} {yL : DL.Generator j' l'} {vL : DL.Generator i' l'}

include hij hjl hil hij' hjl' hil' hpD hpL

/-- **Splicing at the first vertex.** -/
theorem isLeftTriangle_spliceFirst {x₁ : D.Generator i j} {d : D.DiscClass x x₁}
    {c : D.TriClass x₁ y v} {x₁L : DL.Generator i' j'} {δ : DL.DiscClass xL x₁L}
    {χ : DL.TriClass x₁L yL vL} (hd : IsLeftDisc pD pL d δ) (hc : IsLeftTriangle pD pL c χ) :
    IsLeftTriangle pD pL (spliceFirst d c) (spliceFirst δ χ) := by
  have hD := fun o a => D.notMem_circle (hpD o) a
  have hL := fun o a => DL.notMem_circle (hpL o) a
  refine ⟨fun o n hn => ?_, fun μ ν hμ hν => ?_⟩
  · obtain ⟨kd, hkd⟩ := CLS.exists_hasClassMultiplicity (hD o i) (hD o j) d
    obtain ⟨a, ha, -⟩ := existsUnique_isTriangleMultiplicity (hD o i) (hD o j) (hD o l) c
    rw [(existsUnique_isTriangleMultiplicity (hD o i) (hD o j) (hD o l) _).unique hn
      (isTriangleMultiplicity_spliceFirst (hD o i) (hD o j) (hD o l) hkd ha)]
    exact isTriangleMultiplicity_spliceFirst (hL o i') (hL o j') (hL o l') (hd.1 o kd hkd)
      (hc.1 o a ha)
  have hi := D.isCurveFamily_curve
  have ht := D.transverse
  have hi' := DL.isCurveFamily_curve
  have ht' := DL.transverse
  obtain ⟨μd, hμd, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (hi i) (hi j)
    (ht i j hij) d
  obtain ⟨νd, hνd, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (hi' i') (hi' j')
    (ht' i' j' hij') δ
  obtain ⟨μc, hμc, -⟩ := Polygon.existsUnique_isTriangleIndex (hi i) (hi j) (hi l) (ht i j hij)
    (ht j l hjl) (ht i l hil) c
  obtain ⟨νc, hνc, -⟩ := Polygon.existsUnique_isTriangleIndex (hi' i') (hi' j') (hi' l')
    (ht' i' j' hij') (ht' j' l' hjl') (ht' i' l' hil') χ
  rw [(Polygon.existsUnique_isTriangleIndex (hi i) (hi j) (hi l) (ht i j hij) (ht j l hjl)
      (ht i l hil) _).unique hμ (Polygon.isTriangleIndex_spliceFirst (hi i) (hi j) (hi l)
      (ht i j hij) (ht j l hjl) (ht i l hil) hμd hμc),
    (Polygon.existsUnique_isTriangleIndex (hi' i') (hi' j') (hi' l') (ht' i' j' hij')
      (ht' j' l' hjl') (ht' i' l' hil') _).unique hν (Polygon.isTriangleIndex_spliceFirst (hi' i')
      (hi' j') (hi' l') (ht' i' j' hij') (ht' j' l' hjl') (ht' i' l' hil') hνd hνc)]
  exact add_le_add (hd.2 μd νd hμd hνd) (hc.2 μc νc hμc hνc)

/-- **Splicing at the second vertex.** -/
theorem isLeftTriangle_spliceSecond {y₁ : D.Generator j l} {d : D.DiscClass y y₁}
    {c : D.TriClass x y₁ v} {y₁L : DL.Generator j' l'} {δ : DL.DiscClass yL y₁L}
    {χ : DL.TriClass xL y₁L vL} (hd : IsLeftDisc pD pL d δ) (hc : IsLeftTriangle pD pL c χ) :
    IsLeftTriangle pD pL (spliceSecond d c) (spliceSecond δ χ) := by
  have hD := fun o a => D.notMem_circle (hpD o) a
  have hL := fun o a => DL.notMem_circle (hpL o) a
  refine ⟨fun o n hn => ?_, fun μ ν hμ hν => ?_⟩
  · obtain ⟨kd, hkd⟩ := CLS.exists_hasClassMultiplicity (hD o j) (hD o l) d
    obtain ⟨a, ha, -⟩ := existsUnique_isTriangleMultiplicity (hD o i) (hD o j) (hD o l) c
    rw [(existsUnique_isTriangleMultiplicity (hD o i) (hD o j) (hD o l) _).unique hn
      (isTriangleMultiplicity_spliceSecond (hD o i) (hD o j) (hD o l) hkd ha)]
    exact isTriangleMultiplicity_spliceSecond (hL o i') (hL o j') (hL o l') (hd.1 o kd hkd)
      (hc.1 o a ha)
  have hi := D.isCurveFamily_curve
  have ht := D.transverse
  have hi' := DL.isCurveFamily_curve
  have ht' := DL.transverse
  obtain ⟨μd, hμd, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (hi j) (hi l)
    (ht j l hjl) d
  obtain ⟨νd, hνd, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (hi' j') (hi' l')
    (ht' j' l' hjl') δ
  obtain ⟨μc, hμc, -⟩ := Polygon.existsUnique_isTriangleIndex (hi i) (hi j) (hi l) (ht i j hij)
    (ht j l hjl) (ht i l hil) c
  obtain ⟨νc, hνc, -⟩ := Polygon.existsUnique_isTriangleIndex (hi' i') (hi' j') (hi' l')
    (ht' i' j' hij') (ht' j' l' hjl') (ht' i' l' hil') χ
  rw [(Polygon.existsUnique_isTriangleIndex (hi i) (hi j) (hi l) (ht i j hij) (ht j l hjl)
      (ht i l hil) _).unique hμ (Polygon.isTriangleIndex_spliceSecond (hi i) (hi j) (hi l)
      (ht i j hij) (ht j l hjl) (ht i l hil) hμd hμc),
    (Polygon.existsUnique_isTriangleIndex (hi' i') (hi' j') (hi' l') (ht' i' j' hij')
      (ht' j' l' hjl') (ht' i' l' hil') _).unique hν (Polygon.isTriangleIndex_spliceSecond (hi' i')
      (hi' j') (hi' l') (ht' i' j' hij') (ht' j' l' hjl') (ht' i' l' hil') hνd hνc)]
  exact add_le_add (hd.2 μd νd hμd hνd) (hc.2 μc νc hμc hνc)

/-- **Splicing at the third vertex.** -/
theorem isLeftTriangle_spliceThird {v₁ : D.Generator i l} {d : D.DiscClass v₁ v}
    {c : D.TriClass x y v₁} {v₁L : DL.Generator i' l'} {δ : DL.DiscClass v₁L vL}
    {χ : DL.TriClass xL yL v₁L} (hd : IsLeftDisc pD pL d δ) (hc : IsLeftTriangle pD pL c χ) :
    IsLeftTriangle pD pL (spliceThird c d) (spliceThird χ δ) := by
  have hD := fun o a => D.notMem_circle (hpD o) a
  have hL := fun o a => DL.notMem_circle (hpL o) a
  refine ⟨fun o n hn => ?_, fun μ ν hμ hν => ?_⟩
  · obtain ⟨kd, hkd⟩ := CLS.exists_hasClassMultiplicity (hD o i) (hD o l) d
    obtain ⟨a, ha, -⟩ := existsUnique_isTriangleMultiplicity (hD o i) (hD o j) (hD o l) c
    rw [(existsUnique_isTriangleMultiplicity (hD o i) (hD o j) (hD o l) _).unique hn
      (isTriangleMultiplicity_spliceThird (hD o i) (hD o j) (hD o l) ha hkd)]
    exact isTriangleMultiplicity_spliceThird (hL o i') (hL o j') (hL o l') (hc.1 o a ha)
      (hd.1 o kd hkd)
  have hi := D.isCurveFamily_curve
  have ht := D.transverse
  have hi' := DL.isCurveFamily_curve
  have ht' := DL.transverse
  obtain ⟨μd, hμd, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (hi i) (hi l)
    (ht i l hil) d
  obtain ⟨νd, hνd, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex (hi' i') (hi' l')
    (ht' i' l' hil') δ
  obtain ⟨μc, hμc, -⟩ := Polygon.existsUnique_isTriangleIndex (hi i) (hi j) (hi l) (ht i j hij)
    (ht j l hjl) (ht i l hil) c
  obtain ⟨νc, hνc, -⟩ := Polygon.existsUnique_isTriangleIndex (hi' i') (hi' j') (hi' l')
    (ht' i' j' hij') (ht' j' l' hjl') (ht' i' l' hil') χ
  rw [(Polygon.existsUnique_isTriangleIndex (hi i) (hi j) (hi l) (ht i j hij) (ht j l hjl)
      (ht i l hil) _).unique hμ (Polygon.isTriangleIndex_spliceThird (hi i) (hi j) (hi l)
      (ht i j hij) (ht j l hjl) (ht i l hil) hμc hμd),
    (Polygon.existsUnique_isTriangleIndex (hi' i') (hi' j') (hi' l') (ht' i' j' hij')
      (ht' j' l' hjl') (ht' i' l' hil') _).unique hν (Polygon.isTriangleIndex_spliceThird (hi' i')
      (hi' j') (hi' l') (ht' i' j' hij') (ht' j' l' hjl') (ht' i' l' hil') hνc hνd)]
  exact add_le_add (hc.2 μc νc hμc hνc) (hd.2 μd νd hμd hνd)

end FloerTheory.BorderedUniqueness

end
