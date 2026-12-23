import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartLoopsConnected.CoordinateSheets
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ShiftPairs
import Canon.Lemmas.LanglandsStatement.RankOne.DegreeClass.NotCoboundary

/-!
# The degree class as a component of sections

With the coordinate zero the points of finite type of the de Rham space of a scheme are the points
of the de Rham line with sheets of that coordinate.  A cocycle on the points that is no coboundary
gives one on the points with sheets, so on a smooth projective curve the sections over them of
the coefficients of a shift by two have a component other than that of zero, for each non-zero
element of the module.

## Main results

* `RankOne.exists_sheetsCocycle`
* `RankOne.exists_π₀_sections_ne`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial InfinityCat.RelativeNerve
open DerivedGeometry.DeRhamLine.LinePoint (coordinateSheets sheetsElements)
open LanglandsStatement.FormalLine

noncomputable section

namespace RankOne

variable {k : Type u} [Field k]

/-- The zero coordinate is natural. -/
theorem zeroCoordinate_map (X : Over (Spec (CommRingCat.of k))) {R S : CommAlgCat.{u} k}
    (f : R ⟶ S) (_ : ((Scheme.schemePoints (CommRingCat.of k)).obj X).obj R) :
    (0 : S) = f.hom 0 :=
  (map_zero f.hom).symm

/-- The sheets of the zero coordinate: the reduced points. -/
abbrev curveSheets (X : Over (Spec (CommRingCat.of k))) :=
  coordinateSheets (c := fun R _ => (0 : R)) (zeroCoordinate_map X)

/-- The points with sheets are the points of the de Rham space. -/
abbrev sheetsToPoints (X : Over (Spec (CommRingCat.of k))) :
    SheetsOf (curveSheets X) ⥤ CurvePoints X :=
  AsSmall.down ⋙ sheetsElements (c := fun R _ => (0 : R)) (zeroCoordinate_map X)

variable [CharZero k] [IsAlgClosed k] (X : Over (Spec (CommRingCat.of k)))
  [IsSmoothProjectiveCurve X.hom]

/-- **A normalised cocycle on the points with sheets that is no coboundary.** -/
theorem exists_sheetsCocycle :
    ∃ c : ∀ ⦃x y z : SheetsOf (curveSheets X)⦄, (x ⟶ y) → (y ⟶ z) →
        (sheetsGroups (curveSheets X)).obj z,
      (∀ ⦃x y z w : SheetsOf (curveSheets X)⦄ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
        (sheetsGroups _).map h (c f g) - c f (g ≫ h) + c (f ≫ g) h - c g h = 0) ∧
      (∀ ⦃x y : SheetsOf (curveSheets X)⦄ (f : x ⟶ y), c f (𝟙 y) = 0 ∧ c (𝟙 x) f = 0) ∧
      ¬∃ t : ∀ ⦃x y : SheetsOf (curveSheets X)⦄, (x ⟶ y) → (sheetsGroups _).obj y,
        ∀ ⦃x y z : SheetsOf (curveSheets X)⦄ (f : x ⟶ y) (g : y ⟶ z),
          c f g = (sheetsGroups _).map g (t f) - t (f ≫ g) + t g := by
  obtain ⟨c, hc, hnot⟩ := exists_cocycle_not_coboundary (X := X)
  let L := sheetsToPoints X
  let d : ∀ ⦃x y z : SheetsOf (curveSheets X)⦄, (x ⟶ y) → (y ⟶ z) →
      (sheetsGroups (curveSheets X)).obj z := fun x y z f g => c (L.map f) (L.map g)
  have hd : ∀ ⦃x y z w : SheetsOf (curveSheets X)⦄ (f : x ⟶ y) (g : y ⟶ z) (h : z ⟶ w),
      (sheetsGroups _).map h (d f g) - d f (g ≫ h) + d (f ≫ g) h - d g h = 0 :=
    fun x y z w f g h => by
      have e := hc (L.map f) (L.map g) (L.map h)
      rw [← L.map_comp, ← L.map_comp] at e
      exact e
  obtain ⟨d', a, hd', hn, hda⟩ := exists_normalized (M := sheetsGroups (curveSheets X)) d hd
  refine ⟨d', hd', hn, ?_⟩
  rintro ⟨t, ht⟩
  have : (AsSmall.down : SheetsOf (curveSheets X) ⥤ _).IsEquivalence :=
    inferInstanceAs AsSmall.equiv.inverse.IsEquivalence
  have : L.IsEquivalence := Functor.isEquivalence_trans _ _
  let G := L.asEquivalence.inverse
  let η : G ⋙ L ⟶ 𝟭 (CurvePoints X) := L.asEquivalence.counitIso.hom
  let η' (y : CurvePoints X) : L.obj (G.obj y) ⟶ y := η.app y
  let w : ∀ {x y : CurvePoints X}, (x ⟶ y) → (pointAlgebras X).obj (L.obj (G.obj y)) :=
    fun {x y} f => (t (G.map f) + a (G.map f) : (sheetsGroups (curveSheets X)).obj (G.obj y))
  let s : ∀ {x y : CurvePoints X}, (x ⟶ y) → (pointAlgebras X).obj y := fun {x y} f =>
    ((pointAlgebras X).map (η' y)).hom (w f)
  let v : ∀ {x y : CurvePoints X}, (x ⟶ y) → (pointAlgebras X).obj y := fun {x y} f =>
    (show (pointAlgebras X).obj y from c (η' x) f) - c (L.map (G.map f)) (η' y)
  refine hnot ⟨fun {x y} f => s f + v f, fun {x y z} f g => ?_⟩
  have h₁ : c f g -
      ((pointAlgebras X).map (η' z)).hom (c (L.map (G.map f)) (L.map (G.map g))) =
      ((pointAlgebras X).map g).hom (v f) - v (f ≫ g) + v g :=
    cocycle_comp_natTrans (B := pointAlgebras X) hc η f g
  have h₂ : c (L.map (G.map f)) (L.map (G.map g)) =
      ((pointAlgebras X).map (L.map (G.map g))).hom (w f) - w (f ≫ g) + w g := by
    refine ((hda (G.map f) (G.map g)).trans (congrArg (· + _) (ht (G.map f) (G.map g)))).trans ?_
    rw [← G.map_comp]
    refine Eq.trans ?_ (congrArg (· - _ + _)
      (map_add ((sheetsGroups (curveSheets X)).map (G.map g)).hom _ _).symm)
    simp only [w]
    abel
  have h₃ : ((pointAlgebras X).map (η' z)).hom
      (((pointAlgebras X).map (L.map (G.map g))).hom (w f)) =
      ((pointAlgebras X).map g).hom (s f) := by
    have e : (pointAlgebras X).map (L.map (G.map g)) ≫ (pointAlgebras X).map (η' z) =
        (pointAlgebras X).map (η' y) ≫ (pointAlgebras X).map g := by
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg (pointAlgebras X).map (η.naturality g)
    exact congrArg (fun F => CommAlgCat.Hom.hom F (w f)) e
  rw [h₂, map_add, map_sub, h₃] at h₁
  rw [map_add]
  linear_combination h₁

/-- **Sections outside the component of zero**: the sections over the points of the de Rham space
of the coefficients of a shift by two of a non-zero element. -/
theorem exists_π₀_sections_ne (C N : Type u) [CommRing C] [Algebra k C] [AddCommGroup N]
    [Module k N] [Module C N] [Module Cᵐᵒᵖ N] [IsCentralScalar C N] [IsScalarTower k C N]
    {r : ℕ} (i₀ : Fin r) {ν : N} (hν : ν ≠ 0) :
    ∃ s : InfinityCat.Monadicity.Family (𝟙 (nerve (SheetsOf (curveSheets X))))
        (sheetsIncl (curveSheets X) ⋙ coefficientGroup
          (kernelTuples (DerivedGeometry.squareZeroShiftFst k C N 2) r) ⋙ underlyingSSet),
      SSet.π₀.mk (sectionVertex (zeroFamily (curveSheets X)
        (kernelTuples (DerivedGeometry.squareZeroShiftFst k C N 2) r))) ≠
        SSet.π₀.mk (sectionVertex s) := by
  obtain ⟨c, hc, hn, hnot⟩ := exists_sheetsCocycle X
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  exact ⟨_, π₀_cocycleFamily_ne C N i₀ ν c hc hn hν hnot⟩

end RankOne

end
