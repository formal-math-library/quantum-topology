import Canon.Lemmas.LanglandsStatement.Satake.Fusion.DifferentPoints
import Canon.Lemmas.LanglandsStatement.Satake.Fusion.ExteriorProduct

/-!
# The D-module over a curve of an object of the Satake category of a torus

An object `A` of the Satake category of a torus spreads over a curve `X` to a D-module on the
Grassmannian `Gr_{T,X}`, which is determined by `A` up to isomorphism.

## Main results

* `LanglandsStatement.exists_isSpreadOverCurve`
* `LanglandsStatement.nonempty_iso_of_isSpreadOverCurve`
-/

noncomputable section

universe u

open CategoryTheory Simplicial AlgebraicGeometry SSet Limits DerivedGeometry InfinityCat
open AlgebraicGeometry.BeilinsonDrinfeld DerivedGeometry.ClassicalPrestack
open DerivedGeometry.Prestack (QCoh structureSheaf)
open DerivedGeometry.StableSheaves (isStableCategory_qcoh)
open LanglandsSatake LanglandsSatake.Torus

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {M : Type u} [AddCommGroup M]
  [Module.Free ℤ M] [Module.Finite ℤ M] {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left] {i : ULift.{u} Bool}

omit [CharZero k] in
/-- A section over the curve has the point `a` of the affine Grassmannian everywhere just when it is
the section through `a`. -/
theorem forall_hasLoopClassAt_iff {a : TorusGrassmannianPoints k M}
    {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X {j : ULift.{u} Bool // id j = i}))))} :
    (∀ z : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ power X {j : ULift.{u} Bool // id j = i},
      ∃ r, TrivialisedTorsor.toClass r = fibreClass s z ∧ HasLoopClassAt r (coord z ⟨i, rfl⟩) a) ↔
        s = sectionThrough fun _ => a := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : Subsingleton {j : ULift.{u} Bool // id j = i} :=
    inferInstanceAs (Subsingleton {j // j = i})
  constructor
  · refine fun hs => (existsUnique_loopClass_eq (X := X) fun _ => a).unique (fun z j _ => ?_)
      fun z j hz => loopClass_sectionThrough _ z j hz
    obtain ⟨r, hr, hra⟩ := hs z
    obtain rfl : j = ⟨i, rfl⟩ := Subsingleton.elim _ _
    have := nonempty_slice_offGraphs z
    exact (hasLoopClassAt_iff_loopClass _ hr _).1 hra
  · rintro rfl z
    have := nonempty_slice_offGraphs z
    obtain ⟨r, hr⟩ := TrivialisedTorsor.exists_toClass_eq (fibreClass (sectionThrough fun _ => a) z)
    exact ⟨r, hr, (hasLoopClassAt_iff_loopClass _ hr _).2
      (loopClass_sectionThrough _ z _ (Function.injective_of_subsingleton _))⟩

/-- **Every object of the Satake category of a torus spreads over the curve** to a D-module on
`Gr_{T,X}`. -/
theorem exists_isSpreadOverCurve (A : TorusSatakeCat k M) :
    ∃ F : (QCoh (curvePrestack M X i).deRham : SSet.{u + 1}) _⦋0⦌, IsSpreadOverCurve A F := by
  choose Q hQ using fun a : TorusGrassmannianPoints k M => exists_stableObj_eq
    (⨁ fun _ : Fin (Module.finrank k ((stalks k M).obj A a)) =>
      (stableObj (isStableCategory_qcoh (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj
        (power X {j : ULift.{u} Bool // id j = i}))).deRham) (structureSheaf _))⟦(-1 : ℤ)⟧)
  have : Subsingleton {j : ULift.{u} Bool // id j = i} :=
    inferInstanceAs (Subsingleton {j // j = i})
  obtain ⟨F, hF⟩ := exists_iso_powerSection (X := X) fun a => Q (a ⟨i, rfl⟩)
  refine ⟨F, fun a s hs => ?_⟩
  rw [forall_hasLoopClassAt_iff.1 hs]
  exact (hF fun _ => a).map fun e => e ≪≫ eqToIso (hQ a)

/-- **The D-module on `Gr_{T,X}` of an object** of the Satake category is determined up to
isomorphism. -/
theorem nonempty_iso_of_isSpreadOverCurve {A : TorusSatakeCat k M}
    {F F' : (QCoh (curvePrestack M X i).deRham : SSet.{u + 1}) _⦋0⦌} (hF : IsSpreadOverCurve A F)
    (hF' : IsSpreadOverCurve A F') : Nonempty (hoObj F ≅ hoObj F') := by
  have : Subsingleton {j : ULift.{u} Bool // id j = i} :=
    inferInstanceAs (Subsingleton {j // j = i})
  refine nonempty_iso_of_powerSection fun a => ?_
  have ha := forall_hasLoopClassAt_iff.2 (show sectionThrough (X := X) a =
    sectionThrough fun _ => a ⟨i, rfl⟩ from congrArg _ (funext fun j =>
      congrArg a (Subsingleton.elim _ _)))
  obtain ⟨e⟩ := hF _ _ ha
  obtain ⟨e'⟩ := hF' _ _ ha
  exact ⟨e ≪≫ e'.symm⟩

end LanglandsStatement

end
