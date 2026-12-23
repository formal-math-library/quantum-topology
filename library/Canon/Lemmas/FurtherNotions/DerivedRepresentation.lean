/-
Values of the derived category of representations.
-/
import Canon.DerivedGeometry.Representation.CohomologyConditions
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.HomologyVanishes
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.ComplexBridge.Localisation
import Canon.Lemmas.SatakeTheory.RankOne.MicrolocalSheaf.Assembly.DerivedStalk
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic

/-!
# Values of the derived category of representations

The homotopy category of the infinity-category of representations is the derived category of the
abelian category of comodules. So the complexes without homology become zero objects, and the
classes of maps between representations in different degrees are the `Ext` groups.

* `FurtherNotions.DerivedRepresentation.exists_equivalence`
* `FurtherNotions.DerivedRepresentation.isZero_iff`
* `FurtherNotions.DerivedRepresentation.nonempty_hom_equiv_ext`
-/

universe w u

open CategoryTheory DerivedGeometry InfinityCat Limits Opposite SSet Simplicial

namespace FurtherNotions.DerivedRepresentation

open DerivedGeometry.ComoduleTuple

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {L : SSet.{u + 1}} {p : L ⟶ NFin.{u + 1}} {l : nerve (ComoduleTuple k H) ⟶ L}
  {y z : (underlying p : SSet.{u + 1}) _⦋0⦌} {M N : ComoduleComplex k H}

/-- The homotopy category of the derived category of representations is the derived category of the
abelian category of comodules; an object goes to the class of a complex that presents it. -/
theorem exists_equivalence [HasDerivedCategory.{w} (Comod.{u, u, u} k H)]
    (h : IsDerivedRepresentationCategory k H p l) :
    ∃ e : ((truncation 2).obj (underlying p : SSet.{u + 1})).HomotopyCategory ≌
        DerivedCategory (Comod.{u, u, u} k H),
      ∀ {y M}, IsPresentedBy p l y M →
        Nonempty (e.functor.obj (hoObj y) ≅ DerivedCategory.Q.obj M.toCochain) := by
  obtain ⟨l₀, h₀, -⟩ := id h
  obtain ⟨G, e, hG, ⟨i⟩⟩ := h.exists_equivalence_derivedCategory l₀ h₀
  refine ⟨e, fun {y M} ⟨_, z, hz, ⟨a⟩⟩ => ?_⟩
  have h1 : z = l₀.app _ (objectVertex M) :=
    Subtype.ext (hz.trans (congrArg
      (fun φ : (underlying (ComoduleTuple.proj k H) : SSet.{u + 1}) ⟶ L =>
        φ.app (op ⦋0⦌) (objectVertex M)) h₀).symm)
  have h2 : G.obj (point M) = hoObj z :=
    (congrArg (fun a => a.left) (hG (𝟙 (point M)))).trans (congrArg hoObj h1).symm
  exact ⟨e.functor.mapIso (a ≪≫ eqToIso h2.symm) ≪≫ i.app (point M)⟩

/-- **Complexes without homology are zero** in the derived category of representations, and no
others. -/
theorem isZero_iff (h : IsDerivedRepresentationCategory k H p l) (hM : IsPresentedBy p l y M) :
    IsZero (hoObj y) ↔ ∀ n : ℤ, M.toDGModule.HomologyVanishes n := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  obtain ⟨e, he⟩ := exists_equivalence h
  obtain ⟨i⟩ := he hM
  have h1 : IsZero (hoObj y) ↔ IsZero (DerivedCategory.Q.obj M.toCochain) :=
    ⟨fun hy => IsZero.of_full_of_faithful_of_isZero e.inverse _
      (hy.of_iso (e.inverse.mapIso i.symm ≪≫ (e.unitIso.app _).symm)),
      fun hq => IsZero.of_full_of_faithful_of_isZero e.functor _ (hq.of_iso i)⟩
  rw [h1, SatakeTheory.RankOne.DerivedCategory.isZero_Q_obj_iff_exactAt]
  simp only [M.homologyVanishes_iff, ← HomologicalComplex.exactAt_iff_isZero_homology]
  exact ⟨fun h n => h (-n), fun h n => neg_neg n ▸ h (-n)⟩

/-- **The maps between representations in different degrees are the `Ext` groups.** -/
theorem nonempty_hom_equiv_ext [HasExt.{w} (Comod.{u, u, u} k H)]
    (h : IsDerivedRepresentationCategory k H p l)
    (hM : IsPresentedBy p l y M) (hN : IsPresentedBy p l z N) {V W : Comod.{u, u, u} k H} {n : ℕ}
    (hV : Nonempty (M.toCochain ≅ (CochainComplex.singleFunctor _ 0).obj V))
    (hW : Nonempty (N.toCochain ≅ (CochainComplex.singleFunctor _ (-n)).obj W)) :
    Nonempty ((hoObj y ⟶ hoObj z) ≃ Abelian.Ext V W n) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  obtain ⟨e, he⟩ := exists_equivalence h
  obtain ⟨i⟩ := he hM
  obtain ⟨j⟩ := he hN
  obtain ⟨a⟩ := hV
  obtain ⟨b⟩ := hW
  let v : DerivedCategory.Q.obj M.toCochain ≅ (DerivedCategory.singleFunctor _ 0).obj V :=
    DerivedCategory.Q.mapIso a ≪≫ ((DerivedCategory.singleFunctorIsoCompQ _ 0).app V).symm
  let w : DerivedCategory.Q.obj N.toCochain ≅
      ((DerivedCategory.singleFunctor _ 0).obj W)⟦(n : ℤ)⟧ :=
    DerivedCategory.Q.mapIso b ≪≫ ((DerivedCategory.singleFunctorIsoCompQ _ (-n)).app W).symm ≪≫
      (((DerivedCategory.singleFunctors _).shiftIso n (-n) 0 (by simp)).app W).symm
  exact ⟨(e.fullyFaithfulFunctor.homEquiv.trans ((i ≪≫ v).homCongr (j ≪≫ w))).trans
    Abelian.Ext.homEquiv.symm⟩

end FurtherNotions.DerivedRepresentation
