import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.BraidExtension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.PerversePieces
import Canon.Lemmas.StatementNotions.WebsterWilliamson.GradedMember
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.BraidSheaf

/-!
# The sheaf of a closed braid is perverse

The complex of `ℓ`-adic systems of a closed braid corresponds to its complex of Weil systems. It has
a filtration with shifted perverse pieces, so a shift makes it perverse.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_toWeilRational_openExtension_iso`
* `FurtherNotions.WebsterWilliamson.isPerverse_openExtension`
-/

open CategoryTheory DerivedCategory WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  (r : SquareRoot E k)

/-- The complex of a closed braid on the charts has the degrees of a shifted perverse complex. -/
theorem perverseDegrees_integralBraidSheaf :
    perverseDegrees ℓ (braidStack w k) F (IntegerRing E) (((twistedExtension (braidStack w k) F
      ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj (integralBraidSheaf w F ℓ))⟦
        (w.length * (n + 1) + n : ℤ)⟧) := by
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨K, hK, h⟩ := exists_isGradedComplex_wordComplex w F ℓ (k := k)
  replace h := h.shift w.length
  rw [← hK] at h
  let G := (twistedExtension (braidStack w k) F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus
  let P : ObjectProperty (Charts.WeilComplex (braidStack w k) F ℓ) :=
    ((perverseDegrees ℓ (braidStack w k) F (IntegerRing E)).shift
      (w.length * (n + 1) + n : ℤ)).inverseImage G
  refine h.prop (P := P) fun p ↦ ?_
  obtain ⟨m, S, u, -, e⟩ := (isPureSum_wordComplex (hasPurity w k F ℓ) p).exists_iso r.2
  exact perverseDegrees_shift_sum e

variable {U U' : OpenPart (braidStack w k)}
  (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
    x ∈ U.1 A ↔ ∀ a, (w.get a).2 → IsUnit (braidStack.entry a x))
  (hU' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
    x ∈ U'.1 A ↔ ∀ a, ¬ (w.get a).2 → IsUnit (braidStack.entry a x))
  (h : Adic.constructibleComplex _ F E (Adic.openExtension F E U U'))

include hU hU'

/-- The complex of `ℓ`-adic systems of a closed braid corresponds to that of Weil systems. -/
theorem nonempty_toWeilRational_openExtension_iso :
    Nonempty ((toWeilRational _ F E).obj ((Adic.twistShift _ F r w.length).obj
      ((Adic.ofLattice _ F E).obj ⟨_, h⟩)) ≅ Weil.braidSheaf w F r) := by
  obtain ⟨L, ⟨e⟩, ⟨e'⟩⟩ := exists_lattice_openExtension r hU hU' h
  obtain ⟨L', ⟨f⟩, ⟨f'⟩⟩ := exists_lattice_toSystem_iso (F := F) w r
  obtain ⟨i⟩ := nonempty_foldr_twistShift_iso (F := F) (w := w) r
  exact ⟨(toWeilRational _ F E).mapIso e ≪≫ (ofLatticeWeilIso _ F).app L ≪≫
    (Weil.ofLattice _ F E).mapIso (ObjectProperty.isoMk _ (e' ≪≫
      (toSystem _ F _).mapDerivedPlus.mapIso i.symm ≪≫ f')) ≪≫ f.symm⟩

/-- A shift makes the complex of `ℓ`-adic systems of a closed braid perverse. -/
theorem isPerverse_openExtension : Adic.IsPerverse (((Adic.twistShift _ F r w.length).obj
    ((Adic.ofLattice _ F E).obj ⟨_, h⟩))⟦(w.length * (n + 1) + n : ℤ)⟧) := by
  obtain ⟨L, ⟨e⟩, e'⟩ := exists_lattice_openExtension r hU hU' h
  have : (Adic.IsPerverse (S := braidStack w k) (F := F) (E := E)).IsClosedUnderIsomorphisms :=
    inferInstanceAs (ObjectProperty.retractClosure _).IsClosedUnderIsomorphisms
  exact Adic.IsPerverse.prop_of_iso ((shiftFunctor _ _).mapIso e.symm)
    (isPerverse_shift_ofLattice e' (perverseDegrees_integralBraidSheaf r))

end FurtherNotions.WebsterWilliamson
