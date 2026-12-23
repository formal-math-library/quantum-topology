import Canon.Lemmas.CategoryTheory.KrullSchmidt.Local
import Canon.FurtherNotions.GeometricCanonicalBasis.ShiftSums

/-!
# Direct summands up to shift and direct sums of shifts

Basic properties of the relation `OccursUpToShift` and of the property `shiftSums P` of objects of
an additive category with a shift by `ℤ`.

## Main results

* `occursUpToShift_shift_left_iff`, `occursUpToShift_shift_right_iff`: shifts do not matter.
* `OccursUpToShift.exists_iso`: what occurs in an object with a local endomorphism ring is a shift
  of it.
* `shiftSums_le`: `shiftSums P` is contained in every property that contains `P` and is stable under
  isomorphisms, finite direct sums and shifts.
-/

universe v u

open CategoryTheory CategoryTheory.Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasFiniteBiproducts C] [HasShift C ℤ]

section Occurs

variable {L L' M M' N : C}

/-- Whether `L` occurs in `M` depends only on the isomorphism classes. -/
theorem OccursUpToShift.of_iso (h : OccursUpToShift L M) (e : L ≅ L') (f : M ≅ M') :
    OccursUpToShift L' M' := by
  obtain ⟨n, K, ⟨g⟩⟩ := h
  exact ⟨n, K, ⟨f.symm ≪≫ g ≪≫ biprod.mapIso ((shiftFunctor C n).mapIso e) (Iso.refl K)⟩⟩

/-- Every object occurs in its direct sum with another object. -/
theorem occursUpToShift_biprod (L N : C) : OccursUpToShift L (L ⊞ N) :=
  ⟨0, N, ⟨biprod.mapIso ((shiftFunctorZero C ℤ).app L).symm (Iso.refl N)⟩⟩

/-- Every object occurs in itself. -/
theorem occursUpToShift_refl (L : C) : OccursUpToShift L L := by
  let Z : C := ⨁ fun r : Fin 0 => (r.elim0 : C)
  have hZ : IsZero Z := by
    rw [IsZero.iff_id_eq_zero]
    exact biproduct.hom_ext _ _ fun j => j.elim0
  exact (occursUpToShift_biprod L Z).of_iso (Iso.refl L) (isoBiprodZero hZ).symm

/-- An object occurs up to shift exactly when one of its shifts does. -/
theorem occursUpToShift_shift_left_iff (n : ℤ) :
    OccursUpToShift (L⟦n⟧) M ↔ OccursUpToShift L M := by
  constructor
  · rintro ⟨m, K, ⟨g⟩⟩
    exact ⟨n + m, K, ⟨g ≪≫ biprod.mapIso (shiftAdd L n m).symm (Iso.refl K)⟩⟩
  · rintro ⟨m, K, ⟨g⟩⟩
    exact ⟨-n + m, K,
      ⟨g ≪≫ biprod.mapIso ((shiftFunctorAdd' C n (-n + m) m (by ring)).app L) (Iso.refl K)⟩⟩

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- What occurs in `M` occurs in the shifts of `M`. -/
theorem OccursUpToShift.shift_right (h : OccursUpToShift L M) (n : ℤ) :
    OccursUpToShift L (M⟦n⟧) := by
  obtain ⟨m, K, ⟨g⟩⟩ := h
  have := preservesBinaryBiproducts_of_preservesBiproducts (shiftFunctor C n)
  exact ⟨m + n, K⟦n⟧, ⟨(shiftFunctor C n).mapIso g ≪≫ (shiftFunctor C n).mapBiprod _ _ ≪≫
    biprod.mapIso (shiftAdd L m n).symm (Iso.refl _)⟩⟩

/-- What occurs in a shift of `M` occurs in `M`. -/
theorem occursUpToShift_shift_right_iff (n : ℤ) :
    OccursUpToShift L (M⟦n⟧) ↔ OccursUpToShift L M :=
  ⟨fun h => (h.shift_right (-n)).of_iso (Iso.refl L) (shiftShiftNeg M n), fun h => h.shift_right n⟩

/-- What occurs in something that occurs in `N` occurs in `N`. -/
theorem OccursUpToShift.trans (h : OccursUpToShift L M) (h' : OccursUpToShift M N) :
    OccursUpToShift L N := by
  obtain ⟨n, K, ⟨g⟩⟩ := h'
  obtain ⟨m, K', ⟨g'⟩⟩ := h.shift_right n
  exact ⟨m, K' ⊞ K, ⟨g ≪≫ biprod.mapIso g' (Iso.refl K) ≪≫ biprod.associator _ _ _⟩⟩

/-- A nonzero object that occurs in an object with a local endomorphism ring is a shift of it. -/
theorem OccursUpToShift.exists_iso (h : OccursUpToShift L M) (hM : IsLocalRing (End M))
    (hL : ¬ IsZero L) : ∃ n : ℤ, Nonempty (L ≅ M⟦n⟧) := by
  obtain ⟨n, N, ⟨e⟩⟩ := h
  have := isIso_of_comp_eq_id_of_isLocalRing hM (fun h => hL
    (((shiftFunctor _ (-n)).map_isZero h).of_iso (shiftShiftNeg L n).symm)) (biprod.inl ≫ e.inv)
      (e.hom ≫ biprod.fst) (by simp)
  exact ⟨-n, ⟨(shiftShiftNeg L n).symm ≪≫
    (shiftFunctor _ (-n)).mapIso (asIso (biprod.inl ≫ e.inv))⟩⟩

end Occurs

section Sums

variable (P : ObjectProperty C)

/-- The finite direct sums of shifts of members of `P` lie in every property that contains `P` and
is stable under isomorphisms, finite products and shifts. -/
theorem shiftSums_le {Q : ObjectProperty C} [Q.IsClosedUnderIsomorphisms]
    [Q.IsClosedUnderFiniteProducts] [Q.IsStableUnderShift ℤ] (h : P ≤ Q) : shiftSums P ≤ Q := by
  rintro X ⟨m, L, n, hL, ⟨e⟩⟩
  exact Q.prop_of_iso e.symm (Q.prop_of_isLimit (biproduct.isLimit _) fun j =>
    Q.le_shift (n j.as) _ (h _ (hL j.as)))

/-- Additive functors that commute with shifts respect direct sums of shifts. -/
theorem shiftSums_map {P} {D : Type*} [Category* D] [Preadditive D] [HasFiniteBiproducts D]
    [HasShift D ℤ] (F : C ⥤ D) [F.Additive] [F.CommShift ℤ] {Q : ObjectProperty D}
    (h : ∀ X, P X → Q (F.obj X)) {X : C} (hX : shiftSums P X) : shiftSums Q (F.obj X) := by
  obtain ⟨m, L, n, hL, ⟨e⟩⟩ := hX
  exact ⟨m, fun r => F.obj (L r), n, fun r => h _ (hL r), ⟨F.mapIso e ≪≫ F.mapBiproduct _ ≪≫
    biproduct.mapIso fun r => (F.commShiftIso (n r)).app (L r)⟩⟩

end Sums

end ComparisonTheorems.GeometricCanonicalBasis
