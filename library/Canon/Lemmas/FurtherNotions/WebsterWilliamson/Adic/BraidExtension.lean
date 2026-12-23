import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.CellExtensions
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ConstantRestriction
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.HalfTwist
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.CrossingOrder
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.TwistShift
import Canon.StatementNotions.WebsterWilliamson.Adic.DiagramSheaf

/-!
# The complex of a closed braid as a complex of `ℓ`-adic systems

Extend the constant `ℓ`-adic sheaf on the stack of a closed braid by the direct image from the cells
of the generators, and then by zero from the cells of the inverse generators. This gives the complex
that the extensions from the single cells give on the charts.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_openExtension_braidStack_iso`: the complex is constructible,
  and it is the complex on the charts.
* `FurtherNotions.WebsterWilliamson.exists_lattice_openExtension`: the same with half twists.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ]))

/-- The constant `ℓ`-adic sheaf is that on the closed substack without equations. -/
theorem nonempty_constantSheaf_iso :
    Nonempty (Adic.constantSheaf S F E ≅ closedConstant F 1 ∅) :=
  ⟨ObjectProperty.isoMk _ ((toSystemConstantIso _).symm ≪≫ eqToIso (congrArg (fun θ ↦
    (toSystem S F _).obj (locallyConstantSheaf F _ θ ∅)) (map_one (scalarAut _)).symm))⟩

variable {ι : Type*} {c : ι → OpenPart S} {s : ι → Bool} {L : List ι} {U U' : OpenPart S}

/-- The direct image of the constant sheaf from the intersection of some open substacks, extended by
zero from the intersection of the others, is an iterated extension of the constant sheaf. -/
theorem exists_openExtension_iso_foldr
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A ↔ ∀ a ∈ L, s a → x ∈ (c a).1 A)
    (hU' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U'.1 A ↔ ∀ a ∈ L, ¬ s a → x ∈ (c a).1 A) :
    ∃ L' : List ι, L.Perm L' ∧ Nonempty (Adic.openExtension F E U U' ≅ L'.foldr
      (fun a ↦ (adicExtension F E (c a) (s a)).obj)
      ((Plus.singleFunctor _ 0).obj (closedConstant F 1 ∅))) := by
  let G (a : ι) := adicExtension F E (c a) (s a)
  have key (b : Bool) {U : OpenPart S} {L' : List ι}
      (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
        x ∈ U.1 A ↔ ∀ a ∈ L', x ∈ (c a).1 A) (h' : ∀ a ∈ L', s a = b)
      (K : Plus (Adic.ModuleSystem S F E)) :
      Nonempty ((adicExtension F E U b).obj K ≅ L'.foldr (fun a ↦ (G a).obj) K) := by
    rw [List.foldr_ext (fun a ↦ (G a).obj) (fun a ↦ (adicExtension F E (c a) b).obj) K
      fun a ha K ↦ congrArg (fun b ↦ (adicExtension F E (c a) b).obj K) (h' a ha)]
    exact nonempty_adicExtension_iso_foldr c h b K
  let K : Plus (Adic.ModuleSystem S F E) := (Plus.singleFunctor _ 0).obj (closedConstant F 1 ∅)
  obtain ⟨f⟩ := key true (U := U) (L' := L.filter s) (fun A _ _ x ↦ by simp [hU]) (by simp) K
  obtain ⟨f'⟩ := key false (U := U') (L' := L.filter (! s ·)) (fun A _ _ x ↦ by simp [hU'])
    (by simp) ((L.filter s).foldr (fun a ↦ (G a).obj) K)
  obtain ⟨e⟩ := nonempty_restriction_constantSheaf_iso (S := S) (F := F) E U
  obtain ⟨e'⟩ := nonempty_constantSheaf_iso (S := S) F E
  refine ⟨L.filter (! s ·) ++ L.filter s,
    (List.perm_append_comm.trans (List.filter_append_perm s L)).symm, ?_⟩
  rw [List.foldr_append]
  exact ⟨(adicExtension F E U' false).mapIso ((Adic.directImage F E U).mapIso
    ((Plus.singleFunctor _ 0).mapIso e.symm ≪≫
      (singlePlusIso (Adic.restriction F E U)).symm.app _) ≪≫
        (adicExtension F E U true).mapIso ((Plus.singleFunctor _ 0).mapIso e') ≪≫ f) ≪≫ f'⟩

/-- The iterated extensions of a constant `ℓ`-adic sheaf are those of the constant sheaf on the
charts. -/
theorem nonempty_foldr_adicExtension_iso (c : ι → OpenPart S) (s : ι → Bool) (L : List ι)
    (u : (IntegerRing E)ˣ) (Z : Set (SemiInvariant S)) :
    Nonempty ((adicι S F E).mapDerivedPlus.obj (L.foldr
        (fun a ↦ (adicExtension F E (c a) (s a)).obj)
        ((Plus.singleFunctor _ 0).obj (closedConstant F u Z))) ≅
      (toSystem S F (IntegerRing E)).mapDerivedPlus.obj (L.foldr
        (fun a ↦ (Charts.extension F (IntegerRing E) (c a) (s a)).obj)
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E))
          (scalarAut (adicQuotients ℓ (IntegerRing E)) u) Z)))) := by
  let G (a : ι) := (Weil.restriction F (c a) (IntegerRing E)).mapDerivedPlus ⋙
    Weil.extension F (IntegerRing E) (c a) (s a)
  obtain ⟨e₁⟩ := nonempty_foldr_obj_iso (adicι S F E).mapDerivedPlus (G' := G)
    (fun a ↦ nonempty_adicExtension_iso F E (c a) (s a)) L
      ((Plus.singleFunctor _ 0).obj (closedConstant F u Z))
  let V : Charts.WeilSheaf S F (IntegerRing E) :=
    locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z
  obtain ⟨e₂⟩ := nonempty_foldr_obj_iso (toSystem S F (IntegerRing E)).mapDerivedPlus (G' := G)
    (fun a ↦ nonempty_extension_toSystem_iso F (IntegerRing E) (c a) (s a)) L
      ((Plus.singleFunctor _ 0).obj V)
  obtain ⟨e₃⟩ := nonempty_foldr_mapIso G L ((singlePlusIso (adicι S F E)).app
    (closedConstant F u Z) ≪≫ (singlePlusIso (toSystem S F _)).symm.app V)
  exact ⟨e₁ ≪≫ e₃ ≪≫ e₂.symm⟩

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]
  {U U' : OpenPart (braidStack w k)}

/-- The direct image of the constant sheaf from the open cells of the generators, extended by zero
from those of the inverse generators, is a constructible complex. -/
theorem exists_openExtension_braidStack_iso
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ ∀ a, (w.get a).2 → IsUnit (braidStack.entry a x))
    (hU' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U'.1 A ↔ ∀ a, ¬ (w.get a).2 → IsUnit (braidStack.entry a x)) :
    Adic.constructibleComplex _ F E (Adic.openExtension F E U U') ∧
      ∃ L : List (Fin w.length), (List.finRange w.length).Perm L ∧
        Nonempty ((adicι _ F E).mapDerivedPlus.obj (Adic.openExtension F E U U') ≅
          (toSystem _ F (IntegerRing E)).mapDerivedPlus.obj (L.foldr (fun a ↦ (Charts.extension F
            (IntegerRing E) (braidStack.letter w k a).openPart (w.get a).2).obj)
              ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
                (adicQuotients ℓ (IntegerRing E)) 1 ∅)))) := by
  let c (a : Fin w.length) := (braidStack.letter w k a).openPart
  have h {p : Fin w.length → Prop} : (∀ a, p a) ↔ ∀ a ∈ List.finRange w.length, p a := by simp
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_openExtension_iso_foldr F E (c := c) (s := fun a ↦ (w.get a).2)
    (fun A _ _ x ↦ (hU A x).trans h) (fun A _ _ x ↦ (hU' A x).trans h)
  have hK := prop_foldr_adicExtension (P := Adic.constructibleComplex (braidStack w k) F E)
    (fun S u ↦ constructibleComplex_constant u _) (fun a ↦ (w.get a).2)
    (hL.nodup_iff.1 (List.nodup_finRange _)) 1 (S := ∅) (by simp)
  rw [Finset.coe_empty, Set.image_empty] at hK
  obtain ⟨e'⟩ := nonempty_foldr_adicExtension_iso F E c (fun a ↦ (w.get a).2) L 1 ∅
  rw [map_one] at e'
  exact ⟨(Adic.constructibleComplex _ F E).prop_of_iso e.symm hK, L, hL,
    ⟨(adicι _ F E).mapDerivedPlus.mapIso e ≪≫ e'⟩⟩

/-- With the half twists, this complex has a lattice that is the complex of the closed braid on the
charts. -/
theorem exists_lattice_openExtension (r : SquareRoot E k)
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ ∀ a, (w.get a).2 → IsUnit (braidStack.entry a x))
    (hU' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U'.1 A ↔ ∀ a, ¬ (w.get a).2 → IsUnit (braidStack.entry a x))
    (h : Adic.constructibleComplex _ F E (Adic.openExtension F E U U')) :
    ∃ L : (Adic.constructibleComplex (braidStack w k) F E).FullSubcategory,
      Nonempty ((Adic.twistShift _ F r w.length).obj ((Adic.ofLattice _ F E).obj ⟨_, h⟩) ≅
        (Adic.ofLattice _ F E).obj L) ∧
      Nonempty ((adicι _ F E).mapDerivedPlus.obj L.obj ≅ (toSystem _ F _).mapDerivedPlus.obj
        ((twistedExtension _ F ℤ_[ℓ] (r.1 ^ (-w.length : ℤ))).mapDerivedPlus.obj
          (integralBraidSheaf w F ℓ))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  obtain ⟨-, L, hL, ⟨e⟩⟩ := exists_openExtension_braidStack_iso (F := F) (E := E) hU hU'
  let d : ℤ := w.length
  let u : (IntegerRing E)ˣ := r.1 ^ (-d)
  let T := (toSystem (braidStack w k) F (IntegerRing E)).mapDerivedPlus
  let I := (adicι (braidStack w k) F E).mapDerivedPlus
  let X := (Adic.latticeTwist _ F r d).obj ⟨_, h⟩
  obtain ⟨e₁⟩ := nonempty_unitTwist_toSystem_iso (braidStack w k) F u
  obtain ⟨e₂⟩ := nonempty_foldr_unitTwist_iso (F := F) u ℓ (braidStack.letter w k)
    (fun a ↦ (w.get a).2) L
  obtain ⟨e₃⟩ := nonempty_foldr_twistShift_iso_of_perm (F := F) r hL
  obtain ⟨e₄⟩ := nonempty_foldr_twistShift_iso (F := F) (w := w) r
  let e₀ : I.obj X.obj ≅ (Weil.unitTwist _ F u).mapDerivedPlus.obj (I.obj _) :=
    (Weil.latticeComplex _ F E).ι.mapIso ((Adic.latticeTwistIso _ F r d).app ⟨_, h⟩)
  refine ⟨X⟦d⟧, ⟨(shiftFunctor _ d).mapIso ((Adic.ofLatticeTwistIso _ F r d).app ⟨_, h⟩) ≪≫
    ((Adic.ofLattice _ F E).commShiftIso d).symm.app X⟩, ⟨?_⟩⟩
  exact I.mapIso (((Adic.constructibleComplex _ F E).ι.commShiftIso d).app X) ≪≫
    (I.commShiftIso d).app _ ≪≫ (shiftFunctor _ d).mapIso (e₀ ≪≫
      (Weil.unitTwist _ F u).mapDerivedPlus.mapIso e ≪≫ e₁.symm.app _ ≪≫ T.mapIso e₂) ≪≫
        (T.commShiftIso d).symm.app _ ≪≫ T.mapIso (e₃.symm ≪≫ e₄)

end FurtherNotions.WebsterWilliamson
