import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ClosedConstants
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.DerivedFunctors
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenIntersection
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Transport.Recollement
import Canon.Lemmas.StatementNotions.WebsterWilliamson.ExtensionMember
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.Extension
import Canon.StatementNotions.WebsterWilliamson.Adic.ClosedSubstack

/-!
# Extensions of constant `ℓ`-adic sheaves from open cells

The extensions of a complex of `ℓ`-adic systems from an open substack, and its restrictions to the
closed complement, are those of the complex of Weil systems. On the stack of a closed braid, a
constant `ℓ`-adic sheaf on a closed stratum has extensions from the open cells of further crossings.
They lie in the triangulated subcategory that all these constant sheaves generate.

## Main definitions

* `FurtherNotions.WebsterWilliamson.adicClosedPart F E U`: the restrictions to a closed complement.

## Main results

* `FurtherNotions.WebsterWilliamson.nonempty_adicExtension_iso`,
  `FurtherNotions.WebsterWilliamson.nonempty_adicClosedPart_iso`: the comparison with Weil systems.
* `FurtherNotions.WebsterWilliamson.prop_foldr_adicExtension`: the extensions from the open cells.
-/

open CategoryTheory DerivedCategory Functor Limits WebsterWilliamson QuotientStack
open _root_.StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B] [HasDerivedCategory A]
  [HasDerivedCategory B] (G : A ⥤ B) [G.Additive] [PreservesFiniteLimits G]
  [PreservesFiniteColimits G] [G.Full] [G.Faithful] {K : Plus A} {X : A} {d : ℤ}

/-- A complex is an object in one degree, if its image under a fully faithful exact functor is the
image of this object in the same degree. -/
theorem nonempty_single_iso_of_mapDerivedPlus
    (e : Nonempty (G.mapDerivedPlus.obj K ≅ ((Plus.singleFunctor B 0).obj (G.obj X))⟦d⟧)) :
    Nonempty (K ≅ ((Plus.singleFunctor A 0).obj X)⟦d⟧) := by
  have h₀ (j : ℤ) (hj : j ≠ -d) : IsZero ((Plus.homologyFunctor A j).obj K) :=
    (IsZero.iff_id_eq_zero _).2 (G.map_injective (((isZero_homology e hj).of_iso
      ((G.mapDerivedPlusHomologyIso j).symm.app K)).eq_of_src _ _))
  have h₁ : (Plus.ι.obj K).IsLE (-d) := (isLE_iff _ _).2 fun j hj ↦ h₀ j hj.ne'
  have h₂ : (Plus.ι.obj K).IsGE (-d) := (isGE_iff _ _).2 fun j hj ↦ h₀ j hj.ne
  obtain ⟨M, ⟨i⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE (Plus.ι.obj K) (-d)
  let i' : K ≅ ((Plus.singleFunctor A 0).obj M)⟦d⟧ :=
    Plus.ι.preimageIso (i ≪≫ (Plus.singleFunctorιIso A (-d)).symm.app M) ≪≫
      (singleShiftIso M d).symm
  obtain ⟨f⟩ := nonempty_homology_iso e rfl
  obtain ⟨f'⟩ := nonempty_homology_iso ⟨i'⟩ rfl
  exact ⟨i' ≪≫ (shiftFunctor _ d).mapIso ((Plus.singleFunctor A 0).mapIso (f'.symm ≪≫
    G.preimageIso (((G.mapDerivedPlusHomologyIso (-d)).symm.app K) ≪≫ f)))⟩

end

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} (F : Type) [Field F] [Algebra k F]
  [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) (U : OpenPart S)

/-- The restrictions of a complex of `ℓ`-adic systems to the closed complement of an open substack,
as complexes on the whole stack: `i_* i^!` for `true` and `i_* i^*` for `false`. -/
def adicClosedPart : Bool → Plus (Adic.ModuleSystem S F E) ⥤ Plus (Adic.ModuleSystem S F E)
  | true => Adic.closedSupport F E U ⋙ (Adic.closedImage F E U).mapDerivedPlus
  | false => Adic.closedRestriction F E U ⋙ (Adic.closedImage F E U).mapDerivedPlus

/-- The restrictions of a complex of `ℓ`-adic systems are those of the complex of Weil systems. -/
theorem nonempty_adicClosedPart_iso (b : Bool) :
    Nonempty (adicClosedPart F E U b ⋙ (adicι S F E).mapDerivedPlus ≅ (adicι S F E).mapDerivedPlus ⋙
      Weil.closedPart F (IntegerRing E) U b ⋙
        (Weil.closedImage F (IntegerRing E) U).mapDerivedPlus) := by
  let e : (Adic.closedImage F E U).mapDerivedPlus ⋙ (adicι S F E).mapDerivedPlus ≅
      (closedι F E U).mapDerivedPlus ⋙ (Weil.closedImage F (IntegerRing E) U).mapDerivedPlus :=
    (mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus (closedιIso F E U).symm ≪≫
      mapDerivedPlusComp _ _
  let I := (Weil.closedImage F (IntegerRing E) U).mapDerivedPlus
  cases b
  · obtain ⟨e'⟩ := nonempty_closedRestriction_iso F E U
    exact ⟨isoWhiskerLeft (Adic.closedRestriction F E U) e ≪≫ isoWhiskerRight
      (e' ≪≫ isoWhiskerLeft _ (rightDerivedExactIso _).symm) I⟩
  · obtain ⟨e'⟩ := nonempty_closedSupport_iso F E U
    exact ⟨isoWhiskerLeft (Adic.closedSupport F E U) e ≪≫ isoWhiskerRight e' I⟩

variable {F E U}

/-- The restriction of a constant `ℓ`-adic sheaf to a closed substack is again a constant sheaf, if
this holds for sheaves on the charts. -/
theorem nonempty_adicClosedPart_closedConstant_iso {b : Bool} {Z Z' : Set (SemiInvariant S)}
    {u u' : (IntegerRing E)ˣ} {d : ℤ}
    (e : Nonempty ((Charts.closedPart F (IntegerRing E) U b).obj ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u) Z)) ≅
      ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ (IntegerRing E)) (scalarAut _ u') Z'))⟦d⟧)) :
    Nonempty ((adicClosedPart F E U b).obj ((Plus.singleFunctor _ 0).obj (closedConstant F u Z)) ≅
      ((Plus.singleFunctor _ 0).obj (closedConstant F u' Z'))⟦d⟧) := by
  obtain ⟨e⟩ := e
  obtain ⟨e₁⟩ := nonempty_adicClosedPart_iso F E U b
  obtain ⟨e₂⟩ := nonempty_closedPart_toSystem_iso F (IntegerRing E) U b
  let T := toSystem S F (IntegerRing E)
  let W := Weil.closedPart F (IntegerRing E) U b ⋙
    (Weil.closedImage F (IntegerRing E) U).mapDerivedPlus
  exact nonempty_single_iso_of_mapDerivedPlus (adicι S F E) ⟨e₁.app _ ≪≫
    W.mapIso ((singlePlusIso (adicι S F E)).app _ ≪≫ ((singlePlusIso T).app _).symm) ≪≫
      e₂.symm.app _ ≪≫ T.mapDerivedPlus.mapIso e ≪≫ (T.mapDerivedPlus.commShiftIso d).app _ ≪≫
        (shiftFunctor _ d).mapIso ((singlePlusIso T).app _)⟩

variable (F E U) in
/-- The extensions from an open substack are triangulated functors. -/
theorem exists_isTriangulated_adicExtension (b : Bool) :
    ∃ _ : (adicExtension F E U b).CommShift ℤ, (adicExtension F E U b).IsTriangulated := by
  cases b
  · exact ⟨inferInstanceAs (((Adic.restriction F E U).mapDerivedPlus ⋙
      (Adic.restriction F E U).leftAdjoint.mapDerivedPlus).CommShift ℤ),
      inferInstanceAs ((Adic.restriction F E U).mapDerivedPlus ⋙
        (Adic.restriction F E U).leftAdjoint.mapDerivedPlus).IsTriangulated⟩
  · let R := (Adic.restriction F E U).rightAdjoint
    let _ := R.rightDerivedPlusCommShift
    have := R.isTriangulated_rightDerivedFunctorPlus
    exact ⟨inferInstanceAs (((Adic.restriction F E U).mapDerivedPlus ⋙
      R.rightDerivedFunctorPlus).CommShift ℤ), inferInstanceAs
        ((Adic.restriction F E U).mapDerivedPlus ⋙ R.rightDerivedFunctorPlus).IsTriangulated⟩

/-- A triangulated subcategory contains the extension of a complex of `ℓ`-adic systems from an open
substack, if it contains the complex and its restriction to the complement, after a triangulated
functor. -/
theorem prop_obj_adicExtension {D : Type*} [Category* D] [HasShift D ℤ] [Preadditive D]
    [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
    {P : ObjectProperty D} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (G : Plus (Adic.ModuleSystem S F E) ⥤ D) [G.CommShift ℤ] [G.IsTriangulated] {b : Bool}
    {K : Plus (Adic.ModuleSystem S F E)} (h : P (G.obj K))
    (h' : P (G.obj ((adicClosedPart F E U b).obj K))) :
    P (G.obj ((adicExtension F E U b).obj K)) := by
  cases b
  · obtain ⟨f, g, δ, hδ⟩ := exists_triangle_leftAdjoint (Adic.restriction F E U) K
    exact P.ext_of_isTriangulatedClosed₁ _ (G.map_distinguished _ hδ) h h'
  · obtain ⟨f, g, δ, hδ⟩ := exists_triangle_rightAdjoint (Adic.restriction F E U) K
    exact P.ext_of_isTriangulatedClosed₃ _ (G.map_distinguished _ hδ) h' h

variable (F E U) in
/-- The extensions of a complex of `ℓ`-adic systems are those of the complex of Weil systems. -/
theorem nonempty_adicExtension_iso (b : Bool) :
    Nonempty (adicExtension F E U b ⋙ (adicι S F E).mapDerivedPlus ≅ (adicι S F E).mapDerivedPlus ⋙
      (Weil.restriction F U (IntegerRing E)).mapDerivedPlus ⋙
        Weil.extension F (IntegerRing E) U b) := by
  let e : (Adic.restriction F E U).mapDerivedPlus ⋙ (adicι _ F E).mapDerivedPlus ≅
      (adicι S F E).mapDerivedPlus ⋙ (Weil.restriction F U (IntegerRing E)).mapDerivedPlus :=
    (mapDerivedPlusComp _ _).symm ≪≫ NatIso.mapDerivedPlus (restrictionIso F E U).symm ≪≫
      mapDerivedPlusComp _ _
  let W := Weil.extension F (IntegerRing E) U b
  cases b
  · obtain ⟨e'⟩ := nonempty_extensionByZero_iso F E U
    exact ⟨isoWhiskerLeft (Adic.restriction F E U).mapDerivedPlus e' ≪≫ isoWhiskerRight e W⟩
  · obtain ⟨e'⟩ := nonempty_directImage_iso F E U
    exact ⟨isoWhiskerLeft (Adic.restriction F E U).mapDerivedPlus e' ≪≫ isoWhiskerRight e W⟩

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- A triangulated subcategory that contains the constant `ℓ`-adic sheaves on the closed strata
contains their extensions from the open cells of further crossings. -/
theorem prop_foldr_adicExtension
    {P : ObjectProperty (Plus (Adic.ModuleSystem (braidStack w k) F E))} [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ (S : Finset (Fin w.length)) (u : (IntegerRing E)ˣ),
      P ((Plus.singleFunctor _ 0).obj (closedConstant F u (braidStack.letter w k '' S))))
    (s : Fin w.length → Bool) {L : List (Fin w.length)} (hL : L.Nodup) (u : (IntegerRing E)ˣ)
    {S : Finset (Fin w.length)} (hS : ∀ a ∈ L, a ∉ S) :
    P (L.foldr (fun a ↦ (adicExtension F E (braidStack.letter w k a).openPart (s a)).obj)
      ((Plus.singleFunctor _ 0).obj (closedConstant F u (braidStack.letter w k '' S)))) := by
  obtain ⟨_, _⟩ := hasFrobeniusForm_padicInt ℓ (IntegerRing E)
  have : IsAlgClosed F := IsAlgClosure.isAlgClosed k
  induction L using List.reverseRecOn generalizing u S with
  | nil => exact h S u
  | append_singleton L a ih =>
    obtain ⟨hL, -, ha⟩ := List.nodup_append.1 hL
    obtain ⟨G, _, _, hG⟩ := exists_functor_foldr (H := fun K ↦ K) (fun a ↦
      exists_isTriangulated_adicExtension F E (braidStack.letter w k a).openPart (s a)) L
        ⟨𝟭 _, inferInstance, inferInstance, fun _ ↦ rfl⟩
    have hS' (b) (hb : b ∈ L) : b ∉ insert a S := by
      simp only [Finset.mem_insert, not_or]
      exact ⟨ha b hb a (by simp), hS b (by simp [hb])⟩
    have h₀ (v : (IntegerRing E)ˣ) {T : Finset (Fin w.length)} (hT : ∀ b ∈ L, b ∉ T) :=
      hG _ ▸ ih hL v hT
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, ← hG]
    refine prop_obj_adicExtension G (h₀ u fun b hb ↦ hS b (by simp [hb])) ?_
    let M := adicQuotients ℓ (IntegerRing E)
    let U := (braidStack.letter w k a).openPart
    obtain ⟨v, d, e⟩ : ∃ (v : (IntegerRing E)ˣ) (d : ℤ), Nonempty ((Charts.closedPart F
        (IntegerRing E) U (s a)).obj ((Plus.singleFunctor _ 0).obj
          (locallyConstantSheaf F M (scalarAut _ u) (braidStack.letter w k '' S))) ≅
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F M (scalarAut _ v)
          (braidStack.letter w k '' (insert a S : Finset _))))⟦d⟧) := by
      cases s a
      · obtain ⟨e⟩ := nonempty_closedPart_false_iso (F := F) M (scalarAut _ u)
          (braidStack.letter w k '' S) (braidStack.letter w k a) 0
        rw [← Set.image_insert_eq, ← Finset.coe_insert] at e
        exact ⟨u, 0, ⟨(Charts.closedPart F _ U false).mapIso
          ((shiftFunctorZero _ ℤ).symm.app _) ≪≫ e⟩⟩
      · exact ⟨_, -2, nonempty_closedPart_locallyConstantSheaf_iso w F ℓ (k := k) (u := u)
          (v := Units.map (algebraMap ℤ_[ℓ] _).toMonoidHom (isUnit_natCard k ℓ).unit * u) (by simp)
            (hS a (by simp))⟩
    obtain ⟨e'⟩ := nonempty_adicClosedPart_closedConstant_iso e
    exact P.prop_of_iso (G.mapIso e' ≪≫ (G.commShiftIso d).app _).symm (P.le_shift d _ (h₀ _ hS'))

end FurtherNotions.WebsterWilliamson
