import Canon.Lemmas.InfinityCat.BarRealization.SubcategoryColimits
import Canon.Lemmas.InfinityCat.PrLTensor.ConjunctionAlgebra
import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.Parts
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Equivalences between parts of spaces

Restrictions of a map to parts given by classes of vertices, carried along a square of equivalences
and along a lift to a larger universe.

## Main results

* `InfinityCat.BarRealization.isEquivalenceBetween_iff_of_square`
* `InfinityCat.BarRealization.isEquivalenceBetween_ulift_iff`
-/

universe v u

open CategoryTheory SSet Simplicial

namespace InfinityCat.BarRealization

/-- In a square of maps whose horizontal maps are equivalences one vertical map restricts to an
equivalence between two parts exactly when the other one does. -/
theorem isEquivalenceBetween_iff_of_square {X Y X' Y' : SSet.{u}} [Quasicategory X]
    [Quasicategory Y] [Quasicategory X'] [Quasicategory Y'] {R : X ⟶ Y} {U : X' ⟶ Y'} {Φ : X ⟶ X'}
    {Ψ : Y ⟶ Y'} (w : Φ ≫ U = R ≫ Ψ) (hΦ : IsEquivalence Φ) (hΨ : IsEquivalence Ψ)
    {S : Set (X _⦋0⦌)} {T : Set (Y _⦋0⦌)} {S' : Set (X' _⦋0⦌)} {T' : Set (Y' _⦋0⦌)}
    (hS : ∀ x, x ∈ S ↔ Φ.app _ x ∈ S') (hT : ∀ y, y ∈ T ↔ Ψ.app _ y ∈ T')
    (hS' : ∀ {x y : X' _⦋0⦌}, Edge x y → x ∈ S' → y ∈ S')
    (hT' : ∀ {x y : Y' _⦋0⦌}, Edge x y → x ∈ T' → y ∈ T') :
    IsEquivalenceBetween U S' T' ↔ IsEquivalenceBetween R S T := by
  have hinv : ∀ {Z : SSet.{u}} [Quasicategory Z] {x y : Z _⦋0⦌} (e : Edge x y), IsInvertibleEdge e →
      Nonempty (Edge y x) := fun e he => he.nonempty_invStruct.map fun I => I.inv
  have hΦ' := SatakeTheory.isEquivalenceBetween_preimage hΦ hS fun e he hy =>
    (hinv e he).elim fun e' => hS' e' hy
  have hΨ' := SatakeTheory.isEquivalenceBetween_preimage hΨ hT fun e he hy =>
    (hinv e he).elim fun e' => hT' e' hy
  have hw : ∀ x : X _⦋0⦌, U.app _ (Φ.app _ x) = Ψ.app _ (R.app _ x) := fun x =>
    congrArg (fun φ : X ⟶ Y' => φ.app _ x) w
  refine ⟨fun h => SatakeTheory.isEquivalenceBetween_of_square w hΦ' hΨ' h fun x hx => (hT _).2 ?_,
    fun h => FurtherTheorems.FunctorFamilies.isEquivalenceBetween_of_square_left w hΦ' hΨ' h
      fun x hx => ?_⟩
  · rw [← hw]
    exact SatakeTheory.app_mem_of_isEquivalenceBetween h ((hS x).1 hx)
  · obtain ⟨G, η, ε, η₀, η₁, ε₀, ε₁, hη, hε, -⟩ := hΦ.exists_adjointInverse
    let e := MapEdge.component ε ε₀ ε₁ x
    obtain ⟨e'⟩ := hinv e (isInvertibleEdge_of_edge_eq (f := Edge.mk' _) rfl (hε x))
    have hx' : G.app _ x ∈ S := (hS _).2 (hS' e' hx)
    refine hT' (e.map U) ?_
    exact Set.mem_of_eq_of_mem (hw _) ((hT _).1 (SatakeTheory.app_mem_of_isEquivalenceBetween h hx'))

/-- The vertices of a part in a class, after a lift to a larger universe. -/
theorem exists_iso_ulift_inf {Z : SSet.{u}} {A D : Z.Subcomplex} {P : Set (Z _⦋0⦌)}
    (hD : D = A ⊓ fullSubcomplex Z P) :
    ∃ e : SSet.uliftFunctor.{v, u}.obj (D : SSet.{u}) ≅
        (fullSubcomplex (SSet.uliftFunctor.{v, u}.obj (A : SSet.{u})) {x | x.down.1 ∈ P} :
          SSet.{max u v}),
      e.hom ≫ (fullSubcomplex _ _).ι =
        SSet.uliftFunctor.{v, u}.map (Subcomplex.homOfLE (hD.le.trans inf_le_left)) := by
  subst hD
  let R := SSet.uliftFunctor.{v, u}.map
    (Subcomplex.homOfLE (inf_le_left : A ⊓ fullSubcomplex Z P ≤ A))
  have : Mono R := @NatTrans.mono_of_mono_app _ _ _ _ _ _ _ fun n => (mono_iff_injective _).2
    fun x y h => ULift.ext _ _ (Subtype.ext (congrArg (fun z => z.down.1) h))
  refine exists_iso_fullSubcomplex R (fun a => ?_)
    { app := fun d => ↾fun x => ⟨⟨x.1.down.1, x.1.down.2, x.2⟩⟩
      naturality := fun _ _ _ => rfl } rfl
  exact (vertex_mem_fullSubcomplex_iff _).1 a.down.2.2

/-- **Equivalences between parts of spaces after a lift to a larger universe.**  A map of spaces of
maps restricts to an equivalence between two parts, after a lift, exactly when it is a weak
equivalence between the spaces of the maps in these parts. -/
theorem isEquivalenceBetween_ulift_iff {Z W : SSet.{u}} {A D : Z.Subcomplex} {B D' : W.Subcomplex}
    {P : Set (Z _⦋0⦌)} {P' : Set (W _⦋0⦌)} (hD : D = A ⊓ fullSubcomplex Z P)
    (hD' : D' = B ⊓ fullSubcomplex W P') [KanComplex (A : SSet.{u})] [KanComplex (B : SSet.{u})]
    {F : (A : SSet.{u}) ⟶ (B : SSet.{u})} {F' : Z ⟶ W} (hF : F ≫ B.ι = A.ι ≫ F') :
    IsEquivalenceBetween (SSet.uliftFunctor.{v, u}.map F) {x | x.down.1 ∈ P} {y | y.down.1 ∈ P'} ↔
      ∃ R : (D : SSet.{u}) ⟶ (D' : SSet.{u}), R ≫ D'.ι = D.ι ≫ F' ∧
        HigherCat.IsWeakEquivalence R := by
  obtain ⟨e, he⟩ := exists_iso_ulift_inf.{v} hD
  obtain ⟨e', he'⟩ := exists_iso_ulift_inf.{v} hD'
  have := (Ulift.kanComplex_iff.{v} (A : SSet.{u})).2 inferInstance
  have := (Ulift.kanComplex_iff.{v} (B : SSet.{u})).2 inferInstance
  have := kanComplex_fullSubcomplex
    {x : (SSet.uliftFunctor.{v, u}.obj (A : SSet.{u})) _⦋0⦌ | x.down.1 ∈ P}
  have := kanComplex_fullSubcomplex
    {x : (SSet.uliftFunctor.{v, u}.obj (B : SSet.{u})) _⦋0⦌ | x.down.1 ∈ P'}
  have := HigherCat.kanComplex_of_isIso e.hom
  have := HigherCat.kanComplex_of_isIso e'.hom
  have key : ∀ R : (D : SSet.{u}) ⟶ (D' : SSet.{u}), R ≫ D'.ι = D.ι ≫ F' →
      (IsEquivalenceBetween (SSet.uliftFunctor.{v, u}.map F) {x | x.down.1 ∈ P}
        {y | y.down.1 ∈ P'} ↔ HigherCat.IsWeakEquivalence R) := fun R hR => by
    rw [isEquivalenceBetween_iff_of_iso (SSet.uliftFunctor.{v, u}.map R) e e',
      isEquivalence_iff_isWeakEquivalence, ← Ulift.isWeakEquivalence_iff_higherCat,
      Ulift.isWeakEquivalence_map_iff, Ulift.isWeakEquivalence_iff_higherCat]
    rw [he', reassoc_of% he, ← Functor.map_comp, ← Functor.map_comp]
    refine congrArg _ ((cancel_mono B.ι).1 ?_)
    rw [Category.assoc, Category.assoc, hF]
    exact hR
  constructor
  · intro h
    obtain ⟨G, hG, -⟩ := id h
    let R := Ulift.fullyFaithful.{v}.preimage (e.hom ≫ G ≫ e'.inv)
    have hR : R ≫ D'.ι = D.ι ≫ F' := by
      refine Ulift.fullyFaithful.{v}.map_injective ?_
      have h₁ : SSet.uliftFunctor.{v, u}.map D'.ι =
          e'.hom ≫ (fullSubcomplex _ _).ι ≫ SSet.uliftFunctor.{v, u}.map B.ι := by
        rw [reassoc_of% he', ← Functor.map_comp]
        rfl
      have h₂ : SSet.uliftFunctor.{v, u}.map (D.ι ≫ F') =
          e.hom ≫ (fullSubcomplex _ _).ι ≫ SSet.uliftFunctor.{v, u}.map (A.ι ≫ F') := by
        rw [reassoc_of% he, ← Functor.map_comp]
        rfl
      rw [Functor.map_comp, Ulift.fullyFaithful.{v}.map_preimage, h₁, h₂, ← hF, Functor.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% hG]
    exact ⟨R, hR, (key R hR).1 h⟩
  · rintro ⟨R, hR, h⟩
    exact (key R hR).2 h

end InfinityCat.BarRealization
