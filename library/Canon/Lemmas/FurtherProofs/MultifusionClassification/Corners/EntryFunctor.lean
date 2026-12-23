/-
The entries of monomial matrices over a linear Gray category with a central functor.
-/
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.EntryRelation

/-!
# Entries of monomial matrices as a functor

The relation between a linear Gray category and the corners of its monomial matrices respects
central functors, and is natural.

## Main definitions

* `entries S X`: the relation, with the central functors.
* `entriesFunctor S`: the relation as a functor.
-/

universe w u v₁ u₁

open CategoryTheory Bicategory HigherFusion

namespace FurtherProofs.MultifusionClassification

open GrayCategories Monomial

namespace PairPredicates

variable {k : Type w} [Field k] {ι : Type} {i j : ι} {X Y : LinearGrayCat.{w, u} k ι}
  (P : PairPredicates X Y) {x x' : X.hom i j} {y y' : Y.hom i j} {f f' : x ⟶ x'} {g g' h : y ⟶ y'}
  {θ : f ⟶ f'}

/-- Pairs do not depend on the name of the source of the second member. -/
theorem two_eqToIso_trans (e : g = g') {κ : g' ≅ h} (hκ : P.two θ κ.hom) :
    P.two θ (eqToIso e ≪≫ κ).hom := by
  subst e
  simpa using hκ

/-- Pairs do not depend on the name of the target of the second member. -/
theorem two_trans_eqToIso {κ : g ≅ g'} (e : g' = h) (hκ : P.two θ κ.hom) :
    P.two θ (κ ≪≫ eqToIso e).hom := by
  subst e
  simpa using hκ

end PairPredicates

variable {k : Type w} [Field k] {ι : Type} [Finite ι] [DecidableEq ι]
  (S : Submonoid (Function.End ι)) {E : Type u₁} [Category.{v₁} E] [Preadditive E] [Linear k E]
  [MonoidalCategory E] [BraidedCategory E] (X : CentralCat.{w, u} k ι E) {i j : ι}

omit [DecidableEq ι] in
/-- The half-braidings past a matrix consist of those past its entries. -/
theorem isEntryTwo_half (e : E) {m : (monomialMatrices S X.toGrayCat).hom 0 0}
    {x : X.toGrayCat.hom i j} (h : IsEntry (S := S) (D := X.toGrayCat) i m x) :
    IsEntryTwo (S := S) (D := X.toGrayCat) (m := m) (m' := m) i (monomialHalf S X e m).hom
      (X.central.halfBraiding e x).hom := by
  cases h with | mk a => exact .eqToIso_trans _ (.trans_eqToIso _ (.mk _))

/-- The linear Gray category and the corners of its monomial matrices, with their central functors
and the relation of entries. -/
def entries : Related.{w, u} k ι E where
  left := X
  right := (monomial S ⋙ Framed.corners).obj X
  rel := entryRelation S X
  one_fn _ e := IsEntryHom.mk (σ := 1) fun l => (X.central.fn l).obj e
  two_fn _ _ _ a := ⟨_, rfl, IsEntryTwo.mk (σ := 1) fun l => (X.central.fn l).map a⟩
  two_unit _ := ⟨_, rfl, IsEntryTwo.mk (σ := 1) fun l => (Cells.unitIso X.central l).hom⟩
  two_mul _ e e' := ⟨_, rfl, IsEntryTwo.mk (σ := 1) fun l => (Cells.mulIso X.central l e e').hom⟩
  two_half e _ _ a := (entryPairs S X).two_eqToIso_trans _ ((entryPairs S X).two_trans_eqToIso _
    ⟨_, rfl, isEntryTwo_half S X e a.mem⟩)

variable {X} in
/-- Morphisms respect entries. -/
def entriesHom {Y : CentralCat.{w, u} k ι E} (Ψ : X ⟶ Y) : entries S X ⟶ entries S Y where
  left := Ψ
  right := (monomial S ⋙ Framed.corners).map Ψ
  obj a := IsEntry.map Ψ.functor a.mem
  one f := IsEntryHom.map Ψ.functor f.mem
  two := by
    rintro i j a b f g θ _ ⟨Θ, rfl, h⟩
    exact ⟨_, rfl, h.map Ψ.functor⟩
  iso _ e := (entryPairs S Y).two_eqToIso_trans _ ⟨(monomialIso S Ψ e).hom, rfl,
    .eqToIso_trans _ (.mk (σ := 1) _)⟩

/-- Linear Gray categories with the corners of their monomial matrices, as a functor. -/
def entriesFunctor : CentralCat.{w, u} k ι E ⥤ Related.{w, u} k ι E where
  obj := entries S
  map := entriesHom S
  map_id X := Related.Hom.ext rfl ((monomial S ⋙ Framed.corners).map_id X)
  map_comp Ψ Ψ' := Related.Hom.ext rfl ((monomial S ⋙ Framed.corners).map_comp Ψ Ψ')

end FurtherProofs.MultifusionClassification
