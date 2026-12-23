import Canon.Lemmas.FurtherTheory.ProductTensor.InitialPieces
import Canon.Lemmas.FurtherTheory.ProductTensor.Splitting
import Canon.Lemmas.FoundationalLemmas.SiftedComplete.JointPreservation
import Canon.Lemmas.InfinityCat.Transport.Equivalence

/-!
# Splittings of fibre products

A fibre product of two maps splits into its factors as soon as each of the maps has a section with
a transformation from its values to the identity.

## Main definitions and results

* `FurtherTheory.LowerSection`: such a section.
* `FurtherTheory.LowerSection.splitting`: the splitting.
* `FurtherTheory.Splitting.isAdditive_id_of_lift`: it is additive if the values are initial.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityCat.DiscreteDiagram FurtherTheory.DiscreteDiagram

noncomputable section

namespace FurtherTheory

/-- The function on a set with two elements that has the given values. -/
def pairRec {F : ULift.{u} Bool → Sort v} (a : F ⟨false⟩) (b : F ⟨true⟩) (j : ULift.{u} Bool) :
    F j :=
  ULift.rec (Bool.rec a b) j

/-- The two members of a pair, as a family. -/
def pieces (Y Y' : SSet.{u}) : ULift.{u} Bool → SSet.{u} :=
  pairRec Y Y'

namespace Splitting

variable {J : Type u} {X E E' : SSet.{u}} {Y : J → SSet.{u}} {s : Splitting X Y}

/-- A functor that keeps one piece and carries the others to initial objects is additive. -/
theorem isAdditive_of_piece [Quasicategory E] (hE : HasColimitsOfShape (sset J) E) {F : X ⟶ E}
    {i : J} (hi : s.cyl i ≫ F = fst _ _ ≫ F)
    (hj : ∀ j ≠ i, ∀ x, IsHomInitial E ((s.proj j ≫ s.incl j ≫ F).app _ x)) :
    s.IsAdditive F := by
  intro x
  refine isColimitCocone_mapFamily_of_isHomInitial
    (h := fun j => (lift (SSet.const x) (𝟙 Δ[1]) ≫ s.cyl j) ≫ F) hE ?_ (i := i) ?_ fun j hji => ?_
  · exact (congrArg (· ≫ F) (s.ι₁_cocone x)).trans (const_comp _ _)
  · rw [Category.assoc, hi, lift_fst_assoc, const_comp]
  · have h := hj j hji x
    rw [← Category.assoc, ← s.ι₀_cyl] at h
    exact (congrArg (fun y => IsHomInitial E ((s.cyl j ≫ F).app _
      (y, stdSimplex.obj₀Equiv.symm 0)))
        (SSet.const_app_vertex x (stdSimplex.obj₀Equiv.symm 0 : (Δ[1] : SSet.{u}) _⦋0⦌))).mpr h

/-- The identity of an infinity-category is additive if two functors that are jointly an
equivalence onto a product are. -/
theorem isAdditive_id_of_lift {F : X ⟶ E} {F' : X ⟶ E'} (h : IsEquivalence (lift F F'))
    [Quasicategory E] [Quasicategory E'] (hF : s.IsAdditive F) (hF' : s.IsAdditive F') :
    s.IsAdditive (𝟙 X) := by
  intro x
  rw [Category.comp_id]
  refine (h.isColimitCocone_comp_iff (s.ι₁_cocone x)).1 ?_
  rw [comp_lift]
  exact FoundationalLemmas.isColimitCocone_lift (hF x) (hF' x)

end Splitting

/-- A section of `r : M ⟶ A` with a transformation over `A` from its values to the identity. -/
structure LowerSection {A M : SSet.{u}} (r : M ⟶ A) where
  /-- The section. -/
  sec : A ⟶ M
  /-- The transformation. -/
  cyl : M ⊗ Δ[1] ⟶ M
  /-- It is a section. -/
  sec_comp : sec ≫ r = 𝟙 A
  /-- The transformation starts at the values of the section. -/
  ι₀_cyl : ι₀ ≫ cyl = r ≫ sec
  /-- The transformation ends at the identity. -/
  ι₁_cyl : ι₁ ≫ cyl = 𝟙 M
  /-- The transformation lies over `A`. -/
  cyl_comp : cyl ≫ r = fst _ _ ≫ r

namespace LowerSection

variable {X Y Y' S : SSet.{u}} {q : Y ⟶ S} {q' : Y' ⟶ S} {π : X ⟶ Y} {π' : X ⟶ Y'}

section Piece

variable (σ : LowerSection q') (sq : IsPullback π π' q q')

/-- The inclusion of a factor of a fibre product, at the values of a section of the other. -/
def incl : Y ⟶ X :=
  sq.lift (𝟙 Y) (q ≫ σ.sec)
    (by rw [Category.assoc, σ.sec_comp, Category.id_comp, Category.comp_id])

/-- The included factor. -/
theorem incl_comp : σ.incl sq ≫ π = 𝟙 Y :=
  sq.lift_fst _ _ _

/-- The other factor is a value of the section. -/
theorem incl_comp' : σ.incl sq ≫ π' = q ≫ σ.sec :=
  sq.lift_snd _ _ _

/-- The transformation from the projection to a factor, followed by the inclusion, to the
identity. -/
def fill : X ⊗ Δ[1] ⟶ X :=
  sq.lift (fst _ _ ≫ π) (π' ▷ Δ[1] ≫ σ.cyl)
    (by rw [Category.assoc, Category.assoc, σ.cyl_comp, whiskerRight_fst_assoc, sq.w])

/-- The transformation keeps the included factor. -/
theorem fill_comp : σ.fill sq ≫ π = fst _ _ ≫ π :=
  sq.lift_fst _ _ _

/-- The transformation in the other factor. -/
theorem fill_comp' : σ.fill sq ≫ π' = π' ▷ Δ[1] ≫ σ.cyl :=
  sq.lift_snd _ _ _

/-- The start of the transformation. -/
theorem ι₀_fill : ι₀ ≫ σ.fill sq = π ≫ σ.incl sq := by
  refine sq.hom_ext ?_ ?_
  · rw [Category.assoc, fill_comp, ι₀_fst_assoc, Category.assoc, incl_comp, Category.comp_id]
  · rw [Category.assoc, fill_comp', ι₀_comp_assoc, σ.ι₀_cyl, Category.assoc, incl_comp',
      ← Category.assoc, ← Category.assoc, sq.w]

/-- The end of the transformation. -/
theorem ι₁_fill : ι₁ ≫ σ.fill sq = 𝟙 X := by
  refine sq.hom_ext ?_ ?_
  · rw [Category.assoc, fill_comp, ι₁_fst_assoc, Category.id_comp]
  · rw [Category.assoc, fill_comp', ι₁_comp_assoc, σ.ι₁_cyl, Category.comp_id, Category.id_comp]

end Piece

/-- **Fibre products split.**  The splitting of a fibre product into its factors given by sections
of the two maps. -/
def splitting (σ : LowerSection q) (σ' : LowerSection q') (sq : IsPullback π π' q q') :
    Splitting X (pieces Y Y') where
  proj := pairRec π π'
  incl := pairRec (σ'.incl sq) (σ.incl sq.flip)
  cyl := pairRec (σ'.fill sq) (σ.fill sq.flip)
  ι₀_cyl := pairRec (σ'.ι₀_fill sq) (σ.ι₀_fill sq.flip)
  ι₁_cyl := pairRec (σ'.ι₁_fill sq) (σ.ι₁_fill sq.flip)

/-- An initial object is a section over the point. -/
theorem exists_of_isHomInitial [Quasicategory Y] {z : Y _⦋0⦌} (hz : IsHomInitial Y z) :
    ∃ σ : LowerSection (stdSimplex.isTerminalObj₀.from Y), ∀ k, IsHomInitial Y (σ.sec.app _ k) := by
  have hc : ∀ (K : SSet.{u}) k, IsHomInitial Y ((SSet.const z : K ⟶ Y).app _ k) := fun K k => by
    rw [SSet.const_app_vertex]
    exact hz
  obtain ⟨η, h₀, h₁⟩ := exists_transformation_of_isHomInitial (SSet.const z) (𝟙 Y) (hc Y)
  exact ⟨⟨SSet.const z, η, stdSimplex.isTerminalObj₀.hom_ext _ _, h₀.trans (comp_const _ _).symm,
    h₁, stdSimplex.isTerminalObj₀.hom_ext _ _⟩, hc _⟩

end LowerSection

end FurtherTheory
