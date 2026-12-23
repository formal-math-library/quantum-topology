/-
The nerve of the Picard 2-group over the nerve of the braided autoequivalences.
-/
import Canon.Lemmas.SharedLemmasB.NerveTruncation
import Canon.Lemmas.FurtherTheory.FluxSectors.Surjective
import Canon.Lemmas.FurtherTheory.FourthInvariant.SectorProduct
import Canon.Lemmas.TensorCat.Picard.Nerve.Rename
import Canon.Lemmas.TensorCat.Picard.Nerve.Scale
import Canon.TensorCat.Picard

/-!
# The projection `BPic(C) → BAut^br(C)`

For a non-degenerate braided fusion category `C` the categorical group `Aut^br(C)` is the
2-truncation of the Picard 2-group.  To have the projection on simplices, the invertible module
categories are named by the braided autoequivalences that they correspond to.

* `FurtherTheory.FourthInvariant.sectorClass hC`: the Picard 2-group with these names.
* `FurtherTheory.FourthInvariant.projection`: the projection on the simplices of the nerves.
-/

noncomputable section

namespace FurtherTheory.FourthInvariant

open TensorCat CategoryTheory MonoidalCategory

universe w

variable {k : Type w} [Field k] [IsAlgClosed k] [CharZero k] {C : FinTensorCat.{w, w, w + 1} k}
  [BraidedCategory C.carrier] [IsFusion k C.carrier] (hC : HasTrivialMugerCenter C.carrier)

variable (C) in
/-- The braided autoequivalences `F` with an invertible module category that alpha-induction sends
to `F`, and with the isomorphisms `b ⊙ m ≅ F(b) ⊙ m`. -/
abbrev Sector :=
  Σ (F : BraidedAutGroupoid k C.carrier) (M : SemisimpleModuleCat k C), InducedAut M F

/-- All of them, as one family of flux sectors. -/
def sectors : SectorFamily (Discrete.functor fun x : Sector C => x.1) :=
  ⟨⟨inferInstance, hC⟩, fun x => x.2.1, fun x => x.2.2⟩

include hC in
/-- Alpha-induction sends every invertible module category to a braided autoequivalence. -/
theorem exists_sector {M : SemisimpleModuleCat k C}
    (hM : @SemisimpleModuleCat.IsInvertible k _ C (reverseBraiding C.carrier) _ M) :
    ∃ x : Sector C, x.2.1 = M := by
  obtain ⟨F, S, h⟩ := SectorFamily.exists_module_eq (ι := Unit) hC fun _ => hM
  exact ⟨⟨F.obj ⟨()⟩, S.module (), S.alpha ()⟩, congrFun h ()⟩

/-- The Picard 2-group, with its invertible module categories named by the braided autoequivalences
to which alpha-induction sends them. -/
def sectorClass : BimodClass k C :=
  (@picardClass k _ _ _ C (reverseBraiding C.carrier) _
    (hasTrivialMugerCenter_reverseBraiding hC)).rename
      (fun x : Sector C => ⟨x.2.1, x.2.2.isInvertible⟩) fun M =>
        (exists_sector hC M.2).imp fun _ => Subtype.ext

/-- **A product of invertible module categories is carried** by exactly one isomorphism
`F ∘ F' ≅ F''` of the braided autoequivalences. -/
theorem existsUnique_carries (x y z : Sector C)
    (c : FinBimodCat.Composite x.2.1.revBimod y.2.1.revBimod z.2.1.revBimod) :
    ∃! e, x.2.2.Carries y.2.2 z.2.2 c e :=
  (sectors x.2.2.isNondegenerate.2).existsUnique_carries (i := x) (j := y) (l := z) c

variable {hC} {ι : Type} [Preorder ι]

/-- The isomorphisms that carry the products of a simplex associate. -/
theorem choose_existsUnique_carries_assoc (x : (sectorClass hC).Simplex ι) {i j l m : ι}
    (p : i ≤ j) (q : j ≤ l) (r : l ≤ m) :
    (existsUnique_carries _ _ _ (x.triangle p q)).choose ▷ (x.edge l m r).1 ≫
        (existsUnique_carries _ _ _ (x.triangle (p.trans q) r)).choose =
      (α_ (x.edge i j p).1 (x.edge j l q).1 (x.edge l m r).1).hom ≫
        (x.edge i j p).1 ◁ (existsUnique_carries _ _ _ (x.triangle q r)).choose ≫
          (existsUnique_carries _ _ _ (x.triangle p (q.trans r))).choose :=
  SectorFamily.carries_assoc (S := sectors hC) (x.triangle_isComposite p q) (x.tetrahedron p q r)
    (existsUnique_carries _ _ _ (x.triangle p q)).choose_spec.1
    (existsUnique_carries _ _ _ (x.triangle (p.trans q) r)).choose_spec.1
    (existsUnique_carries _ _ _ (x.triangle q r)).choose_spec.1
    (existsUnique_carries _ _ _ (x.triangle p (q.trans r))).choose_spec.1

/-- The **projection** `BPic(C) → BAut^br(C)` on simplices, by alpha-induction. It sends a module
category to its braided autoequivalence, and a product of module categories to the one isomorphism
`F ∘ F' ≅ F''` through which it carries the isomorphisms `b ⊙ m ≅ F(b) ⊙ m` of the factors to those
of the product. -/
def projection (x : (sectorClass hC).Simplex ι) : Simplex (BraidedAutGroupoid k C.carrier) ι where
  edge i j p := (x.edge i j p).1
  triangle p q := (existsUnique_carries _ _ _ (x.triangle p q)).choose
  triangle_assoc p q r := by rw [choose_existsUnique_carries_assoc]
  exists_unit _ := SharedLemmasB.NerveTruncation.exists_unit_of_mul _

end FurtherTheory.FourthInvariant

end
