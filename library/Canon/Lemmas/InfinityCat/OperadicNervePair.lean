/-
The edges of the operadic nerve from the empty family and from a pair to a one-member family.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveUnion

/-!
# The unit edge and the tensor edge of the operadic nerve

In the operadic nerve of a topological category with underlying sets, the edge from the empty
family to a one-member family lies over the map `⟨0⟩ → ⟨1⟩`, and the edge from a pair of objects
to a one-member family given by two morphisms with disjoint images lies over the map
`⟨2⟩ → ⟨1⟩` that sends both points to the point.

* `OperadicNerve.Fam.Hom.ofPair inl inr hl hr hd`: the morphism of families from the pair
  `(A, B)` to the one-member family `(S)` with the components `inl` and `inr`.
* `OperadicNerve.proj_app_edge_ofEmpty`, `OperadicNerve.proj_app_edge_ofPair`: the edges of
  the nerve of pointed finite sets under these edges.
* `OperadicNerve.isCoCartesianEdge_edge_ofPair`: the edge of the two inclusions in a disjoint
  union is coCartesian.
-/

universe u

open CategoryTheory Simplicial Opposite Set

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The two morphisms `inl` and `inr` as the components of a morphism from the pair `(A, B)`. -/
def Fam.pairComponent {A B S : C} (inl : A ⟶ S) (inr : B ⟶ S) (i : Fin 2) :
    (Fam.pair U hC A B).2 i ⟶ S :=
  match i with
  | 0 => inl
  | 1 => inr

/-- The morphism of families from the pair `(A, B)` to the one-member family `(S)` whose
components are two morphisms `inl : A ⟶ S` and `inr : B ⟶ S` with injective underlying maps
and disjoint images. -/
def Fam.Hom.ofPair {A B S : C} (inl : A ⟶ S) (inr : B ⟶ S)
    (hl : Function.Injective (U.map inl)) (hr : Function.Injective (U.map inr))
    (hd : Disjoint (range (U.map inl)) (range (U.map inr))) :
    Fam.pair U hC A B ⟶ Fam.singleObj U hC S :=
  Fam.Hom.ofIndexed (Y := Fam.singleObj U hC S) (fun _ => 0) (Fam.pairComponent inl inr)
    (fun i => match i with
      | 0 => hl
      | 1 => hr)
    (fun i i' hii' x x' => by
      have hlt : (i : ℕ) < (i' : ℕ) := hii'
      have hi' : (i' : ℕ) < 2 := i'.2
      have h0 : i = (0 : Fin 2) := Fin.ext (show (i : ℕ) = 0 by omega)
      have h1 : i' = (1 : Fin 2) := Fin.ext (show (i' : ℕ) = 1 by omega)
      subst h0 h1
      exact Fam.sigma_mk_ne fun h => disjoint_left.1 hd ⟨x, rfl⟩ ⟨x', h.symm⟩)

/-- The morphism of families `Fam.Hom.ofPair inl inr` sends the member `A` of the pair to the only
member of the target by the morphism `inl`. -/
theorem Fam.Hom.ofPair_apply_zero {A B S : C} (inl : A ⟶ S) (inr : B ⟶ S) (hl hr hd) :
    (Fam.Hom.ofPair (U := U) (hC := hC) inl inr hl hr hd).1 0 = Sum.inr ⟨0, inl⟩ :=
  rfl

/-- The morphism of families `Fam.Hom.ofPair inl inr` sends the member `B` of the pair to the only
member of the target by the morphism `inr`. -/
theorem Fam.Hom.ofPair_apply_one {A B S : C} (inl : A ⟶ S) (inr : B ⟶ S) (hl hr hd) :
    (Fam.Hom.ofPair (U := U) (hC := hC) inl inr hl hr hd).1 1 = Sum.inr ⟨0, inr⟩ :=
  rfl

/-- The edge from the empty family to a one-member family lies over the map `⟨0⟩ → ⟨1⟩`. -/
theorem proj_app_edge_ofEmpty (S : C) :
    (proj U hC).app _ (edge (Fam.Hom.ofEmpty (Fam.singleObj U hC S))) = (NFin.fold 0).edge :=
  (proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (funext fun i => i.elim0))

/-- The edge of a morphism from a pair to a one-member family with two components lies over
the map `⟨2⟩ → ⟨1⟩` that sends both points to the point. -/
theorem proj_app_edge_ofPair {A B S : C} (inl : A ⟶ S) (inr : B ⟶ S) (hl hr hd) :
    (proj U hC).app _ (edge (Fam.Hom.ofPair (U := U) (hC := hC) inl inr hl hr hd)) =
      (NFin.fold 2).edge :=
  (proj_app_edge _).trans (congrArg ComposableArrows.mk₁ (funext fun _ => rfl))

/-- The tensor product is the disjoint union: the edge of the two inclusions in a disjoint
union `S` of `A` and `B`, from the pair `(A, B)` to `(S)`, is coCartesian. -/
theorem isCoCartesianEdge_edge_ofPair {A B S : C} {inl : A ⟶ S} {inr : B ⟶ S}
    (h : IsBinaryDisjointUnion U A B S inl inr) :
    IsCoCartesianEdge (proj U hC)
      (edge (Fam.Hom.ofPair (U := U) (hC := hC) inl inr h.1.1 h.1.2 h.2.1)) :=
  isCoCartesianEdge_edge_of_isBinaryDisjointUnion h _ rfl rfl

end OperadicNerve

end InfinityCat
