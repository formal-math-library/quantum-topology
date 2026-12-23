/-
The coCartesian edges of the operadic nerve that exhibit the unit and the tensor product.
-/
import Canon.Lemmas.InfinityCat.OperadicNerveMonoidal

/-!
# The unit and the tensor product in the operadic nerve

In the operadic nerve of a topological category with underlying sets, the edge from the empty
family to the one-member family of an empty object is coCartesian, and so is the edge from a
family of two objects to the one-member family of a disjoint union of the two.  So the unit
object is the empty object and the tensor product is the disjoint union.  The same holds in the
full simplicial subset on the families whose members satisfy a property.

* `OperadicNerve.isCoCartesianEdge_edge_of_forall_isDisjointUnion`: the edge of a morphism of
  families that exhibits every member of its target as a disjoint union is coCartesian.
* `OperadicNerve.isCoCartesianEdge_edge_of_isEmpty`: the unit.
* `OperadicNerve.isCoCartesianEdge_edge_of_isBinaryDisjointUnion`: the tensor product.
* `OperadicNerve.isCoCartesianEdge_memberSubcomplex`: a coCartesian edge of the operadic nerve
  is coCartesian in the full simplicial subset on the families whose members satisfy a property.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory Opposite Set Topology

namespace InfinityCat

section

variable {C : Type u} [Category.{v} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)] {U : C ⥤ Type w}

/-- A disjoint union of two objects is a disjoint union of a family with exactly two members,
these two objects. -/
theorem IsBinaryDisjointUnion.isDisjointUnion {ι : Type} {M : ι → C} {S : C}
    {inc : ∀ i, M i ⟶ S} (a₀ a₁ : ι) (hne : a₀ ≠ a₁) (hall : ∀ i, i = a₀ ∨ i = a₁)
    (h : IsBinaryDisjointUnion U (M a₀) (M a₁) S (inc a₀) (inc a₁)) :
    IsDisjointUnion U M S inc := by
  obtain ⟨⟨hil, hir⟩, hdisj, hcover, hemb, hdesc⟩ := h
  refine ⟨fun i => ?_, fun i i' hii' => ?_, ?_, fun Z => ?_, fun Z f hf hff => ?_⟩
  · rcases hall i with hi | hi
    · rw [hi]
      exact hil
    · rw [hi]
      exact hir
  · rcases hall i with hi | hi <;> rcases hall i' with hi' | hi'
    · exact absurd (hi.trans hi'.symm) hii'
    · rw [hi, hi']
      exact hdisj
    · rw [hi, hi']
      exact hdisj.symm
    · exact absurd (hi.trans hi'.symm) hii'
  · refine eq_univ_of_forall fun x => ?_
    rcases (hcover ▸ mem_univ x : x ∈ range (U.map (inc a₀)) ∪ range (U.map (inc a₁))) with
      hx | hx
    · exact mem_iUnion.2 ⟨a₀, hx⟩
    · exact mem_iUnion.2 ⟨a₁, hx⟩
  · have hφ : Continuous fun (g : S ⟶ Z) (i : ι) => inc i ≫ g := by
      refine continuous_pi fun i => ?_
      rcases hall i with hi | hi
      · rw [hi]
        exact continuous_fst.comp (hemb Z).continuous
      · rw [hi]
        exact continuous_snd.comp (hemb Z).continuous
    have he : Continuous fun F : (∀ i, M i ⟶ Z) => (F a₀, F a₁) :=
      (continuous_apply a₀).prodMk (continuous_apply a₁)
    exact IsEmbedding.of_comp hφ he (hemb Z)
  · obtain ⟨k, hk₀, hk₁⟩ := hdesc Z (f a₀) (f a₁) (hf a₀) (hf a₁) (hff hne)
    refine ⟨k, fun i => ?_⟩
    rcases hall i with hi | hi
    · rw [hi]
      exact hk₀
    · rw [hi]
      exact hk₁

end

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

/-- The edge of a morphism of families is coCartesian for the structure map of the operadic
nerve when, for every member of its target, the components of the morphism that end there
exhibit this member as a disjoint union. -/
theorem isCoCartesianEdge_edge_of_forall_isDisjointUnion {X Y : Fam U hC} (e : X ⟶ Y)
    (h : ∀ (j : Fin Y.1)
      (inc : ∀ i : {i : Fin X.1 // Fam.Hom.index e i = some j}, X.2 i ⟶ Y.2 j),
      (∀ i : {i : Fin X.1 // Fam.Hom.index e i = some j}, e.1 i = Sum.inr ⟨j, inc i⟩) →
        IsDisjointUnion U (fun i : {i : Fin X.1 // Fam.Hom.index e i = some j} => X.2 i)
          (Y.2 j) inc) :
    IsCoCartesianEdge (proj U hC) (edge e) := by
  choose inc hinc using fun (j : Fin Y.1) (i : {i : Fin X.1 // Fam.Hom.index e i = some j}) =>
    Fam.Hom.exists_of_index_eq_some e i.2
  exact isCoCartesianEdge_edge_of_isDisjointUnion e inc hinc fun j => h j (inc j) (hinc j)

/-- The unit: the edge from the empty family to the one-member family of an object with no
points and exactly one morphism to every object is coCartesian. -/
theorem isCoCartesianEdge_edge_of_isEmpty {S₀ : C} (hS : IsEmpty (U.obj S₀))
    (huniq : ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (e : Fam.empty U hC ⟶ Fam.singleObj U hC S₀) :
    IsCoCartesianEdge (proj U hC) (edge e) := by
  refine isCoCartesianEdge_edge_of_forall_isDisjointUnion e fun j inc _ => ?_
  have hι : IsEmpty {i : Fin (Fam.empty U hC).1 // Fam.Hom.index e i = some j} :=
    ⟨fun i => i.1.elim0⟩
  obtain rfl : inc = fun i => isEmptyElim i := funext fun i => isEmptyElim i
  exact isDisjointUnion_of_isEmpty _ S₀ hS huniq

/-- The tensor product: the edge of a morphism from the family of two objects `A` and `B` to
the one-member family of a disjoint union `S` of `A` and `B`, whose components are the two
inclusions, is coCartesian. -/
theorem isCoCartesianEdge_edge_of_isBinaryDisjointUnion {A B S : C} {inl : A ⟶ S}
    {inr : B ⟶ S} (h : IsBinaryDisjointUnion U A B S inl inr)
    (e : Fam.pair U hC A B ⟶ Fam.singleObj U hC S) (h₀ : e.1 0 = Sum.inr ⟨0, inl⟩)
    (h₁ : e.1 1 = Sum.inr ⟨0, inr⟩) : IsCoCartesianEdge (proj U hC) (edge e) := by
  refine isCoCartesianEdge_edge_of_forall_isDisjointUnion e fun j inc hinc => ?_
  obtain rfl : j = 0 := Subsingleton.elim _ _
  let a₀ : {i : Fin (Fam.pair U hC A B).1 // Fam.Hom.index e i = some 0} :=
    ⟨0, Fam.Hom.index_of_eq_inr e h₀⟩
  let a₁ : {i : Fin (Fam.pair U hC A B).1 // Fam.Hom.index e i = some 0} :=
    ⟨1, Fam.Hom.index_of_eq_inr e h₁⟩
  have e₀ : inc a₀ = inl :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hinc a₀).symm.trans h₀))).2
  have e₁ : inc a₁ = inr :=
    eq_of_heq (Sigma.mk.inj (Sum.inr.inj ((hinc a₁).symm.trans h₁))).2
  refine IsBinaryDisjointUnion.isDisjointUnion a₀ a₁ (fun h' => ?_) ?_ ?_
  · exact Nat.zero_ne_one (congrArg (fun i => ((i.1 : Fin 2) : ℕ)) h')
  · rintro ⟨i, hi⟩
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rw [e₀, e₁]
    exact h

/-- An edge of the full simplicial subset of the operadic nerve on the families whose members
satisfy `P` is coCartesian for its structure map as soon as it is coCartesian in the operadic
nerve. -/
theorem isCoCartesianEdge_memberSubcomplex (P : C → Prop)
    (e : (memberSubcomplex U hC P : SSet.{u + 1}) _⦋1⦌)
    (h : IsCoCartesianEdge (proj U hC) e.1) :
    IsCoCartesianEdge ((memberSubcomplex U hC P).ι ≫ proj U hC) e :=
  isCoCartesianEdge_fullSubcomplex_ι_comp _ _ e h

end OperadicNerve

end InfinityCat
