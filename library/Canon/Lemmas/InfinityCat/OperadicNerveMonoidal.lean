/-
The operadic nerve of a topological category with disjoint unions is a symmetric monoidal
infinity-category.
-/
import Canon.Lemmas.InfinityCat.OperadicNervePush
import Canon.Lemmas.InfinityCat.OperadicNerveSegal

/-!
# The operadic nerve of a topological category with disjoint unions

Let `C` be a topological category with underlying sets that has an empty object and binary
disjoint unions.  Then the structure map of its operadic nerve is a coCartesian fibration: the
coCartesian lift of a map `α` of pointed sets at a family `X` is the push of `X` along `α`,
whose members are the disjoint unions of the members of `X` over the points of the target.
With the Segal condition this makes the operadic nerve a symmetric monoidal infinity-category.
The same holds for the full simplicial subset on the families whose members satisfy a property
that holds for the empty object and is preserved by binary disjoint unions.

* `OperadicNerve.isCoCartesianEdge_edge_pushHom`: the edge of a push is coCartesian.
* `OperadicNerve.isCoCartesianEdge_edge_of_isDisjointUnion`: the edge of a morphism of families
  that exhibits every member of its target as a disjoint union is coCartesian.
* `OperadicNerve.isSymmetricMonoidal_proj`, `OperadicNerve.isSymmetricMonoidal_memberSubcomplex`:
  the operadic nerve, and its full simplicial subset on the families whose members satisfy a
  property, are symmetric monoidal infinity-categories.
-/

universe u

open CategoryTheory Simplicial SimplicialCategory Opposite

namespace InfinityCat

/-- An edge of the nerve of pointed finite sets that starts at `⟨k⟩` is the edge of a map of
pointed sets from `⟨k⟩` to some `⟨l⟩`. -/
theorem NFin.exists_mk₁_of_δ_one {k : ℕ} (f : NFin.{u} _⦋1⦌) (hf : NFin.δ 1 f = NFin.pt k) :
    ∃ (l : ℕ) (α : Fin k → Option (Fin l)),
      f = ComposableArrows.mk₁ (X₀ := FinPtd.of.{u} k) (X₁ := FinPtd.of l) α := by
  obtain ⟨a, b, φ, rfl⟩ : ∃ (a b : FinPtd.{u}) (φ : a ⟶ b), f = ComposableArrows.mk₁ φ :=
    ⟨_, _, ComposableArrows.hom f, ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm⟩
  obtain rfl : a = FinPtd.of k :=
    congrArg (fun x : ComposableArrows FinPtd.{u} 0 => x.obj 0) hf
  exact ⟨b.card, φ, rfl⟩

/-- An edge of a full simplicial subset whose image is coCartesian for a map `p` is coCartesian
for the restriction of `p`. -/
theorem isCoCartesianEdge_fullSubcomplex_ι_comp {X S : SSet.{u}} (p : X ⟶ S)
    (P : Set (X _⦋0⦌)) (e : (fullSubcomplex X P : SSet.{u}) _⦋1⦌)
    (h : IsCoCartesianEdge p ((fullSubcomplex X P).ι.app _ e)) :
    IsCoCartesianEdge ((fullSubcomplex X P).ι ≫ p) e := by
  intro N σ₀ τ hσ₀ he₀
  obtain ⟨τ', h₁, h₂⟩ := h N (σ₀ ≫ (fullSubcomplex X P).ι) τ (by rw [Category.assoc, hσ₀])
    (by rw [NatTrans.comp_app, types_comp_apply, he₀])
  obtain ⟨σ, h₃, h₄⟩ := isCoCartesianEdge_fullSubcomplex_ι _ _ N σ₀ τ' h₁.symm he₀
  exact ⟨σ, h₃, (Category.assoc _ _ _).symm.trans ((congrArg (fun f => f ≫ p) h₄).trans h₂)⟩

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  (U : C ⥤ Type u) (hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2)

variable {U hC} in
/-- The edge of the push of a family along a map of pointed sets is coCartesian for the
structure map of the operadic nerve. -/
theorem isCoCartesianEdge_edge_pushHom (X : Fam U hC) {l : ℕ} (α : Fin X.1 → Option (Fin l))
    (Y : Fin l → C) (inc : ∀ (j : Fin l) (i : {i : Fin X.1 // α i = some j}), X.2 i ⟶ Y j)
    (hY : ∀ j, IsDisjointUnion U (fun i : {i : Fin X.1 // α i = some j} => X.2 i) (Y j)
      (inc j)) :
    IsCoCartesianEdge (proj U hC) (edge (Fam.pushHom X α Y inc hY)) :=
  CoherentNerve.isCoCartesianEdge_ofNerve_app_mk₁ (Fam.indexFunctor U hC)
    (Fam.isConstantOnEdges_indexFunctor U hC) (proj U hC) (fun _ _ => rfl) _
    (Fam.isStrictlyCoCartesian_pushHom X α Y inc hY)

variable {U hC} in
/-- The edge of a morphism of families is coCartesian for the structure map of the operadic
nerve when the morphism exhibits every member of its target as a disjoint union of the members
of its source that it sends there. -/
theorem isCoCartesianEdge_edge_of_isDisjointUnion {X Y : Fam U hC} (e : X ⟶ Y)
    (inc : ∀ (j : Fin Y.1) (i : {i : Fin X.1 // Fam.Hom.index e i = some j}), X.2 i ⟶ Y.2 j)
    (hinc : ∀ (j : Fin Y.1) (i : {i : Fin X.1 // Fam.Hom.index e i = some j}),
      e.1 i = Sum.inr ⟨j, inc j i⟩)
    (hY : ∀ j, IsDisjointUnion U (fun i : {i : Fin X.1 // Fam.Hom.index e i = some j} => X.2 i)
      (Y.2 j) (inc j)) :
    IsCoCartesianEdge (proj U hC) (edge e) := by
  have he : e = Fam.pushHom X (Fam.Hom.index e) Y.2 inc hY := by
    refine Subtype.ext (funext fun i => ?_)
    rcases hi : Fam.Hom.index e i with _ | j
    · rw [Fam.pushHom_apply_of_eq_none X _ Y.2 inc hY hi]
      exact Fam.Hom.eq_inl_of_index_eq_none e hi
    · rw [Fam.pushHom_apply_of_eq_some X _ Y.2 inc hY hi]
      exact hinc j ⟨i, hi⟩
  rw [he]
  exact isCoCartesianEdge_edge_pushHom X _ Y.2 inc hY

/-- A map of pointed sets out of the index set of a family whose members satisfy `P` has a
coCartesian lift that ends at a family whose members satisfy `P`, when the objects that satisfy
`P` have an empty object and binary disjoint unions. -/
theorem exists_isCoCartesianEdge_edge (P : C → Prop)
    (hempty : ∃ S₀ : C, P S₀ ∧ IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, P A → P B → ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      P S ∧ IsBinaryDisjointUnion U A B S inl inr)
    (X : Fam U hC) (hX : ∀ i, P (X.2 i)) {l : ℕ} (α : Fin X.1 → Option (Fin l)) :
    ∃ (Y : Fin l → C) (e : X ⟶ Fam.ofFn U hC Y), (∀ j, P (Y j)) ∧ Fam.Hom.index e = α ∧
      IsCoCartesianEdge (proj U hC) (edge e) := by
  choose Y inc hYP hY using fun j : Fin l =>
    exists_isDisjointUnion hC P hempty hsum {i : Fin X.1 // α i = some j} (fun i => X.2 i)
      fun i => hX i
  exact ⟨Y, Fam.pushHom X α Y inc hY, hYP, Fam.index_pushHom X α Y inc hY,
    isCoCartesianEdge_edge_pushHom X α Y inc hY⟩

/-- The structure map of the full simplicial subset of the operadic nerve on the families whose
members satisfy `P` is a coCartesian fibration, when the objects that satisfy `P` have an empty
object and binary disjoint unions. -/
theorem isCoCartesianFibration_memberSubcomplex (P : C → Prop)
    (hempty : ∃ S₀ : C, P S₀ ∧ IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, P A → P B → ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      P S ∧ IsBinaryDisjointUnion U A B S inl inr) :
    IsCoCartesianFibration ((memberSubcomplex U hC P).ι ≫ proj U hC) := by
  have hq : SSet.Quasicategory (memberSubcomplex U hC P : SSet.{u + 1}) :=
    inferInstanceAs (SSet.Quasicategory
      (fullSubcomplex (OperadicNerve U hC) {S | ∀ i, P ((family S).2 i)} : SSet.{u + 1}))
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _, fun x f hf => ?_⟩
  have hx : ∀ i, P ((family x.1).2 i) := (vertex_mem_fullSubcomplex_iff _).1 x.2
  have hf' : NFin.δ 1 f = NFin.pt (family x.1).1 := by
    rw [hf]
    change (proj U hC).app _ x.1 = _
    rw [← proj_app_vertex (family x.1), vertex_family]
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  obtain ⟨Y, e, hYP, he, hcc⟩ := exists_isCoCartesianEdge_edge U hC P hempty hsum (family x.1)
    hx α
  have key : ∀ F : Fam U hC, F = family x.1 ∨ F = Fam.ofFn U hC Y → ∀ j, P (F.2 j) := by
    rintro F (rfl | rfl) j
    · exact hx j
    · exact hYP j
  have hmem : edge e ∈ (memberSubcomplex U hC P).obj (op ⦋1⦌) := fun v =>
    key _ (family_map_edge e v)
  refine ⟨⟨edge e, hmem⟩, Subtype.ext ((δ_one_edge e).trans (vertex_family x.1)), ?_,
    isCoCartesianEdge_fullSubcomplex_ι_comp _ _ _ hcc⟩
  refine (proj_app_edge e).trans ?_
  rw [he]

/-- The structure map of the operadic nerve of a topological category with an empty object and
binary disjoint unions is a coCartesian fibration. -/
theorem isCoCartesianFibration_proj
    (hempty : ∃ S₀ : C, IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      IsBinaryDisjointUnion U A B S inl inr) :
    IsCoCartesianFibration (proj U hC) := by
  refine ⟨innerFibration_of_quasicategory_nerve (D := FinPtd.{u + 1}) _, fun x f hf => ?_⟩
  have hf' : NFin.δ 1 f = NFin.pt (family x).1 := by
    rw [hf, ← proj_app_vertex (family x), vertex_family]
  obtain ⟨l, α, rfl⟩ := NFin.exists_mk₁_of_δ_one f hf'
  obtain ⟨S₀, hS₀, hu⟩ := hempty
  obtain ⟨Y, e, -, he, hcc⟩ := exists_isCoCartesianEdge_edge U hC (fun _ => True)
    ⟨S₀, trivial, hS₀, hu⟩
    (fun A B _ _ => let ⟨S, inl, inr, h⟩ := hsum A B; ⟨S, inl, inr, trivial, h⟩) (family x)
    (fun _ => trivial) α
  refine ⟨edge e, (δ_one_edge e).trans (vertex_family x), ?_, hcc⟩
  refine (proj_app_edge e).trans ?_
  rw [he]

/-- The operadic nerve of a topological category with an empty object and binary disjoint
unions is a symmetric monoidal infinity-category: its structure map is a coCartesian fibration
and satisfies the Segal condition. -/
theorem isSymmetricMonoidal_proj
    (hempty : ∃ S₀ : C, IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      IsBinaryDisjointUnion U A B S inl inr) :
    IsSymmetricMonoidal (proj U hC) :=
  ⟨isCoCartesianFibration_proj U hC hempty hsum, segal_proj U hC⟩

/-- The full simplicial subset of the operadic nerve on the families whose members satisfy `P`
is a symmetric monoidal infinity-category, when the objects that satisfy `P` have an empty
object and binary disjoint unions. -/
theorem isSymmetricMonoidal_memberSubcomplex (P : C → Prop)
    (hempty : ∃ S₀ : C, P S₀ ∧ IsEmpty (U.obj S₀) ∧ ∀ Z : C, Nonempty (Unique (S₀ ⟶ Z)))
    (hsum : ∀ A B : C, P A → P B → ∃ (S : C) (inl : A ⟶ S) (inr : B ⟶ S),
      P S ∧ IsBinaryDisjointUnion U A B S inl inr) :
    IsSymmetricMonoidal ((memberSubcomplex U hC P).ι ≫ proj U hC) :=
  ⟨isCoCartesianFibration_memberSubcomplex U hC P hempty hsum, segal_memberSubcomplex U hC P⟩

end OperadicNerve

end InfinityCat
