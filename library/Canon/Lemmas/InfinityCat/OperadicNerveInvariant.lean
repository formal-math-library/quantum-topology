/-
Maps from an operadic nerve to nerves of categories, and invariants.
-/
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.InfinityCat.OperadicNerveCells
import Canon.Lemmas.InfinityCat.CoherentFullCoCartesian
import Canon.Lemmas.InfinityCat.TruthValuesFibration

/-!
# Invariants of an operadic nerve

Let `C` be a topological category with underlying sets and maps `U`, as in the definition of
`InfinityCat.OperadicNerve U hC`.

## Main definitions and results

* Every edge of the operadic nerve is the edge of a morphism of families (`exists_edge_eq`),
  and the structure map sends the vertex of a family with `k` members to `⟨k⟩`
  (`proj_app_vertex`).
* `InfinityCat.OperadicNerve.toNerve hG`: the map to the nerve of a category `D` given by a
  functor from families to `D` that is constant on the edges of the spaces of morphisms.
* `InfinityCat.OperadicNerve.ofInvariant P hP`: the map to the symmetric monoidal ∞-category
  of truth values given by a property `P` of the objects of `C` that is inherited along
  morphisms; it sends the family `(X_i)` to the family `(P X_i)`.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

/-- A morphism of families whose index map sends `a` to `b` has a component `X_a ⟶ Y_b`. -/
theorem Hom.exists_of_index_eq_some {X Y : Fam U hC} (F : X ⟶ Y) {a : Fin X.1} {b : Fin Y.1}
    (h : Hom.index F a = some b) : ∃ f : X.2 a ⟶ Y.2 b, F.1 a = Sum.inr ⟨b, f⟩ := by
  unfold Hom.index at h
  rcases hF : F.1 a with c | ⟨j, f⟩
  · rw [hF] at h
    exact absurd h (by simp)
  · rw [hF] at h
    obtain rfl : j = b := Option.some_injective _ h
    exact ⟨f, rfl⟩

/-- The index map of a morphism of families at a member that is sent into a member. -/
theorem Hom.index_of_eq_inr {X Y : Fam U hC} (F : X ⟶ Y) {a : Fin X.1} {b : Fin Y.1}
    {f : X.2 a ⟶ Y.2 b} (h : F.1 a = Sum.inr ⟨b, f⟩) : Hom.index F a = some b := by
  unfold Hom.index
  rw [h]
  rfl

/-- The index map of a morphism of families at a member that is discarded. -/
theorem Hom.index_of_eq_inl {X Y : Fam U hC} (F : X ⟶ Y) {a : Fin X.1} {c : PUnit.{u + 1}}
    (h : F.1 a = Sum.inl c) : Hom.index F a = none := by
  unfold Hom.index
  rw [h]
  rfl

end Fam

theorem vertex_injective : Function.Injective (vertex (U := U) (hC := hC)) := fun X Y h => by
  rw [← family_vertex X, ← family_vertex Y, h]

theorem pt_eq_vertex (M : C) : pt U hC M = vertex (Fam.singleObj U hC M) :=
  rfl

/-- Every edge of the operadic nerve is the edge of a morphism of families. -/
theorem exists_edge_eq (e : (OperadicNerve U hC) _⦋1⦌) :
    ∃ (X Y : Fam U hC) (F : X ⟶ Y), e = edge F :=
  ⟨_, _, _, CoherentNerve.eq_ofOrderFunctor_mk₁ e⟩

/-- The structure map sends the vertex of a family with `k` members to the pointed set
`⟨k⟩`. -/
theorem proj_app_vertex (X : Fam U hC) : (proj U hC).app _ (vertex X) = NFin.pt X.1 := by
  refine (proj_ofNerve U hC _ _).trans ?_
  exact ComposableArrows.ext₀ rfl

section ToNerve

variable {D : Type (u + 1)} [Category.{0} D]

/-- The map from the operadic nerve to the nerve of a category `D` given by a functor from
finite families to `D` that is constant on the edges of the spaces of morphisms. -/
noncomputable def toNerve {G : Fam U hC ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G) :
    OperadicNerve U hC ⟶ nerve D where
  app d := ↾fun S => CoherentNerve.toNerveApp hG d.unop.len S
  naturality d d' g := by
    ext S
    exact CoherentNerve.toNerveApp_naturality hG g.unop S

/-- The structure map is the map given by the functor that sends a family to its index set. -/
theorem toNerve_indexFunctor :
    toNerve (Fam.isConstantOnEdges_indexFunctor U hC) = proj U hC :=
  rfl

theorem toNerve_app_vertex {G : Fam U hC ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G)
    (X : Fam U hC) : (toNerve hG).app _ (vertex X) = nerveEquiv.symm (G.obj X) := by
  change CoherentNerve.toNerveApp hG 0
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ nerveEquiv.symm X)) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor]
  exact ComposableArrows.ext₀ rfl

theorem toNerve_app_edge {G : Fam U hC ⥤ D} (hG : CoherentNerve.IsConstantOnEdges G)
    {X Y : Fam U hC} (F : X ⟶ Y) :
    (toNerve hG).app _ (edge F) = ComposableArrows.mk₁ (G.map F) := by
  change CoherentNerve.toNerveApp hG 1
    (CoherentNerve.ofOrderFunctor (CoherentNerve.down _ ⋙ ComposableArrows.mk₁ F)) = _
  rw [CoherentNerve.toNerveApp_ofOrderFunctor, CoherentNerve.mk₁_comp]

end ToNerve

section Invariant

variable (P : C → Prop) (hP : ∀ ⦃X Y : C⦄, (X ⟶ Y) → P X → P Y)

/-- The functor from finite families of objects of `C` to finite families of propositions given
by a property of objects that is inherited along morphisms: it sends `(X_i)` to `(P X_i)`. -/
def Fam.invariantFunctor : Fam U hC ⥤ PropFam.{u + 1} where
  obj X := PropFam.of fun i => P (X.2 i)
  map F := ⟨Fam.Hom.index F, fun _ _ hab ha =>
    (Fam.Hom.exists_of_index_eq_some F hab).elim fun f _ => hP f ha⟩
  map_id _ := rfl
  map_comp F G := PropFam.index_map_injective ((Fam.indexFunctor U hC).map_comp F G)

theorem Fam.isConstantOnEdges_invariantFunctor :
    CoherentNerve.IsConstantOnEdges (Fam.invariantFunctor (U := U) (hC := hC) P hP) :=
  fun _ _ e => PropFam.index_map_injective (Fam.isConstantOnEdges_indexFunctor U hC e)

/-- The map from the operadic nerve to the symmetric monoidal ∞-category of truth values given
by a property of the objects of `C` that is inherited along morphisms. -/
noncomputable def ofInvariant : OperadicNerve U hC ⟶ nerve PropFam.{u + 1} :=
  toNerve (Fam.isConstantOnEdges_invariantFunctor (U := U) (hC := hC) P hP)

/-- The map of an invariant lies over the nerve of pointed finite sets. -/
theorem ofInvariant_comp_proj :
    ofInvariant (U := U) (hC := hC) P hP ≫ PropFam.proj = proj U hC :=
  rfl

/-- The map of an invariant sends the vertex of a family `(X_i)` to the family `(P X_i)`. -/
theorem ofInvariant_app_vertex (X : Fam U hC) :
    (ofInvariant P hP).app _ (vertex X) = nerveEquiv.symm (PropFam.of fun i => P (X.2 i)) :=
  toNerve_app_vertex _ X

/-- The map of an invariant sends the vertex of an object `M` to the one-member family
`(P M)`. -/
theorem ofInvariant_app_pt (M : C) :
    (ofInvariant P hP).app _ (pt U hC M) = nerveEquiv.symm (PropFam.of fun _ : Fin 1 => P M) :=
  ofInvariant_app_vertex P hP _

/-- The map of an invariant sends the edge of a morphism of families to the edge of the
morphism of families of propositions with the same index map. -/
theorem ofInvariant_app_edge {X Y : Fam U hC} (F : X ⟶ Y) :
    (ofInvariant P hP).app _ (edge F) =
      ComposableArrows.mk₁ ((Fam.invariantFunctor (U := U) (hC := hC) P hP).map F) :=
  toNerve_app_edge _ F

end Invariant

end OperadicNerve

end InfinityCat
