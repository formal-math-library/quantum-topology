import Canon.AlgebraicTopology.Quasicategory.Operad.Algebra

/-!
# Simplices of the space of maps over a base

An `n`-simplex of the space of maps `A ⟶ C` over `S` is a map `A × Δ[n] ⟶ C` over `S`. It lies in
the subcomplex of the maps that preserve two classes of edges exactly when each of its vertices
preserves them.

## Main definitions

* `Published3.OverMaps.equiv`: the simplices of the space of maps over a base.

## Main results

* `Published3.OverMaps.toMap_map`: faces and degeneracies act on the factor `Δ[n]`.
* `Published3.OverMaps.mem_edgePreservingFunctors_iff`: the maps that preserve classes of edges.
-/

universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

namespace Published3.OverMaps

noncomputable section

variable {A C S : SSet.{u}} {f : A ⟶ S} {q : C ⟶ S} {n m : SimplexCategory}

/-- The map `A × Δ[n] ⟶ C` of a simplex of the space of maps over a base. -/
def toMap (w : (relativeFunctorSpace f q).obj (op n)) : A ⊗ SSet.stdSimplex.obj n ⟶ C :=
  uncurry (yonedaEquiv.symm w ≫ pullback.fst _ _)

/-- A map that is the structure map on the first factor is constant as a family. -/
theorem uncurry_comp_const {K : SSet.{u}} (t : K ⟶ Δ[0]) :
    uncurry (t ≫ const (yonedaEquiv (curry (fst A Δ[0] ≫ f)))) = fst A K ≫ f := by
  rw [← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry,
    whiskerLeft_fst_assoc]

/-- The map of a simplex lies over the base. -/
theorem toMap_comp (w : (relativeFunctorSpace f q).obj (op n)) :
    toMap w ≫ q = fst _ _ ≫ f := by
  rw [toMap, ← uncurry_natural_right, Category.assoc, pullback.condition, ← Category.assoc,
    uncurry_comp_const]

variable (f q n) in
/-- The simplices of the space of maps `A ⟶ C` over `S` are the maps `A × Δ[n] ⟶ C` over `S`. -/
def equiv : (relativeFunctorSpace f q).obj (op n) ≃
    {h : A ⊗ SSet.stdSimplex.obj n ⟶ C // h ≫ q = fst _ _ ≫ f} where
  toFun w := ⟨toMap w, toMap_comp w⟩
  invFun h := yonedaEquiv (pullback.lift (curry h.1) (SSet.stdSimplex.isTerminalObj₀.from _) (by
    rw [← curry_natural_right, h.2, ← uncurry_comp_const (SSet.stdSimplex.isTerminalObj₀.from _),
      curry_uncurry]))
  left_inv w := by
    refine ((Equiv.eq_symm_apply _).1 (pullback.hom_ext ?_ ?_))
    · exact (pullback.lift_fst _ _ _).trans (curry_uncurry _)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv h := Subtype.ext (by
    change uncurry (SSet.yonedaEquiv.symm (SSet.yonedaEquiv _) ≫ pullback.fst _ _) = h.1
    rw [Equiv.symm_apply_apply, pullback.lift_fst, uncurry_curry])

/-- Faces and degeneracies act on the factor `Δ[n]`. -/
theorem toMap_map (θ : m ⟶ n) (w : (relativeFunctorSpace f q).obj (op n)) :
    toMap ((relativeFunctorSpace f q).map θ.op w) = A ◁ SSet.stdSimplex.map θ ≫ toMap w := by
  rw [toMap, toMap, ← uncurry_natural_left, ← Category.assoc,
    SSet.yonedaEquiv_symm_naturality_left]

/-- The map named by a vertex. -/
theorem toHom_eq (v : (relativeFunctorSpace f q) _⦋0⦌) :
    relativeFunctorSpace.toHom v =
      lift (𝟙 A) (SSet.stdSimplex.isTerminalObj₀.from A) ≫ toMap v := by
  rw [relativeFunctorSpace.toHom, homOfVertex, toMap, yonedaEquiv_symm_comp]

/-- The map named by a vertex of a simplex. -/
theorem toHom_map_app (θ : ⦋0⦌ ⟶ n) (w : (relativeFunctorSpace f q).obj (op n)) (e : A _⦋1⦌) :
    (relativeFunctorSpace.toHom ((relativeFunctorSpace f q).map θ.op w)).app _ e =
      (toMap w).app _ (e, (SSet.stdSimplex.obj n).map (SimplexCategory.σ 0).op
        (SSet.stdSimplex.objEquiv (m := op ⦋0⦌).symm θ)) := by
  rw [toHom_eq, toMap_map]
  refine congrArg ((toMap w).app _) (Prod.ext rfl ?_)
  exact congrArg ((SSet.stdSimplex.map θ).app (op ⦋1⦌)) (SSet.stdSimplex.objEquiv.injective
    (SimplexCategory.isTerminalZero.hom_ext _ (SimplexCategory.σ 0)) :
      _ = SSet.stdSimplex.objEquiv.symm (SimplexCategory.σ 0))

/-- A simplex lies in the largest subcomplex whose vertices satisfy a condition exactly when its
vertices satisfy it. -/
theorem mem_largestWith_zero_iff {X : SSet.{u}} {R : X _⦋0⦌ → Prop} (s : X.obj (op n)) :
    s ∈ (Subcomplex.largestWith X 0 R).obj (op n) ↔ ∀ θ : ⦋0⦌ ⟶ n, R (X.map θ.op s) := by
  constructor
  · intro hs θ
    have h := (Subcomplex.largestWith X 0 R).map θ.op hs
    simp only [Subcomplex.largestWith, Subfunctor.sSup_obj, Set.sSup_eq_sUnion, Set.mem_preimage,
      Set.mem_sUnion] at h
    obtain ⟨_, ⟨B, hB, rfl⟩, hm⟩ := h
    exact hB _ hm
  · intro h
    refine (show Subcomplex.ofSimplex s ≤ Subcomplex.largestWith X 0 R from
      le_sSup fun t ht => ?_) _ (Subcomplex.mem_ofSimplex_obj s)
    rw [Subcomplex.mem_ofSimplex_obj_iff] at ht
    obtain ⟨g, rfl⟩ := ht
    exact h g

/-- A simplex of the space of maps over a base lies in the subcomplex of the maps that preserve two
classes of edges exactly when its map does so at each vertex. -/
theorem mem_edgePreservingFunctors_iff {IA : A _⦋1⦌ → Prop} {IC : C _⦋1⦌ → Prop}
    (w : (relativeFunctorSpace f q).obj (op n)) :
    w ∈ (edgePreservingFunctors f q IA IC).obj (op n) ↔
      ∀ (v : (SSet.stdSimplex.obj n : SSet.{u}) _⦋0⦌) (e : A _⦋1⦌), IA e →
        IC ((toMap w).app _ (e, (SSet.stdSimplex.obj n).map (SimplexCategory.σ 0).op v)) := by
  rw [edgePreservingFunctors, mem_largestWith_zero_iff]
  exact (SSet.stdSimplex.objEquiv (m := op ⦋0⦌)).symm.forall_congr fun {θ} =>
    forall₂_congr fun e _ => iff_of_eq (congrArg IC (toHom_map_app θ w e))

end

end Published3.OverMaps
