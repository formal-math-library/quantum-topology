import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.AlgebraicTopology.SimplicialSet.StdSimplex

/-!
# Two triangles with a common side

The shape `InfinityCat.twoTriangles` is the union of the faces `{0, 2, 3}` and `{1, 2, 3}` of
`Δ[3]`: two triangles, with tips `0` and `1`, glued along the side from `2` to `3`.  Two prisms
over a simplicial set `S` which agree on that side are glued to a map out of the product of `S`
with this shape, in a larger universe.

## Main definitions and results

* `InfinityCat.twoTriangles`, with its corners, edges and the two compositions.
* `InfinityCat.twoTriangles.desc`: the map given by two prisms, with its restrictions to the
  triangles, to the slices at the corners and its values on the edges.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

/-- Two triangles with a common side, as a subcomplex of a tetrahedron. -/
def twoTriangles : SSet.{u} :=
  (stdSimplex.face {0, 2, 3} ⊔ stdSimplex.face {1, 2, 3} : (Δ[3] : SSet.{u}).Subcomplex)

namespace twoTriangles

variable (k : Fin 2)

/-- The vertices of the triangle `k`. -/
def vertices : Fin 3 →o Fin 4 :=
  ⟨![k.castLE (by omega), 2, 3], by fin_cases k <;> decide⟩

/-- The triangle `k` lies in the union. -/
theorem mem_vertices {n : ℕ} (f : Fin (n + 1) →o Fin 3) :
    (stdSimplex.objMk.{u} (m := op ⦋n⦌) ((vertices k).comp f)) ∈
      (stdSimplex.face {0, 2, 3} ⊔ stdSimplex.face {1, 2, 3} :
        (Δ[3] : SSet.{u}).Subcomplex).obj _ := by
  have h : (∀ j, vertices 0 j ∈ ({0, 2, 3} : Finset (Fin 4))) ∧
      ∀ j, vertices 1 j ∈ ({1, 2, 3} : Finset (Fin 4)) := by decide
  fin_cases k
  · exact Or.inl ((stdSimplex.mem_face_iff _ _).2 fun i => h.1 (f i))
  · exact Or.inr ((stdSimplex.mem_face_iff _ _).2 fun i => h.2 (f i))

/-- The inclusion of the triangle `k`. -/
def triangle : Δ[2] ⟶ twoTriangles.{u} where
  app _ := ↾fun x => ⟨stdSimplex.objMk ((vertices k).comp (stdSimplex.asOrderHom x)),
    mem_vertices k (stdSimplex.asOrderHom x)⟩
  naturality _ _ _ := rfl

/-- The corners of the triangle `k`. -/
def corner (j : Fin 3) : twoTriangles.{u} _⦋0⦌ :=
  (triangle k).app _ (stdSimplex.obj₀Equiv.symm j)

/-- The first side of the triangle `k`, from its tip. -/
def leg : Edge (corner.{u} k 0) (corner 0 1) :=
  Edge.mk ((triangle k).app _ (stdSimplex.edge 2 0 1 (by decide)))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; fin_cases k <;> rfl))

/-- The common side. -/
def base : Edge (corner.{u} 0 1) (corner 0 2) :=
  Edge.mk ((triangle 0).app _ (stdSimplex.edge 2 1 2 (by decide)))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))

/-- The long side of the triangle `k`, from its tip. -/
def long : Edge (corner.{u} k 0) (corner 0 2) :=
  Edge.mk ((triangle k).app _ (stdSimplex.edge 2 0 2 (by decide)))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i; fin_cases k <;> rfl))

/-- The triangle `k` composes its first side with the common one to the long one. -/
def comp : Edge.CompStruct (leg.{u} k) base (long k) :=
  Edge.CompStruct.mk ((triangle k).app _ (stdSimplex.triangle 0 1 2 (by decide) (by decide)))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> fin_cases k <;> rfl))
    (Subtype.ext (stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl))

variable {S : SSet.{u}} {X : SSet.{max u v}}
  (σ : Fin 2 → (uliftFunctor.{v, u}.obj S ⊗ Δ[2] ⟶ X))

/-- The projection to a triangle, which forgets which tip a vertex is. -/
def collapse {n : SimplexCategoryᵒᵖ} (x : twoTriangles.{u}.obj n) :
    (Δ[2] : SSet.{max u v}).obj n :=
  stdSimplex.objEquiv.symm (stdSimplex.objEquiv x.1 ≫ SimplexCategory.σ 0)

open scoped Classical in
/-- The triangle in which a simplex lies. -/
def side {n : SimplexCategoryᵒᵖ} (x : twoTriangles.{u}.obj n) : Fin 2 :=
  if ∃ i, stdSimplex.asOrderHom x.1 i = 1 then 1 else 0

/-- Prisms which agree on the common side agree on a simplex that avoids the tips. -/
theorem app_eq_of_ne_zero
    (h : uliftFunctor.{v, u}.obj S ◁ stdSimplex.δ 0 ≫ σ 0 =
      uliftFunctor.{v, u}.obj S ◁ stdSimplex.δ 0 ≫ σ 1)
    {n : SimplexCategoryᵒᵖ} (s : (uliftFunctor.{v, u}.obj S).obj n)
    (y : (Δ[2] : SSet.{max u v}).obj n) (hy : ∀ i, stdSimplex.asOrderHom y i ≠ 0)
    (i j : Fin 2) : (σ i).app n (s, y) = (σ j).app n (s, y) := by
  have h01 : (σ 0).app n (s, y) = (σ 1).app n (s, y) := by
    let w : (Δ[1] : SSet.{max u v}).obj n := stdSimplex.objMk
      ⟨fun i => (stdSimplex.asOrderHom y i).pred (hy i),
        fun a b hab => Fin.pred_le_pred_iff.2 ((stdSimplex.asOrderHom y).monotone hab)⟩
    have hw : (stdSimplex.δ (0 : Fin 3)).app n w = y := by
      obtain ⟨⟨n⟩⟩ := n
      exact stdSimplex.ext _ _ fun i => Fin.succ_pred _ (hy i)
    exact hw ▸ congrArg (fun f => f.app n (s, w)) h
  fin_cases i <;> fin_cases j <;> first | rfl | exact h01 | exact h01.symm

variable (h : uliftFunctor.{v, u}.obj S ◁ stdSimplex.δ 0 ≫ σ 0 =
  uliftFunctor.{v, u}.obj S ◁ stdSimplex.δ 0 ≫ σ 1)

include h in
/-- The value on a simplex of the triangle `k`. -/
theorem app_side_triangle {n : SimplexCategoryᵒᵖ} (s : (uliftFunctor.{v, u}.obj S).obj n)
    (x : (Δ[2] : SSet.{u}).obj n) :
    (σ (side ((triangle k).app n x))).app n (s, collapse ((triangle k).app n x)) =
      (σ k).app n (s, stdSimplex.objEquiv.symm (stdSimplex.objEquiv x)) := by
  have hc : collapse.{v} ((triangle k).app n x) =
      stdSimplex.objEquiv.symm (stdSimplex.objEquiv x) := by
    obtain ⟨⟨n⟩⟩ := n
    refine stdSimplex.ext _ _ fun i => ?_
    have : ∀ (k : Fin 2) (j : Fin 3), Fin.predAbove 0 (vertices k j) = j := by decide
    exact this k (x i)
  rw [hc]
  by_cases hs : side ((triangle k).app n x) = k
  · rw [hs]
  refine app_eq_of_ne_zero σ h s _ (fun i hi => hs ?_) _ _
  have hi' : stdSimplex.asOrderHom x i = 0 := hi
  unfold side
  by_cases hk : k = 1
  · rw [if_pos ⟨i, (congrArg (vertices k) hi').trans (by rw [hk]; rfl)⟩, hk]
  · obtain rfl : k = 0 := by omega
    have : ∀ j, vertices 0 j ≠ 1 := by decide
    exact if_neg fun ⟨l, hl⟩ => this _ hl

include h in
/-- The value on a simplex commutes with faces and degeneracies. -/
theorem app_side_naturality {n m : SimplexCategoryᵒᵖ} (θ : n ⟶ m)
    (s : (uliftFunctor.{v, u}.obj S).obj n) (x : twoTriangles.{u}.obj n) :
    (σ (side (twoTriangles.map θ x))).app m
        ((uliftFunctor.{v, u}.obj S).map θ s, collapse (twoTriangles.map θ x)) =
      X.map θ ((σ (side x)).app n (s, collapse x)) := by
  have hc : collapse.{v} (twoTriangles.map θ x) =
      (Δ[2] : SSet.{max u v}).map θ (collapse x) :=
    congrArg stdSimplex.objEquiv.symm (Category.assoc _ _ _)
  refine Eq.trans ?_ (ConcreteCategory.congr_hom ((σ (side x)).naturality θ)
    (show (uliftFunctor.{v, u}.obj S ⊗ Δ[2]).obj n from (s, collapse x)))
  change _ = (σ (side x)).app m
    ((uliftFunctor.{v, u}.obj S).map θ s, (Δ[2] : SSet.{max u v}).map θ (collapse x))
  rw [hc]
  by_cases hs : side (twoTriangles.map θ x) = side x
  · rw [hs]
  refine app_eq_of_ne_zero σ h _ _ (fun i hi => hs ?_) _ _
  -- a simplex through a tip of the triangle `1` stays in that triangle
  unfold side
  have hx : (stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom i) : Fin 4) = 0 ∨
      stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom i) = 1 := by
    have : ∀ j : Fin 4, Fin.predAbove 0 j = (0 : Fin 3) → j = 0 ∨ j = 1 := by decide
    exact this _ hi
  rcases hx with h0 | h1
  · have hne : ∀ l, stdSimplex.asOrderHom x.1 l ≠ 1 := by
      intro l hl
      rcases x.2 with hx | hx
      · exact absurd (hl ▸ (show stdSimplex.asOrderHom x.1 l ∈ ({0, 2, 3} : Finset (Fin 4)) from
          (stdSimplex.mem_face_iff _ _).1 hx l)) (by decide)
      · exact absurd (h0 ▸ (show stdSimplex.asOrderHom x.1 (θ.unop.toOrderHom i) ∈
          ({1, 2, 3} : Finset (Fin 4)) from (stdSimplex.mem_face_iff _ _).1 hx _)) (by decide)
    rw [if_neg fun ⟨_, hl⟩ => hne _ hl, if_neg fun ⟨_, hl⟩ => hne _ hl]
  · rw [if_pos ⟨i, h1⟩, if_pos ⟨_, h1⟩]

/-- The map out of the product with two triangles given by two prisms which agree on the common
side. -/
def desc : uliftFunctor.{v, u}.obj (S ⊗ twoTriangles.{u}) ⟶ X where
  app n := ↾fun p => (σ (side p.down.2)).app n (ULift.up p.down.1, collapse p.down.2)
  naturality n m θ := by
    ext p
    exact app_side_naturality σ h θ (ULift.up p.down.1) p.down.2

/-- The map restricts to the prism `k` on the triangle `k`. -/
theorem desc_app_triangle {n : SimplexCategoryᵒᵖ} (s : S.obj n)
    (x : (Δ[2] : SSet.{u}).obj n) :
    (desc σ h).app n (ULift.up (s, (triangle k).app n x)) =
      (σ k).app n (ULift.up s, stdSimplex.objEquiv.symm (stdSimplex.objEquiv x)) :=
  app_side_triangle k σ h (ULift.up s) x

/-- The restriction to the slice at a corner of the triangle `k`. -/
theorem map_slice_desc (j : Fin 3) :
    uliftFunctor.{v, u}.map (lift (𝟙 S) (SSet.const (corner k j))) ≫ desc σ h =
      lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm j)) ≫ σ k := by
  ext n s
  exact desc_app_triangle k σ h s.down
    ((Δ[2] : SSet.{u}).map (SimplexCategory.const n.unop ⦋0⦌ 0).op
      (stdSimplex.obj₀Equiv.symm j))

/-- The value on the edge of the product over a vertex and along the image of an edge of the
triangle `k`. -/
theorem desc_app_edge (s : S _⦋0⦌) {a b : Fin 3} (hab : a ≤ b) :
    (desc σ h).app _ (ULift.up (S.σ 0 s, (triangle k).app _ (stdSimplex.edge 2 a b hab))) =
      SSet.yonedaEquiv (lift (SSet.const (ULift.up s)) (𝟙 Δ[1]) ≫
        uliftFunctor.{v, u}.obj S ◁ SSet.yonedaEquiv.symm (stdSimplex.edge 2 a b hab) ≫ σ k) := by
  rw [desc_app_triangle]
  refine congrArg ((σ k).app _) (Prod.ext (congrArg ULift.up ?_) ?_)
  · exact congrArg (fun f : ⦋1⦌ ⟶ ⦋0⦌ => S.map f.op s) (Subsingleton.elim _ _)
  · exact stdSimplex.ext _ _ fun i => rfl

end twoTriangles

end InfinityCat
