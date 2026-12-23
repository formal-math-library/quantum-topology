import Canon.Lemmas.FoundationalLemmas.CoCartesianSlice.SimplexUnder
import Canon.Lemmas.InfinityCat.Boundary

/-!
# The slices under a vertex and under an edge

An `n`-simplex of the slice under a vertex is an `(n + 1)`-simplex with that first vertex, and
an `n`-simplex of the slice under an edge is an `(n + 2)`-simplex with that first edge.  For an
edge `f : c₁ ⟶ c₂` and a map `p : C ⟶ D` this file defines the map
`C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}`.

## Main definitions and results

* `FoundationalLemmas.CoCartesianSlice.leg₀`, `leg₁`: the simplices of `C`.
* `FoundationalLemmas.CoCartesianSlice.sliceMap`: the map of slices.
-/

open CategoryTheory MonoidalCategory Limits Simplicial Opposite
open AugmentedSimplexCategory (inl' inr' tensorObjOf)

universe u

noncomputable section

namespace FoundationalLemmas.CoCartesianSlice

/-- Ordinals of equal lengths are isomorphic by the identity on the vertices. -/
def castIso {a b : SimplexCategory} (h : a.len = b.len) : a ≅ b where
  hom := SimplexCategory.Hom.mk ⟨fun i ↦ i.cast (by rw [h]), fun _ _ hij ↦ hij⟩
  inv := SimplexCategory.Hom.mk ⟨fun i ↦ i.cast (by rw [h]), fun _ _ hij ↦ hij⟩
  hom_inv_id := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))
  inv_hom_id := SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ ↦ rfl))

/-- `[n + 1]` is the ordinal sum of a point and `[n]`. -/
def sum₀ (n : SimplexCategory) : ⦋n.len + 1⦌ ≅ tensorObjOf ⦋0⦌ n :=
  castIso (by simp)

/-- `[n + 2]` is the ordinal sum of an edge and `[n]`. -/
def sum₁ (n : SimplexCategory) : ⦋n.len + 2⦌ ≅ tensorObjOf ⦋1⦌ n :=
  castIso (by change n.len + 2 = 1 + n.len + 1; omega)

/-- The extension of a map of simplices by a first vertex. -/
def extend₀ {n' n : SimplexCategory} (θ : n' ⟶ n) : ⦋n'.len + 1⦌ ⟶ ⦋n.len + 1⦌ :=
  (sum₀ n').hom ≫ joinHom (𝟙 ⦋0⦌) θ ≫ (sum₀ n).inv

/-- The extension of a map of simplices by a first edge. -/
def extend₁ {n' n : SimplexCategory} (θ : n' ⟶ n) : ⦋n'.len + 2⦌ ⟶ ⦋n.len + 2⦌ :=
  (sum₁ n').hom ≫ joinHom (𝟙 ⦋1⦌) θ ≫ (sum₁ n).inv

/-- The added vertex is kept. -/
theorem extend₀_zero {n' n : SimplexCategory} (θ : n' ⟶ n) :
    (extend₀ θ).toOrderHom 0 = 0 := by
  refine Fin.ext ?_
  exact joinHom_inl (𝟙 ⦋0⦌) θ (0 : Fin 1) ((sum₀ n').hom.toOrderHom 0) rfl

/-- The other vertices are moved by the map. -/
theorem extend₀_succ {n' n : SimplexCategory} (θ : n' ⟶ n) (i : Fin (n'.len + 1)) :
    (extend₀ θ).toOrderHom i.succ = (θ.toOrderHom i).succ := by
  refine Fin.ext ((joinHom_inr (𝟙 ⦋0⦌) θ i ((sum₀ n').hom.toOrderHom i.succ) ?_).trans ?_)
  · change (i : ℕ) + 1 = 0 + 1 + i
    omega
  · change 0 + 1 + (θ.toOrderHom i : ℕ) = (θ.toOrderHom i : ℕ) + 1
    omega

/-- The first added vertex is kept. -/
theorem extend₁_zero {n' n : SimplexCategory} (θ : n' ⟶ n) :
    (extend₁ θ).toOrderHom 0 = 0 := by
  refine Fin.ext ?_
  exact joinHom_inl (𝟙 ⦋1⦌) θ (0 : Fin 2) ((sum₁ n').hom.toOrderHom 0) rfl

/-- The second added vertex is kept. -/
theorem extend₁_one {n' n : SimplexCategory} (θ : n' ⟶ n) :
    (extend₁ θ).toOrderHom 1 = 1 := by
  refine Fin.ext ?_
  exact (joinHom_inl (𝟙 ⦋1⦌) θ (1 : Fin 2) ((sum₁ n').hom.toOrderHom 1) rfl).trans rfl

/-- The other vertices are moved by the map. -/
theorem extend₁_succ {n' n : SimplexCategory} (θ : n' ⟶ n) (i : Fin (n'.len + 1)) :
    (extend₁ θ).toOrderHom i.succ.succ = (θ.toOrderHom i).succ.succ := by
  refine Fin.ext ((joinHom_inr (𝟙 ⦋1⦌) θ i ((sum₁ n').hom.toOrderHom i.succ.succ) ?_).trans ?_)
  · change (i : ℕ) + 1 + 1 = 1 + 1 + i
    omega
  · change 1 + 1 + (θ.toOrderHom i : ℕ) = (θ.toOrderHom i : ℕ) + 1 + 1
    omega

/-- Extending a face map by a first edge gives a face map. -/
theorem extend₁_δ {n : ℕ} (i : Fin (n + 2)) :
    extend₁ (SimplexCategory.δ i) = SimplexCategory.δ (i.succ.succ : Fin (n + 4)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  induction j using Fin.cases with
  | zero => exact (extend₁_zero _).trans (Fin.succ_succAbove_zero i.succ).symm
  | succ j =>
    induction j using Fin.cases with
    | zero =>
      exact (extend₁_one _).trans (by
        change _ = i.succ.succ.succAbove (Fin.succ 0)
        rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_zero]; rfl)
    | succ j =>
      exact (extend₁_succ _ j).trans (by
        change (i.succAbove j).succ.succ = i.succ.succ.succAbove j.succ.succ
        rw [Fin.succ_succAbove_succ, Fin.succ_succAbove_succ])

/-- Extending a face map by a first vertex gives a face map. -/
theorem extend₀_δ {n : ℕ} (i : Fin (n + 2)) :
    extend₀ (SimplexCategory.δ i) = SimplexCategory.δ (i.succ : Fin (n + 3)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun j ↦ ?_))
  induction j using Fin.cases with
  | zero => exact (extend₀_zero _).trans (Fin.succ_succAbove_zero i).symm
  | succ j =>
    exact (extend₀_succ _ j).trans (by
      change (i.succAbove j).succ = i.succ.succAbove j.succ
      rw [Fin.succ_succAbove_succ])

/-- The edge from the vertex `0` to the vertex `1`. -/
def firstEdge (n : ℕ) : ⦋1⦌ ⟶ ⦋n + 2⦌ :=
  SimplexCategory.mkOfLe 0 1 (Fin.zero_le _)

/-- The inclusion of the first edge into the ordinal sum. -/
theorem inl'_sum₁ (n : SimplexCategory) : inl' ⦋1⦌ n ≫ (sum₁ n).inv = firstEdge n.len := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  change ((inl' ⦋1⦌ n).toOrderHom i : ℕ) = _
  rw [AugmentedSimplexCategory.inl'_eval]
  fin_cases i <;> rfl

/-- The inclusion of the first vertex into the ordinal sum. -/
theorem inl'_sum₀ (n : SimplexCategory) :
    inl' ⦋0⦌ n ≫ (sum₀ n).inv = SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0 := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  change ((inl' ⦋0⦌ n).toOrderHom i : ℕ) = _
  rw [AugmentedSimplexCategory.inl'_eval]
  fin_cases i
  rfl

/-- Restricting from the first edge to its source is the face that omits the vertex `1`. -/
theorem sum₀_joinHom_δ (n : SimplexCategory) :
    (sum₀ n).hom ≫ joinHom (SimplexCategory.δ (1 : Fin 2)) (𝟙 n) ≫ (sum₁ n).inv =
      SimplexCategory.δ (1 : Fin (n.len + 3)) := by
  refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i ↦ Fin.ext ?_))
  induction i using Fin.cases with
  | zero =>
    refine (joinHom_inl (SimplexCategory.δ (1 : Fin 2)) (𝟙 n) (0 : Fin 1)
      ((sum₀ n).hom.toOrderHom 0) rfl).trans ?_
    rfl
  | succ i =>
    refine (joinHom_inr (SimplexCategory.δ (1 : Fin 2)) (𝟙 n) i
      ((sum₀ n).hom.toOrderHom i.succ) (by change (i : ℕ) + 1 = 0 + 1 + i; omega)).trans ?_
    change 1 + 1 + (i : ℕ) =
      ((1 : Fin (n.len + 3)).succAbove i.succ : ℕ)
    rw [show (1 : Fin (n.len + 3)) = Fin.succ 0 from rfl, Fin.succ_succAbove_succ,
      Fin.succAbove_zero]
    simp
    omega

variable {C : SSet.{u}}

section Edge

variable (r : Δ[1] ⟶ C) {n : SimplexCategory}

/-- The simplex of `C` of a simplex of the slice under an edge. -/
def leg₁ (η : (SSet.sliceUnder r).obj (op n)) : C _⦋n.len + 2⦌ :=
  C.map (sum₁ n).hom.op (simplex r η)

/-- The first edge of the simplex is the edge. -/
theorem map_firstEdge_leg₁ (η : (SSet.sliceUnder r).obj (op n)) :
    C.map (firstEdge n.len).op (leg₁ r η) = SSet.yonedaEquiv r := by
  rw [leg₁, ← Functor.map_comp_apply, ← op_comp, ← inl'_sum₁, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact map_inl_simplex r η

/-- A simplex of the slice is fixed by the simplex of `C`. -/
theorem leg₁_injective : Function.Injective (leg₁ r : (SSet.sliceUnder r).obj (op n) → _) := by
  intro η η' h
  refine simplex_injective r ?_
  have h' := congrArg (C.map (sum₁ n).inv.op) h
  simpa only [leg₁, ← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
    Functor.map_id_apply] using h'

/-- A simplex of `C` with the given first edge gives a simplex of the slice. -/
def ofLeg₁ (s : C _⦋n.len + 2⦌) (hs : C.map (firstEdge n.len).op s = SSet.yonedaEquiv r) :
    (SSet.sliceUnder r).obj (op n) :=
  ofSimplex r (C.map (sum₁ n).inv.op s) (by
    rw [← Functor.map_comp_apply, ← op_comp, inl'_sum₁, hs])

/-- The simplex of the simplex made from it. -/
theorem leg₁_ofLeg₁ (s : C _⦋n.len + 2⦌)
    (hs : C.map (firstEdge n.len).op s = SSet.yonedaEquiv r) : leg₁ r (ofLeg₁ r s hs) = s := by
  rw [leg₁, ofLeg₁, simplex_ofSimplex, ← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id,
    op_id, Functor.map_id_apply]

/-- The simplices of `C` are natural. -/
theorem leg₁_map {n' : SimplexCategory} (θ : n' ⟶ n) (η : (SSet.sliceUnder r).obj (op n)) :
    leg₁ r ((SSet.sliceUnder r).map θ.op η) = C.map (extend₁ θ).op (leg₁ r η) := by
  rw [leg₁, leg₁, simplex_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
    ← op_comp]
  simp [extend₁]

end Edge

section Vertex

variable (r : Δ[0] ⟶ C) {n : SimplexCategory}

/-- The simplex of `C` of a simplex of the slice under a vertex. -/
def leg₀ (η : (SSet.sliceUnder r).obj (op n)) : C _⦋n.len + 1⦌ :=
  C.map (sum₀ n).hom.op (simplex r η)

/-- The first vertex of the simplex is the vertex. -/
theorem map_first_leg₀ (η : (SSet.sliceUnder r).obj (op n)) :
    C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op (leg₀ r η) = SSet.yonedaEquiv r := by
  rw [leg₀, ← Functor.map_comp_apply, ← op_comp, ← inl'_sum₀, Category.assoc, Iso.inv_hom_id,
    Category.comp_id]
  exact map_inl_simplex r η

/-- A simplex of the slice is fixed by the simplex of `C`. -/
theorem leg₀_injective : Function.Injective (leg₀ r : (SSet.sliceUnder r).obj (op n) → _) := by
  intro η η' h
  refine simplex_injective r ?_
  have h' := congrArg (C.map (sum₀ n).inv.op) h
  simpa only [leg₀, ← Functor.map_comp_apply, ← op_comp, Iso.inv_hom_id, op_id,
    Functor.map_id_apply] using h'

/-- A simplex of `C` with the given first vertex gives a simplex of the slice. -/
def ofLeg₀ (s : C _⦋n.len + 1⦌)
    (hs : C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op s = SSet.yonedaEquiv r) :
    (SSet.sliceUnder r).obj (op n) :=
  ofSimplex r (C.map (sum₀ n).inv.op s) (by
    rw [← Functor.map_comp_apply, ← op_comp, inl'_sum₀, hs])

/-- The simplex of the simplex made from it. -/
theorem leg₀_ofLeg₀ (s : C _⦋n.len + 1⦌)
    (hs : C.map (SimplexCategory.const ⦋0⦌ ⦋n.len + 1⦌ 0).op s = SSet.yonedaEquiv r) :
    leg₀ r (ofLeg₀ r s hs) = s := by
  rw [leg₀, ofLeg₀, simplex_ofSimplex, ← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id,
    op_id, Functor.map_id_apply]

/-- The simplices of `C` are natural. -/
theorem leg₀_map {n' : SimplexCategory} (θ : n' ⟶ n) (η : (SSet.sliceUnder r).obj (op n)) :
    leg₀ r ((SSet.sliceUnder r).map θ.op η) = C.map (extend₀ θ).op (leg₀ r η) := by
  rw [leg₀, leg₀, simplex_map, ← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp,
    ← op_comp]
  simp [extend₀]

end Vertex

variable {D : SSet.{u}}

/-- Composing simplices of the slice under a vertex composes the simplices of `C`. -/
theorem leg₀_push {r : Δ[0] ⟶ C} (p : C ⟶ D) {r'' : Δ[0] ⟶ D} (e : r ≫ p = r'')
    {n : SimplexCategory} (η : (SSet.sliceUnder r).obj (op n)) :
    leg₀ r'' ((push r p e).app (op n) η) = p.app _ (leg₀ r η) :=
  (NatTrans.naturality_apply p _ _).symm

/-- Composing simplices of the slice under an edge composes the simplices of `C`. -/
theorem leg₁_push {r : Δ[1] ⟶ C} (p : C ⟶ D) {r'' : Δ[1] ⟶ D} (e : r ≫ p = r'')
    {n : SimplexCategory} (η : (SSet.sliceUnder r).obj (op n)) :
    leg₁ r'' ((push r p e).app (op n) η) = p.app _ (leg₁ r η) :=
  (NatTrans.naturality_apply p _ _).symm

/-- Restricting to the source of the edge is the face omitting the vertex `1`. -/
theorem leg₀_restrict {r : Δ[1] ⟶ C} {r' : Δ[0] ⟶ C}
    (e : SSet.stdSimplex.δ (1 : Fin 2) ≫ r = r') {n : SimplexCategory}
    (η : (SSet.sliceUnder r).obj (op n)) :
    leg₀ r' ((restrict r (SimplexCategory.δ (1 : Fin 2)) e).app (op n) η) =
      C.δ 1 (leg₁ r η) := by
  refine (congrArg (C.map (sum₀ n).hom.op) (simplex_restrict r _ e η)).trans ?_
  rw [leg₁, SimplicialObject.δ_def, ← sum₀_joinHom_δ, ← Functor.map_comp_apply,
    ← Functor.map_comp_apply, ← op_comp, ← op_comp]
  simp

/-- The source of an edge, as a map out of the point, restricts the edge. -/
theorem δ_comp_edge (f : C _⦋1⦌) :
    SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.yonedaEquiv.symm f = SSet.const (C.δ 1 f) := by
  rw [← SSet.yonedaEquiv_symm_zero]
  apply SSet.yonedaEquiv.injective
  rw [InfinityCat.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- An edge composed with a map is the edge of the image. -/
theorem edge_comp (p : C ⟶ D) (f : C _⦋1⦌) :
    SSet.yonedaEquiv.symm f ≫ p = SSet.yonedaEquiv.symm (p.app _ f) :=
  SSet.yonedaEquiv_symm_comp f p

/-- The map `C_{c₁/} ⟶ D_{p c₁/}` of slices under vertices. -/
def vertexMap (p : C ⟶ D) (f : C _⦋1⦌) :
    SSet.sliceUnderVertex (C.δ 1 f) ⟶ SSet.sliceUnderVertex (p.app _ (C.δ 1 f)) :=
  push (SSet.const (C.δ 1 f)) p (SSet.const_comp _ _)

/-- The map `D_{p f/} ⟶ D_{p c₁/}` that restricts to the source of the edge. -/
def sourceMap (p : C ⟶ D) (f : C _⦋1⦌) :
    SSet.sliceUnder (SSet.yonedaEquiv.symm (p.app _ f)) ⟶
      SSet.sliceUnderVertex (p.app _ (C.δ 1 f)) :=
  restrict (SSet.yonedaEquiv.symm (p.app _ f)) (SimplexCategory.δ (1 : Fin 2))
    ((δ_comp_edge _).trans (congrArg SSet.const (NatTrans.naturality_apply p _ f).symm))

/-- The map `C_{f/} ⟶ C_{c₁/} ×_{D_{p c₁/}} D_{p f/}` induced by the restriction to the source
of `f` and the composition with `p`. -/
def sliceMap (p : C ⟶ D) (f : C _⦋1⦌) :
    SSet.sliceUnder (SSet.yonedaEquiv.symm f) ⟶ pullback (vertexMap p f) (sourceMap p f) :=
  pullback.lift (restrict (SSet.yonedaEquiv.symm f) (SimplexCategory.δ (1 : Fin 2))
      (δ_comp_edge f))
    (push (SSet.yonedaEquiv.symm f) p (edge_comp p f)) (by
      ext ⟨n⟩ η
      refine leg₀_injective _ ?_
      refine (leg₀_push p (SSet.const_comp _ _) _).trans ((congrArg (p.app _)
        (leg₀_restrict (δ_comp_edge f) η)).trans (Eq.symm ?_))
      refine (leg₀_restrict
        ((δ_comp_edge _).trans (congrArg SSet.const (NatTrans.naturality_apply p _ f).symm))
        ((push _ p (edge_comp p f)).app (op n) η)).trans ?_
      rw [leg₁_push]
      exact (NatTrans.naturality_apply p _ _).symm)

end FoundationalLemmas.CoCartesianSlice
