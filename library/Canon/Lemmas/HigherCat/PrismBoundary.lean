import Canon.Lemmas.HigherCat.SpineSpace

/-!
# A diagram with two directions whose Segal maps depend on the second index

The boundary of the prism `Δ[2] × Δ[1]` is regarded as a diagram of sets with two directions:
at `(k, l)` it has the pairs of a `k`-simplex `y` of `Δ[2]` and an `l`-simplex `t` of `Δ[1]`
with `y` in the boundary of `Δ[2]` or `t` constant. Its row at the second index `0` is two
copies of `Δ[2]`, which is strict Segal; its row at the second index `1` contains a copy of the
boundary of `Δ[2]`, in which the two edges `0 → 1 → 2` are the spine of no triangle. With
discrete levels, its Segal maps in the first direction are therefore weak homotopy equivalences
at the second index `0`, and the second Segal map at the second index `1` is not one.

## Main definitions and results

* `HigherCat.prismBoundary`: the boundary of the prism, as a functor of two simplices.
* `HigherCat.isWeakEquivalence_strictSegalMap_prismBoundary_zero`,
  `HigherCat.not_isWeakEquivalence_strictSegalMap_prismBoundary_one`: its Segal maps at the
  second indices `0` and `1`.
-/

open CategoryTheory Simplicial Opposite

namespace HigherCat

/-- The boundary of the prism `Δ[2] × Δ[1]`, as a functor of two simplices: at `(k, l)` the
pairs of a `k`-simplex `y` of `Δ[2]` and an `l`-simplex `t` of `Δ[1]` such that `y` lies in the
boundary of `Δ[2]`, that is, is not surjective, or `t` is constant. A pair of maps of simplices
acts by restriction along the first on `y` and along the second on `t`. -/
def prismBoundary : (Fin 2 → SimplexCategory)ᵒᵖ ⥤ Type where
  obj K := {p : (K.unop 0 ⟶ ⦋2⦌) × (K.unop 1 ⟶ ⦋1⦌) //
    Function.Surjective p.1.toOrderHom → ∀ x x', p.2.toOrderHom x = p.2.toOrderHom x'}
  map {K K'} φ := ↾fun p => ⟨(φ.unop 0 ≫ p.1.1, φ.unop 1 ≫ p.1.2), fun h x x' =>
    p.2 (fun b => (h b).elim fun a ha => ⟨(φ.unop 0).toOrderHom a, ha⟩) _ _⟩
  map_id K := by
    ext p <;> rfl
  map_comp φ ψ := by
    ext p <;> rfl

namespace prismBoundary

variable (K : Fin 2 → SimplexCategory)

/-- The row of the boundary of the prism at the entry `K 1` in the second direction: the
simplicial set of the pairs `(y, t)` with `t` a simplex of `Δ[1]` of shape `K 1`, on which maps
of simplices act through `y`. -/
abbrev row : SSet.{0} :=
  (sliceFunctor 0 K).op ⋙ prismBoundary

variable {K} {M : SimplexCategory}

/-- The simplex of `Δ[2]` of an element of a row. -/
def row.fst (p : (row K).obj (op M)) : M ⟶ ⦋2⦌ :=
  p.1.1

/-- The simplex of `Δ[1]` of an element of a row. -/
def row.snd (p : (row K).obj (op M)) : K 1 ⟶ ⦋1⦌ :=
  p.1.2

/-- The element of a row with given simplices of `Δ[2]` and `Δ[1]`. -/
def row.mk (y : M ⟶ ⦋2⦌) (t : K 1 ⟶ ⦋1⦌)
    (h : Function.Surjective y.toOrderHom → ∀ x x', t.toOrderHom x = t.toOrderHom x') :
    (row K).obj (op M) :=
  ⟨(y, t), h⟩

/-- Two elements of a row of the boundary of the prism with the same simplex of `Δ[2]` and the same
simplex of `Δ[1]` are equal. -/
theorem row.ext {p q : (row K).obj (op M)} (h₁ : row.fst p = row.fst q)
    (h₂ : row.snd p = row.snd q) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- A map of simplices acts on the simplex of `Δ[2]` of an element of a row by composition. -/
theorem row.fst_map {M' : SimplexCategory} (f : M ⟶ M') (p : (row K).obj (op M')) :
    row.fst ((row K).map f.op p) = f ≫ row.fst p :=
  rfl

/-- A map of simplices does not change the simplex of `Δ[1]` of an element of a row. -/
theorem row.snd_map {M' : SimplexCategory} (f : M ⟶ M') (p : (row K).obj (op M')) :
    row.snd ((row K).map f.op p) = row.snd p :=
  Category.id_comp _

/-- An element of a row is determined by its spine. -/
theorem row.spine_injective (K : Fin 2 → SimplexCategory) (m : ℕ) :
    Function.Injective ((row K).spine m) := fun p q h => by
  have hv : ∀ i : Fin (m + 1), (row K).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op p =
      (row K).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ i).op q := fun i => by
    rw [← SSet.spine_vertex, ← SSet.spine_vertex, h]
  refine row.ext (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_))) ?_
  · exact congrArg (fun r => (row.fst r).toOrderHom 0) (hv i)
  · have := congrArg row.snd (hv 0)
    rwa [row.snd_map, row.snd_map] at this

/-- The simplices of `Δ[1]` of the vertices of a path in a row are all equal. -/
theorem row.snd_vertex (K : Fin 2 → SimplexCategory) {m : ℕ} (π : (row K).Path m)
    (i : Fin (m + 1)) : row.snd (π.vertex i) = row.snd (π.vertex 0) := by
  induction i using Fin.induction with
  | zero => rfl
  | succ i ih =>
    rw [← ih, ← π.arrow_tgt i, ← π.arrow_src i]
    exact (row.snd_map _ _).trans (row.snd_map _ _).symm

/-- In a row all of whose simplices of `Δ[1]` are constant, every path is a spine. -/
theorem row.spine_surjective (K : Fin 2 → SimplexCategory)
    (hK : ∀ (t : K 1 ⟶ ⦋1⦌) (x x' : Fin ((K 1).len + 1)), t.toOrderHom x = t.toOrderHom x')
    (m : ℕ) : Function.Surjective ((row K).spine m) := fun π => by
  have hs : ∀ i : Fin m, (row.fst (π.arrow i)).toOrderHom 0 =
      (row.fst (π.vertex i.castSucc)).toOrderHom 0 := fun i =>
    congrArg (fun r => (row.fst r).toOrderHom 0) (π.arrow_src i)
  have ht : ∀ i : Fin m, (row.fst (π.arrow i)).toOrderHom 1 =
      (row.fst (π.vertex i.succ)).toOrderHom 0 := fun i =>
    congrArg (fun r => (row.fst r).toOrderHom 0) (π.arrow_tgt i)
  let y : ⦋m⦌ ⟶ ⦋2⦌ := SimplexCategory.Hom.mk
    ⟨fun i => (row.fst (π.vertex i)).toOrderHom 0, Fin.monotone_iff_le_succ.2 fun i => by
      rw [← hs i, ← ht i]
      exact (row.fst (π.arrow i)).toOrderHom.monotone (Fin.zero_le 1)⟩
  refine ⟨row.mk y (row.snd (π.vertex 0)) fun _ => hK _, SSet.Path.ext (funext fun i => ?_)
    (funext fun i => ?_)⟩
  · rw [SSet.spine_vertex]
    exact row.ext (SimplexCategory.Hom.ext_zero_left _ _ rfl)
      ((row.snd_map _ _).trans (row.snd_vertex K π i).symm)
  · rw [SSet.spine_arrow]
    refine row.ext (SimplexCategory.Hom.ext_one_left _ _ (hs i).symm (ht i).symm)
      ((row.snd_map _ _).trans ?_)
    rw [← row.snd_vertex K π i.castSucc, ← π.arrow_src i]
    exact row.snd_map (SimplexCategory.δ 1) (π.arrow i)

/-- In a row with a simplex `t` of `Δ[1]` that is not constant, the path of the two edges
`0 → 1 → 2` of `Δ[2]`, each paired with `t`, is the spine of no element: the triangle of
`Δ[2]` with these edges is not in its boundary. -/
theorem row.not_surjective_spine_two (K : Fin 2 → SimplexCategory) (t : K 1 ⟶ ⦋1⦌)
    {x x' : Fin ((K 1).len + 1)} (ht : t.toOrderHom x ≠ t.toOrderHom x') :
    ¬ Function.Surjective ((row K).spine 2) := fun H => by
  have h₀ : ∀ y : ⦋0⦌ ⟶ ⦋2⦌, ¬ Function.Surjective y.toOrderHom := fun y h =>
    absurd (Fintype.card_le_of_surjective _ h) (by decide)
  have h₁ : ∀ y : ⦋1⦌ ⟶ ⦋2⦌, ¬ Function.Surjective y.toOrderHom := fun y h =>
    absurd (Fintype.card_le_of_surjective _ h) (by decide)
  obtain ⟨e, he⟩ := H
    { vertex := fun i => row.mk (SimplexCategory.const ⦋0⦌ ⦋2⦌ i) t fun h => absurd h (h₀ _)
      arrow := fun i => row.mk (SimplexCategory.mkOfSucc i) t fun h => absurd h (h₁ _)
      arrow_src := fun i => row.ext (SimplexCategory.δ_one_mkOfSucc i) (row.snd_map _ _)
      arrow_tgt := fun i => row.ext (SimplexCategory.δ_zero_mkOfSucc i) (row.snd_map _ _) }
  have hv : ∀ i : Fin 3, (row.fst e).toOrderHom i = i := fun i =>
    congrArg (fun r => (row.fst r).toOrderHom 0)
      (((row K).spine_vertex 2 e i).symm.trans (SSet.Path.congr_vertex he i))
  have hs : row.snd e = t :=
    (row.snd_map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0) e).symm.trans (congrArg row.snd
      (((row K).spine_vertex 2 e 0).symm.trans (SSet.Path.congr_vertex he 0)))
  exact ht (hs ▸ e.2 (fun b => ⟨b, hv b⟩) x x')

end prismBoundary

/-- With discrete levels, the Segal maps in the first direction of the boundary of the prism
at the second index `0` are weak homotopy equivalences. -/
theorem isWeakEquivalence_strictSegalMap_prismBoundary_zero (k : ℕ) (hk : 0 < k) :
    IsWeakEquivalence (strictSegalMap
      (NUpleSimplicialSpace.slice (prismBoundary ⋙ discrete) 0 (zeroIndex 2)) k) :=
  (isWeakEquivalence_strictSegalMap_comp_discrete_iff k (prismBoundary.row (zeroIndex 2)) hk).2
    ⟨prismBoundary.row.spine_injective _ k, prismBoundary.row.spine_surjective _
      (fun _ x x' => congrArg _ (Subsingleton.elim (α := Fin 1) x x')) k⟩

/-- With discrete levels, the second Segal map in the first direction of the boundary of the
prism at the second index `1` is not a weak homotopy equivalence. -/
theorem not_isWeakEquivalence_strictSegalMap_prismBoundary_one :
    ¬ IsWeakEquivalence (strictSegalMap
      (NUpleSimplicialSpace.slice (prismBoundary ⋙ discrete) 0 fun _ => ⦋1⦌) 2) :=
  fun h => prismBoundary.row.not_surjective_spine_two (fun _ => ⦋1⦌) (𝟙 ⦋1⦌)
    (x := 0) (x' := 1) (by decide)
    ((isWeakEquivalence_strictSegalMap_comp_discrete_iff 2
      (prismBoundary.row fun _ => ⦋1⦌) (by decide)).1 h).2

end HigherCat
