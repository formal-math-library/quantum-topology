import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex

/-!
# The simplicial set of colourings of edges

The simplicial set whose `n`-simplices are the colourings by two colours of the edges of the
standard `n`-simplex, degenerate edges included.  A map of simplicial sets from `K` into it is
a colouring of the edges of `K`, so a map defined on a subcomplex extends to the whole
simplicial set, in two ways as soon as an edge lies outside the subcomplex.  Hence it is a Kan
complex in which fillers of horns are not unique: it is not the nerve of a category.
-/

open CategoryTheory SSet Simplicial Opposite HomotopicalAlgebra

namespace InfinityCat

/-- The simplicial set of colourings of edges: an `n`-simplex is a function from the monotone
maps `[1] → [n]`, the edges of the standard `n`-simplex, to `Bool`, and a monotone map
`[m] → [n]` sends it to its composite with the map induced on edges. -/
def edgeColourings : SSet.{0} where
  obj n := (⦋1⦌ ⟶ n.unop) → Bool
  map φ := ↾fun c e ↦ c (e ≫ φ.unop)

/-- The map into the simplicial set of colourings of edges given by a colouring `c` of the
edges of `K`: a simplex of `K` goes to the colours of its edges. -/
def ofColouring {K : SSet.{0}} (c : K _⦋1⦌ → Bool) : K ⟶ edgeColourings where
  app n := ↾fun x e ↦ c (K.map e.op x)
  naturality n m φ := by
    ext x
    funext e
    change c (K.map e.op (K.map φ x)) = c (K.map (e ≫ φ.unop).op x)
    rw [op_comp, Functor.map_comp_apply]
    rfl

/-- The colour that `ofColouring c` gives to an edge of `K` is its colour under `c`. -/
theorem ofColouring_app_id {K : SSet.{0}} (c : K _⦋1⦌ → Bool) (e : K _⦋1⦌) :
    (ofColouring c).app _ e (𝟙 ⦋1⦌) = c e := by
  change c (K.map (𝟙 ⦋1⦌).op e) = c e
  rw [op_id, Functor.map_id_apply]

open Classical in
/-- A map from a subcomplex `A` of `K` into the simplicial set of colourings of edges extends
to `K`, and the edges outside `A` can be given any one colour `b`. -/
theorem exists_ι_comp_eq {K : SSet.{0}} (A : K.Subcomplex)
    (σ₀ : (A : SSet.{0}) ⟶ edgeColourings) (b : Bool) :
    ∃ σ : K ⟶ edgeColourings, A.ι ≫ σ = σ₀ ∧
      ∀ e : K _⦋1⦌, e ∉ A.obj (op ⦋1⦌) → σ.app _ e (𝟙 ⦋1⦌) = b := by
  refine ⟨ofColouring fun e ↦ if h : e ∈ A.obj (op ⦋1⦌) then σ₀.app _ ⟨e, h⟩ (𝟙 ⦋1⦌) else b,
    ?_, fun e he ↦ ?_⟩
  · ext n x
    funext e
    have hx : K.map e.op x.1 ∈ A.obj (op ⦋1⦌) := A.map e.op x.2
    change (if h : K.map e.op x.1 ∈ A.obj (op ⦋1⦌) then σ₀.app _ ⟨_, h⟩ (𝟙 ⦋1⦌) else b) = _
    rw [dif_pos hx]
    have h := NatTrans.naturality_apply σ₀ e.op x
    change σ₀.app _ ⟨K.map e.op x.1, hx⟩ = edgeColourings.map e.op (σ₀.app n x) at h
    rw [h]
    change σ₀.app n x (𝟙 ⦋1⦌ ≫ e) = _
    rw [Category.id_comp]
    rfl
  · rw [ofColouring_app_id, dif_neg he]

open modelCategoryQuillen in
/-- The simplicial set of colourings of edges is a Kan complex: every horn has a filler. -/
instance : KanComplex edgeColourings := by
  refine (isFibrant_iff _).2 ⟨?_⟩
  rw [fibrations_eq]
  intro _ _ _ hf
  simp only [J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  refine ⟨fun {t _} _ ↦ ?_⟩
  obtain ⟨σ, hσ, -⟩ := exists_ι_comp_eq Λ[n + 1, i] t false
  exact ⟨⟨{ l := σ, fac_left := hσ, fac_right := by subsingleton }⟩⟩

/-- In the simplicial set of colourings of edges every horn `Λ[2, 0]` has two different
fillers: the colour of the edge from the vertex `1` to the vertex `2`, which is not in the horn,
is free. -/
theorem exists_horn_two_zero_fillers_ne (σ₀ : (Λ[2, 0] : SSet.{0}) ⟶ edgeColourings) :
    ∃ σ σ' : Δ[2] ⟶ edgeColourings,
      Λ[2, 0].ι ≫ σ = σ₀ ∧ Λ[2, 0].ι ≫ σ' = σ₀ ∧ σ ≠ σ' := by
  have he : stdSimplex.objEquiv.symm (SimplexCategory.δ (0 : Fin 3)) ∉
      (Λ[2, 0] : (Δ[2] : SSet.{0}).Subcomplex).obj (op ⦋1⦌) := by
    rw [mem_horn_iff, not_not, stdSimplex.coe_asOrderHom_objEquiv_symm, SimplexCategory.coe_δ,
      Fin.range_succAbove, Set.compl_union_self]
  obtain ⟨σ, hσ, h⟩ := exists_ι_comp_eq Λ[2, 0] σ₀ false
  obtain ⟨σ', hσ', h'⟩ := exists_ι_comp_eq Λ[2, 0] σ₀ true
  refine ⟨σ, σ', hσ, hσ', fun hσσ' ↦ ?_⟩
  have h1 := h _ he
  rw [hσσ', h' _ he] at h1
  exact Bool.noConfusion h1

end InfinityCat
