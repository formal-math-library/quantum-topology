import Canon.Lemmas.IntegralTransform.Surface.Diagram
import Canon.InfinityCat.FinPointed

/-!
# The pieces of a chain of simplices of bordisms

A chain of simplices of bordisms, each pulled back from the one before along an operator and with
its entries joined along a pointed map, gives a diagram of spaces on its entries: the entry `r`
over the interval from the `l`-th to the `b`-th simplex is the piece of the `l`-th simplex from
its first cut to the cut that becomes the first one of the `b`-th, of the entries that go to `r`.
The diagram is strictly compatible with selection of simplices of the chain.

## Main definitions

* `IntegralTransform.Surface.BordChain n V`: chains of simplices over the pointed sets `V`.
* `IntegralTransform.Surface.ChainEntry V`: the entries over the intervals of a chain.
* `IntegralTransform.Surface.BordChain.pieces`: the diagram of spaces.
-/

universe w

open CategoryTheory HigherBord Set Opposite InfinityCat
open scoped Simplicial

noncomputable section

namespace IntegralTransform.Surface

/-- A larger set of entries gives a larger piece. -/
theorem piece_mono_entries {n m l : ℕ} {K : Fin 1 → ℕ} (p : StablePBordTuple n 1 m K l)
    {S S' : Set (Fin m)} (h : S ⊆ S') (i j : Fin (K 0 + 1)) : piece p S i j ⊆ piece p S' i j :=
  inter_subset_inter_left _ (biUnion_subset_biUnion_left h)

/-- A pointed map as a map of the sets with the base point in front. -/
def pointedFun {m k : ℕ} (α : Fin m → Option (Fin k)) : Fin (m + 1) → Fin (k + 1) :=
  Fin.cases 0 fun i => (α i).elim 0 Fin.succ

/-- The entries over the intervals `l ≤ b` of a chain of pointed sets. -/
structure ChainEntry {N : ℕ} (V : Fin (N + 1) ⥤ FinPtd.{w}) where
  /-- The first index. -/
  first : Fin (N + 1)
  /-- The last index. -/
  last : Fin (N + 1)
  /-- The indices are in order. -/
  le : first ≤ last
  /-- An entry at the last index. -/
  entry : Fin (V.obj last).card

namespace ChainEntry

variable {N M : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}}

/-- An entry lies below another if its interval lies in that of the other and it goes to it. -/
instance instPreorder : Preorder (ChainEntry V) where
  le x y := y.first ≤ x.first ∧ ∃ h : x.last ≤ y.last, V.map (homOfLE h) x.entry = some y.entry
  le_refl x := ⟨le_rfl, le_rfl, congrFun (V.map_id x.last) x.entry⟩
  le_trans x y z := fun ⟨h₁, h, e⟩ ⟨h₁', h', e'⟩ => ⟨h₁'.trans h₁, h.trans h',
    (congrFun (V.map_comp (homOfLE h) (homOfLE h')) x.entry).trans
      ((congrArg (·.bind (V.map (homOfLE h'))) e).trans e')⟩

/-- The entries of the pointed set at the first index that go to an entry. -/
def sel (x : ChainEntry V) : Set (Fin (V.obj x.first).card) :=
  {β | V.map (homOfLE x.le) β = some x.entry}

/-- An entry of the chain selected by a monotone map, as an entry of the chain. -/
def select (h : Fin (M + 1) →o Fin (N + 1)) :
    ChainEntry (h.monotone.functor ⋙ V) →o ChainEntry V where
  toFun x := ⟨h x.first, h x.last, h.monotone x.le, x.entry⟩
  monotone' _ _ := fun ⟨h₁, h₂, e⟩ => ⟨h.monotone h₁, h.monotone h₂, e⟩

/-- Entries that go to an entry go to every entry above it. -/
theorem sel_map {x y : ChainEntry V} (h : x ≤ y) {β : Fin (V.obj y.first).card}
    {γ : Fin (V.obj x.first).card} (hβ : V.map (homOfLE h.1) β = some γ) (hγ : γ ∈ x.sel) :
    β ∈ y.sel := by
  obtain ⟨h₂, e⟩ := h.2
  show V.map (homOfLE y.le) β = some y.entry
  rw [show homOfLE y.le = homOfLE h.1 ≫ homOfLE x.le ≫ homOfLE h₂ from rfl, V.map_comp, V.map_comp]
  show (V.map (homOfLE h.1) β).bind (fun γ => (V.map (homOfLE x.le) γ).bind _) = _
  rw [hβ]
  show (V.map (homOfLE x.le) γ).bind _ = _
  rw [hγ]
  exact e

end ChainEntry

/-- A chain of simplices of bordisms over a chain of pointed sets: the operators between the
dimensions and, at every index, a simplex with as many cuts as its dimension, every simplex being
pulled back from the earlier ones with the entries joined. -/
structure BordChain (n : ℕ) {N : ℕ} (V : Fin (N + 1) ⥤ FinPtd.{w}) where
  /-- The dimensions and the operators. -/
  cells : Fin (N + 1) ⥤ SimplexCategoryᵒᵖ
  /-- The simplices. -/
  tuple : ∀ i, StablePBordTuple n 1 (V.obj i).card (fun _ => (cells.obj i).unop.len)
    (cells.obj i).unop.len
  /-- A later simplex is pulled back from an earlier one and pushed forward. -/
  compat : ∀ {i j : Fin (N + 1)} (h : i ≤ j), tuple j =
    (((tuple i).reindex fun _ => (cells.map (homOfLE h)).unop.toOrderHom).spatial
      (cells.map (homOfLE h)).unop.toOrderHom).gamma
      (pointedFun (V.map (homOfLE h)))

namespace BordChain

variable {n N M : ℕ} {V : Fin (N + 1) ⥤ FinPtd.{w}} (C : BordChain n V)

/-- The chain of the selected simplices. -/
def select (h : Fin (M + 1) →o Fin (N + 1)) : BordChain n (h.monotone.functor ⋙ V) where
  cells := h.monotone.functor ⋙ C.cells
  tuple i := C.tuple (h i)
  compat hij := C.compat (h.monotone hij)

/-- The dimensions as a functor on the entries. -/
def firstCell : ChainEntry V ⥤ SimplexCategory where
  obj x := (C.cells.obj x.first).unop
  map φ := (C.cells.map (homOfLE (leOfHom φ).1)).unop
  map_id x := by
    rw [show homOfLE (leOfHom (𝟙 x)).1 = 𝟙 x.first from rfl, C.cells.map_id]
    rfl
  map_comp {x y z} φ ψ := by
    rw [show homOfLE (leOfHom (φ ≫ ψ)).1 = homOfLE (leOfHom ψ).1 ≫ homOfLE (leOfHom φ).1 from rfl,
      C.cells.map_comp]
    rfl

/-- The cuts of the piece at an entry. -/
def cuts (x : ChainEntry V) : CutInterval (C.cells.obj x.first).unop.len :=
  ⟨(OrderDual.toDual 0, (C.cells.map (homOfLE x.le)).unop.toOrderHom 0), Fin.zero_le _⟩

/-- The space at an entry. -/
def subset (x : ChainEntry V) : Set (TotalInf 1 (C.cells.obj x.first).unop.len) :=
  pieceAt (C.tuple x.first) x.sel (C.cuts x, Over.mk (𝟙 _))

/-- Membership of the space at an entry. -/
theorem mem_subset {x : ChainEntry V} {z : TotalInf 1 (C.cells.obj x.first).unop.len} :
    z ∈ C.subset x ↔ z ∈ piece (C.tuple x.first) x.sel 0
      ((C.cells.map (homOfLE x.le)).unop.toOrderHom 0) := by
  show TotalInf.map _ z ∈ piece _ _ _ _ ↔ _
  rw [show TotalInf.map (Over.mk (𝟙 (⦋(C.cells.obj x.first).unop.len⦌ : SimplexCategory))).hom.toOrderHom
      z = z from Prod.ext rfl (Prod.ext rfl (ExtSimplex.map_id z.2.2))]
  rfl

/-- The operators of the chain carry the space at an entry into the spaces above it. -/
theorem mapsTo_subset {x y : ChainEntry V} (φ : x ⟶ y) :
    MapsTo ((C.firstCell ⋙ totalFunctor).map φ) (C.subset x) (C.subset y) := by
  intro (z : TotalInf 1 (C.cells.obj x.first).unop.len) (hz : z ∈ C.subset x)
  have h := leOfHom φ
  obtain ⟨h₂, -⟩ := h.2
  have hz' := C.mem_subset.1 hz
  rw [C.compat h.1, piece_gamma, piece_spatial, mem_preimage, piece_reindex] at hz'
  refine C.mem_subset.2 ?_
  refine piece_mono (C.tuple y.first) y.sel (Fin.zero_le _) ?_
    (piece_mono_entries (C.tuple y.first) ?_ _ _ hz')
  · show (C.cells.map (homOfLE h.1)).unop.toOrderHom
        ((C.cells.map (homOfLE x.le)).unop.toOrderHom 0) ≤
      (C.cells.map (homOfLE y.le)).unop.toOrderHom 0
    rw [show homOfLE y.le = homOfLE h.1 ≫ homOfLE x.le ≫ homOfLE h₂ from rfl, C.cells.map_comp,
      C.cells.map_comp]
    exact (C.cells.map (homOfLE h.1)).unop.toOrderHom.monotone
      ((C.cells.map (homOfLE x.le)).unop.toOrderHom.monotone (Fin.zero_le _))
  · rintro β ⟨γ, hγ, e⟩
    refine ChainEntry.sel_map h ?_ hγ
    change (V.map (homOfLE h.1) β).elim 0 Fin.succ = γ.succ at e
    cases hV : V.map (homOfLE h.1) β with
    | none => rw [hV] at e; exact absurd e.symm (Fin.succ_ne_zero γ)
    | some c => rw [hV] at e; exact congrArg some (Fin.succ_injective _ e)

/-- **The diagram of spaces of a chain.** -/
def pieces : ChainEntry V ⥤ TopCat.{0} :=
  subspaceFunctor (C.firstCell ⋙ totalFunctor) C.subset C.mapsTo_subset

/-- Selection of simplices selects the spaces. -/
theorem pieces_select (h : Fin (M + 1) →o Fin (N + 1)) :
    (C.select h).pieces = (ChainEntry.select h).monotone.functor ⋙ C.pieces :=
  rfl

end BordChain

end IntegralTransform.Surface
