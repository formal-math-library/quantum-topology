import Canon.Lemmas.Hyperbolic.SiteCells.OrderedTetrahedra
import Canon.Published2.OrderComplex
import Mathlib.Data.Fintype.Sort

/-!
# Flags of cells and the order complex

The strictly increasing sequences of `k + 1` cells of a system of sites, for `k = 3` its ordered
tetrahedra, are the simplices of dimension `k` of the order complex of the set of cells.

## Main results

* `Published3.Links.SiteTetrahedra.flagEquiv`: the bijection, which forgets the numbering.
* `Published3.Links.SiteTetrahedra.exists_tetrahedron_equiv`: the same for the tetrahedra.
-/

namespace Published3.Links.SiteTetrahedra

open Published2.OrderComplex (orderComplex)
open Hyperbolic.SiteCells

variable {ι : Type*} {S : Sites ι} {k : ℕ}

/-- The cells of a system of sites, ordered by inclusion of the sets of their sites. -/
abbrev Cell (S : Sites ι) : Type _ := {A : Finset ι // S.IsCell A}

/-- The cells of a flag, in increasing order. -/
def cell (f : S.Flag k) : Fin (k + 1) ↪ Cell S :=
  ⟨fun i => ⟨f.vertex i, f.isCell_vertex i⟩,
    fun _ _ h => f.strictMono_vertex.injective (congrArg Subtype.val h)⟩

/-- The enumeration of the cells of a flag is strictly increasing. -/
theorem strictMono_cell (f : S.Flag k) : StrictMono (cell f) :=
  fun _ _ h => f.strictMono_vertex h

/-- **The tetrahedra agree**: the flags of `k + 1` cells are the simplices of dimension `k` of the
order complex of the set of cells; a flag goes to the set of its cells. -/
noncomputable def flagEquiv (S : Sites ι) (k : ℕ) :
    S.Flag k ≃ {s // s ∈ orderComplex (Cell S) ∧ s.card = k + 1} :=
  Equiv.ofBijective (fun f => ⟨Finset.univ.map (cell f),
    ⟨⟨(cell f) 0, Finset.mem_map_of_mem _ (Finset.mem_univ _)⟩, by
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      exact (strictMono_cell f).monotone.isChain_range⟩, by
      rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]⟩) <| by
    classical
    constructor
    · intro f g h
      have h' : Set.range (cell f) = Set.range (cell g) := by
        simpa using congrArg (fun s => (s.1 : Set (Cell S))) h
      have he := ((strictMono_cell f).range_inj (strictMono_cell g)).1 h'
      exact Sites.Flag.ext (funext fun i => congrArg Subtype.val (congrFun he i))
    · rintro ⟨s, ⟨-, hs⟩, hk⟩
      let := hs.linearOrder
      let e := monoEquivOfFin (s : Set (Cell S)) (k := k + 1) (by simpa using hk)
      refine ⟨⟨fun i => (e i).1.1, fun i j h => e.strictMono h, fun i => (e i).1.2⟩,
        Subtype.ext (Finset.coe_injective ?_)⟩
      rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]
      exact (Set.range_comp Subtype.val e).trans
        (by rw [e.range_eq, Set.image_univ, Subtype.range_coe])

/-- **The ordered tetrahedra** are the simplices of dimension three of the order complex of the set
of cells. -/
theorem exists_tetrahedron_equiv (S : Sites ι) :
    ∃ e : S.Tetrahedron ≃ {s // s ∈ orderComplex (Cell S) ∧ s.card = 4},
      ∀ T, ((e T).1 : Set (Cell S)) = Set.range (cell T) :=
  ⟨flagEquiv S 3, fun T => by
    change ((Finset.univ.map (cell T) : Finset (Cell S)) : Set (Cell S)) = _
    rw [Finset.coe_map, Finset.coe_univ, Set.image_univ]⟩

end Published3.Links.SiteTetrahedra
