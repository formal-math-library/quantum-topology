import Canon.Lemmas.Links2.Proofs.TetrahedralGluing.Chains
import Canon.Lemmas.SpineCalculus.OneLoop.Truncated.Shapes
import Canon.Published2.FacePairing

/-!
# Flags in the subdivision of truncated tetrahedra

The subdivision of truncated tetrahedra in the proofs is built on tetrahedra with ordered vertices,
on steps between them, and on the chains of cells that the steps leave unchanged. The tetrahedra
with ordered vertices are the official flags of the gluing, and the chains are the official cells
of flags.

## Main definitions and results

* `Published2.Links.TruncatedFlags.flag_eq`: the flags.
* `Published2.Links.TruncatedFlags.crossFlag_eq_adjacent`: the flag on the other side of a triangle.
* `Published2.Links.TruncatedFlags.chainEquiv`: the chains of cells.
* `Published2.Links.TruncatedFlags.vertexEquiv`: the vertices of the subdivision.
-/

noncomputable section

open Equiv Finset TuraevViro SpineCalculus.OneLoop.Truncated
open Published2.FacePairing (facePairing)

namespace Published2.Links.TruncatedFlags

variable {M : Type*} [TopologicalSpace M] (T : GluedTetrahedra M)

/-- For every triangulation by glued tetrahedra, the tetrahedra with ordered vertices are the flags
of its family of tetrahedra. -/
theorem flag_eq : Flag T = GluingFlag.Flag T.Tet :=
  rfl

variable {T}

/-- For every flag, the flag on the other side of its triangle is its image under the involution
that exchanges the tetrahedra of flags. -/
theorem crossFlag_eq_adjacent (x : Flag T) :
    crossFlag x = GluingFlag.adjacent (facePairing T) 3 x :=
  rfl

private theorem cellLabels_eq_iff : ∀ (p q : Perm (Fin 4)) (d : Fin 4),
    TetrahedralGluing.cellLabels p d = TetrahedralGluing.cellLabels q d ↔
      ∀ i, p.symm (q i) ≤ d ↔ i ≤ d := by
  decide +kernel

private theorem swap_le_iff : ∀ j d i : Fin 4, j ≠ 3 → d ≠ j → (swap j (j + 1) i ≤ d ↔ i ≤ d) := by
  decide +kernel

/-- Two flags have the same chain of cells in the dimensions `D`, for every set `D` of dimensions,
exactly if they lie in one cell of flags for the involutions whose numbers are not in `D`. -/
theorem cls_eq_iff (D : Finset (Fin 4)) (x y : Flag T) :
    cls D x = cls D y ↔ GluingFlag.Cell.mk (facePairing T) (D : Set (Fin 4))ᶜ x =
      GluingFlag.Cell.mk (facePairing T) (D : Set (Fin 4))ᶜ y := by
  constructor
  · refine eq_of_cls_eq _ fun x y h => ?_
    rcases h with ⟨h, hD⟩ | ⟨h, rfl⟩
    · rw [← GluingCells.sameChain_iff]
      have h3 : 3 ∈ insert 3 D := mem_insert_self 3 D
      refine TetrahedralGluing.SameChain.mono (subset_insert 3 D)
        ((TetrahedralGluing.sameChain_iff_of_three h3).2 ⟨h.symm, fun k hk => ?_⟩)
      rw [cellLabels_eq_iff]
      rcases mem_insert.1 hk with rfl | hk
      · exact fun i => iff_of_true (Fin.le_last _) (Fin.le_last _)
      · exact hD k hk
    · exact (GluingFlag.Cell.mk_adjacent (g := facePairing T) (J := (D : Set (Fin 4))ᶜ)
        (fun h' => h (mem_coe.1 h')) x).symm
  · refine GluingFlag.eq_of_mk_eq fun j (hj : j ∉ D) z => ?_
    by_cases h3 : j = 3
    · subst h3
      exact cls_crossFlag (T := T) hj z
    · rw [GluingFlag.adjacent_of_ne h3]
      have h : Step (T := T) D z (z.1, z.2 * swap j (j + 1)) := by
        refine Or.inl ⟨rfl, fun d hd i => ?_⟩
        rw [Perm.mul_apply, symm_apply_apply]
        exact swap_le_iff j d i h3 fun h => hj (h ▸ hd)
      exact (cls_eq_of_step h).symm

/-- For every set `D` of dimensions, the chains of cells in these dimensions are the cells of flags
for the involutions whose numbers are not in `D`. The chain of a flag goes to its cell. -/
def chainEquiv (D : Finset (Fin 4)) :
    Cls T D ≃ GluingFlag.Cell (facePairing T) (D : Set (Fin 4))ᶜ :=
  Equiv.ofBijective (Quot.lift (GluingFlag.Cell.mk (facePairing T) (D : Set (Fin 4))ᶜ)
      fun x y h => (cls_eq_iff D x y).1 (cls_eq_of_step h))
    ⟨fun a b h => by
      obtain ⟨x, rfl⟩ := cls_surjective D a
      obtain ⟨y, rfl⟩ := cls_surjective D b
      exact (cls_eq_iff D x y).2 h,
    fun c => by
      obtain ⟨F, rfl⟩ := c.exists_mk
      exact ⟨cls D F, rfl⟩⟩

/-- The chain of a flag corresponds to its cell. -/
@[simp]
theorem chainEquiv_cls (D : Finset (Fin 4)) (x : Flag T) :
    chainEquiv D (cls D x) = GluingFlag.Cell.mk (facePairing T) (D : Set (Fin 4))ᶜ x :=
  rfl

variable (T) in
/-- For every triangulation by glued tetrahedra, the vertices of the subdivision of the truncated
tetrahedra are the official cells of flags, one kind of cell for every nonempty set of dimensions
other than `{0}`. -/
def vertexEquiv : Vertex T ≃ Σ D : Dims, GluingFlag.Cell (facePairing T) (D.1 : Set (Fin 4))ᶜ :=
  Equiv.sigmaCongrRight fun D => chainEquiv D.1

end Published2.Links.TruncatedFlags
