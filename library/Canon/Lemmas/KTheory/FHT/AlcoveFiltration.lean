/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveCells
import Canon.Lemmas.KTheory.FHT.AlcoveMap
import Canon.Lemmas.KTheory.Sections.CellDecomposition

/-!
# The filtration of a space over the alcove by cells

A space with a continuous invariant map to the alcove of a factor frame is filtered by the
preimages of the skeleta, and its strata consist of the preimages of the open faces, one for each
cell of the product of simplices.  These parts satisfy the hypotheses of the cell decomposition
of the tower of the filtration.  The group acting on itself by conjugation, with the point of the
class, and the alcove with a trivial action are such spaces.

## Main definitions

* `LieStrata.invariantPart`: the part over a set of values of an invariant map.
* `LieStrata.IsFactorFrame.cellSet`: the open face of a set of walls.

## Main results

* `LieStrata.IsFactorFrame.mem_stratum_iff`, `LieStrata.IsFactorFrame.cell_subset_stratum`,
  `LieStrata.IsFactorFrame.exists_cell_mem`: the strata are made of the cells.
* `LieStrata.IsFactorFrame.isOpen_cell_stratum`, `LieStrata.IsFactorFrame.isOpen_cell_facet`:
  cells are open in their strata and beside cells they are no facets of.
-/

open Topology LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace LieStrata

/-- The part of a space over a set of values of an invariant map. -/
def invariantPart {K X Y : Type*} [SMul K X] (f : X → Y) (hf : ∀ (g : K) x, f (g • x) = f x)
    (s : Set Y) : SubMulAction K X where
  carrier := f ⁻¹' s
  smul_mem' g x hx := by rwa [Set.mem_preimage, hf]

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {S : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {τ : L →ₛₗ[starRingEnd ℂ] L}

namespace IsFactorFrame

variable (h : IsFactorFrame S φ C B τ)

include h

/-- The open face of a set of walls: the points of the alcove with these walls through them. -/
def cellSet (c : Finset (Σ j, Option (I j))) : Set ((Σ j, I j) → ℝ) :=
  {y | y ∈ h.toIsCompactFrame.alcoveSystem.alcove ∧ wallSet C y = c}

/-- The open face of a cell is the open face of a point. -/
theorem exists_cellSet_eq_openFace {c : Finset (Σ j, Option (I j))} (hc : IsCell c) :
    ∃ x ∈ h.cellSet c, h.toIsCompactFrame.openFace x = h.cellSet c := by
  obtain ⟨x, hx, rfl⟩ := h.exists_wallSet_eq hc
  exact ⟨x, ⟨hx, rfl⟩, h.openFace_eq hx⟩

variable {K X : Type*} [Group K] [MulAction K X] {f : X → (Σ j, I j) → ℝ}
  (hinv : ∀ (g : K) x, f (g • x) = f x)

/-- The strata of the preimages of the skeleta. -/
theorem mem_stratum_iff {p : ℕ} {x : X} :
    x ∈ stratum (fun p => invariantPart f hinv (h.toIsCompactFrame.skeleton p)) p ↔
      f x ∈ h.toIsCompactFrame.alcoveSystem.alcove ∧ h.toIsCompactFrame.faceDim (f x) = p := by
  cases p with
  | zero =>
    exact and_congr_right fun _ => Nat.le_zero
  | succ p =>
    rw [mem_stratum_succ]
    exact ⟨fun hx => ⟨hx.1.1, le_antisymm hx.1.2
        (not_le.1 fun hle => hx.2 ⟨hx.1.1, hle⟩)⟩,
      fun hx => ⟨⟨hx.1, hx.2.le⟩, fun h' =>
        Nat.not_succ_le_self p (hx.2.symm.le.trans h'.2)⟩⟩

/-- The preimages of the skeleta increase. -/
theorem skeleton_part_mono (p : ℕ) :
    (invariantPart f hinv (h.toIsCompactFrame.skeleton p) : Set X) ⊆
      invariantPart f hinv (h.toIsCompactFrame.skeleton (p + 1)) :=
  fun _ hx => ⟨hx.1, hx.2.trans p.le_succ⟩

/-- A cell lies in the stratum of its dimension. -/
theorem cell_subset_stratum {p : ℕ} {c : Finset (Σ j, Option (I j))}
    (hcard : c.card + p = ∑ j, Fintype.card (I j)) :
    (invariantPart f hinv (h.cellSet c) : Set X) ⊆
      stratum (fun p => invariantPart f hinv (h.toIsCompactFrame.skeleton p)) p := by
  rintro x ⟨hx, rfl⟩
  refine (h.mem_stratum_iff hinv).2 ⟨hx, ?_⟩
  have := h.faceDim_add_card hx
  omega

/-- **The strata are covered by their cells.** -/
theorem exists_cell_mem {p : ℕ} {x : X}
    (hx : x ∈ stratum (fun p => invariantPart f hinv (h.toIsCompactFrame.skeleton p)) p) :
    ∃ c, IsCell c ∧ c.card + p = ∑ j, Fintype.card (I j) ∧
      x ∈ invariantPart f hinv (h.cellSet c) := by
  obtain ⟨hxa, rfl⟩ := (h.mem_stratum_iff hinv).1 hx
  exact ⟨wallSet C (f x), isCell_wallSet, by rw [add_comm, h.faceDim_add_card hxa], hxa, rfl⟩

/-- Different cells are disjoint. -/
theorem disjoint_cell {c c' : Finset (Σ j, Option (I j))} (hne : c ≠ c') :
    Disjoint (invariantPart f hinv (h.cellSet c) : Set X) (invariantPart f hinv (h.cellSet c')) :=
  Set.disjoint_left.2 fun _ hx hx' => hne (hx.2.symm.trans hx'.2)

variable [TopologicalSpace X] (hcont : Continuous f)

include hcont

/-- The preimages of the skeleta are closed. -/
theorem isClosed_skeleton_part (p : ℕ) :
    IsClosed (invariantPart f hinv (h.toIsCompactFrame.skeleton p) : Set X) :=
  (h.toIsCompactFrame.isClosed_skeleton p).preimage hcont

/-- **A cell is open in its stratum.** -/
theorem isOpen_cell_stratum {p : ℕ} {c : Finset (Σ j, Option (I j))} (hc : IsCell c)
    (hcard : c.card + p = ∑ j, Fintype.card (I j)) :
    IsOpen (Subtype.val ⁻¹' (invariantPart f hinv (h.cellSet c) : Set X) :
      Set (stratum (fun p => invariantPart f hinv (h.toIsCompactFrame.skeleton p)) p)) := by
  obtain ⟨x₀, ⟨hx₀, rfl⟩, heq⟩ := h.exists_cellSet_eq_openFace hc
  obtain ⟨U, hU, hUeq⟩ := h.toIsCompactFrame.exists_isOpen_inter_layer x₀
  have hdim : h.toIsCompactFrame.faceDim x₀ = p := by
    have := h.faceDim_add_card hx₀
    omega
  convert (hU.preimage hcont).preimage continuous_subtype_val using 1
  ext ⟨x, hx⟩
  obtain ⟨hxa, hxp⟩ := (h.mem_stratum_iff hinv).1 hx
  show f x ∈ h.cellSet (wallSet C x₀) ↔ f x ∈ U
  rw [← heq, ← hUeq]
  exact ⟨fun hy => hy.1, fun hy => ⟨hy, hxa, hxp.trans hdim.symm⟩⟩

/-- **A cell is open in its union with a cell whose walls it does not contain.** -/
theorem isOpen_cell_facet {c r : Finset (Σ j, Option (I j))} (hc : IsCell c) (hcr : ¬c ⊆ r) :
    IsOpen (Subtype.val ⁻¹' (invariantPart f hinv (h.cellSet r) : Set X) :
      Set ↥(invariantPart f hinv (h.cellSet c) ⊔ invariantPart f hinv (h.cellSet r) :
        SubMulAction K X)) := by
  obtain ⟨x₀, ⟨hx₀, rfl⟩, heq⟩ := h.exists_cellSet_eq_openFace hc
  convert ((h.toIsCompactFrame.isCompact_closedFace x₀).isClosed.isOpen_compl.preimage
    hcont).preimage continuous_subtype_val using 1
  ext ⟨x, hx⟩
  show f x ∈ h.cellSet r ↔ f x ∉ h.toIsCompactFrame.closedFace x₀
  rw [h.closedFace_eq hx₀]
  refine ⟨fun hxr hcl => hcr (hxr.2 ▸ hcl.2), fun hxn => hx.resolve_left fun hxc => hxn ?_⟩
  exact ⟨hxc.1, hxc.2.ge⟩

end IsFactorFrame

/-- The alcove with a trivial action is compact. -/
theorem IsFactorFrame.compactSpace_trivialAlcove (h : IsFactorFrame S φ C B τ) (K : Type*) :
    CompactSpace (WithTrivialAction K h.toIsCompactFrame.alcoveSystem.alcove) :=
  (isCompact_iff_compactSpace.1 h.toIsCompactFrame.alcoveSystem.isCompact_alcove :
    CompactSpace h.toIsCompactFrame.alcoveSystem.alcove)

/-- A skeleton of the group is the part over the skeleton of the alcove. -/
theorem IsFactorFrame.skeletonPart_eq {G : Subgroup (Matrix.unitaryGroup n ℂ)}
    (h : IsFactorFrame (matrixSubmonoid G) φ C B τ) (p : ℕ) :
    h.toIsCompactFrame.skeletonPart p = invariantPart h.toIsCompactFrame.classPoint
      h.toIsCompactFrame.classPoint_smul (h.toIsCompactFrame.skeleton p) :=
  rfl

end LieStrata
