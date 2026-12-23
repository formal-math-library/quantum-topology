/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.AlcoveFiltration
import Canon.Lemmas.KTheory.Sections.ConvexBody

/-!
# Restriction from the alcove to its vertices

On a space that embeds in the alcove by invariant coordinates, restriction from the whole alcove
to each of its points is bijective, as the alcove is a compact convex body.

## Main results

* `LieStrata.IsFactorFrame.bijective_pullK_alcove_point`: restriction to a point is bijective.
* `LieStrata.IsFactorFrame.bijective_pullK_alcove_vertex`: the same for the cell of a vertex.
-/

open Function Set Topology Module LieAlgebra QuantumGroup Verlinde.AlcoveComplex KTheory
  KTheory.CompactOperatorBundle
open scoped Matrix.Norms.L2Operator ZeroAtInfty

noncomputable section

namespace LieStrata.IsFactorFrame

variable {J : Type*} [Fintype J] [DecidableEq J] {I : J → Type*} [∀ j, Fintype (I j)]
  [∀ j, DecidableEq (I j)] {C : ∀ j, CartanDatum (I j)} {L : Type*} [LieRing L]
  [LieAlgebra ℂ L] [IsKilling ℂ L] [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L}
  {n : Type*} [Fintype n] [DecidableEq n] {S : Submonoid (Matrix n n ℂ)}
  {φ : L →ₗ[ℂ] Matrix n n ℂ} {B : LieAlgebra.Basis (Σ j, I j) H}
  {θ : L →ₛₗ[starRingEnd ℂ] L} (h : IsFactorFrame S φ C B θ)

include h

/-- The alcove has interior points: those on no wall. -/
theorem interior_alcove_nonempty :
    (interior h.toIsCompactFrame.alcoveSystem.alcove).Nonempty := by
  obtain ⟨x, hx, hxw⟩ :=
    h.exists_wallSet_eq (P := ∅) (isCell_iff.2 fun j => ⟨none, by simp⟩)
  have hw : ∀ w, wallForm C w x ≠ wallLevel w := fun w hw => by
    simpa [hxw] using mem_wallSet.2 hw
  let U : Set ((Σ j, I j) → ℝ) := (⋂ y : Σ j, I j, {z | 0 < wallForm C ⟨y.1, some y.2⟩ z}) ∩
    ⋂ j, {z | wallForm C ⟨j, none⟩ z < 1}
  have hU : IsOpen U := (isOpen_iInter_of_finite fun y => isOpen_lt continuous_const
    (wallForm C _).continuous_of_finiteDimensional).inter
      (isOpen_iInter_of_finite fun j => isOpen_lt
        (wallForm C _).continuous_of_finiteDimensional continuous_const)
  refine ⟨x, interior_maximal (fun z hz => ?_) hU
    ⟨mem_iInter.2 fun y => lt_of_le_of_ne ((h.mem_alcove_iff.1 hx).1 y.1 y.2) ?_,
      mem_iInter.2 fun j => lt_of_le_of_ne ((h.mem_alcove_iff.1 hx).2 j) ?_⟩⟩
  · exact h.mem_alcove_iff.2
      ⟨fun j i => (mem_iInter.1 hz.1 ⟨j, i⟩).le, fun j => (mem_iInter.1 hz.2 j).le⟩
  · simpa [wallLevel] using (hw ⟨y.1, some y.2⟩).symm
  · simpa [wallLevel] using hw ⟨j, none⟩

/-- The open face of a vertex is one point. -/
theorem subsingleton_cellSet {v : Finset (Σ j, Option (I j))}
    (hcard : v.card = ∑ j, Fintype.card (I j)) : (h.cellSet v).Subsingleton := by
  intro y hy z hz
  have hdim : h.toIsCompactFrame.faceDim y = 0 := by
    have := h.faceDim_add_card hy.1
    rw [hy.2] at this
    omega
  have hz' : z ∈ h.toIsCompactFrame.closedFace y := by
    rw [h.closedFace_eq hy.1]
    exact ⟨hz.1, by rw [hy.2, hz.2]⟩
  have := h.toIsCompactFrame.sub_mem_faceDir hz'
  rw [Submodule.finrank_eq_zero.1 hdim, Submodule.mem_bot, sub_eq_zero] at this
  exact this.symm

variable {K X Hs P : Type*} [Group K] [TopologicalSpace K] [TopologicalSpace X] [MulAction K X]
  [ContinuousSMul K X] [IsTopologicalGroup K] [CompactSpace K] [T2Space X] [LocallyCompactSpace X]
  [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs] [CompleteSpace Hs] [Nontrivial Hs]
  [TopologicalSpace P] [MulAction K P] [T2Space K] {f : X → (Σ j, I j) → ℝ}
  (hinv : ∀ (g : K) x, f (g • x) = f x) (hf : IsEmbedding f)
  (hrange : h.toIsCompactFrame.alcoveSystem.alcove ⊆ range f) (τ : CompactOperatorBundle K X Hs P)

include hf hrange

/-- **Restriction from the alcove to a point of it is bijective.** -/
theorem bijective_pullK_alcove_point {T : SubMulAction K X} {x : X} (hT : (T : Set X) = {x})
    (hsub : MapsTo id (T : Set X)
      (invariantPart f hinv h.toIsCompactFrame.alcoveSystem.alcove))
    (hp : IsProperMap (hsub.restrict id (T : Set X) _)) (j : ℕ) :
    Bijective (τ.isBundleMap_id.pullK hsub hp j) :=
  τ.bijective_pullK_point_of_convex hf h.toIsCompactFrame.alcoveSystem.convex_alcove
    h.toIsCompactFrame.alcoveSystem.isCompact_alcove h.interior_alcove_nonempty hrange hinv rfl hT
    hsub hp j

/-- **Restriction from the alcove to the cell of a vertex is bijective.** -/
theorem bijective_pullK_alcove_vertex {v : Finset (Σ j, Option (I j))} (hv : IsCell v)
    (hcard : v.card = ∑ j, Fintype.card (I j))
    (hsub : MapsTo id (invariantPart f hinv (h.cellSet v) : Set X)
      (invariantPart f hinv h.toIsCompactFrame.alcoveSystem.alcove))
    (hp : IsProperMap (hsub.restrict id (invariantPart f hinv (h.cellSet v) : Set X) _)) (j : ℕ) :
    Bijective (τ.isBundleMap_id.pullK hsub hp j) := by
  obtain ⟨y, hy, hyv⟩ := h.exists_wallSet_eq hv
  obtain ⟨x, rfl⟩ := hrange hy
  refine h.bijective_pullK_alcove_point hinv hf hrange τ (x := x) ?_ hsub hp j
  exact Set.ext fun z =>
    ⟨fun hz => hf.injective (h.subsingleton_cellSet hcard hz ⟨hy, hyv⟩),
      fun hz => (mem_singleton_iff.1 hz) ▸ ⟨hy, hyv⟩⟩

end LieStrata.IsFactorFrame
