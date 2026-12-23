import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Spreading an isotopy of the solid torus

An ambient isotopy of the solid torus `S¹ × D²` need not fix the boundary torus, so it does not
extend by the identity to a space in which the solid torus is embedded.  It can however be spread
over a collar: on the torus of radius `1 + s` one uses the map of the boundary torus at the
time `1 - s`, and beyond radius `2` the identity.

## Main results

* `FurtherProofs.DInvariant.Knot.exists_homeomorph_of_isOpenEmbedding`: a homeomorphism that fixes
  every point outside a compact set extends by the identity through an open embedding into a
  Hausdorff space. -/

open Set Metric Topology Module

namespace FurtherProofs.DInvariant.Knot

/-- A homeomorphism `Ψ` of a space `Y` that fixes every point outside a compact set extends,
through an open embedding `j` of `Y` into a Hausdorff space `X`, to a homeomorphism of `X` that
fixes every point outside the image of `j`. -/
theorem exists_homeomorph_of_isOpenEmbedding {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] {j : Y → X} (hj : IsOpenEmbedding j) (Ψ : Y ≃ₜ Y) {C : Set Y}
    (hC : IsCompact C) (hΨ : ∀ y, y ∉ C → Ψ y = y) :
    ∃ Φ : X ≃ₜ X, (∀ y, Φ (j y) = j (Ψ y)) ∧ ∀ x, x ∉ range j → Φ x = x := by
  classical
  -- the extension of a map of `Y` by the identity
  let ext : (Y → Y) → X → X := fun g x =>
    if h : x ∈ range j then j (g h.choose) else x
  have hext : ∀ (g : Y → Y) (y : Y), ext g (j y) = j (g y) := by
    intro g y
    have h : j y ∈ range j := ⟨y, rfl⟩
    simp only [ext, dif_pos h]
    rw [hj.injective h.choose_spec]
  have hext' : ∀ (g : Y → Y) (x : X), x ∉ range j → ext g x = x := by
    intro g x hx
    simp only [ext, dif_neg hx]
  have hcont : ∀ g : Y → Y, Continuous g → (∀ y, y ∉ C → g y = y) → Continuous (ext g) := by
    intro g hg hgC
    have hclosed : IsClosed (j '' C) := (hC.image hj.continuous).isClosed
    have h1 : ContinuousOn (ext g) (range j) := by
      rw [continuousOn_iff_continuous_domRestrict]
      have e : (range j).domRestrict (ext g) =
          fun x : range j => j (g (hj.toIsEmbedding.toHomeomorph.symm x)) := by
        funext x
        obtain ⟨y, hy⟩ := x.2
        have hx : x = hj.toIsEmbedding.toHomeomorph y := Subtype.ext hy.symm
        rw [hx, Homeomorph.symm_apply_apply]
        exact hext g y
      rw [e]
      exact hj.continuous.comp (hg.comp hj.toIsEmbedding.toHomeomorph.symm.continuous)
    have h2 : ContinuousOn (ext g) (j '' C)ᶜ := by
      refine continuousOn_id.congr fun x hx => ?_
      by_cases hxr : x ∈ range j
      · obtain ⟨y, rfl⟩ := hxr
        have hy : y ∉ C := fun hy => hx ⟨y, hy, rfl⟩
        rw [hext g y, hgC y hy]
        rfl
      · exact hext' g x hxr
    have hcover : range j ∪ (j '' C)ᶜ = univ := by
      ext x
      simp only [mem_union, mem_compl_iff, mem_univ, iff_true]
      by_cases hxr : x ∈ range j
      · exact Or.inl hxr
      · exact Or.inr fun ⟨y, _, hy⟩ => hxr ⟨y, hy⟩
    rw [← continuousOn_univ, ← hcover]
    exact h1.union_of_isOpen h2 hj.isOpen_range hclosed.isOpen_compl
  have hsymm : ∀ y, y ∉ C → Ψ.symm y = y := by
    intro y hy
    rw [Homeomorph.symm_apply_eq, hΨ y hy]
  have hinv : ∀ (g g' : Y → Y), (∀ y, g' (g y) = y) → ∀ x, ext g' (ext g x) = x := by
    intro g g' hgg x
    by_cases hxr : x ∈ range j
    · obtain ⟨y, rfl⟩ := hxr
      rw [hext g y, hext g' (g y), hgg]
    · rw [hext' g x hxr, hext' g' x hxr]
  exact ⟨{ toFun := ext Ψ
           invFun := ext Ψ.symm
           left_inv := hinv Ψ Ψ.symm Ψ.symm_apply_apply
           right_inv := hinv Ψ.symm Ψ Ψ.apply_symm_apply
           continuous_toFun := hcont Ψ Ψ.continuous hΨ
           continuous_invFun := hcont Ψ.symm Ψ.symm.continuous hsymm }, hext Ψ, hext' Ψ⟩

end FurtherProofs.DInvariant.Knot
