import Canon.Lemmas.Diagram.PresentsLinking
import Canon.Lemmas.Diagram.SaddleBraid.Marking
import Canon.Lemmas.Kirby.SurgeryExistence
import Canon.Lemmas.Knot.LinkingNumber
import Canon.Lemmas.Lescop.BorromeanZeta
import Canon.Lemmas.Lescop.ZetaValues

/-!
# Zero surgery on the Borromean rings

Different components of the closure of `(σ₀⁻¹ σ₁)³` have linking number zero, so with zero
framings only the term of all three components is left in Lescop's formula and its value is
`ζ = 1`. This is the invariant of the manifold that this surgery gives, the 3-torus.

## Main results

* `Lescop.exists_isFormulaValue_borromeanWord`: the formula has the value `1`.
* `Lescop.exists_isLescopInvariant_borromeanWord`: zero surgery gives the invariant `1`.
-/

noncomputable section

open Diagram Braid
open scoped Manifold

namespace Lescop

/-- A link with a code without free circles in which the signs of the crossings of any one
component over any other one add up to zero has zero linking numbers. -/
theorem linkingNumber_eq_zero_of_sum_sign_over_eq_zero {k : ℕ} {P : PD} {o : P.Orientation}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k} (h : P.IsDiagramOf o K) (h0 : P.loops = 0)
    (hsum : ∀ d d' : P.Dart, ¬ P.componentSetoid d d' →
      (∑ c with P.componentSetoid (c, if P.oddOver c then 1 else 0) d ∧
        P.componentSetoid (c, if P.oddOver c then 0 else 1) d',
          P.sign o c) = 0)
    {i j : Fin k} (hij : i ≠ j) : K.linkingNumber i j = 0 := by
  classical
  obtain ⟨D, ⟨comp, par, hm⟩, L', hiso, hD⟩ := h
  have hsurj : Function.Surjective comp := Set.range_eq_univ.1
    (Set.eq_of_subset_of_ncard_le (Set.subset_univ _) (by
      have := hm.card_range_add_loops
      rw [Set.ncard_univ, Nat.card_fin, ← Nat.card_coe_set_eq]
      omega))
  obtain ⟨d, rfl⟩ := hsurj i
  obtain ⟨d', rfl⟩ := hsurj j
  rw [hiso.linkingNumber_eq, ← hm.sum_sign_over_rel_eq hD hij]
  refine Eq.trans ?_ (hsum d d' fun hr => hij (hm.comp_eq_of_rel hr))
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext c
  rw [Finset.mem_filter, Finset.mem_filter]
  exact Iff.rfl

/-- The linking numbers of a link with the Borromean diagram vanish. -/
theorem linkingNumber_borromeanWord {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 3}
    (h : (closureDiagram borromeanWord).IsDiagramOf (closureOrientation borromeanWord) K)
    {i j : Fin 3} (hij : i ≠ j) : K.linkingNumber i j = 0 := by
  refine linkingNumber_eq_zero_of_sum_sign_over_eq_zero h (by decide +kernel) ?_ hij
  decide +kernel

/-- **Zero framings on the Borromean rings give the value `1`**, and no other link data enter. -/
theorem exists_isFormulaValue_borromeanWord :
    ∃ L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3,
      (closureDiagram borromeanWord).IsDiagramOfSphere (closureOrientation borromeanWord)
        L.toLink ∧ L.toLink.linkingMatrix L.framing = 0 ∧ IsFormulaValue L 1 := by
  obtain ⟨⟨K, K₀, hK, hD⟩, hz⟩ := exists_isZeta_borromeanWord
  let L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 := ⟨K, 0⟩
  have hE : L.toLink.linkingMatrix L.framing = 0 := by
    ext i j
    by_cases hij : i = j
    · simp [L, Knot.Link.linkingMatrix, hij]
    · simp [L, Knot.Link.linkingMatrix, hij,
        Knot.Link.sphereLinkingNumber_eq_of_isotopic_toSphere hK,
        linkingNumber_borromeanWord hD hij]
  exact ⟨L, ⟨K₀, hK, hD⟩, hE,
    (isFormulaValue_iff_isZeta_of_linkingMatrix_eq_zero (by norm_num) L hE 1).2
      (hz K ⟨K₀, hK, hD⟩)⟩

/-- **Zero surgery on the Borromean rings has the invariant `1`.** -/
theorem exists_isLescopInvariant_borromeanWord :
    ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3)
      (M : BordismB.ClosedOrientedManifold 3),
      (closureDiagram borromeanWord).IsDiagramOfSphere (closureOrientation borromeanWord)
        L.toLink ∧ L.toLink.linkingMatrix L.framing = 0 ∧
      Kirby.IsSurgery L M.carrier M.orientation ∧ IsLescopInvariant M 1 := by
  obtain ⟨L, hL, hE, hF⟩ := exists_isFormulaValue_borromeanWord
  obtain ⟨M, _, _, _, o, hT2, h⟩ := Kirby.exists_isSurgery_of_intFramedLink L
  have := hT2
  have := h.compactSpace
  refine ⟨L, ⟨M, o⟩, hL, hE, h, 3, L, 1, h, hF, ?_⟩
  rw [IsLescopInvariant.ofFormulaValue, hE]
  rw [Matrix.map_zero _ Int.cast_zero, ← Matrix.diagonal_zero, Matrix.negInertia_diagonal]
  simp

end Lescop
