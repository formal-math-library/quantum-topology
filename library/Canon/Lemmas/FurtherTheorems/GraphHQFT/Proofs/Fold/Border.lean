/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Comparison.Proofs.System.PatternSigns
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Regular

/-!
# The border of a flat tetrahedron in a regular region

A tetrahedron lies flat on triangles of a regular region.  The other triangles meet it in its
border.

## Main results

* `FurtherTheorems.GraphHQFT.Region.IsRegular.length_eq_zero`: the segment through a common point is a
  point.
-/

open Function Set DefectTQFT FieldTheoryResults.RimSystem FieldTheoryResults.DeltaSurface

universe v'

noncomputable section

namespace FurtherTheorems.GraphHQFT.Region

variable {X : Type v'} [TopologicalSpace X] {x : X} {P : Region X x}

/-- The sides of a flat tetrahedron are different. -/
theorem comp_tetraSide_injective {w : Slant} {flat : C(stdSimplex ℝ (Fin 4), P.around.W)}
    (hf : ∀ {y y'}, flat y = flat y' ↔ ∃ s, ∀ i, y' i = y i + s * w.coord i) :
    Injective fun i => flat.comp (tetraSide i) := fun i i' e => by
  obtain ⟨s, hs⟩ := hf.1 (DFunLike.congr_fun e stdSimplex.barycenter)
  by_contra hne
  have hm : ∀ l l' : Fin 4, l' ≠ l → tetraSide l stdSimplex.barycenter l' = 3⁻¹ := fun l l' h => by
    obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq h
    exact (stdSimplex.map_succAbove_apply l _ m).trans (by simp)
  have key : ∀ i i' : Fin 4, ∃ l, l ≠ i ∧ l ≠ i' := by decide
  obtain ⟨l, hl, hl'⟩ := key i i'
  have h₀ := hs l
  rw [hm _ _ hl, hm _ _ hl', left_eq_add, mul_eq_zero, or_iff_left (w.coord_ne l)] at h₀
  have h₁ := hs i
  rw [hm _ _ hne, tetraSide_apply_self, h₀] at h₁
  norm_num at h₁

/-- **Other triangles meet a flat tetrahedron in its border.** -/
theorem IsRegular.length_eq_zero (hP : P.IsRegular) {w : Slant} (hw : ∀ i, ∃ j ≠ i, 0 < w.coord j)
    {flat : C(stdSimplex ℝ (Fin 4), P.around.W)}
    (hf : ∀ {y y'}, flat y = flat y' ↔ ∃ s, ∀ i, y' i = y i + s * w.coord i)
    {index : {i // w.coord i < 0} → P.Index} (hi : ∀ i, P.face (index i) = flat.comp (tetraSide i))
    (i : {i // w.coord i < 0}) (q : stdSimplex ℝ (Fin 3)) (j : P.Index) (q' : stdSimplex ℝ (Fin 3))
    (hj : j ∉ range index) (e : P.face (index i) q = P.face j q') :
    w.length (tetraSide i q) = 0 := by
  obtain ⟨n, ν, positive, mate, H⟩ := hP.isClosedPattern
  by_contra hl
  have hpos : ∀ l, 0 < w.coord l → tetraSide i q l ≠ 0 := fun l hl' h₀ => hl
    ((Slant.length_eq_height_iff.2 ⟨i, i.2, tetraSide_apply_self _ _⟩).trans
      (Slant.height_eq_zero_iff.2 ⟨l, hl', h₀⟩))
  have hneg : ∀ k, q k = 0 → w.coord (i.1.succAbove k) < 0 := fun k hk =>
    (w.coord_ne _).lt_or_gt.resolve_right fun h' => hpos _ h'
      ((stdSimplex.map_succAbove_apply i.1 q k).trans hk)
  have hcard : (Finset.univ.filter fun k => q k = 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun k hk k' hk' => ?_
    by_contra hne
    have key : ∀ k k' : Fin 3, k ≠ k' → ∃ r, ∀ s, s ≠ r → s = k ∨ s = k' := by decide
    obtain ⟨r, hr⟩ := key k k' hne
    obtain ⟨j, hj, hj'⟩ := hw (i.1.succAbove r)
    obtain ⟨s, rfl⟩ := Fin.exists_succAbove_eq fun h' : j = i.1 => i.2.not_gt (h' ▸ hj')
    rcases hr s fun h' => hj (congrArg _ h') with rfl | rfl
    exacts [(hneg _ (Finset.mem_filter.1 hk).2).not_gt hj',
      (hneg _ (Finset.mem_filter.1 hk').2).not_gt hj']
  rcases eq_or_eq_mate H.mate_mate hcard (H.glued (ν.symm (index i), q) (ν.symm j, q')
    (Subtype.ext (by simpa [rimFace] using e))) with ⟨h₁, -⟩ | ⟨k, hk, h₁, -⟩
  · exact hj ⟨i, ν.symm.injective h₁⟩
  let i' : {i // w.coord i < 0} := ⟨i.1.succAbove k, hneg k hk⟩
  rcases eq_or_eq_mate_of_side_eq H (a := (ν.symm (index i), k))
    (b := (ν.symm (index i'), k.predAbove i.1)) (ContinuousMap.ext fun q => Subtype.ext (by
      show P.face (ν (ν.symm _)) _ = P.face (ν (ν.symm _)) _
      rw [ν.apply_symm_apply, ν.apply_symm_apply, hi, hi]
      exact congrArg flat (tetraSide_predAbove i.1 k q))) with h₂ | h₂
  · -- the two sides would be one triangle
    have h₃ : index i' = index i := ν.symm.injective (congrArg Prod.fst h₂)
    exact Fin.succAbove_ne _ _ (comp_tetraSide_injective hf
      ((hi i').symm.trans ((congrArg P.face h₃).trans (hi i))))
  · exact hj ⟨i', ν.symm.injective ((congrArg Prod.fst h₂).trans h₁.symm)⟩

end FurtherTheorems.GraphHQFT.Region

end
