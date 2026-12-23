/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.FlipSum
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Neighbours
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.StripMap

/-!
# The flat tetrahedron on a sheet

A tetrahedron lies flat on the side of a strip.  Two of its sides are the triangles of the sheet
with the rising diagonal, the other two those with the falling one.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.sheetFold`: the flat tetrahedron.
-/

open Set Function RibbonGraphB
open FurtherTheorems.GraphHQFT (Region Slant tetraSide)

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- The corners of a strip, from behind the coupon to behind the arc and in front to the coupon. -/
def boxCorner : Fin 4 → ℝ × ℝ :=
  ![(1, -1), (0, -1), (0, 1), (1, 1)]

/-- The corner of a strip that is not on a triangle. -/
def missing (rises near : Bool) : Fin 4 :=
  match rises, near with
  | true, true => 1
  | true, false => 3
  | false, true => 2
  | false, false => 0

theorem corner_eq (rises near : Bool) (i : Fin 3) :
    corner rises near i = boxCorner ((missing rises near).succAbove i) := by
  cases rises <;> cases near <;> fin_cases i <;>
    simp [corner, cornerBit, level, outward, missing] <;> rfl

theorem sum_tetraSide (i : Fin 4) (q : stdSimplex ℝ (Fin 3)) (v : Fin 4 → ℝ × ℝ) :
    ∑ j, tetraSide i q j • v j = ∑ j, q j • v (i.succAbove j) := by
  rw [Fin.sum_univ_succAbove _ i, FurtherTheorems.GraphHQFT.tetraSide_apply_self, zero_smul, zero_add]
  exact Finset.sum_congr rfl fun j _ => congrArg (· • _) (stdSimplex.map_succAbove_apply i q j)

theorem boxCorner_sum (y : stdSimplex ℝ (Fin 4)) :
    ∑ i, y i • boxCorner i = (y 0 + y 3, y 2 + y 3 - y 0 - y 1) := by
  simp only [Fin.sum_univ_four, boxCorner]
  ext <;> simp
  ring

theorem boxCorner_sum_mem (y : stdSimplex ℝ (Fin 4)) : ∑ i, y i • boxCorner i ∈ stripBox :=
  ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => y.2.1 i) y.2.2
    fun i _ => by fin_cases i <;> norm_num [boxCorner, stripBox]

/-- The direction across the tetrahedron. -/
def across : Slant where
  coord := ![1, -1, 1, -1]
  coord_ne i := by fin_cases i <;> norm_num
  sum_coord := by simp [Fin.sum_univ_four]

theorem boxCorner_sum_eq_iff {y y' : stdSimplex ℝ (Fin 4)} :
    ∑ i, y i • boxCorner i = ∑ i, y' i • boxCorner i ↔
      ∃ s, ∀ i, y' i = y i + s * across.coord i := by
  rw [boxCorner_sum, boxCorner_sum, Prod.ext_iff]
  have h := y.2.2
  have h' := y'.2.2
  rw [Fin.sum_univ_four] at h h'
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨y' 0 - y 0, fun i => ?_⟩
    fin_cases i <;> simp [across] <;> linarith!
  · rintro ⟨s, hs⟩
    have h₀ := hs 0
    have h₁ := hs 1
    have h₂ := hs 2
    have h₃ := hs 3
    simp [across] at h₀ h₁ h₂ h₃
    constructor <;> simp only [h₀, h₁, h₂, h₃] <;> ring

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W}

/-- The flat tetrahedron on a sheet. -/
def flatSheet (a : Γ.Flank) : C(stdSimplex ℝ (Fin 4), W.W) where
  toFun y := sheet a (∑ i, y i • boxCorner i)
  continuous_toFun := (continuousOn_sheet a).comp_continuous
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      continuous_subtype_val).smul continuous_const) boxCorner_sum_mem

theorem flatSheet_tetraSide (a : Γ.Flank) (rises near : Bool) :
    (flatSheet a).comp (tetraSide (missing rises near)) = sheetFace a rises near :=
  ContinuousMap.ext fun q => congrArg (sheet a) ((sum_tetraSide _ q _).trans
    (Finset.sum_congr rfl fun i _ => congrArg (q i • ·) (corner_eq rises near i).symm))

theorem injOn_sheet (a : Γ.Flank) : InjOn (sheet a) stripBox := fun p hp q hq h => by
  have h₁ := injOn_block a (x₁ := (p.1, FieldTheoryResults.CutOpen.edge p.2))
    ⟨hp.1, FieldTheoryResults.CutOpen.edge_mem hp.2⟩ (x₂ := (q.1, FieldTheoryResults.CutOpen.edge q.2))
    ⟨hq.1, FieldTheoryResults.CutOpen.edge_mem hq.2⟩ h
  exact Prod.ext (Prod.ext_iff.1 h₁).1 (edge_injOn hp.2 hq.2 (Prod.ext_iff.1 h₁).2)

theorem across_neg_iff {i : Fin 4} : across.coord i < 0 ↔ i = 1 ∨ i = 3 := by
  fin_cases i <;> simp [across]

theorem across_pos_iff {i : Fin 4} : 0 < across.coord i ↔ i = 0 ∨ i = 2 := by
  fin_cases i <;> simp [across]

/-- The lines across the tetrahedron are points over the edge of the strip. -/
theorem across_length_eq_zero {y : stdSimplex ℝ (Fin 4)}
    (h : (∃ e, (∑ i, y i • boxCorner i).1 = level e) ∨
      ∃ z, (∑ i, y i • boxCorner i).2 = outward z) :
    across.length y = 0 := by
  have h₀ := y.2.1 0
  have h₁ := y.2.1 1
  have h₂ := y.2.1 2
  have h₃ := y.2.1 3
  have h₄ : y 0 + y 1 + y 2 + y 3 = 1 := (Fin.sum_univ_four _).symm.trans y.2.2
  rw [boxCorner_sum] at h
  change 0 ≤ y 0 at h₀
  change 0 ≤ y 1 at h₁
  change 0 ≤ y 2 at h₂
  change 0 ≤ y 3 at h₃
  obtain ⟨i, j, hi, hj, hi', hj'⟩ : ∃ i j, 0 < across.coord i ∧ across.coord j < 0 ∧ y i = 0 ∧
      y j = 0 := by
    rcases h with ⟨_ | _, h⟩ | ⟨_ | _, h⟩ <;> simp [level, outward] at h
    · exact ⟨0, 3, by simp [across], by simp [across], by linarith, by linarith⟩
    · exact ⟨2, 1, by simp [across], by simp [across], by linarith, by linarith⟩
    · exact ⟨2, 3, by simp [across], by simp [across], by linarith, by linarith⟩
    · exact ⟨0, 1, by simp [across], by simp [across], by linarith, by linarith⟩
  rw [Slant.length_eq_height_iff.2 ⟨j, hj, hj'⟩, Slant.height_eq_zero_iff.2 ⟨i, hi, hi'⟩]

variable {X : Type v'} [TopologicalSpace X] {x : X} (g : C(↥Γ.supportᶜ, X)) (η : ∀ q, Path (g q) x)

/-- **The flat tetrahedron on a sheet** between triangles `tri` with the rising diagonal there and
triangles `f` with the falling one. -/
def sheetFold {ι : Type} {tri f : ι → C(stdSimplex ℝ (Fin 3), W.W)} (a : Γ.Flank) (c : Bool → ι)
    (h₁ : ∀ near, tri (c near) = sheetFace a true near)
    (h₂ : ∀ near, f (c near) = sheetFace a false near) (h₃ : ∀ i ∉ range c, f i = tri i)
    (h₄ : ∀ i ∉ range c, ∀ q, ∀ p ∈ stripBox, tri i q = sheet a p →
      (∃ e, p.1 = level e) ∨ ∃ z, p.2 = outward z) : (Γ.region g η tri).Fold f :=
  have hc : range (fun i : {i // across.coord i < 0} => c (i.1 = 1)) = range c := by
    ext i
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨_, rfl⟩
    · rintro ⟨_ | _, rfl⟩
      exacts [⟨⟨3, by simp [across]⟩, rfl⟩, ⟨⟨1, by simp [across]⟩, rfl⟩]
  have hi : ∀ i : {i // across.coord i < 0},
      tri (c (i.1 = 1)) = (flatSheet a).comp (tetraSide i) := by
    rintro ⟨i, hi⟩
    rcases across_neg_iff.1 hi with rfl | rfl
    exacts [(h₁ true).trans (flatSheet_tetraSide a true true).symm,
      (h₁ false).trans (flatSheet_tetraSide a true false).symm]
  { slant := across
    exists_ne := fun i => by
      by_cases h : i = 0
      · exact ⟨2, by omega, by simp [across]⟩
      · exact ⟨0, by omega, by simp [across]⟩
    flat := flatSheet a
    flat_eq_iff := ⟨fun h => boxCorner_sum_eq_iff.1 (injOn_sheet a (boxCorner_sum_mem _)
      (boxCorner_sum_mem _) h), fun h => congrArg (sheet a) (boxCorner_sum_eq_iff.2 h)⟩
    index := fun i => c (i.1 = 1)
    face_index := hi
    length_eq := fun i q j q' hj h => across_length_eq_zero (h₄ j (hc ▸ hj) q' _
      (boxCorner_sum_mem _) (h.symm.trans (DFunLike.congr_fun (hi i) q)))
    exists_old := fun i hi => ⟨i, h₃ i (hc ▸ hi)⟩
    exists_new := fun i hi => by
      rcases across_pos_iff.1 hi with rfl | rfl
      exacts [⟨_, (h₂ false).trans (flatSheet_tetraSide a false false).symm⟩,
        ⟨_, (h₂ true).trans (flatSheet_tetraSide a false true).symm⟩]
    face_cases := fun i => by
      by_cases hi : i ∈ range c
      · obtain ⟨near, rfl⟩ := hi
        refine Or.inr ⟨missing false near, ?_,
          (h₂ near).trans (flatSheet_tetraSide a false near).symm⟩
        cases near <;> simp [across, missing]
      · exact Or.inl ⟨i, hc ▸ hi, h₃ i hi⟩ }

section

variable {g η} {ι : Type} {tri f : ι → C(stdSimplex ℝ (Fin 3), W.W)} {a : Γ.Flank} {c : Bool → ι}
  (h₁ : ∀ near, tri (c near) = sheetFace a true near)
  (h₂ : ∀ near, f (c near) = sheetFace a false near) (h₃ : ∀ i ∉ range c, f i = tri i)
  (h₄ : ∀ i ∉ range c, ∀ q, ∀ p ∈ stripBox, tri i q = sheet a p →
    (∃ e, p.1 = level e) ∨ ∃ z, p.2 = outward z)

theorem isFlip_sheetFold : (sheetFold g η a c h₁ h₂ h₃ h₄).IsFlip 1 3 0 2 :=
  ⟨by decide, by decide, fun _ => across_neg_iff, fun _ => across_pos_iff⟩

end

end FurtherTheory.GraphHQFT.RibbonGraph

end
