/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.FlipSide
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.FlankFold

/-!
# Quadrilaterals on a sheet

Two lines across a strip end at four points of a sheet.  The tetrahedron with these corners lies
flat on the sheet.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.flatQuad`: the flat tetrahedron.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.isFlatOn_flatQuad`: it lies on two triangles of a row.
-/

open Set RibbonGraphB
open FurtherTheorems.GraphHQFT (Slant tetraSide Region)

universe v'

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- The ends of two lines, `b` and `b'` behind and `c` and `c'` in front. -/
def quadCorner (b b' c' c : ℝ) : Fin 4 → ℝ × ℝ :=
  ![(b, outward false), (b', outward false), (c', outward true), (c, outward true)]

variable {b b' c' c : ℝ}

/-- The direction across the tetrahedron. -/
def quadSlant (hb : b' < b) (hc : c' < c) : Slant where
  coord := ![c - c', c' - c, b - b', b' - b]
  coord_ne i := by
    fin_cases i
    exacts [(sub_pos.2 hc).ne', (sub_neg.2 hc).ne, (sub_pos.2 hb).ne', (sub_neg.2 hb).ne]
  sum_coord := by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring

theorem quadCorner_sum_mem (hb : b' ∈ Ico 0 b) (hb₁ : b ≤ 1) (hc : c' ∈ Ico 0 c) (hc₁ : c ≤ 1)
    (y : stdSimplex ℝ (Fin 4)) : ∑ i, y i • quadCorner b b' c' c i ∈ stripBox := by
  have h₁ := hb.1.trans hb.2.le
  have h₂ := hc.1.trans hc.2.le
  refine ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (-1 : ℝ) 1)).sum_mem (fun i _ => y.2.1 i) y.2.2
    fun i _ => ?_
  fin_cases i
  exacts [⟨⟨h₁, hb₁⟩, outward_mem false⟩, ⟨⟨hb.1, hb.2.le.trans hb₁⟩, outward_mem false⟩,
    ⟨⟨hc.1, hc.2.le.trans hc₁⟩, outward_mem true⟩, ⟨⟨h₂, hc₁⟩, outward_mem true⟩]

theorem quadCorner_sum_eq_iff (hb : b' < b) (hc : c' < c) {y y' : stdSimplex ℝ (Fin 4)} :
    ∑ i, y i • quadCorner b b' c' c i = ∑ i, y' i • quadCorner b b' c' c i ↔
      ∃ s, ∀ i, y' i = y i + s * (quadSlant hb hc).coord i := by
  have e (y : stdSimplex ℝ (Fin 4)) : ∑ i, y i • quadCorner b b' c' c i =
      (y 0 * b + y 1 * b' + y 2 * c' + y 3 * c, y 2 + y 3 - y 0 - y 1) := by
    simp only [Fin.sum_univ_four, quadCorner, outward]
    ext <;> simp
    ring
  have h := y.2.2
  have h' := y'.2.2
  rw [Fin.sum_univ_four] at h h'
  rw [e, e, Prod.ext_iff]
  constructor
  · rintro ⟨h₁, h₂⟩
    refine ⟨(y' 0 - y 0) / (c - c'), fun i => ?_⟩
    have hc' := (sub_pos.2 hc).ne'
    have h₃ : y' 1 - y 1 = -(y' 0 - y 0) := by linarith!
    have h₄ : y' 3 - y 3 = -(y' 2 - y 2) := by linarith!
    have h₅ : (y' 2 - y 2) * (c - c') = (y' 0 - y 0) * (b - b') := by
      linear_combination h₁ + b' * h₃ + c * h₄
    fin_cases i <;> simp [quadSlant] <;> field_simp
    · ring
    · linear_combination (c - c') * h₃
    · linear_combination h₅
    · linear_combination (c - c') * h₄ - h₅
  · rintro ⟨s, hs⟩
    have h₀ := hs 0
    have h₁ := hs 1
    have h₂ := hs 2
    have h₃ := hs 3
    simp [quadSlant] at h₀ h₁ h₂ h₃
    constructor <;> simp only [h₀, h₁, h₂, h₃] <;> ring

variable {W : HQFT.Cobordism.{0} 2} {Γ : RibbonGraph W} (a : Γ.Flank) (hb : b' ∈ Ico 0 b)
  (hb₁ : b ≤ 1) (hc : c' ∈ Ico 0 c) (hc₁ : c ≤ 1)

/-- **The flat tetrahedron** with four corners on a sheet. -/
def flatQuad : C(stdSimplex ℝ (Fin 4), W.W) where
  toFun y := sheet a (∑ i, y i • quadCorner b b' c' c i)
  continuous_toFun := (continuousOn_sheet a).comp_continuous
    (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp
      continuous_subtype_val).smul continuous_const) (quadCorner_sum_mem hb hb₁ hc hc₁)

theorem flatQuad_tetraSide (i : Fin 4) (q : stdSimplex ℝ (Fin 3)) :
    flatQuad a hb hb₁ hc hc₁ (tetraSide i q) =
      sheet a (∑ j, q j • quadCorner b b' c' c (i.succAbove j)) :=
  congrArg (sheet a) (sum_tetraSide i q _)

variable {X : Type v'} [TopologicalSpace X] {x : X} {g : C(↥Γ.supportᶜ, X)} {η : ∀ q, Path (g q) x}
  {J : Type} {tri : J → C(stdSimplex ℝ (Fin 3), W.W)} {i j : J}

/-- **The flat tetrahedron lies on two triangles of a row.** -/
theorem isFlatOn_flatQuad
    (hi : ∀ q, tri i q = sheet a (∑ l, q l • ![(b, outward false), (c', outward true),
      (c, outward true)] l))
    (hj : ∀ q, tri j q = sheet a (∑ l, q l • ![(b, outward false), (b', outward false),
      (c', outward true)] l)) :
    (Γ.region g η tri).IsFlatOn (quadSlant hb.2 hc.2) (flatQuad a hb hb₁ hc hc₁) i j where
  pos_iff l := by
    have h₁ := hb.2
    have h₂ := hc.2
    fin_cases l <;> simp [quadSlant, h₁, h₂, h₁.le, h₂.le]
  flat_eq_iff := ⟨fun h => (quadCorner_sum_eq_iff hb.2 hc.2).1 (injOn_sheet a
    (quadCorner_sum_mem hb hb₁ hc hc₁ _) (quadCorner_sum_mem hb hb₁ hc hc₁ _) h),
    fun h => congrArg (sheet a) ((quadCorner_sum_eq_iff hb.2 hc.2).2 h)⟩
  face_fst := ContinuousMap.ext fun q => (hi q).trans <|
    ((flatQuad_tetraSide a hb hb₁ hc hc₁ 1 q).trans (congrArg (sheet a)
      (Finset.sum_congr rfl fun l _ => by fin_cases l <;> rfl))).symm
  face_snd := ContinuousMap.ext fun q => (hj q).trans <|
    ((flatQuad_tetraSide a hb hb₁ hc hc₁ 3 q).trans (congrArg (sheet a)
      (Finset.sum_congr rfl fun l _ => by fin_cases l <;> rfl))).symm

end FurtherTheory.GraphHQFT.RibbonGraph

end
