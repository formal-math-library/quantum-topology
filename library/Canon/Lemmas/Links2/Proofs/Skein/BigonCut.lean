/-
The cut of the bigon along its middle arc, in the proofs and officially.
-/
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Cut.HalfCoord
import Canon.Published2.BigonCut

/-!
# Cutting the bigon along its middle arc

The bigon of the proofs is the closed disc without its top and its bottom, the official one is the
strip `[0, 1] × ℝ`.  The strip coordinates of the disc are a diffeomorphism, which carries the two
halves of the disc to the two halves of the strip and the vertical diameter to the middle line.

## Main results

* `Published2.Links.BigonCut.stripDiffeomorph`: the bigons are diffeomorphic.
* `Published2.Links.BigonCut.gluing_eq`: the gluings of two bigons agree.
* `Published2.Links.BigonCut.mem_middleArc_iff`: the arcs along which the bigon is cut agree.
-/

open Canon.Skein.Bigon Set
open Canon.Skein (bigon)
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BigonCut

/-- The position across the strip is smooth. -/
theorem contMDiff_position :
    ContMDiff (𝓡∂ 2) (𝓡∂ 1) ∞ fun q : bigon.punctured =>
      (⟨(stripInv q).1, stripInv_mem q⟩ : Icc (0 : ℝ) 1) := by
  refine contMDiff_iff_comp_subtypeVal_Icc.2 ⟨continuous_stripInv.fst.subtype_mk _, ?_⟩
  exact (contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).contMDiff.comp contMDiff_stripInv

/-- The bigon of the proofs is diffeomorphic to the official bigon, by the strip coordinates. -/
def stripDiffeomorph :
    bigon.punctured ≃ₘ^∞⟮𝓡∂ 2, (𝓡∂ 1).prod 𝓘(ℝ, ℝ)⟯ (Icc (0 : ℝ) 1 × ℝ) where
  toFun q := (⟨(stripInv q).1, stripInv_mem q⟩, (stripInv q).2)
  invFun p := stripPoint p.1 p.2
  left_inv q := stripPoint_stripInv q
  right_inv p := by simp [stripInv_stripPoint p.1.2]
  contMDiff_toFun := contMDiff_position.prodMk
    ((contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (n := ∞)).contMDiff.comp contMDiff_stripInv)
  contMDiff_invFun :=
    (contMDiffOn_stripPoint (x := (Prod.fst : ℝ × ℝ → ℝ)) (y := Prod.snd) contDiff_fst contDiff_snd
      (s := Prod.fst ⁻¹' Icc (0 : ℝ) 1) fun _ hp => hp).comp_contMDiff
      (f := fun p : Icc (0 : ℝ) 1 × ℝ => ((p.1 : ℝ), p.2))
      ((contMDiff_subtypeVal_Icc.comp contMDiff_fst).prodMk_space contMDiff_snd) fun p => p.1.2

/-- A half of the disc is the official half of the strip. -/
theorem half_eq (k : Fin 2) (q : bigon.punctured) :
    Skein.Bigon.IsCoproduct.half k (stripDiffeomorph q) = stripDiffeomorph (halfProj k q) := by
  obtain ⟨p, rfl⟩ : ∃ p, stripDiffeomorph.symm p = q :=
    ⟨stripDiffeomorph q, stripDiffeomorph.symm_apply_apply q⟩
  have hp : (p.1 + (k : ℕ) : ℝ) / 2 ∈ Icc (0 : ℝ) 1 := by
    have := p.1.2
    fin_cases k <;> simp <;> constructor <;> linarith [this.1, this.2]
  have h : halfProj k (stripDiffeomorph.symm p) =
      stripDiffeomorph.symm (⟨(p.1 + (k : ℕ)) / 2, hp⟩, p.2) := halfProj_stripPoint k p.1.2 p.2
  rw [h, Diffeomorph.apply_symm_apply, Diffeomorph.apply_symm_apply]
  exact Prod.ext (projIcc_of_mem zero_le_one hp) rfl

/-- **The gluings of two bigons agree**: under the strip coordinates the projection of the two
pieces of the middle cut onto the bigon is the official gluing. -/
theorem gluing_eq (q : bigon.punctured ⊕ bigon.punctured) :
    BigonCut.gluing (Sum.map stripDiffeomorph stripDiffeomorph q) =
      stripDiffeomorph (Sum.elim (middleCut.proj (0 : Fin 2)) (middleCut.proj (1 : Fin 2)) q) := by
  rcases q with q | q
  exacts [half_eq 0 q, half_eq 1 q]

/-- **The cuts agree**: the arc along which the proofs cut the bigon is the middle line. -/
theorem mem_middleArc_iff (q : bigon.punctured) :
    q.1 ∈ middleArc.inner ↔ ((stripDiffeomorph q).1 : ℝ) = 1 / 2 := by
  have hs : √(1 - Canon.SmoothDisc.val q.1 1 ^ 2) ≠ 0 :=
    (Real.sqrt_pos.2 (sub_pos.2 (sq_val_one_lt q))).ne'
  have h : ((stripDiffeomorph q).1 : ℝ) =
      (Canon.SmoothDisc.val q.1 0 / √(1 - Canon.SmoothDisc.val q.1 1 ^ 2) + 1) / 2 := rfl
  refine mem_inner_middleArc.trans ((and_iff_left (sq_val_one_lt q)).trans ?_)
  rw [h, div_left_inj' two_ne_zero, add_eq_right, div_eq_zero_iff, or_iff_left hs]

end Published2.Links.BigonCut
