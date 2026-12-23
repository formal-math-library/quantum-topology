/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Coordinates
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Square
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Thickening.SquareIsotopy

/-!
# Isotopies of a strip

A bijection of a strip that keeps the corners keeps the sides.  There is an isotopy to it, which on
the middles of the arc and of the coupon runs along straight lines.

## Main definitions

* `FurtherTheory.GraphHQFT.RibbonGraph.toSquare`: a strip as the unit square.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.sides_of_corners`: the sides.
* `FurtherTheory.GraphHQFT.RibbonGraph.exists_stripIsotopy`: the isotopy.
-/

open Set Function RibbonGraphB
open FurtherTheorems.GraphHQFT.Thickening (hat exists_squareIsotopy)
open scoped unitInterval

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph

/-- The coordinates of a strip as those of the unit square: along the framing and along the arc. -/
def toSquare : ℝ × ℝ ≃ₜ ℝ × ℝ where
  toFun p := ((1 + p.2) / 2, p.1)
  invFun p := (p.2, 2 * p.1 - 1)
  left_inv p := Prod.ext rfl (by ring)
  right_inv p := Prod.ext (by ring) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem toSquare_mem {p : ℝ × ℝ} : toSquare p ∈ unitSquare ↔ p ∈ stripBox := by
  have h₁ : 0 ≤ (1 + p.2) / 2 ↔ -1 ≤ p.2 := by constructor <;> intro h <;> linarith
  have h₂ : (1 + p.2) / 2 ≤ 1 ↔ p.2 ≤ 1 := by constructor <;> intro h <;> linarith
  change ((0 ≤ (1 + p.2) / 2 ∧ (1 + p.2) / 2 ≤ 1) ∧ _) ↔ (_ ∧ (-1 ≤ p.2 ∧ p.2 ≤ 1))
  rw [h₁, h₂, and_comm]
  rfl

theorem toSquare_corner (e z : Bool) : toSquare (level e, outward z) = (level z, level e) := by
  cases z <;> norm_num [toSquare, level, outward]

theorem toSquare_symm_mem {p : ℝ × ℝ} : toSquare.symm p ∈ stripBox ↔ p ∈ unitSquare := by
  rw [← toSquare_mem, Homeomorph.apply_symm_apply]

variable {α : ℝ × ℝ → ℝ × ℝ}

theorem bijOn_toSquare : BijOn toSquare stripBox unitSquare :=
  toSquare.toEquiv.bijOn fun _ => toSquare_mem

theorem bijOn_toSquare_symm : BijOn toSquare.symm unitSquare stripBox :=
  toSquare.symm.toEquiv.bijOn fun _ => toSquare_symm_mem

/-- A bijection of a strip that keeps the corners keeps the sides. -/
theorem sides_of_corners (hα : ContinuousOn α stripBox) (hb : BijOn α stripBox stripBox)
    (hc : ∀ e z, α (level e, outward z) = (level e, outward z)) :
    (∀ z, ∀ s ∈ Icc (0 : ℝ) 1, (α (s, outward z)).2 = outward z) ∧
      ∀ e, ∀ ζ ∈ Icc (-1 : ℝ) 1, (α (level e, ζ)).1 = level e := by
  obtain ⟨h₁, h₂⟩ := FieldTheoryResults.CutOpen.edges_of_corners (α := toSquare ∘ α ∘ toSquare.symm)
    (toSquare.continuous.comp_continuousOn (hα.comp toSquare.symm.continuous.continuousOn
      bijOn_toSquare_symm.mapsTo)) (bijOn_toSquare.comp (hb.comp bijOn_toSquare_symm))
    fun z e => by
      rw [← toSquare_corner, comp_apply, comp_apply, Homeomorph.symm_apply_apply, hc]
  refine ⟨fun z s hs => ?_, fun e ζ hζ => ?_⟩
  · have h := h₂ z s hs
    have e : toSquare.symm (level z, s) = (s, outward z) := by
      cases z <;> norm_num [toSquare, level, outward]
    rw [comp_apply, comp_apply, e] at h
    have h : (1 + (α (s, outward z)).2) / 2 = level z := h
    cases z <;> norm_num [level, outward] at h ⊢ <;> linarith
  · have h := h₁ e ((1 + ζ) / 2) ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    have e' : toSquare.symm ((1 + ζ) / 2, level e) = (level e, ζ) :=
      toSquare.symm_apply_apply (level e, ζ)
    rwa [comp_apply, comp_apply, e'] at h

/-- The inverse of a continuous bijection of a strip is continuous. -/
theorem exists_stripInverse (hα : ContinuousOn α stripBox) (hb : BijOn α stripBox stripBox) :
    ∃ β, ContinuousOn β stripBox ∧ BijOn β stripBox stripBox ∧ InvOn β α stripBox stripBox := by
  obtain ⟨β, hβ, hb', hi⟩ := FieldTheoryResults.CutOpen.exists_inverse (α := toSquare ∘ α ∘ toSquare.symm)
    (toSquare.continuous.comp_continuousOn (hα.comp toSquare.symm.continuous.continuousOn
      bijOn_toSquare_symm.mapsTo)) (bijOn_toSquare.comp (hb.comp bijOn_toSquare_symm))
  refine ⟨toSquare.symm ∘ β ∘ toSquare, toSquare.symm.continuous.comp_continuousOn
    (hβ.comp toSquare.continuous.continuousOn bijOn_toSquare.mapsTo),
    bijOn_toSquare_symm.comp (hb'.comp bijOn_toSquare), fun p hp => ?_, fun p hp => ?_⟩
  · have h := hi.1 (toSquare_mem.2 hp)
    rw [comp_apply, comp_apply, Homeomorph.symm_apply_apply] at h
    exact (congrArg toSquare.symm h).trans (toSquare.symm_apply_apply p)
  · have h := hi.2 (toSquare_mem.2 hp)
    exact toSquare.injective h

/-- **An isotopy of a strip** for a bijection that keeps the corners. -/
theorem exists_stripIsotopy (hα : ContinuousOn α stripBox) (hb : BijOn α stripBox stripBox)
    (hc : ∀ e z, α (level e, outward z) = (level e, outward z)) :
    ∃ F : I → ℝ × ℝ → ℝ × ℝ, Continuous (fun p : I × ℝ × ℝ => F p.1 p.2) ∧
      (∀ u, BijOn (F u) stripBox stripBox) ∧ (∀ p, F 0 p = p) ∧ EqOn (F 1) α stripBox ∧
        ∀ u e, ∀ ζ ∈ Icc (-1 : ℝ) 1, F u (level e, ζ) =
          (level e, ζ + u * ((α (level e, ζ)).2 - ζ)) := by
  obtain ⟨h₁, h₂⟩ := sides_of_corners hα hb hc
  have hsymm : ∀ x e, toSquare.symm (x, level e) = (level e, 2 * x - 1) := fun x e => rfl
  have hsymm' : ∀ e t, toSquare.symm (level e, t) = (t, outward e) := fun e t => by
    cases e <;> norm_num [toSquare, level, outward]
  obtain ⟨G, hG, hGh, hG₀, hG₁, hGm, -, hGl⟩ := exists_squareIsotopy
    (α := toSquare ∘ α ∘ toSquare.symm)
    (toSquare.continuous.comp_continuousOn (hα.comp toSquare.symm.continuous.continuousOn
      bijOn_toSquare_symm.mapsTo)) (bijOn_toSquare.comp (hb.comp bijOn_toSquare_symm))
    (fun e s hs => h₂ e (2 * s - 1) ⟨by linarith [hs.1], by linarith [hs.2]⟩)
    (fun e t ht => by
      rw [comp_apply, comp_apply, hsymm']
      show (1 + (α (t, outward e)).2) / 2 = level e
      rw [h₁ e t ht]
      cases e <;> norm_num [level, outward]) one_half_pos le_rfl
  refine ⟨fun u => toSquare.symm ∘ G u ∘ toSquare, ?_, fun u => ?_, fun p => ?_, fun p hp => ?_,
    fun u e ζ hζ => ?_⟩
  · exact toSquare.symm.continuous.comp (hG.comp
      (continuous_fst.prodMk (toSquare.continuous.comp continuous_snd)))
  · exact bijOn_toSquare_symm.comp (((Equiv.ofBijective _ (hGh u).bijective).bijOn
      fun p => hGm u p).comp bijOn_toSquare)
  · show toSquare.symm (G 0 (toSquare p)) = p
    rw [hG₀, Homeomorph.symm_apply_apply]
  · show toSquare.symm (G 1 (toSquare p)) = α p
    rw [hG₁ (toSquare_mem.2 hp), comp_apply, comp_apply, Homeomorph.symm_apply_apply,
      Homeomorph.symm_apply_apply]
  · have hx : (1 + ζ) / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hζ.1], by linarith [hζ.2]⟩
    have he : toSquare.symm ((1 + ζ) / 2, level e) = (level e, ζ) :=
      toSquare.symm_apply_apply (level e, ζ)
    show toSquare.symm (G u ((1 + ζ) / 2, level e)) = _
    rw [hGl u _ hx (level e) (by cases e <;> simp [level])]
    refine Prod.ext rfl ?_
    have h₀ : hat (1 / 2) 0 = 1 := by norm_num [hat]
    have h₁ : hat (1 / 2) 1 = 0 := by norm_num [hat]
    have h₂ : hat (1 / 2) (-1) = 0 := by norm_num [hat]
    cases e
    · have he : toSquare.symm ((1 + ζ) / 2, 0) = (0, ζ) := by simpa [level] using he
      show 2 * ((1 + ζ) / 2 + u * (hat (1 / 2) 0 *
        ((1 + (α (toSquare.symm ((1 + ζ) / 2, 0))).2) / 2 - (1 + ζ) / 2) +
          hat (1 / 2) (0 - 1) * _)) - 1 = ζ + u * ((α (0, ζ)).2 - ζ)
      rw [he, h₀, zero_sub, h₂]
      ring
    · have he : toSquare.symm ((1 + ζ) / 2, 1) = (1, ζ) := by simpa [level] using he
      show 2 * ((1 + ζ) / 2 + u * (hat (1 / 2) 1 * _ + hat (1 / 2) (1 - 1) *
        ((1 + (α (toSquare.symm ((1 + ζ) / 2, 1))).2) / 2 - (1 + ζ) / 2))) - 1 =
          ζ + u * ((α (1, ζ)).2 - ζ)
      rw [he, h₁, sub_self, h₀]
      ring

end FurtherTheory.GraphHQFT.RibbonGraph
