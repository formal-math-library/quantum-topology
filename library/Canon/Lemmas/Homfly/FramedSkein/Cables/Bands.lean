/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Homfly.FramedSkein.CableLinking
import Canon.Lemmas.Homfly.FramedSkein.Cables.Action
import Canon.Lemmas.Homfly.FramedSkein.CoreFraming
import Canon.Lemmas.Homfly.FramedSkein.Spanning.AnnulusKnot
import Canon.Lemmas.Skein.Bracket.LiftedBands

/-!
# The cables of the core of the solid torus

The curve of class `γ (1, 0)` of the boundary torus, pushed into the solid torus through the
shell, as a band, its core in the coordinates of the covering, and its linking in space.

## Main definitions

* `Homfly.Cables.cable γ`: the band.

## Main results

* `Homfly.Cables.exists_shellMap_decorate_powerSum_one`: its class is that of `P₁` on the slope.
* `Homfly.Cables.totalLinkingIntegral_cable`: its linking in space.
* `Homfly.Cables.cable_core`: its core.
-/

open Skein Function Matrix Real
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.Cables

open TorusPlacement TorusAlgebra FramedAnnulus
open Braid (strandPerm strand)
open Braid.ClosedBraid (numCycles cycleMin strandPos pagePos)

/-- The band of the cable of class `γ (1, 0)` in the solid torus. -/
def cable (γ : SpecialLinearGroup (Fin 2) ℤ) : Fin 1 → ℝ × ℝ → (Circle × ℝ) × ℝ := fun _ p =>
  Collar.outer Lens.shell (slopeEmbedding γ ((Circle.exp (2 * π * p.1), -1 + 8⁻¹ * p.2), 0))

/-- The bands of the closure of the empty braid on one strand. -/
theorem braidBands_nil_one (i : Fin (numCycles (strandPerm (n := 1)
    ([] : List (Fin (1 - 1) × Bool))))) (p : ℝ × ℝ) :
    braidBands (n := 1) ([] : List (Fin (1 - 1) × Bool)) i p =
      ((Circle.exp (2 * π * p.1), -1 + 8⁻¹ * p.2), 0) := by
  have h : Function.minimalPeriod (strandPerm ([] : List (Fin (1 - 1) × Bool)))
      (cycleMin (strandPerm ([] : List (Fin (1 - 1) × Bool))) i) = 1 :=
    Function.minimalPeriod_eq_one_iff_isFixedPt.2 (Subsingleton.elim _ _)
  simp [braidBands, ClosedBraidBand.band, ClosedBraidBand.angle, h, strandPos,
    strand, pagePos]

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The decorated core of a slope gives the cable. -/
theorem exists_shellMap_decorate_core (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ∃ hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (cable γ),
      shellMap a z δ
          (decorate a z δ γ (FramedAnnulus.closure a z δ ([] : List (Fin (1 - 1) × Bool)))) =
        FramedSkein.mk _ a z δ (cable γ) hb := by
  have hn : numCycles (strandPerm (n := 1) ([] : List (Fin (1 - 1) × Bool))) = 1 := by decide
  rw [← collarAction_shell_one, FramedAnnulus.closure, decorate_mk_bands,
    show (1 : FramedSkeinAlgebra annulusOrientation a z δ) =
      FramedSkein.mk _ a z δ Fin.elim0 (IsBandFamily.of_fin_zero _) from rfl]
  obtain ⟨hc, e⟩ := FramedSkein.collarAction_apply_mk a z δ Lens.isCollarOfEnd_shell
    (fun i p => slopeEmbedding γ (braidBands (n := 1) ([] : List (Fin (1 - 1) × Bool)) i p))
    ((isBandFamily_braidBands _).comp_of_preserves (contMDiff_slopeEmbedding γ)
      (injective_slopeEmbedding γ) (preserves_slopeEmbedding γ))
    (Fin.elim0 : Fin 0 → ℝ × ℝ → (Circle × ℝ) × ℝ) (IsBandFamily.of_fin_zero _)
  have hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (cable γ) := by
    have h := hc.reindex (σ := fun i : Fin 1 => Fin.castAdd 0 (finCongr hn.symm i))
      ((Fin.castAdd_injective _ 0).comp (finCongr hn.symm).injective)
    convert h using 2 with i
    funext p
    simp only [cable, Fin.append_left]
    erw [braidBands_nil_one]
  refine ⟨hb, e.trans (FramedSkein.mk_congr _ a z δ (OrientedLinkClass.mk_eq_of_reindex _ _
    ((finCongr (Nat.add_zero _)).trans (finCongr hn)) fun i => ?_))⟩
  induction i using Fin.addCases with
  | left i =>
    funext p
    rw [Fin.append_left]
    simp only [cable]
    erw [braidBands_nil_one]
  | right i => exact i.elim0

variable {K : Type*} [Field K] (v s : Kˣ)

/-- The power sum `P₁` is the core. -/
theorem powerSum_one : powerSum v s 1 =
    FramedAnnulus.closure _ _ _ (n := 1) ([] : List (Fin (1 - 1) × Bool)) := by
  rw [powerSum, Finset.sum_range_one, show crossingWord 1 0 = [] from rfl, Nat.cast_one,
    show QuantumGroup.qInt s (1 : ℤ) = 1 by simp [QuantumGroup.qInt], inv_one, one_smul]

/-- The decorated power sum `P₁` of a slope gives the cable. -/
theorem exists_shellMap_decorate_powerSum_one (γ : SpecialLinearGroup (Fin 2) ℤ) :
    ∃ hb : IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (cable γ),
      shellMap _ _ _ (decorate _ _ _ γ (powerSum v s 1)) =
        FramedSkein.mk _ (↑v⁻¹ : K) ((s : K) - ↑s⁻¹) (((↑v⁻¹ : K) - v) / ((s : K) - ↑s⁻¹))
          (cable γ) hb := by
  rw [powerSum_one]
  exact exists_shellMap_decorate_core _ _ _ γ

/-- The linking of the cable in space. -/
theorem totalLinkingIntegral_cable (γ : SpecialLinearGroup (Fin 2) ℤ) :
    totalLinkingIntegral (fun i p => unknotTube (cable γ i p)) =
      4 * π * ((-(γ 0 0 * γ 1 0) : ℤ) : ℝ) :=
  totalLinkingIntegral_cableBand γ

/-- The core of the cable in the covering of the solid torus. -/
theorem cable_core (γ : SpecialLinearGroup (Fin 2) ℤ) (i : Fin 1) (t : ℝ) :
    cable γ i (t, 0) = Lens.solidCover (2 * π) !₂[(γ 0 0 : ℝ) * t - (γ 0 1 : ℝ) / 8,
      exp 2 * cos (2 * π * ((γ 1 0 : ℝ) * t) - (γ 1 1 : ℝ) * (π / 4)),
      -(exp 2 * sin (2 * π * ((γ 1 0 : ℝ) * t) - (γ 1 1 : ℝ) * (π / 4)))] := by
  have hl : Collar.lift 0 = 2 := by norm_num [Collar.lift]
  have h0 : 2 * π * ((γ 0 0 : ℝ) * t - (γ 0 1 : ℝ) / 8) =
      (γ 0 0 : ℝ) * (2 * π * t) + (γ 0 1 : ℝ) * -(π / 4) := by ring
  have h1 : 2 * π * ((γ 1 0 : ℝ) * t) - (γ 1 1 : ℝ) * (π / 4) =
      (γ 1 0 : ℝ) * (2 * π * t) + (γ 1 1 : ℝ) * -(π / 4) := by ring
  simp only [Lens.solidCover_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h0, h1]
  simp only [cable, Collar.outer, slopeEmbedding, thickMatrix, axisAnnulus, Function.comp_apply,
    Prod.map_apply, id_eq, mul_zero, add_zero, arctan_neg, arctan_one, ← Circle.exp_intCast_mul,
    ← Circle.exp_add, hl, Lens.shell, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  rfl

end Homfly.Cables
