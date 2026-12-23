/-
The bicollar of the common surface of a smooth Heegaard splitting.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold3.SmoothHandlebody
import Canon.Lemmas.FurtherProofs.RationalSurgery.QuantumRep.InfiniteImage.ThickeningRange
import Mathlib.Geometry.Manifold.Algebra.Structures

/-!
# The bicollar of a Heegaard surface

The gradient push of the standard surface is a collar of `ℝ × Σ` in space whose non-positive
heights are the points in the standard handlebody.  Carried by the map of an embedded handlebody
it is a bicollar of the common surface of a smooth Heegaard splitting.

## Main results

* `Manifold3.GenusBound.exists_standardCollar`: the collar in space.
-/

open scoped Manifold ContDiff Topology Gradient
open Set Filter Module

noncomputable section

namespace FurtherProofs.RationalSurgery.Manifold3.GenusBound

open _root_.Manifold3
open Surface.StandardModel

/-- Space. -/
@[reducible] private def E3 := EuclideanSpace ℝ (Fin 3)

/-- A function of the line which vanishes only at `0` and has positive derivative there is
positive exactly at the positive numbers. -/
theorem pos_iff_of_hasDerivAt {φ : ℝ → ℝ} (hc : Continuous φ) (hz : ∀ r, φ r = 0 ↔ r = 0) {c : ℝ}
    (hd : HasDerivAt φ c 0) (hpos : 0 < c) (r : ℝ) : φ r ≤ 0 ↔ r ≤ 0 := by
  have hev : ∀ᶠ u in 𝓝[≠] (0 : ℝ), 0 < slope φ 0 u :=
    (hasDerivAt_iff_tendsto_slope.1 hd).eventually (lt_mem_nhds hpos)
  have hsl : ∀ u, slope φ 0 u = φ u / u := fun u => by
    rw [slope_def_field, (hz 0).2 rfl, sub_zero, sub_zero]
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hnear : ∀ u, u ≠ 0 → |u| < ε → 0 < φ u / u := fun u hu hue => by
    rw [← hsl u]
    exact hball ⟨by simpa using hue, hu⟩
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · refine iff_of_true ?_ hr.le
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hu'⟩ : ∃ u, r < u ∧ u < 0 ∧ -ε < u :=
      ⟨max (r / 2) (-ε / 2), lt_of_lt_of_le (by linarith) (le_max_left _ _),
        max_lt (by linarith) (by linarith), lt_of_lt_of_le (by linarith) (le_max_right _ _)⟩
    have h1 := hnear u hu'.1.ne (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h2 : φ u < 0 := by
      rcases div_pos_iff.1 h1 with ⟨-, h⟩ | ⟨h, -⟩
      · linarith
      · exact h
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.le hc.continuousOn ⟨h2.le, hcon.le⟩
    linarith [hv.2, (hz v).1 hv0, hu'.1]
  · exact iff_of_true ((hz 0).2 rfl).le le_rfl
  · refine iff_of_false (fun hcon => ?_) hr.not_ge
    obtain ⟨u, hu, hu'⟩ : ∃ u, u < r ∧ 0 < u ∧ u < ε :=
      ⟨min (r / 2) (ε / 2), lt_of_le_of_lt (min_le_left _ _) (by linarith),
        lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
    have h1 := hnear u hu'.1.ne' (abs_lt.2 ⟨by linarith, by linarith⟩)
    have h2 : 0 < φ u := (div_pos_iff_of_pos_right hu'.1).1 h1
    obtain ⟨v, hv, hv0⟩ := intermediate_value_Icc' hu.le hc.continuousOn ⟨hcon, h2.le⟩
    linarith [hv.1, (hz v).1 hv0, hu'.1]

/-- **A collar of the standard surface in space**, inside a given neighbourhood: an injective
local diffeomorphism whose non-positive heights are its points in the standard handlebody. -/
theorem exists_standardCollar (g : ℕ) {U : Set E3} (hU : IsOpen U)
    (hSU : Surface.standard g ⊆ U) :
    ∃ b : ℝ × Surface.standard g → E3,
      (∀ p, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ b p) ∧ Function.Injective b ∧
      range b ⊆ U ∧ (∀ y, b (0, y) = y) ∧ ∀ p, b p ∈ smoothHandlebody g ↔ p.1 ≤ 0 := by
  obtain ⟨δ, hδ, hinj, hbij, hrange⟩ :=
    QuantumRep.exists_standardThickening_range_subset g hU hSU
  set b : ℝ × Surface.standard g → E3 := fun p => QuantumRep.standardThickening g δ p.swap
  have hbs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ b :=
    (QuantumRep.contMDiff_standardThickening g δ).comp (contMDiff_snd.prodMk contMDiff_fst)
  have hswap : ∀ p : ℝ × Surface.standard g,
      Function.Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) b p) := fun p => by
    let sw := Diffeomorph.prodComm 𝓘(ℝ, ℝ) (𝓡 2) ℝ (Surface.standard g) ∞
    have h1 := mfderiv_comp p
      ((QuantumRep.contMDiff_standardThickening g δ _).mdifferentiableAt (by simp))
      (sw.mdifferentiable (by simp) p)
    change Function.Bijective
      (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) (QuantumRep.standardThickening g δ ∘ sw) p)
    rw [h1]
    exact (hbij _).comp (sw.mfderivToContinuousLinearEquiv (by simp) p).bijective
  refine ⟨b, fun p => Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun _ => hbs.contMDiffAt) (hswap p),
    hinj.comp Prod.swap_injective, fun _ ⟨p, hp⟩ => hp ▸ hrange (mem_range_self _),
    fun y => QuantumRep.standardThickening_apply_zero g δ y, fun p => ?_⟩
  obtain ⟨r, y⟩ := p
  rw [smoothHandlebody_eq]
  change defect g (b (r, y)) ≤ 0 ↔ r ≤ 0
  have hline : HasDerivAt (fun t : ℝ => b (t, y))
      (δ • ∇ (defect g) (y : E3)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => δ * Real.arctan t) δ 0 := by
      simpa using (Real.hasDerivAt_arctan 0).const_mul δ
    have h2 : (fun t : ℝ => b (t, y)) =
        fun t : ℝ => (y : E3) + (δ * Real.arctan t) • ∇ (defect g) (y : E3) := rfl
    rw [h2]
    exact (h1.smul_const (∇ (defect g) (y : E3))).const_add (y : E3)
  have hG : HasFDerivAt (defect g) (fderiv ℝ (defect g) (y : E3)) (b (0, y)) := by
    rw [show b (0, y) = y from QuantumRep.standardThickening_apply_zero g δ y]
    exact ((Surface.contDiff_defect g).differentiable (by simp) _).hasFDerivAt
  have hd := hG.comp_hasDerivAt 0 hline
  refine pos_iff_of_hasDerivAt ((Surface.contDiff_defect g).continuous.comp
    (hbs.continuous.comp (Continuous.prodMk_left y))) (fun t => ?_) hd ?_ r
  · refine ⟨fun ht => ?_, fun ht => ?_⟩
    · have hmem : b (t, y) ∈ Surface.standard g :=
        ((Surface.isRegularLevelSet_standard g).mem_iff _).2 ht
      have h2 : QuantumRep.standardThickening g δ (y, t) =
          QuantumRep.standardThickening g δ (⟨b (t, y), hmem⟩, 0) :=
        (QuantumRep.standardThickening_apply_zero g δ ⟨b (t, y), hmem⟩).symm
      exact congrArg Prod.snd (hinj h2)
    · subst ht
      change defect g (b (0, y)) = 0
      rw [show b (0, y) = y from QuantumRep.standardThickening_apply_zero g δ y]
      exact ((Surface.isRegularLevelSet_standard g).mem_iff _).1 y.2
  · rw [map_smul, smul_eq_mul, ← Manifold.inner_gradient_left, real_inner_self_eq_norm_sq]
    have hne : ∇ (defect g) (y : E3) ≠ 0 := fun h0 => fderiv_defect_ne_zero y.2 (by
      rw [Manifold.fderiv_eq_innerSL_gradient, h0, map_zero])
    positivity

end FurtherProofs.RationalSurgery.Manifold3.GenusBound
