/-
The lengths of the chords at the ends of a disc.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CylindricalSetting
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.DiscEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.EndDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.KnotChords
import Canon.Lemmas.FurtherProofs.KnotContact.Quadric.Confined
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Lengths at the ends of a disc

If a structure is standard far away, then the chords at the finite punctures of a disc are together
at most as long as that at infinity.  The same holds for the structures of the quadric: their discs
stay in a ball that contains the knot, so the structure may be taken to be standard outside.

## Main results

* `KnotContact.IsDisc.sum_length_le_of_standard`: the lengths at the ends of a disc.
* `KnotContact.IsDisc.sum_length_le`: the same for the quadric.
* `KnotContact.IsDisc.sum_length_le_of_link`: the same for a knot and a point.
-/

open Set
open scoped ContDiff

noncomputable section

namespace KnotContact

open Compactness

variable {K : SpaceKnot} {k₀ : ℝ → ℝ} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}

/-- **Lengths at the ends of a disc** for a structure that is standard far away. -/
theorem IsDisc.sum_length_le_of_standard {L : Set Phase} (hL : IsLagrangianCone L) {R : ℝ}
    (hR : ∀ y ∈ L, ‖y.1‖ ≤ R) (hR0 : 0 ≤ R) (hfin : Finite (Chord L))
    (hnd : ∀ c : Chord L, c.IsNondegenerate) {J : Phase → Phase →L[ℝ] Phase} (hJ : IsCylindrical J)
    (hstd : ∀ y : Phase, y.2 ≠ 0 → R < ‖y.1‖ → ∀ v : Phase,
      J y v = (‖y.2‖⁻¹ • v.2, -(‖y.2‖ • v.1))) {c : Chord L} {e : Fin k → Chord L}
    (hu : IsDisc L J x u (stripCylinder (c, false)) fun i => stripCylinder (e i, false)) :
    ∑ i, (e i).length ≤ c.length := by
  have hT : (⟨J, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J :=
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h1 := (hasCylinderEnds_of_isDisc hT hR hR0 hstd hu
    (e' := Function.extend x (fun i => (e i, false)) fun _ => (c, false))
    fun j => hu.strictMono.injective.extend_apply _ _ j).sum_action_le
      (isSetting_cylindricalTargets hJ hL hR hfin hnd) hT
  rw [Finset.sum_image hu.strictMono.injective.injOn] at h1
  simpa [hu.strictMono.injective.extend_apply, chordCylinders] using h1

/-- **Lengths at the ends of a disc of the quadric**, with boundary on a cone over a compact set. -/
theorem IsDisc.sum_length_le_of_isLagrangianCone {L : Set Phase} (hL : IsLagrangianCone L) {R : ℝ}
    (hR : ∀ y ∈ L, ‖y.1‖ ≤ R) (hR0 : 0 ≤ R) (hfin : Finite (Chord L))
    (hnd : ∀ c : Chord L, c.IsNondegenerate) (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) {c : Chord L} {e : Fin k → Chord L}
    (hu : IsDisc L (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u (stripCylinder (c, false))
      fun i => stripCylinder (e i, false)) : ∑ i, (e i).length ≤ c.length := by
  have hc := hu.norm_fst_le (isCylindrical_quadricStructure (hk.comp (contDiff_id.norm_sq ℝ))
    fun q => hk₀ _).contDiffOn (isCylindrical_quadricStructure (hk.comp (contDiff_id.norm_sq ℝ))
    fun q => hk₀ _).apply_apply hR (fun y hy _ => isConvexAt_quadricStructure hk hk₀ hy)
    (fun w hw => norm_stripCylinder_le hR _ hw) fun i w hw => norm_stripCylinder_le hR _ hw
  -- a structure that is standard far away
  set k₁ : ℝ → ℝ := fun a => k₀ a * Real.smoothTransition (R ^ 2 + 1 - a)
  have hk1 : ContDiff ℝ ∞ k₁ := hk.mul (Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_id))
  have hk2 (a : ℝ) : k₁ a ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg (hk₀ a).1 (Real.smoothTransition.nonneg _),
      mul_le_one₀ (hk₀ a).2 (Real.smoothTransition.nonneg _) (Real.smoothTransition.le_one _)⟩
  set J := quadricStructure fun q => k₁ (‖q‖ ^ 2)
  have hJ : IsCylindrical J := isCylindrical_quadricStructure (hk1.comp (contDiff_id.norm_sq ℝ))
    fun q => hk2 _
  have hu' : IsDisc L J x u (stripCylinder (c, false)) fun i => stripCylinder (e i, false) := by
    refine { hu with holomorphic := fun z hz => ?_ }
    have h1 : k₁ (‖(u z).1‖ ^ 2) = k₀ (‖(u z).1‖ ^ 2) := by
      have h2 := pow_le_pow_left₀ (norm_nonneg _) (hc z hz) 2
      simp only [k₁]
      rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    have h2 : J (u z) = quadricStructure (fun q => k₀ (‖q‖ ^ 2)) (u z) := by
      simp only [J, quadricStructure, planarStructure, h1]
    rw [h2]
    exact hu.holomorphic z hz
  exact hu'.sum_length_le_of_standard hL (fun y hy => (hR y hy).trans (by linarith)) (R := R + 1)
    (by positivity) hfin hnd hJ fun y hy hyR v => quadricStructure_apply_of_eq_zero hy (by
      simp only [k₁]
      rw [Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero]) v

/-- **Lengths at the ends of a disc of the quadric.** -/
theorem IsDisc.sum_length_le (h : HasMorseChords K) (hk : ContDiff ℝ ∞ k₀)
    (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) {c : Chord (conormalCone K)}
    {e : Fin k → Chord (conormalCone K)}
    (hu : IsDisc (conormalCone K) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
      (stripCylinder (c, false)) fun i => stripCylinder (e i, false)) :
    ∑ i, (e i).length ≤ c.length := by
  obtain ⟨R, hR⟩ : ∃ R, ∀ s, ‖K 0 s‖ ≤ R := by
    obtain ⟨R, hR⟩ := ((K.periodic 0).compact_of_continuous (by positivity)
      (K.contDiff 0).continuous).isBounded.exists_norm_le
    exact ⟨R, fun s => hR _ ⟨s, rfl⟩⟩
  refine hu.sum_length_le_of_isLagrangianCone (isLagrangianCone_conormalCone K) (R := R) ?_
    ((norm_nonneg _).trans (hR 0)) (finite_chord h) (fun c => c.isNondegenerate h) hk hk₀
  rintro y ⟨-, s, hs, -⟩
  exact hs ▸ hR s

/-- The same for a knot and a point. -/
theorem IsDisc.sum_length_le_of_link {p : Space} (h : HasMorseLinkChords K p)
    (hk : ContDiff ℝ ∞ k₀) (hk₀ : ∀ a, k₀ a ∈ Icc (0 : ℝ) 1) {c : LinkChord K p}
    {e : Fin k → LinkChord K p}
    (hu : IsDisc (conormalCone K ∪ fibreCone p) (quadricStructure fun q => k₀ (‖q‖ ^ 2)) x u
      (c.cylinder false) fun i => (e i).cylinder false) : ∑ i, (e i).length ≤ c.length := by
  obtain ⟨R, hR⟩ := exists_norm_fst_le K p
  exact hu.sum_length_le_of_isLagrangianCone (c := .ofLinkChord c)
    (e := fun i => .ofLinkChord (e i)) (isLagrangianCone_union h.notMem)
    (fun y hy => (hR y hy).trans (le_max_right 0 R)) (le_max_left _ _) (finite_chord_union h)
    (Chord.isNondegenerate_union h) hk hk₀

end KnotContact
