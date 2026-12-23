/-
The map of tangent spaces along a map of the strip and the same map with a pole.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.SphereFamily
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleChange
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Hits.PoleFrame

/-!
# Adding a pole, on tangent spaces

A map of the strip and the same map with a pole differ, in the coordinates of the blow-down, by a
translation.  So the identity of these coordinates is a map from the tangent spaces along the one to
those along the other.  It is complex linear, and invertible except where the first map meets the
exceptional set.

## Main definitions

* `SeidelSmith.BlowDown.poleMap`: this map, read in frames.

## Main results

* `SeidelSmith.BlowDown.IsPoleChange.contDiffOn_poleMap`: it is smooth.
* `SeidelSmith.BlowDown.IsPoleChange.poleMap_mem_stripSections`: it carries sections to sections.
* `SeidelSmith.BlowDown.IsPoleChange.bijective_poleMap`: it is invertible off the crossing.
-/

open Filter Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith.BlowDown

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set X} {f : X → ℂ} {e : X}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {B : BlowDown J O f e F}
  {Θ : OpenPartialHomeomorph X F} {a c q : ℝ × ℝ} {r : ℝ} {κ : ℝ × ℝ → ℝ} {s : ℂ}
  {Tα Tβ : Set X} {x y : X} {ρ ρ' : StripRep d X}

/-- The derivative of the blow-down is complex linear. -/
theorem frameDeriv_structure {v : Fin d → ℂ} (hq : q.1 ∈ B.times) (hs : ρ.map q ∈ B.source)
    (hc : (ρ.frame q).comp (ρ.coframe q) = ContinuousLinearMap.id ℝ _) :
    frameDeriv B.toFun ρ q (ρ.coframe q (J q.1 (ρ.map q) (ρ.frame q v))) =
      Complex.I • frameDeriv B.toFun ρ q v :=
  (congrArg (derivAt B.toFun (ρ.map q)) (DFunLike.congr_fun hc _)).trans
    (B.holomorphic q.1 hq _ hs (ρ.frame q v))

/-- Where the blow-down is a local diffeomorphism its derivative along a frame is invertible. -/
theorem isInvertible_frameDeriv (hf : (ρ.frame q).comp (ρ.coframe q) = ContinuousLinearMap.id ℝ _ ∧
      (ρ.coframe q).comp (ρ.frame q) = ContinuousLinearMap.id ℝ _) (hs : ρ.map q ∈ B.source)
    (h0 : B.fst (B.toFun (ρ.map q)) ≠ 0 ∨ B.snd (B.toFun (ρ.map q)) ≠ 0) :
    (frameDeriv B.toFun ρ q).IsInvertible :=
  isInvertible_of_bijective ((B.bijective_derivAt hs h0).comp
    (ContinuousLinearMap.IsInvertible.of_inverse hf.1 hf.2).bijective)

variable (B c r ρ ρ') in
/-- The map from coordinates in the frame of `ρ` to those in the frame of `ρ'`: near `c` it is the
identity in the coordinates of the blow-down, elsewhere the identity of tangent spaces. -/
def poleMap (q : ℝ × ℝ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) :=
  open Classical in
  if StripRep.distFrom c q < 3 * r then
    (frameDeriv B.toFun ρ' q).inverse.comp (frameDeriv B.toFun ρ q)
  else (ρ'.coframe q).comp (ρ.frame q)

section Map

variable (h : B.IsPoleChange Θ c r κ s ρ.map ρ'.map)
include h

/-- The disc lies in the strip. -/
theorem IsPoleChange.mem_strip (hq : StripRep.distFrom c q ≤ 3 * r) : q ∈ HeegaardFloer.strip :=
  ⟨Ioo_subset_Icc_self (h.interior q hq), mem_univ _⟩

/-- The map without the pole has values in the part with coordinates. -/
theorem IsPoleChange.mem_source_left (hq : StripRep.distFrom c q ≤ 3 * r) : ρ.map q ∈ B.source :=
  B.finite_subset (h.isChart.subset (h.mem_chart q hq))

variable (ha : StripRep.distFrom c a < r)
  (ha0 : ∀ q, StripRep.distFrom c q < r → (B.fst (B.toFun (ρ.map q)) = 0 ↔ q = a))
include ha ha0

/-- Off the crossing the map without the pole avoids the exceptional set. -/
theorem IsPoleChange.fst_eq_zero_iff (hq : StripRep.distFrom c q ≤ 3 * r) :
    B.fst (B.toFun (ρ.map q)) = 0 ↔ q = a := by
  rcases lt_or_ge (StripRep.distFrom c q) r with h1 | h1
  · exact ha0 q h1
  · exact ⟨fun h2 => absurd h2 (h.fst_ne_zero q h1 hq), fun h2 => absurd h1 (h2 ▸ ha.not_ge)⟩

/-- The map with the pole avoids the centre. -/
theorem IsPoleChange.ne_zero_right (hq : StripRep.distFrom c q ≤ 3 * r) :
    B.fst (B.toFun (ρ'.map q)) ≠ 0 ∨ B.snd (B.toFun (ρ'.map q)) ≠ 0 := by
  rw [h.toFun_eq q hq, map_add, map_smul, B.fst_vector, smul_zero, add_zero]
  rcases eq_or_ne q a with rfl | h1
  · have h2 := (h.fst_eq_zero_iff ha ha0 hq).2 rfl
    refine Or.inr ?_
    rw [map_add, map_smul, B.snd_vector, B.snd_eq _ (h.isChart.subset (h.mem_chart q hq)), h2,
      zero_mul, zero_add, smul_eq_mul, mul_one, h.eq_one q ha.le, Complex.ofReal_one, one_mul]
    exact h.ne_zero
  · exact Or.inl fun h2 => h1 ((h.fst_eq_zero_iff ha ha0 hq).1 h2)

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {φ φ' : WhitneyClass Tα Tβ x y}

section Right

variable (hρ' : ρ'.IsOver φ')
include hρ'

/-- Along the map with the pole the derivative of the blow-down is invertible. -/
theorem IsPoleChange.isInvertible_frameDeriv (hq : StripRep.distFrom c q ≤ 3 * r) :
    (frameDeriv B.toFun ρ' q).IsInvertible :=
  BlowDown.isInvertible_frameDeriv (hρ'.2.1 q (h.mem_strip hq)) (h.mem_source q hq)
    (h.ne_zero_right ha ha0 hq)

/-- Near the crossing the map is the identity in the coordinates of the blow-down. -/
theorem IsPoleChange.frameDeriv_poleMap (hq : StripRep.distFrom c q < 3 * r) (v : Fin d → ℂ) :
    frameDeriv B.toFun ρ' q (B.poleMap c r ρ ρ' q v) = frameDeriv B.toFun ρ q v := by
  rw [poleMap, if_pos hq]
  exact (h.isInvertible_frameDeriv ha ha0 hρ' hq.le).self_apply_inverse _

/-- Outside the disc the map is the identity of tangent spaces. -/
theorem IsPoleChange.poleMap_eq (hq : q ∈ HeegaardFloer.strip)
    (h2 : 2 * r ≤ StripRep.distFrom c q) :
    B.poleMap c r ρ ρ' q = (ρ'.coframe q).comp (ρ.frame q) := by
  by_cases h3 : StripRep.distFrom c q < 3 * r
  · ext1 v
    refine (h.isInvertible_frameDeriv ha ha0 hρ' h3.le).injective ?_
    rw [h.frameDeriv_poleMap ha ha0 hρ' h3]
    have h4 : ρ'.frame q (ρ'.coframe q (ρ.frame q v)) = ρ.frame q v :=
      DFunLike.congr_fun (hρ'.2.1 q hq).1 _
    change derivAt B.toFun (ρ.map q) (ρ.frame q v) =
      derivAt B.toFun (ρ'.map q) (ρ'.frame q (ρ'.coframe q (ρ.frame q v)))
    rw [h4, h.eq_outside q hq h2]
  · rw [poleMap, if_neg h3]

/-- Outside the disc it does not change the field of a section. -/
theorem IsPoleChange.frame_poleMap (hq : q ∈ HeegaardFloer.strip)
    (h2 : 2 * r ≤ StripRep.distFrom c q) (v : Fin d → ℂ) :
    ρ'.frame q (B.poleMap c r ρ ρ' q v) = ρ.frame q v := by
  rw [h.poleMap_eq ha ha0 hρ' hq h2]
  exact DFunLike.congr_fun (hρ'.2.1 q hq).1 _

/-- The map has a cut-off at the disc. -/
theorem IsPoleChange.exists_isSpliceCutoff : ∃ χ,
    Orientation.IsSpliceCutoff χ ρ ρ' (B.poleMap c r ρ ρ') fun _ : Fin 1 => a := by
  have h1 : ∀ q, StripRep.distFrom c q ≤ 2 * r → q ∈ Ioo (0 : ℝ) 1 ×ˢ univ := fun q hq =>
    ⟨h.interior q (by linarith [h.radius_pos]), mem_univ _⟩
  obtain ⟨χ, hχ, h2⟩ := Orientation.exists_discCutoff (mul_pos two_pos h.radius_pos) h1
  have h3 : StripRep.distFrom c a < 2 * r := by linarith [h.radius_pos]
  refine ⟨χ, hχ, fun _ => ?_, fun _ => h1 a h3.le, fun q hq hne => ?_⟩
  · filter_upwards [(isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds h3] with q hq
      using h2 q (le_of_lt hq)
  · have h4 : 2 * r ≤ StripRep.distFrom c q := le_of_not_ge fun h5 => hne (h2 q h5)
    refine ⟨h.eq_outside q hq h4, (h.poleMap_eq ha ha0 hρ' hq h4).trans ?_⟩
    simp [Orientation.frameChange]

variable (hρ : ρ.IsOver φ)
include hρ

/-- The map is smooth. -/
theorem IsPoleChange.contDiffOn_poleMap :
    ContDiffOn ℝ ∞ (B.poleMap c r ρ ρ') HeegaardFloer.strip := by
  intro q hq
  rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with h1 | h1
  · have h2 := (h.isInvertible_frameDeriv ha ha0 hρ' h1.le).contDiffAt_map_inverse (n := ∞)
    refine ((h2.comp_contDiffWithinAt q (contDiffWithinAt_frameDeriv hρ' B.isOpen_source
      B.contMDiffOn_toFun hq (h.mem_source q h1.le))).clm_comp (contDiffWithinAt_frameDeriv hρ
        B.isOpen_source B.contMDiffOn_toFun hq
          (h.mem_source_left h1.le))).congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt (continuous_distFrom c) continuous_const).mem_nhds h1)] with p hp
    exact if_pos hp
  · have h2 : ∀ p ∈ HeegaardFloer.strip, 2 * r ≤ StripRep.distFrom c p →
        ρ'.map p ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (ρ'.map q)).source → B.poleMap c r ρ ρ' p =
          Ring.inverse (ρ'.frameInChart (ρ'.map q) p) * ρ.frameInChart (ρ'.map q) p := by
      intro p hp h3 h4
      have h5 := Orientation.frameChange_eq_chart (r := ρ) (c := 0) hρ' hp
        (by simpa using h.eq_outside p hp h3) h4
      rw [h.poleMap_eq ha ha0 hρ' hp h3]
      simpa [Orientation.frameChange] using h5
    have h3 : 2 * r < StripRep.distFrom c q := by linarith [h.radius_pos]
    have h4 : ρ'.map q ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) (ρ'.map q)).source := mem_extChartAt_source _
    obtain ⟨h5, h6⟩ := Orientation.contDiffWithinAt_frameInChart hρ' hq h4
    have h7 := Orientation.contDiffWithinAt_frameInChart hρ hq
      (z := ρ'.map q) (h.eq_outside q hq h3.le ▸ h4)
    obtain ⟨a, ha⟩ := Orientation.frameInChart_inverse (hρ'.2.1 q hq) h4
    refine (((ha ▸ contDiffAt_ringInverse ℝ a : ContDiffAt ℝ ∞ Ring.inverse
      (ρ'.frameInChart (ρ'.map q) q)).comp_contDiffWithinAt q h5).mul
        h7.1).congr_of_eventuallyEq_of_mem ?_ hq
    filter_upwards [h6, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      ((isOpen_lt continuous_const (continuous_distFrom c)).mem_nhds h3)] with p hp hps hp3
    exact h2 p hps hp3.le hp

/-- The map is complex linear. -/
theorem IsPoleChange.poleMap_structure (hq : q ∈ HeegaardFloer.strip) (v : Fin d → ℂ) :
    B.poleMap c r ρ ρ' q (ρ.coframe q (J q.1 (ρ.map q) (ρ.frame q v))) =
      ρ'.coframe q (J q.1 (ρ'.map q) (ρ'.frame q (B.poleMap c r ρ ρ' q v))) := by
  rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with h1 | h1
  · refine (h.isInvertible_frameDeriv ha ha0 hρ' h1.le).injective ?_
    rw [h.frameDeriv_poleMap ha ha0 hρ' h1,
      frameDeriv_structure (h.mem_times q h1.le) (h.mem_source_left h1.le) (hρ.2.1 q hq).1,
      frameDeriv_structure (h.mem_times q h1.le) (h.mem_source q h1.le) (hρ'.2.1 q hq).1,
      h.frameDeriv_poleMap ha ha0 hρ' h1]
  · have h2 : 2 * r ≤ StripRep.distFrom c q := by linarith [h.radius_pos]
    rw [h.frame_poleMap ha ha0 hρ' hq h2, h.poleMap_eq ha ha0 hρ' hq h2, h.eq_outside q hq h2]
    exact congrArg (ρ'.coframe q) (DFunLike.congr_fun (hρ.2.1 q hq).1 _)

/-- Off the crossing the map is invertible. -/
theorem IsPoleChange.bijective_poleMap (hq : q ∈ HeegaardFloer.strip) (hqa : q ≠ a) :
    Function.Bijective (B.poleMap c r ρ ρ' q) := by
  rcases lt_or_ge (StripRep.distFrom c q) (3 * r) with h1 | h1
  · rw [poleMap, if_pos h1]
    exact ((h.isInvertible_frameDeriv ha ha0 hρ' h1.le).inverse.comp
      (BlowDown.isInvertible_frameDeriv (hρ.2.1 q hq) (h.mem_source_left h1.le)
        (Or.inl fun h2 => hqa ((h.fst_eq_zero_iff ha ha0 h1.le).1 h2)))).bijective
  · rw [poleMap, if_neg h1.not_gt]
    exact ((ContinuousLinearMap.IsInvertible.of_inverse (hρ'.2.1 q hq).2 (hρ'.2.1 q hq).1).comp
      (ContinuousLinearMap.IsInvertible.of_inverse (hρ.2.1 q hq).1 (hρ.2.1 q hq).2)).bijective

/-- The map carries sections to sections. -/
theorem IsPoleChange.poleMap_mem_stripSections {ξ : ℝ × ℝ → Fin d → ℂ} (hξ : ξ ∈ stripSections d) :
    (fun q => B.poleMap c r ρ ρ' q (ξ q)) ∈ stripSections d := by
  obtain ⟨χ, hχ⟩ := h.exists_isSpliceCutoff ha ha0 hρ'
  obtain ⟨L, -, hL⟩ := hχ.exists_endLimit hρ hρ' hρ.2.2.2.2.2.2 hρ'.2.2.2.2.2.2
  obtain ⟨L', -, hL'⟩ := hχ.exists_endLimit hρ hρ' hρ.2.2.2.2.2.1 hρ'.2.2.2.2.2.1
  exact ⟨Orientation.clm_apply_mem_stripTargets (Orientation.hasBoundedDeriv_of_endLimits
    (h.contDiffOn_poleMap ha ha0 hρ' hρ) hL hL') hξ.1, fun t =>
      ⟨hχ.map_real hρ hρ' (Or.inl rfl) t (hξ.2 t).1, hχ.map_real hρ hρ' (Or.inr rfl) t (hξ.2 t).2⟩⟩

end Right

end Map

end SeidelSmith.BlowDown
