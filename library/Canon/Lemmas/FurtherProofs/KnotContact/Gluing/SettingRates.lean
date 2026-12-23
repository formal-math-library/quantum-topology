/-
One rate of convergence for all the ends of the discs of a setting.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.CobordismCone
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.EndRates
import Canon.Lemmas.FurtherProofs.KnotContact.Gluing.Rates

/-!
# One rate of convergence for a setting

Curves that tend to a cylinder over a nondegenerate chord do so with an exponent that depends on the
chord alone, so finitely many chords have one exponent.  In a cobordism a curve is near each of its
ends a curve for the lower structure, or its image is one for the upper structure.

## Main results

* `KnotContact.Gluing.exists_hasRate`: cylindrical structures.
* `KnotContact.Gluing.exists_hasRate_cobordism`: cobordisms.
-/

open Set Filter Topology Metric

noncomputable section

namespace KnotContact.Gluing

open Compactness

/-- **Rates.**  Curves for a cylindrical structure tend to the cylinders over nondegenerate chords
with one exponent. -/
theorem exists_hasRate {J : Phase → Phase →L[ℝ] Phase} {L : Set Phase} (hJ : IsCylindrical J)
    (hL : IsLagrangianCone L) [Finite (Chord L)] (hnd : ∀ c : Chord L, c.IsNondegenerate) (R : ℝ) :
    ∃ δ > 0, HasRate (cylindricalTargets J) L R (chordCylinders L) δ := by
  choose δ hδ h using fun i : Chord L × Bool => exists_rate (i := i) hJ hL (hnd i.1) R
  obtain ⟨δ', h1, h2⟩ := ((eventually_all.2 fun i => mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (hδ i))).and (self_mem_nhdsWithin (s := Ioi 0))).exists
  exact ⟨δ', h2, hasRate_iff.2 fun T hT i => ((hasRate_iff (V := ⟨fun _ : Unit =>
    (chordCylinders L).map i, 0⟩)).1 (fun T hT _ => h i T hT) T hT ()).mono (h1 i).le⟩

/-- The same for a cobordism. -/
theorem exists_hasRate_cobordism {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase} (C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁) (hJ₀ : IsCylindrical J₀)
    (hJ₁ : IsCylindrical J₁) (hL₀ : IsLagrangianCone (conormalCone K₀ ∪ fibreCone p₀))
    (hL₁ : IsLagrangianCone (conormalCone K₁ ∪ fibreCone p₁))
    [Finite (Chord (conormalCone K₀ ∪ fibreCone p₀))]
    [Finite (Chord (conormalCone K₁ ∪ fibreCone p₁))]
    (h₀ : ∀ c : Chord (conormalCone K₀ ∪ fibreCone p₀), c.IsNondegenerate)
    (h₁ : ∀ c : Chord (conormalCone K₁ ∪ fibreCone p₁), c.IsNondegenerate) (f : Phase → ℝ)
    (κ R : ℝ) : ∃ δ > 0, HasRate (cobordismTargets C f κ) (conormalCone K₀ ∪ fibreCone p₀) R
      (cobordismCylinders C κ) δ := by
  obtain ⟨R', hR'⟩ := (isCompact_closedBall (0 : Space) R).exists_bound_of_continuousOn
    C.map.continuous.continuousOn
  obtain ⟨N, hN, hN'⟩ := exists_norm_snd_le_mul C.map R
  obtain ⟨δ₀, hδ₀, H₀⟩ := exists_hasRate hJ₀ hL₀ h₀ R
  obtain ⟨δ₁, hδ₁, H₁⟩ := exists_hasRate hJ₁ hL₁ h₁ R'
  refine ⟨min δ₀ δ₁, lt_min hδ₀ hδ₁, hasRate_iff.2 fun T hT i => ?_⟩
  obtain ⟨k, hk, hW⟩ : ∃ k ≠ 0, IsHomogeneous ((cobordismCylinders C κ).map i) k := by
    obtain i | i := i
    · exact ⟨_, div_ne_zero (action_chordCylinders_ne_zero i) Real.pi_ne_zero,
        isHomogeneous_chordCylinders i⟩
    · exact ⟨_, div_ne_zero (action_chordCylinders_ne_zero i) Real.pi_ne_zero,
        (isHomogeneous_chordCylinders i).cotangentLift_comp C.map.symm⟩
  set W := (cobordismCylinders C κ).map i
  have hT₀ : (⟨J₀, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J₀ :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have hT₁ : (⟨J₁, fun x => ‖x.2‖⁻¹⟩ : Target) ∈ cylindricalTargets J₁ :=
    ⟨eqOn_refl _ _, eqOn_refl _ _⟩
  have r₀ := (IsRate.of_isHomogeneous hJ₀ hL₀ hT₀ (hasRate_iff.1 H₀ _ hT₀) hW hk).mono
    (min_le_left δ₀ δ₁)
  have r₁ := ((IsRate.of_isHomogeneous hJ₁ hL₁ hT₁ (hasRate_iff.1 H₁ _ hT₁)
    (hW.cotangentLift_comp C.map) hk).pullBack C.map hδ₁ (fun q hq => hR' q
      (mem_closedBall_zero_iff.2 hq)) hW κ).mono (min_le_right δ₀ δ₁)
  rw [C.preimage_union] at r₁
  obtain hT | hT | ⟨c, hc, hT⟩ := hT
  · exact .of_ends hW hk ⟨_, r₀, 1, one_pos, fun x hx _ _ => hT.1 hx⟩
      ⟨_, r₀, 0, fun x hx _ _ => hT.1 hx⟩
  · exact .of_ends hW hk ⟨_, r₁, 1, one_pos, fun x hx _ _ => hT.1 hx⟩
      ⟨_, r₁, 0, fun x hx _ _ => hT.1 hx⟩
  · refine .of_ends hW hk ⟨_, r₀, c⁻¹, inv_pos.2 hc, fun x hx _ hxc => (hT.1 hx).trans ?_⟩
      ⟨_, r₁, C.ratio * N / c, fun x hx hxR hxc => (hT.1 hx).trans ?_⟩
    · have h1 := (isFamily_cylindricalTargets hJ₀).scale_mem _ hT₀ c hc
      refine (Target.scale_eq_of_mem (T := ⟨C.acs, fun x => ‖x.2‖⁻¹⟩) h1
        (A := {y | y.2 ≠ 0 ∧ ‖y.2‖ ≤ 1}) ⟨fun y hy => C.lower y hy.1 hy.2, eqOn_refl _ _⟩ hx
          ⟨smul_ne_zero hc.ne' hx, ?_⟩).1
      rwa [scaleFibre, norm_smul, Real.norm_of_nonneg hc.le, ← le_inv_mul_iff₀ hc, mul_one]
    · set T₁ : Target := ⟨J₁, fun x => ‖x.2‖⁻¹⟩
      have h1 : (T₁.scale c).IsSame T₁ :=
        (isFamily_cylindricalTargets hJ₁).scale_mem _ hT₁ c hc
      have h2 : ((T₁.pullBack C.map κ).scale c).IsSame (T₁.pullBack C.map κ) := by
        rw [Target.scale_pullBack C.map T₁ hc.ne']
        exact h1.pullBack C.map
      refine (Target.scale_eq_of_mem (T := ⟨C.acs, (T₁.pullBack C.map κ).weight⟩) h2
        (A := {y | C.ratio ≤ ‖(cotangentLift C.map y).2‖})
        ⟨fun y hy => C.upper y hy, eqOn_refl _ _⟩ hx ?_).1
      have h3 := hxc.trans (hN' x hxR)
      rw [div_le_iff₀ hc, mul_comm, mul_assoc, mul_le_mul_iff_right₀ hN, mul_comm] at h3
      rwa [mem_ofPred_eq, cotangentLift_scaleFibre, scaleFibre, norm_smul,
        Real.norm_of_nonneg hc.le]

end KnotContact.Gluing

end
