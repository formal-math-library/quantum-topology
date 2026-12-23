/-
Families of operators on the cylinder whose potentials have limits at both ends.
-/
import Canon.Lemmas.FloerApplications.Taubes.Fredholm.Scale
import Canon.Lemmas.FloerApplications.Taubes.Orientation.EndPotentials

/-!
# Families of operators on the cylinder

If the potentials depend continuously on a parameter, in the supremum norm, and their limits are
nondegenerate after all small shifts, then the operators on exponentially decaying functions are
realised by continuous families of Fredholm operators between Banach spaces.  So they have framings,
which frame near operators, too.

## Main result

* `FarFloer.Taubes.exists_realisesScale`
-/

open Filter Set Topology
open FurtherProofs.InstantonKnot
open scoped ContDiff

noncomputable section

namespace FarFloer.Taubes

variable {Λ : Type*} [TopologicalSpace Λ] {I : Set Λ} {S : Λ → ℝ → ℝ → ℂ →L[ℝ] ℂ}
  {A B : Λ → ℝ → ℂ →L[ℝ] ℂ} {r δ : ℝ}

open Classical in
/-- A potential after the shift by `r`. -/
def shiftedPotential (S : ℝ → ℝ → ℂ →L[ℝ] ℂ) (r : ℝ) : cylinderSpace.potentials :=
  if h : IsCylinderPotential S then (h.sub_smul r).toPotential else 0

theorem shiftedPotential_eq {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} (h : IsCylinderPotential S) (r : ℝ) :
    shiftedPotential S r = (h.sub_smul r).toPotential := dif_pos h

theorem continuousOn_shiftedPotential (h : ∀ t ∈ I, IsCylinderPotential (S t))
    (hc : ∀ t₀ ∈ I, ∀ ε > 0, ∀ᶠ t in 𝓝[I] t₀, ∀ x y, ‖S t x y - S t₀ x y‖ ≤ ε) (r : ℝ) :
    ContinuousOn (fun t => shiftedPotential (S t) r) I := fun t₀ ht₀ => by
  refine Metric.continuousWithinAt_iff'.2 fun ε hε => ?_
  filter_upwards [hc t₀ ht₀ (ε / 2) (half_pos hε), self_mem_nhdsWithin] with t ht htI
  rw [shiftedPotential_eq (h t htI), shiftedPotential_eq (h t₀ ht₀), dist_eq_norm]
  refine ((BoundedMap.norm_le (half_pos hε).le).2 fun q => ?_).trans_lt (half_lt_self hε)
  refine (congrArg norm ?_).trans_le (ht q.1 q.2)
  exact sub_sub_sub_cancel_right _ _ _

/-- Solutions decay as fast as their right-hand sides. -/
theorem IsEndPotential.gains {S : ℝ → ℝ → ℂ →L[ℝ] ℂ} {A B : ℝ → ℂ →L[ℝ] ℂ}
    (hS : IsEndPotential S A B) (hn : ∀ c ∈ Ioc 0 δ,
      IsNondegeneratePotential (fun t => A t - c • .id ℝ ℂ) ∧
        IsNondegeneratePotential fun t => B t - c • .id ℝ ℂ) (hδ : 0 < δ) :
    Gains cylinderSubmodule (decayingFields δ) (cylinderOperator S) := fun f hf hg => by
  obtain ⟨δ', hδ', h⟩ := exists_mem_decayingFields hf
  have h1 : 0 < min δ' δ := lt_min hδ' hδ
  exact hS.mem_decayingFields hn h.1 h1 (min_le_right _ _) (h.2 _ ⟨h1, min_le_left _ _⟩) hg

section Family

variable (hS : ∀ t ∈ I, IsEndPotential (S t) (A t) (B t))
  (hc : ∀ t₀ ∈ I, ∀ ε > 0, ∀ᶠ t in 𝓝[I] t₀, ∀ x y, ‖S t x y - S t₀ x y‖ ≤ ε)
  (hn : ∀ t ∈ I, ∀ c ∈ Ioc 0 δ, IsNondegeneratePotential (fun y => A t y - c • .id ℝ ℂ) ∧
    IsNondegeneratePotential fun y => B t y - c • .id ℝ ℂ)
include hS hc hn

/-- The family on functions that decay at one rate. -/
theorem realisesFamily (hr : 0 < r) (hrδ : r < δ) :
    (weightedFields hr hrδ).RealisesFamily cylinderForms I (fun t => cylinderOperator (S t))
      fun t => cylinderSpace.operator (shiftedPotential (S t) r) where
  realises t ht := by
    rw [shiftedPotential_eq (hS t ht).toIsCylinderPotential]
    exact (hS t ht).realises (hn t ht) hr hrδ
  isFredholm t ht := by
    rw [shiftedPotential_eq (hS t ht).toIsCylinderPotential]
    obtain ⟨h1, h2⟩ := hn t ht r ⟨hr, hrδ.le⟩
    exact (hS t ht).isFredholm h1 h2
  continuousOn := TestSpace.continuous_operator.comp_continuousOn
    (continuousOn_shiftedPotential (fun t ht => (hS t ht).toIsCylinderPotential) hc r)
  isLinearMap_form := by
    rintro _ ⟨s, t, w, rfl⟩
    exact ⟨fun f g => map_add w _ _, fun c f => map_smul w _ _⟩
  continuousOn_form := by
    rintro _ ⟨s, t, w, rfl⟩ J - n f c u x - hx hu -
    have h1 : ContinuousOn (fun t' => (x t').1.1 (s, t)) J :=
      ((BoundedMap.continuous_apply (s, t)).comp
        (continuous_fst.comp continuous_subtype_val)).comp_continuousOn hx
    refine (w.continuous.comp_continuousOn (h1.const_smul (Real.exp (-(r * s))))).congr
      fun t' ht' => congrArg w ?_
    change (u t').1 s t = Real.exp (-(r * s)) • (x t').1.1 (s, t)
    have h2 : (x t').1.1 (s, t) = Real.exp (r * s) * (u t').1 s t :=
      congrArg (fun g : cylinderSpace.values => g.1 (s, t)) (hu t' ht')
    rw [h2, ← Complex.real_smul, smul_smul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_smul]

/-- **Continuous families** of operators between Banach spaces. -/
theorem exists_realisesScale (hδ : 0 < δ) : ∃ (V : ℕ → Submodule ℝ CylinderField)
    (W : ∀ n, WeakSpaces (V n) cylinderSpace.fields cylinderSpace.values)
    (L : ℕ → Λ → cylinderSpace.fields →L[ℝ] cylinderSpace.values),
    RealisesScale cylinderSubmodule W cylinderForms I (fun t => cylinderOperator (S t)) L := by
  have hρ (n : ℕ) : 0 < δ / (n + 1) := by positivity
  have hρδ (n : ℕ) : δ / (n + 1) ≤ δ := div_le_self hδ.le (by simp)
  have hm {m n : ℕ} (h : m ≤ n) : δ / (n + 1) ≤ δ / (m + 1) := by gcongr
  refine ⟨fun n => decayingFields (δ / (n + 1)), fun n =>
    weightedFields (half_pos (hρ n)) (half_lt_self (hρ n)), fun n t =>
      cylinderSpace.operator (shiftedPotential (S t) (δ / (n + 1) / 2)),
    ⟨⟨fun m n h => monotone_decayingFields (hm h), fun n => decayingFields_le (hρ n),
      fun {f} hf => ?_, fun n => denseRange_expValue (half_pos (hρ n)) (half_lt_self (hρ n))
        (hm n.zero_le)⟩, fun n t ht => (hS t ht).gains (fun c h =>
          hn t ht c ⟨h.1, h.2.trans (hρδ n)⟩) (hρ n), fun n =>
            realisesFamily hS hc (fun t ht c h => hn t ht c ⟨h.1, h.2.trans (hρδ n)⟩) _ _⟩⟩
  obtain ⟨δ', hδ', h⟩ := exists_mem_decayingFields hf
  obtain ⟨n, hn⟩ := exists_nat_ge (δ / δ')
  refine ⟨n, monotone_decayingFields ?_ h⟩
  rw [div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ hδ'] at hn
  nlinarith

end Family

end FarFloer.Taubes
