/-
The jets of test maps of the half plane with marked points are dense in the sections.
-/
import Canon.Lemmas.FurtherProofs.ScaledHalfPlane.Scale

/-!
# Test maps

The test maps form a vector space, so that a closed condition on sections of the half plane with
marked points can be checked on the jets of test maps.

## Main results

* `ScaledHalfPlane.ae_mem_area`: almost every point lies in the half plane, off the marked points.
* `ScaledHalfPlane.forall_mem_sections`: a closed condition that holds for the jets of test maps
  holds for all sections.
-/

open MeasureTheory Set
open scoped ENNReal ContDiff
open KnotContact (upperHalf)

noncomputable section

namespace ScaledHalfPlane

theorem isClosed_upperHalf : IsClosed upperHalf :=
  isClosed_le continuous_const Complex.continuous_im

theorem convex_upperHalf : Convex ℝ upperHalf :=
  convex_halfSpace_im_ge 0

theorem interior_upperHalf : interior upperHalf = {z : ℂ | 0 < z.im} :=
  Complex.interior_setOfPred_le_im 0

variable {d : ℕ} {X : Finset ℂ} {w : ℂ → ℝ} {F : ℝ → Submodule ℝ (Fin d → ℂ)}

theorem area_absolutelyContinuous (X : Finset ℂ) (w : ℂ → ℝ) :
    area X w ≪ volume.restrict upperHalf :=
  withDensity_absolutelyContinuous _ _

/-- Almost every point lies in the half plane, off the marked points. -/
theorem ae_mem_area (X : Finset ℂ) (w : ℂ → ℝ) : ∀ᵐ z ∂area X w, z ∈ upperHalf \ X := by
  refine (area_absolutelyContinuous X w).ae_le ?_
  filter_upwards [ae_restrict_mem isClosed_upperHalf.measurableSet,
    ae_restrict_of_ae (compl_mem_ae_iff.2 (X.finite_toSet.measure_zero volume))] with z h h'
  exact ⟨h, h'⟩

theorem jet_add {v v' : ℂ → Fin d → ℂ} (hv : ContDiffOn ℝ ∞ v upperHalf)
    (hv' : ContDiffOn ℝ ∞ v' upperHalf) {z : ℂ} (hz : z ∈ upperHalf) :
    jet X (v + v') z = jet X v z + jet X v' z := by
  have h := fderivWithin_add (uniqueDiffOn_upperHalf z hz) (hv.differentiableOn (by simp) z hz)
    (hv'.differentiableOn (by simp) z hz)
  simp only [jet, h, Pi.add_apply, add_apply, smul_add, Prod.mk_add_mk]

theorem jet_smul {v : ℂ → Fin d → ℂ} (hv : ContDiffOn ℝ ∞ v upperHalf) (c : ℝ) {z : ℂ}
    (hz : z ∈ upperHalf) : jet X (c • v) z = c • jet X v z := by
  have h := fderivWithin_const_smul (uniqueDiffOn_upperHalf z hz)
    (hv.differentiableOn (by simp) z hz) c
  simp only [jet, h, Pi.smul_apply, smul_apply, Prod.smul_mk, smul_comm c]

theorem isTest_zero : IsTest X F 0 :=
  ⟨contDiffOn_const, fun _ => zero_mem _, ∅, isCompact_empty, empty_subset _, fun _ _ _ => rfl⟩

theorem IsTest.add {v v' : ℂ → Fin d → ℂ} (hv : IsTest X F v) (hv' : IsTest X F v') :
    IsTest X F (v + v') := by
  obtain ⟨K, hK, hKs, hK0⟩ := hv.support
  obtain ⟨K', hK', hKs', hK0'⟩ := hv'.support
  refine ⟨hv.contDiffOn.add hv'.contDiffOn, fun s => add_mem (hv.boundary s) (hv'.boundary s),
    K ∪ K', hK.union hK', union_subset hKs hKs', fun z hz h => ?_⟩
  rw [Pi.add_apply, hK0 z hz fun hm => h (.inl hm), hK0' z hz fun hm => h (.inr hm), add_zero]

theorem IsTest.smul {v : ℂ → Fin d → ℂ} (hv : IsTest X F v) (c : ℝ) : IsTest X F (c • v) := by
  obtain ⟨K, hK, hKs, hK0⟩ := hv.support
  exact ⟨contDiffOn_const.smul hv.contDiffOn, fun s => Submodule.smul_mem _ _ (hv.boundary s),
    K, hK, hKs, fun z hz h => by rw [Pi.smul_apply, hK0 z hz h, smul_zero]⟩

theorem IsTest.sub {v v' : ℂ → Fin d → ℂ} (hv : IsTest X F v) (hv' : IsTest X F v') :
    IsTest X F (v - v') := by
  have := hv.add (hv'.smul (-1))
  rwa [neg_one_smul, ← sub_eq_add_neg] at this

/-- The combinations of jets of test maps are jets of test maps. -/
theorem exists_isTest_of_mem_span
    {ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w)}
    (hξ : ξ ∈ Submodule.span ℝ {ξ : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w) |
      ∃ v, IsTest X F v ∧ ξ =ᵐ[area X w] jet X v}) :
    ∃ v, IsTest X F v ∧ ξ =ᵐ[area X w] jet X v := by
  induction hξ using Submodule.span_induction with
  | mem ξ h => exact h
  | zero =>
    refine ⟨0, isTest_zero, (Lp.coeFn_zero _ _ _).trans (.of_forall fun z => ?_)⟩
    simp [jet, Prod.zero_eq_mk]
  | add ξ η _ _ h h' =>
    obtain ⟨v, hv, e⟩ := h
    obtain ⟨v', hv', e'⟩ := h'
    refine ⟨v + v', hv.add hv', ?_⟩
    filter_upwards [Lp.coeFn_add ξ η, e, e', ae_mem_area X w] with z h h₁ h₂ hz
    rw [h, Pi.add_apply, h₁, h₂, jet_add hv.contDiffOn hv'.contDiffOn hz.1]
  | smul c ξ _ h =>
    obtain ⟨v, hv, e⟩ := h
    refine ⟨c • v, hv.smul c, ?_⟩
    filter_upwards [Lp.coeFn_smul c ξ, e, ae_mem_area X w] with z h h₁ hz
    rw [h, Pi.smul_apply, h₁, jet_smul hv.contDiffOn c hz.1]

/-- A closed condition that holds for the jets of test maps holds for all sections. -/
theorem forall_mem_sections {p : Lp ((Fin d → ℂ) × (Fin d → ℂ) × (Fin d → ℂ)) 4 (area X w) → Prop}
    (hp : IsClosed {ξ | p ξ})
    (h : ∀ (ξ : Lp _ 4 (area X w)) v, IsTest X F v → ξ =ᵐ[area X w] jet X v → p ξ) :
    ∀ ξ ∈ sections X w F, p ξ := fun _ hξ =>
  closure_minimal (fun η hη => let ⟨v, hv, e⟩ := exists_isTest_of_mem_span hη; h η v hv e) hp hξ

end ScaledHalfPlane

end
