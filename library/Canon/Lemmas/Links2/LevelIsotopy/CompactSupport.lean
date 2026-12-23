/-
Continuous families of bijections that move only points of a compact set.
-/
import Canon.Published2.LevelIsotopy
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Continuous families of bijections with compact support

In a Hausdorff space a jointly continuous family of bijections that moves only points of a compact
set is an isotopy: the inverses depend continuously on the time and the point by themselves.

## Main results

* `Published2.isLevelIsotopy_of_isCompact`: such a family is an isotopy.
* `Published2.isLevelIsotopy_twist`: the example of the plane that turns every circle around the
  origin by an angle depending on its radius and on the time.
-/

open Set

namespace Published2

/-- A jointly continuous family of bijections of a Hausdorff space that moves only points of a
compact set is an isotopy. -/
theorem isLevelIsotopy_of_isCompact {X : Type*} [TopologicalSpace X] [T2Space X]
    {h : unitInterval → X → X} (hc : Continuous fun p : unitInterval × X => h p.1 p.2)
    (hb : ∀ t, (h t).Bijective) {K : Set X} (hK : IsCompact K) (hfix : ∀ t, ∀ x ∉ K, h t x = x) :
    IsLevelIsotopy h := by
  set Φ : unitInterval × X → unitInterval × X := fun p => (p.1, h p.1 p.2)
  have hΦ : Continuous Φ := continuous_fst.prodMk hc
  refine isHomeomorph_iff_continuous_isClosedMap_bijective.2 ⟨hΦ, fun A hA => ?_, ?_, ?_⟩
  · have hfix' : closure (univ ×ˢ Kᶜ : Set (unitInterval × X)) ⊆ {p | Φ p = p} :=
      closure_minimal (fun q hq => Prod.ext rfl (hfix _ _ hq.2)) (isClosed_eq hΦ continuous_id)
    have hA' : Φ '' A = Φ '' (A ∩ univ ×ˢ K) ∪ A ∩ closure (univ ×ˢ Kᶜ) := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        by_cases hqK : q.2 ∈ K
        · exact .inl ⟨q, ⟨hq, mem_univ _, hqK⟩, rfl⟩
        · have hq' := subset_closure (show q ∈ (univ ×ˢ Kᶜ : Set (unitInterval × X)) from
            ⟨mem_univ _, hqK⟩)
          exact .inr ((hfix' hq').symm ▸ ⟨hq, hq'⟩)
      · rintro (⟨q, hq, rfl⟩ | hp)
        · exact ⟨q, hq.1, rfl⟩
        · exact ⟨p, hp.1, hfix' hp.2⟩
    rw [hA']
    exact (((isCompact_univ.prod hK).inter_left hA).image hΦ).isClosed.union
      (hA.inter isClosed_closure)
  · rintro ⟨s, x⟩ ⟨t, y⟩ e
    obtain ⟨rfl, e⟩ := Prod.mk.inj e
    exact Prod.ext rfl ((hb s).1 e)
  · rintro ⟨t, y⟩
    obtain ⟨x, hx⟩ := (hb t).2 y
    exact ⟨(t, x), Prod.ext rfl hx⟩

open Complex in
/-- Let the circle of radius `r` around the origin of the plane turn by the angle `φ t r` in the
time `t`.  If the angle is zero for all large radii, this is an isotopy. -/
theorem isLevelIsotopy_twist {φ : unitInterval → ℝ → ℝ}
    (hφ : Continuous fun p : unitInterval × ℝ => φ p.1 p.2) {R : ℝ} (hR : ∀ t, ∀ r > R, φ t r = 0) :
    IsLevelIsotopy fun t (z : ℂ) => z * exp (φ t ‖z‖ * I) := by
  refine isLevelIsotopy_of_isCompact ?_ (fun t => ?_) (isCompact_closedBall (0 : ℂ) R) ?_
  · have : Continuous fun p : unitInterval × ℂ => φ p.1 ‖p.2‖ :=
      hφ.comp (continuous_fst.prodMk (continuous_norm.comp continuous_snd))
    fun_prop
  · refine Function.bijective_iff_has_inverse.2 ⟨fun z => z * exp (-(φ t ‖z‖ * I)), fun z => ?_,
      fun z => ?_⟩
    · simp [norm_exp_ofReal_mul_I, mul_assoc, ← exp_add]
    · have : ‖exp (-(φ t ‖z‖ * I))‖ = 1 := by
        rw [← neg_mul, ← ofReal_neg, norm_exp_ofReal_mul_I]
      simp [this, mul_assoc, ← exp_add]
  · intro t z hz
    have : R < ‖z‖ := by simpa using hz
    simp [hR t _ this]

end Published2
