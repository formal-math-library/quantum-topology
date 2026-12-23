/-
Functions on the level that turn zero times along the circles extend over the handlebody.
-/
import Canon.Lemmas.FloerApplications.Cosmetic.BandWindings

/-!
# Functions of one side

A function without zeros on the level of a handlebody that turns zero times along each of the
circles is the restriction of a function without zeros of the handlebody.

## Main results

* `FurtherProofs.ContactClass.exists_extension_of_winds`
-/

open Set Function PoleDegree FloerAnalysis.SpinClass
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {g : ℕ}
  {w : ∀ q : M, TangentSpace (𝓡 3) q}

/-- **Extension over the handlebody** of a function that turns zero times along the circles. -/
theorem exists_extension_of_winds (F : LowerFlow w g) {c : Fin g → Circle → M}
    (hc : ∀ i, Continuous (c i)) (hci : ∀ i, Injective (c i)) (hr : ∀ i, range (c i) = F.circle i)
    {z : M} (hz : z ∈ F.level) (hzc : ∀ i, z ∉ F.circle i) {ρ : M → ℂ}
    (hρ : ContinuousOn ρ F.level) (hρ0 : ∀ p ∈ F.level, ρ p ≠ 0)
    (hw : ∀ i, Winds (fun t => ρ (c i (Circle.exp t))) 0) :
    ∃ A : M → ℂ, ContinuousOn A F.below ∧ (∀ p ∈ F.below, A p ≠ 0) ∧
      ∀ p ∈ F.level, A p = ρ p := by
  have hcl : ∀ i s, c i s ∈ F.level := fun i s => (hr i ▸ mem_range_self s : c i s ∈ F.circle i).1
  let a : Fin g → C(Circle, F.level) := fun i => ⟨fun s => ⟨c i s, hcl i s⟩, by fun_prop⟩
  have hn : ∀ p : F.level, ‖ρ p‖ ≠ 0 := fun p => norm_ne_zero_iff.2 (hρ0 p p.2)
  let u : C(F.level, Circle) := ⟨fun p => ⟨ρ p / ‖ρ p‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (hn p)])⟩,
    Continuous.subtype_mk (hρ.domRestrict.div (by
      exact Complex.continuous_ofReal.comp hρ.domRestrict.norm)
      fun p => Complex.ofReal_ne_zero.2 (hn p)) _⟩
  have hu : ∀ p : F.level, ρ p = ‖ρ p‖ * u p := fun p =>
    (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hn p))).symm
  have hper : ∀ i, Periodic (fun t => ρ (c i (Circle.exp t))) (2 * π) := fun i t => by
    simp only [Circle.exp_add, Circle.exp_two_pi, mul_one]
  obtain ⟨A, hA, hA0, hAe⟩ := F.exists_extension_of_degree (a := a)
    (fun i s t h => hci i (congrArg Subtype.val h)) (fun i => hr i) hz hzc (u := u) fun i => by
      have h := FarFloer.Cosmetic.winds_of_degree (u := u.comp (a i)) (Φ := id) (ρ := 1)
        continuous_id (fun θ => by simp)
        (f := fun t => ρ (c i (Circle.exp t)))
        (hρ.comp_continuous ((hc i).comp Circle.exp.continuous) fun t => hcl i _)
        (fun t => hρ0 _ (hcl i _)) (hper i) fun t => hu (a i (Circle.exp t))
      simpa using h.unique (hw i)
  have : CompactSpace F.level := isCompact_iff_compactSpace.1 F.isClosed_level.isCompact
  obtain ⟨R, hR⟩ := ContinuousMap.exists_restrict_eq F.isClosed_level
    (⟨fun p => Real.log ‖ρ p‖, hρ.domRestrict.norm.log hn⟩ : C(F.level, ℝ))
  refine ⟨fun p => A p * (Real.exp (R p) : ℂ), hA.mul (by fun_prop),
    fun p hp => mul_ne_zero (hA0 p hp) (Complex.ofReal_ne_zero.2 (Real.exp_ne_zero _)),
    fun p hp => ?_⟩
  have e : R p = Real.log ‖ρ p‖ := DFunLike.congr_fun hR ⟨p, hp⟩
  simp only
  rw [hAe p hp, e, Real.exp_log (norm_pos_iff.2 (hρ0 p hp)), mul_comm]
  exact (hu ⟨p, hp⟩).symm

end FurtherProofs.ContactClass
