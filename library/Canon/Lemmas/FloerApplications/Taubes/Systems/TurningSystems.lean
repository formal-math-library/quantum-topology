/-
Linear equations on the cylinder that become complex linear are regular with test functions.
-/
import Canon.Lemmas.FloerApplications.Taubes.Orientation.CanonicalFraming
import Canon.Lemmas.FloerApplications.Taubes.Systems.EndSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.ExistsRegular
import Canon.Lemmas.FloerApplications.Taubes.Systems.LineSigns
import Canon.Lemmas.FloerApplications.Taubes.Systems.ShiftedLoops

/-!
# Equations that become complex linear

An equation on the cylinder whose term `A` becomes complex linear on one side has nondegenerate
limits, once a small multiple of the identity is subtracted there. So it is uniquely solvable with
further unknowns and equations that are given by test functions. If two systems on the cylinder have
the same limits in the other order, they have together as many further equations as unknowns.

## Main definition

* `FarFloer.Taubes.IsTurnable`: the limits are nondegenerate.

## Main results

* `FarFloer.Taubes.eventually_isTurnable`: they are so for small multiples.
* `FarFloer.Taubes.CylinderSystem.IsRegular.n_add_n`: the numbers of unknowns and equations.
* `FarFloer.Taubes.IsTurnable.exists_isRegular`: **regular systems** from `A` to its complex linear
  part and back.
-/

open EmbeddedContact.Ends Filter FurtherProofs.InstantonKnot Set
open scoped BoundedContinuousFunction ContDiff Topology

namespace FarFloer.Taubes

attribute [local instance] circleBorel borelSpace_circle

variable {A : ℝ → ℂ →L[ℝ] ℂ} {c δ : ℝ}

/-- The loop `A` is nondegenerate, also if multiples of the identity up to `δ c` are subtracted, and
so is its complex linear part if `δ c` is subtracted. -/
def IsTurnable (δ c : ℝ) (A : ℝ → ℂ →L[ℝ] ℂ) : Prop :=
  IsNondegeneratePotential (fun t => complexPart (A t) - (δ * c) • .id ℝ ℂ) ∧
    ∀ x ∈ Icc 0 δ, IsNondegeneratePotential fun t => A t - (x * c) • .id ℝ ℂ

/-- **Small multiples** of the identity may be subtracted. -/
theorem eventually_isTurnable (hc : 0 < c) (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), IsTurnable δ c A := by
  have hA' := isSymmetricLoop_complexPart hA
  obtain ⟨ε, hε, h1⟩ := exists_nondegenerate_sub hA.contDiff hA.periodic hA.inner_apply
  obtain ⟨ε', hε', h2⟩ := exists_nondegenerate_sub hA'.contDiff hA'.periodic hA'.inner_apply
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hε hε') hc)] with δ hδ
  have h3 : 0 < δ * c := mul_pos hδ.1 hc
  have h4 := lt_min_iff.1 ((lt_div_iff₀ hc).1 hδ.2)
  refine ⟨h2 _ h3.ne' ((abs_of_pos h3).trans_le h4.2.le), fun x hx => ?_⟩
  rcases hx.1.eq_or_lt with rfl | hx0
  · convert hn using 2
    ext z
    simp
  · have h5 : 0 < x * c := mul_pos hx0 hc
    exact h1 _ h5.ne' ((abs_of_pos h5).trans_le
      ((mul_le_mul_of_nonneg_right hx.2 hc.le).trans h4.1.le))

/-- The operators from one loop to another and back are glued. -/
private theorem exists_isGlueing (A B : Loop) : ∃ P : Ioi (0 : ℝ) → Pieces CylinderSobolev
    CylinderSquare (CylinderSobolev × CylinderSobolev) (CylinderSquare × CylinderSquare),
      IsGlueing atTop P (loopOperators A A) (loopOperators A B) (loopOperators B A) := by
  have h (A : Loop) : (circleBundle.lineOperator (Ψ := circleEnd (-1))
      (.trivial circleMetric.cylinder ℂ) ![.id ℝ ℂ, mulI] (.id ℝ ℂ) (.id ℝ ℂ)
        (.const ℝ (loopTerm A.1) : ℝ →ᵇ CircleTerm)).IsInvertible := by
    have h1 := exists_loopTerm.choose_spec.2.2 A.1 A.2.1 A.2.2
    exact h1
  exact ⟨_, MetricBundle.isGlueing_lineOperators
    (fun c => (circleMetric.isIdentification_translate c).trivial) h 0 A B A⟩

/-- **There and back**: two systems with the same limits in the other order have together as many
further equations as unknowns. -/
theorem CylinderSystem.IsRegular.n_add_n {ℓ ℓ' : CylinderSystem} (h : ℓ.IsRegular)
    (h' : ℓ'.IsRegular) (hL : ∀ σ, ℓ'.limit σ = ℓ.limit (-σ)) :
    ℓ.border.n + ℓ'.border.n = ℓ.border.m + ℓ'.border.m := by
  let L (σ : ℤˣ) : Loop := ⟨ℓ.limit σ, h.isSymmetricLoop σ, h.isNondegeneratePotential σ⟩
  obtain ⟨P, hP⟩ := exists_isGlueing (L 1) (L (-1))
  have h1 : corner ℓ.operator ∈ loopOperators (L 1) (L (-1)) := by
    rw [operator, corner_borderedBy]
    exact h.periodicMap_mem
  have h2 : corner ℓ'.operator ∈ loopOperators (L (-1)) (L 1) := by
    rw [operator, corner_borderedBy]
    have h3 := h'.periodicMap_mem
    simp only [hL] at h3
    exact h3
  obtain ⟨S, hS, hi, -⟩ := hP.exists_glued (σ := ⟨fun _ => 0⟩) h1 h2 h.isInvertible h'.isInvertible
    ⟨1, one_pos, .of_forall fun _ _ _ _ => rfl⟩
  have hA := (L 1).2.1
  have h3 : periodicMap (fun p => (L 1).1 p.2) ∈ loopOperators (L 1) (L 1) :=
    periodicMap_mem_loopOperators (R := 0) (hA.contDiff.continuous.comp continuous_snd)
      (fun _ => hA.contDiff) (fun _ => hA.periodic) (fun _ _ _ => rfl) fun _ _ _ => rfl
  have h4 := add_eq_add (isInvertible_withoutBorder (isInvertible_periodicMap hA (L 1).2.2)) hi
    (hP.whole.sub_mem h3 hS)
  omega

private theorem exists_isRegular_turningSystem (hc : 0 < c) (hA : IsSymmetricLoop A)
    (hn : IsNondegeneratePotential A)
    (hB : IsNondegeneratePotential fun t => complexPart (A t) - (δ * c) • .id ℝ ℂ) (τ : ℤˣ) :
    ∃ f : ValueBorder (ℝ × ℝ), f.IsTest ∧ (turningSystem c δ τ A f).IsRegular := by
  have hB' := isSymmetricLoop_sub_smul (isSymmetricLoop_complexPart hA) (δ * c)
  let D (t : ℝ) : ℂ →L[ℝ] ℂ := A t - complexPart (A t) + (δ * c) • .id ℝ ℂ
  have hD : (fun t => A t - D t) = fun t => complexPart (A t) - (δ * c) • .id ℝ ℂ := by
    ext t z
    simp [D]
    abel
  have hD' : D = fun t => A t - (complexPart (A t) - (δ * c) • .id ℝ ℂ) := by
    ext t z
    simp [D]
    ring
  have hDs : ContDiff ℝ ∞ D := hD' ▸ hA.contDiff.sub hB'.contDiff
  refine CylinderSystem.exists_isRegular ?_ (fun s => ?_) (fun s t => ?_) (fun σ => ?_)
    ⟨1 / c, fun σ s t hs => ?_⟩
  · have h1 : Continuous fun p : ℝ × ℝ => Real.smoothTransition (1 - τ * (c * p.1)) :=
      Real.smoothTransition.continuous.comp (by fun_prop)
    exact (hA.contDiff.continuous.comp continuous_snd).sub
      (h1.smul (hDs.continuous.comp continuous_snd))
  · exact hA.contDiff.sub (hDs.const_smul (Real.smoothTransition (1 - τ * (c * s))))
  · simp only [hA.periodic t]
  · by_cases h : σ = τ
    · simpa [h] using ⟨hA, hn⟩
    · simpa [h] using hD ▸ ⟨hB', hB⟩
  · rw [div_le_iff₀ hc] at hs
    by_cases h : σ = τ
    · subst h
      rw [if_pos rfl, Real.smoothTransition.zero_of_nonpos (by linarith)]
      ext z
      simp
    · obtain rfl : τ = -σ := by
        rcases Int.units_eq_one_or τ with rfl | rfl <;>
          rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h ⊢
      rw [if_neg h, Real.smoothTransition.one_of_one_le (by push_cast; linarith)]
      ext z
      simp

/-- **Regular systems** from `A` to its complex linear part and back, with test functions. -/
theorem IsTurnable.exists_isRegular (h : IsTurnable δ c A) (hδ : 0 ≤ δ) (hc : 0 < c)
    (hA : IsSymmetricLoop A) : ∃ f f' : ValueBorder (ℝ × ℝ), f.IsTest ∧ f'.IsTest ∧
      (turningSystem c δ 1 A f).IsRegular ∧ (turningSystem c δ (-1) A f').IsRegular ∧
        f.n + f'.n = f.m + f'.m := by
  have hn : IsNondegeneratePotential A := by
    convert h.2 0 ⟨le_rfl, hδ⟩ using 2
    ext z
    simp
  obtain ⟨f, hf, h1⟩ := exists_isRegular_turningSystem hc hA hn h.1 1
  obtain ⟨f', hf', h2⟩ := exists_isRegular_turningSystem hc hA hn h.1 (-1)
  exact ⟨f, f', hf, hf', h1, h2, h1.n_add_n h2 fun σ => by
    simp [turningSystem, neg_eq_iff_eq_neg]⟩

end FarFloer.Taubes
