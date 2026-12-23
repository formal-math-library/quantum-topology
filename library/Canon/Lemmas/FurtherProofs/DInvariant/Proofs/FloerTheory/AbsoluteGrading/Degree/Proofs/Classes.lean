import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.AbsoluteGrading.Degree.Proofs.Value

/-!
# The classes of a model

The classes of the standard and the dual circles identify integral vectors with functionals on the
classes of maps to the circle.  They take the form `ω` to the intersection form and, for a
diffeomorphism that fixes the disc, the action of its reading to the action on the circles.  Hence
both systems span isotropic subspaces.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.form_classMap`: the form on
  integral vectors.
* `FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading.GradingModel.circleClass_comp`: the action.
  -/

open Set Function Bruschlinsky HeegaardFloer FloerAnalysis FiniteTypeFoundations.MoritaCore
  FurtherProofs.DInvariant.FiniteTypeFoundations.MoritaCore Matrix

open FurtherProofs.DInvariant.Surface.Johnson (wordStabilizer)

open FloerTheory.GradingAgreement (IsDualPair)

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading

open _root_.FloerTheory.AbsoluteGrading

open FurtherProofs.DInvariant

namespace GradingModel

variable {n : ℕ} (M : GradingModel n) {s : M.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ M.Surface}

/-- The generators are the circles of the two systems. -/
theorem coe_generatorMap (j : Fin n ⊕ Fin n) :
    ⇑(M.generatorMap j) = Sum.elim M.circle M.dual j := by
  cases j <;> rfl

/-- The class of a sum of vectors. -/
theorem classMap_add (K : Type*) [Field K] (v w : Vec n) :
    M.classMap K (v + w) = M.classMap K v + M.classMap K w := by
  simp [classMap, add_smul, Finset.sum_add_distrib]

/-- The class of an opposite vector. -/
theorem classMap_neg (K : Type*) [Field K] (v : Vec n) :
    M.classMap K (-v) = -M.classMap K v := by
  simp [classMap]

/-- A generator is the class of its unit vector. -/
theorem classMap_single (K : Type*) [Field K] (j : Fin n ⊕ Fin n) :
    M.classMap K (Pi.single j 1) = circleClass K (M.generatorMap j) := by
  simp [classMap, Pi.single_apply, apply_ite (Int.cast : ℤ → K), ite_smul]

/-- The form on two generators. -/
theorem form_generatorMap (j k : Fin n ⊕ Fin n) :
    M.form (circleClass ℚ (M.generatorMap j)) (circleClass ℚ (M.generatorMap k)) =
      (omega (Pi.single j 1) (Pi.single k 1 : Vec n) : ℤ) := by
  obtain ⟨hQ, halt, -⟩ := M.form_spec
  have hab : ∀ i l, algebraicIntersection (M.circle i) (M.dual l) = if i = l then 1 else 0 := by
    intro i l
    split_ifs with h
    · rw [← h]
      exact M.intersection_eq_one i
    · exact algebraicIntersection_eq_zero_of_disjoint (M.isDualPair.disjoint i l h)
  have htr : ∀ i l, ∀ u t, M.circle i u = M.dual l t → crossingSign (M.circle i) (M.dual l) u t ≠ 0 :=
    M.isDualPair.transverse
  have key : ∀ i l, M.form (circleClass ℚ (M.generatorMap (.inl i)))
      (circleClass ℚ (M.generatorMap (.inr l))) = if i = l then (1 : ℚ) else 0 := fun i l => by
    refine (hQ.apply_eq_algebraicIntersection (M.circle_attaching.1 i) (M.dual_attaching.1 l)
      (htr i l)).trans ?_
    rw [hab]
    split_ifs <;> simp
  rcases j with i | i <;> rcases k with l | l
  · rw [show M.form (circleClass ℚ (M.generatorMap (.inl i)))
      (circleClass ℚ (M.generatorMap (.inl l))) = 0 from hQ.systemSpan_isotropic M.circle_attaching _
        (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨l, rfl⟩)]
    simp
  · rw [key]
    simp [Pi.single_apply, eq_comm]
  · rw [← halt.neg_eq, key]
    simp only [omega_single_inl, Pi.single_apply, Sum.inr.injEq]
    split_ifs <;> simp_all
  · rw [show M.form (circleClass ℚ (M.generatorMap (.inr i)))
      (circleClass ℚ (M.generatorMap (.inr l))) = 0 from hQ.systemSpan_isotropic M.dual_attaching _
        (Submodule.subset_span ⟨i, rfl⟩) _ (Submodule.subset_span ⟨l, rfl⟩)]
    simp

/-- **The form is `ω`** on integral vectors. -/
theorem form_classMap (v w : Vec n) :
    M.form (M.classMap ℚ v) (M.classMap ℚ w) = (omega v w : ℤ) := by
  conv_rhs => rw [pi_eq_sum_univ' v, pi_eq_sum_univ' w]
  simp only [classMap, map_sum, map_smul, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply,
    M.form_generatorMap, smul_eq_mul, Int.cast_sum, Int.cast_mul]

/-- **The action** on the classes of the circles is that of the reading. -/
theorem circleClass_comp (hs : s ∈ M.fixedGroup) (j : Fin n ⊕ Fin n) :
    circleClass ℚ ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap j)) =
      M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ Pi.single j 1) := by
  refine LinearMap.ext fun u => ?_
  rw [circleClass_apply, M.degree_moved s hs M.generatorMap M.coe_generatorMap j u,
    Matrix.mulVec_single_one]
  simp [classMap, LinearMap.sum_apply]

/-- A moved circle. -/
theorem circleClass_movedCircle (hs : s ∈ M.fixedGroup) (i : Fin n) :
    circleClass ℚ ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl i))) =
      M.classMap ℚ (classMatrix (M.reading s : Aut n) *ᵥ Pi.single (.inl i) 1) :=
  M.circleClass_comp hs _

/-- The standard circles span an isotropic subspace. -/
theorem standardSpan_isotropic :
    ∀ a ∈ M.standardSpan ℚ, ∀ a' ∈ M.standardSpan ℚ, M.form a a' = 0 :=
  M.form_spec.1.systemSpan_isotropic M.circle_attaching

/-- So do the moved circles. -/
theorem movedSpan_isotropic (hs : s ∈ M.fixedGroup) :
    ∀ b ∈ M.movedSpan s ℚ, ∀ b' ∈ M.movedSpan s ℚ, M.form b b' = 0 := by
  intro φ hφ ψ hψ
  obtain ⟨r, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hφ
  obtain ⟨r', rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hψ
  have h0 : ∀ i l, M.form
      (circleClass ℚ ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl i))))
      (circleClass ℚ ((⟨s, s.continuous⟩ : C(M.Surface, M.Surface)).comp (M.generatorMap (.inl l)))) =
        0 := fun i l => by
    rw [M.circleClass_movedCircle hs, M.circleClass_movedCircle hs, M.form_classMap, omega_mulVec]
    simp
  simp [map_sum, LinearMap.sum_apply, h0]

end GradingModel

end FurtherProofs.DInvariant.FloerTheory.AbsoluteGrading
