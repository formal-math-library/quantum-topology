/-
The mapping cones of the surgery formulas on each labelled copy.
-/
import Canon.KnotFloer.MappingConeHomology
import Canon.Lemmas.HeegaardFloer.PolynomialHomology

/-!
# The surgery cones copy by copy

The differential and the variable of the mapping cone on each labelled copy, the fact that they
commute and square to zero, and the two maps of the cone basis induced by a map of labels.

## Main results

* `KnotFloer.SurgeryFormula.coneDifferential_inclA`, `coneDifferential_inclB`, `coneU_inclA`,
  `coneU_inclB`: the two maps on one copy.
* `KnotFloer.SurgeryFormula.commute_coneU_coneDifferential`: they commute.
* `KnotFloer.SurgeryFormula.coneDifferential_coneDifferential`: the cone is a complex.
* `KnotFloer.SurgeryFormula.cone_hom_ext`: maps out of a cone agree when they do on every copy.
* `KnotFloer.SurgeryFormula.coneShift_succ`: the shift of consecutive labels.
-/

noncomputable section

namespace KnotFloer.SurgeryFormula

open Finsupp

variable {G : Type*} (C : KnotComplex G) (e : FlipEquivalence C) (s : ℤ → ℤ) (step n : ℤ)

/-- The differential of the cone on the copy of `A⁺` with label `n`. -/
theorem coneDifferential_inclA (v : (aComplex C (s n)).Chain) :
    coneDifferential C e s step (coneInclA C s n v) =
      coneInclA C s n ((aComplex C (s n)).differential v) +
        coneInclB C s n ((verticalMap C (s n)).1 v) +
        coneInclB C s (n + step) ((horizontalMap C (s n) e).1 v) := by
  suffices h : coneDifferential C e s step ∘ₗ coneInclA C s n =
      coneInclA C s n ∘ₗ (aComplex C (s n)).differential +
        coneInclB C s n ∘ₗ (verticalMap C (s n)).1 +
        coneInclB C s (n + step) ∘ₗ (horizontalMap C (s n) e).1 from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [coneDifferential, coneInclA]

/-- The differential of the cone on the copy of `B⁺` with label `n`. -/
theorem coneDifferential_inclB (v : (bComplex C).Chain) :
    coneDifferential C e s step (coneInclB C s n v) =
      coneInclB C s n ((bComplex C).differential v) := by
  suffices h : coneDifferential C e s step ∘ₗ coneInclB C s n =
      coneInclB C s n ∘ₗ (bComplex C).differential from LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [coneDifferential, coneInclB]

/-- The variable of the cone on the copy of `A⁺` with label `n`. -/
theorem coneU_inclA (v : (aComplex C (s n)).Chain) :
    coneU C s (coneInclA C s n v) = coneInclA C s n ((aComplex C (s n)).U v) := by
  suffices h : coneU C s ∘ₗ coneInclA C s n = coneInclA C s n ∘ₗ (aComplex C (s n)).U from
    LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [coneU, coneInclA]

/-- The variable of the cone on the copy of `B⁺` with label `n`. -/
theorem coneU_inclB (v : (bComplex C).Chain) :
    coneU C s (coneInclB C s n v) = coneInclB C s n ((bComplex C).U v) := by
  suffices h : coneU C s ∘ₗ coneInclB C s n = coneInclB C s n ∘ₗ (bComplex C).U from
    LinearMap.congr_fun h v
  refine Finsupp.lhom_ext' fun p => LinearMap.ext_ring ?_
  simp [coneU, coneInclB]

/-- Linear maps out of a cone agree when they agree on every copy. -/
theorem cone_hom_ext {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    {f g : (ConeBasis C s →₀ ZMod 2) →ₗ[ZMod 2] V}
    (hA : ∀ n v, f (coneInclA C s n v) = g (coneInclA C s n v))
    (hB : ∀ n v, f (coneInclB C s n v) = g (coneInclB C s n v)) : f = g := by
  refine Finsupp.lhom_ext' fun b => LinearMap.ext_ring ?_
  rcases b with ⟨n, p⟩ | ⟨n, p⟩
  · simpa [coneInclA] using hA n (single p 1)
  · simpa [coneInclB] using hB n (single p 1)

/-- The variable of the cone commutes with its differential. -/
theorem commute_coneU_coneDifferential : Commute (coneU C s) (coneDifferential C e s step) := by
  refine cone_hom_ext C s (fun n v => ?_) fun n v => ?_ <;>
    simp only [Module.End.mul_apply]
  · simp only [coneDifferential_inclA, map_add, coneU_inclA, coneU_inclB]
    rw [← LinearMap.comp_apply (aComplex C (s n)).U, (aComplex C (s n)).U_comp_differential,
      ← LinearMap.comp_apply (bComplex C).U (verticalMap C (s n)).1, ← (verticalMap C (s n)).2.2.1,
      ← LinearMap.comp_apply (bComplex C).U (horizontalMap C (s n) e).1,
      ← (horizontalMap C (s n) e).2.2.1]
    rfl
  · simp only [coneDifferential_inclB, coneU_inclB]
    rw [← LinearMap.comp_apply (bComplex C).U, (bComplex C).U_comp_differential]
    rfl

/-- The differential of the cone squares to zero. -/
theorem coneDifferential_coneDifferential (v : ConeBasis C s →₀ ZMod 2) :
    coneDifferential C e s step (coneDifferential C e s step v) = 0 := by
  have add_self : ∀ w : ConeBasis C s →₀ ZMod 2, w + w = 0 := fun w =>
    Finsupp.ext fun b => by simp [CharTwo.add_self_eq_zero]
  suffices h : coneDifferential C e s step ∘ₗ coneDifferential C e s step = 0 from
    LinearMap.congr_fun h v
  refine cone_hom_ext C s (fun n v => ?_) fun n v => ?_ <;>
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
  · simp only [coneDifferential_inclA, map_add, coneDifferential_inclB]
    have e1 := LinearMap.congr_fun (aComplex C (s n)).differential_sq v
    have e2 := LinearMap.congr_fun (verticalMap C (s n)).2.1 v
    have e3 := LinearMap.congr_fun (horizontalMap C (s n) e).2.1 v
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e1 e2 e3
    simp only [e1, ← e2, ← e3, map_zero, zero_add]
    rw [add_assoc (coneInclB C s n _ + coneInclB C s (n + step) _), add_self]
  · simp only [coneDifferential_inclB]
    have e1 := LinearMap.congr_fun (bComplex C).differential_sq v
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at e1
    rw [e1, map_zero]

/-- The grading of a cone with consecutive labels on a copy of `A⁺`. -/
theorem coneGrading_one_inl (p : Σ n : ℤ, regionBasis C.alexander (aRegion (s n))) :
    coneGrading C s 1 (Sum.inl p) = (aComplex C (s p.1)).grading p.2 + coneShift s 1 p.1 := by
  simp [coneGrading]

/-- The grading of a cone with consecutive labels on a copy of `B⁺`. -/
theorem coneGrading_one_inr (p : ℤ × regionBasis C.alexander bRegion) :
    coneGrading C s 1 (Sum.inr p) = (bComplex C).grading p.2 + coneShift s 1 p.1 - 1 := by
  simp [coneGrading]

/-- The constant of a cone with consecutive labels grows by `2 s n` from `n` to `n + 1`. -/
theorem coneShift_succ :
    coneShift s 1 (n + 1) = coneShift s 1 n + 2 * s n := by
  simp only [coneShift, Int.fdiv_one, Int.fmod_one, one_mul, zero_add]
  rcases le_or_gt 0 n with h | h
  · rw [Finset.Ico_eq_empty (by omega : ¬ n + 1 < 0), Finset.Ico_eq_empty (by omega : ¬ n < 0),
      show Finset.Ico 0 (n + 1) = insert n (Finset.Ico 0 n) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp
    ring
  · rw [Finset.Ico_eq_empty (by omega : ¬ (0 : ℤ) < n + 1),
      Finset.Ico_eq_empty (by omega : ¬ (0 : ℤ) < n),
      show Finset.Ico n 0 = insert n (Finset.Ico (n + 1) 0) by
        ext j; simp only [Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]
    simp
    ring

end KnotFloer.SurgeryFormula
