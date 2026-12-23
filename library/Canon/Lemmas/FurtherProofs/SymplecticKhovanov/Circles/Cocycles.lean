/-
Cycles for the labellings of the circles of the states of a diagram.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Circles.Dotted
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.Cohomology
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.StateBlocks

/-!
# Cycles for labellings

If the cohomology of a complex has a basis of labellings of circles, there are cycles for the
labellings, on which the dots change labels up to boundaries.

## Main results

* `SeidelSmith.DottedSpace.HasCircles.exists_isCocycleBasis`: any circles.
* `SymplecticKhovanov.exists_isCocycleBasis_of_hasCircles`: the circles of a state of a diagram.
-/

open Function SeidelSmith

attribute [local instance] DottedSpace.addCommGroup DottedSpace.module

variable {F : Type} [Field F] {V : SeidelSmith.DottedSpace F} {M : Type*} [AddCommGroup M]
  [Module F M] {C : ℤ → Submodule F M} {d : Module.End F M} {q : M →ₗ[F] V.carrier} {m : ℕ}

namespace SeidelSmith

/-- **Cycles for the labellings of the circles.** -/
theorem DottedSpace.HasCircles.exists_isCocycleBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    {r : Fin m → ι} (h : V.HasCircles r) (hq : V.IsClassMap C d q) :
    ∃ z : (ι → Bool) → M, SymplecticKhovanov.IsCocycleBasis d z ∧
      (∀ l, z l ∈ C (∑ c, if l c then 1 else -1)) ∧
      ∀ (p : Fin m) X, V.IsDot d q p X → ∀ l, ∃ u, X (z l) =
        (if l (r p) then 0 else (-1 : F) ^ p.val • z (update l (r p) true)) + d u := by
  obtain ⟨b, hb, hb'⟩ := h
  choose z hz hdz hqz using fun l => (hq.mem_part_iff _ _).1 (hb l)
  have hu : ∀ v w, d v = 0 → d w = 0 → q v = q w → ∃ u, v = w + d u := fun v w hv hw h => by
    obtain ⟨u, hu⟩ := (hq.eq_zero_iff (v - w) (by rw [map_sub, hv, hw, sub_zero])).1
      (by rw [map_sub, h, sub_self])
    exact ⟨u, by rw [hu, add_sub_cancel]⟩
  have hs : ∀ c : (ι → Bool) → F, d (∑ l, c l • z l) = 0 := fun c => by simp [hdz]
  refine ⟨z, ⟨hdz, fun v hv => ?_, fun c u hc => ?_⟩, hz, fun p X hX l => ?_⟩
  · obtain ⟨u, hu⟩ := hu v (∑ l, b.repr (q v) l • z l) hv (hs _) (by simp [hqz, b.sum_repr])
    exact ⟨_, u, hu⟩
  · have h1 := (hq.eq_zero_iff _ (hs c)).2 ⟨u, hc.symm⟩
    simp only [map_sum, map_smul, hqz] at h1
    exact funext (Fintype.linearIndependent_iff.1 b.linearIndependent c h1)
  · obtain ⟨h1, h2⟩ := hX (z l) (hdz l)
    refine hu _ _ h1 ?_ ?_
    · split_ifs <;> simp [hdz]
    · rw [h2, hqz, hb']
      split_ifs <;> simp [hqz]

end SeidelSmith

namespace SymplecticKhovanov

open KhovanovB

variable {P : Diagram.PD} (o : P.Orientation)

/-- The sum of the degrees of the labels. -/
theorem sum_label_eq (x : EnhancedState P) :
    (∑ c, if x.label c then 1 else -1 : ℤ) = (stateGrade o x).2 + P.writhe o := by
  have h1 : (∑ c, if x.label c then 1 else -1 : ℤ) = -x.pDegree := by
    rw [Finset.sum_ite, EnhancedState.pDegree]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, mul_neg, Bool.not_eq_true]
    ring
  have h2 : P.writhe o = ((Finset.univ.filter fun c : P.Crossing => P.sign o c = 1).card : ℤ) -
      (Finset.univ.filter fun c : P.Crossing => P.sign o c = -1).card := by
    rw [Diagram.PD.writhe, ← Finset.sum_boole, ← Finset.sum_boole, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold Diagram.PD.sign
    split_ifs <;> simp_all
  rw [h1, h2]
  simp only [stateGrade, EnhancedState.quantumDegree]
  ring

/-- **Cycles for the labellings of the circles of a state.** -/
theorem exists_isCocycleBasis_of_hasCircles {s : P.State} {e : Fin m → P.Edge}
    (h : V.HasCircles fun p => P.circleOf s (e p)) (hq : V.IsClassMap C d q) :
    ∃ z : (P.Circle s → Bool) → M, IsCocycleBasis d z ∧
      (∀ ℓ, z ℓ ∈ C ((stateGrade o ⟨s, ℓ⟩).2 + P.writhe o)) ∧
      ∀ (p : Fin m) X, V.IsDot d q p X → ∀ ℓ, ∃ u, ((-1 : F) ^ p.val • X) (z ℓ) =
        (if ℓ (P.circleOf s (e p)) = false then z (update ℓ (P.circleOf s (e p)) true) else 0) +
          d u := by
  obtain ⟨z, hz, hzk, hzX⟩ := h.exists_isCocycleBasis hq
  refine ⟨z, hz, fun ℓ => ?_, fun p X hX ℓ => ?_⟩
  · rw [← sum_label_eq o ⟨s, ℓ⟩]
    exact hzk ℓ
  · obtain ⟨u, hu⟩ := hzX p X hX ℓ
    refine ⟨(-1 : F) ^ p.val • u, ?_⟩
    rw [LinearMap.smul_apply, hu, smul_add, map_smul]
    congr 1
    by_cases h : ℓ (P.circleOf s (e p))
    · simp [h]
    · simp [h, smul_smul, ← mul_pow]

end SymplecticKhovanov
