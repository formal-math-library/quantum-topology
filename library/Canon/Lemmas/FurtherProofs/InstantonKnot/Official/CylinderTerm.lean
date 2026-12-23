/-
Finite sums of cylinder functions as functions of slice terms.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SmallerLift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.SystemTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CylinderLoops

/-!
# Cylinder functions

A cylinder function is a finite sum of averages of an invariant function of the holonomies over
systems of loops.  So it is the function of a smooth slice term, and so is each finite sum of
cylinder functions.

## Main results

* `FurtherProofs.InstantonKnot.Official.exists_sliceTerm_cylinder`: cylinder functions.
* `FurtherProofs.InstantonKnot.Official.exists_sliceTerm_eval`: perturbations.
-/

open scoped ContDiff NNReal ENNReal
open InstantonWeb

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [T2Space M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {A : BifoldAtlas 3 I M (∅ : Set M)} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A} {U w : Set M}
  (hB : P.IsConnection B) (L : SpinLift P (U \ (∅ ∪ w)))

/-- **A cylinder function** is the function of a smooth slice term.  Its majorant does not depend on
the values in a set which the solid tori avoid. -/
theorem exists_sliceTerm_cylinder (D : CylinderDatum A U w) :
    ∃ S : SliceTerm (quaternionBundle (I := I) g ho hA hB),
      (S.IsSmoothTerm ∧ ∀ K, Avoids D K → DependsOn S.majorant.toFun Kᶜ) ∧
        ∀ a, (quaternionBundle (I := I) g ho hA hB).IsConnection a →
          S.function a = D.eval L (B + ofForm (I := I) g ho hA P a) := by
  classical
  rcases Nat.eq_zero_or_pos D.l with hl | hl
  · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
    refine ⟨.ofField 0 (fun _ => D.eval L B) ‖D.eval L B‖₊ (fun _ _ => le_rfl)
      (fun _ _ _ _ => rfl) fun _ _ t => by simpa using hasDerivAt_const t (D.eval L B),
        ⟨SliceTerm.isSmoothTerm_ofField .zero, fun _ _ _ _ _ => rfl⟩,
          fun a _ => eval_eq_of_isEmpty D L _ _⟩
  obtain ⟨s, S, ψ, hS, hval⟩ := exists_loopSystems g ho hA hB L D hl
  choose Q hQs hQ using fun i : s => (S i).exists_sliceTerm (contDiff_quaternionFunction D)
    (fun u hu x => quaternionFunction_conj D x hu) (hS i).2.1 (hS i).2.2.1 (hS i).2.2.2
  have htori (i : s) : (S i).tori ⊆ {x | ∃ k t y, ‖y‖ ≤ 1 ∧ D.q k t y = x} := by
    rintro x ⟨j, p, hp, h⟩
    exact ⟨_, p.1, p.2, hp, ((hS i).1 j p).symm.trans h⟩
  obtain ⟨R, hRs, hR⟩ := SliceTerm.exists_sum Finset.univ fun i _ =>
    ⟨(hQs i).1, (hQs i).2.mono (htori i)⟩
  refine ⟨R, ⟨hRs.1, fun K hK => hRs.2.mono ?_⟩, fun a ha => by simp only [hR, hQ, hval a ha]⟩
  rintro x ⟨k, t, y, hy, rfl⟩
  exact hK k t y hy

/-- **Perturbations** are the functions of smooth slice terms, whose majorants do not depend on the
values in a set which the solid tori avoid. -/
theorem exists_sliceTerm_eval (π : InstantonWeb.Perturbation A U w) :
    ∃ S : SliceTerm (quaternionBundle (I := I) g ho hA hB),
      (S.IsSmoothTerm ∧ ∀ K, AllAvoid π K → DependsOn S.majorant.toFun Kᶜ) ∧
        ∀ a, (quaternionBundle (I := I) g ho hA hB).IsConnection a →
          S.function a = π.eval L (B + ofForm (I := I) g ho hA P a) := by
  induction π with
  | nil => exact ⟨0, ⟨SliceTerm.isSmoothTerm_ofField .zero, fun _ _ _ _ _ => rfl⟩, fun a _ => rfl⟩
  | cons t π ih =>
    obtain ⟨S, hSs, hS⟩ := exists_sliceTerm_cylinder g ho hA hB L t.2
    obtain ⟨Q, hQs, hQ⟩ := ih
    refine ⟨t.1 • S + Q, ⟨SliceTerm.isSmoothTerm_ofField
      ((SliceTerm.isSmoothTerm_ofField (hSs.1.smul t.1)).add hQs.1), fun K hK f f' hf => ?_⟩,
        fun a ha => ?_⟩
    · have h := (List.forall_cons _ _ _).1 hK
      exact congrArg₂ (fun u v => (((1 + ‖t.1‖₊ : ℝ≥0) : ℝ≥0∞) • u : M → ℝ≥0∞) + v)
        (hSs.2 K h.1 hf) (hQs.2 K h.2 hf)
    rw [SliceTerm.add_function, SliceTerm.smul_function, hS a ha, hQ a ha]
    exact (List.sum_cons ..).symm

end FurtherProofs.InstantonKnot.Official
