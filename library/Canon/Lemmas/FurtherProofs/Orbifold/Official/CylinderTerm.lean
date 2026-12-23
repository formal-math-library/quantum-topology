/-
Finite sums of cylinder functions on a bifold as functions of slice terms.
-/
import Canon.Lemmas.FurtherProofs.BifoldPart.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Existence.SmallerLift
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CylinderLoops
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SmoothTermSum
import Canon.Lemmas.FurtherProofs.Orbifold.Holonomy.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Official.RegularPart

/-!
# Cylinder functions on a bifold

The loops of a cylinder function lie in the regular part of the bifold.  So a cylinder function is
the function of a smooth slice term over the orbifold, and so is each finite sum of them.

## Main results

* `FurtherProofs.Orbifold.Official.exists_sliceTerm_cylinder`: cylinder functions.
* `FurtherProofs.Orbifold.Official.exists_sliceTerm_eval`: perturbations.
-/

open scoped ContDiff NNReal ENNReal
open InstantonWeb
open FurtherProofs.InstantonKnot (Avoids AllAvoid)
open FurtherProofs.InstantonKnot.Official (contDiff_quaternionFunction quaternionFunction_conj
  eval_eq_of_isEmpty exists_loopSystems)

noncomputable section

namespace FurtherProofs.Orbifold.Official

open BifoldPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M]
  [BorelSpace M] {K : Set M} {A : BifoldAtlas 3 I M K} (g : BifoldMetric A) (ho : A.IsOriented)
  (hA : ∀ i, Convex ℝ (A.domain i)) {P : BifoldBundle A} {B : FrameOneForm A} {U w : Set M}
  (hB : P.IsConnection B) (L : SpinLift P (U \ (K ∪ w)))

/-- **A cylinder function** is the function of a smooth slice term.  Its majorant does not depend on
the values in a set which the solid tori avoid. -/
theorem exists_sliceTerm_cylinder (D : CylinderDatum A U w) :
    ∃ Q : SliceTerm (quaternionBundle g ho hA hB),
      (Q.IsSmoothTerm ∧ ∀ K', Avoids D K' → DependsOn Q.majorant.toFun K'ᶜ) ∧
        ∀ a, (quaternionBundle g ho hA hB).IsConnection a →
          Q.function a = D.eval L (B + ofForm g hA P a) := by
  classical
  rcases Nat.eq_zero_or_pos D.l with hl | hl
  · have : IsEmpty (Fin D.l) := by rw [hl]; infer_instance
    refine ⟨.ofField 0 (fun _ => D.eval L B) ‖D.eval L B‖₊ (fun _ _ => le_rfl)
      (fun _ _ _ _ => rfl) fun _ _ t => by simpa using hasDerivAt_const t (D.eval L B),
        ⟨SliceTerm.isSmoothTerm_ofField .zero, fun _ _ _ _ _ => rfl⟩,
          fun a _ => eval_eq_of_isEmpty D L _ _⟩
  have hO := disjoint_regularPart A
  obtain ⟨χ⟩ := nonempty_discBump D
  obtain ⟨V, R, h, hform⟩ := exists_isBundleMap_toRegular g ho hA hB
  obtain ⟨s, S, ψ, hS, hval⟩ := exists_loopSystems (I := I) (metric hO g) (isOriented_atlas hO ho)
    (fun p => p.convex_domain) (isConnection_oneForm hO hB) (spinLift hO L (marked_eq hO))
      (datum hO χ) hl
  have hw := (quaternionBundle g ho hA hB).toMetricBundle.isWindow_onRegular
  choose Q hQs hQ using fun i : s => hw.exists_sliceTerm
    (G := (quaternionBundle g ho hA hB).onRegular) ((S i).map h rfl)
    (contDiff_quaternionFunction (datum hO χ)) (fun u hu x => quaternionFunction_conj _ x hu)
    (hS i).2.1 (hS i).2.2.1 (hS i).2.2.2
  have htori (i : s) : RegularPart.val '' ((S i).map h rfl).tori ⊆
      {x : M | ∃ k t y, ‖y‖ ≤ 1 ∧ D.q k t y = x} := by
    rintro _ ⟨_, ⟨j, p, hp, rfl⟩, rfl⟩
    exact ⟨j, p.1, p.2, hp, (χ.coe_loop j p.1 hp).symm.trans
      (congrArg Subtype.val ((hS i).1 j p)).symm⟩
  obtain ⟨Q', hQs', hQ'⟩ := SliceTerm.exists_sum Finset.univ fun i _ =>
    ⟨(hQs i).1, (hQs i).2.mono (htori i)⟩
  refine ⟨Q', ⟨hQs'.1, fun K' hK => hQs'.2.mono ?_⟩, fun a ha => ?_⟩
  · rintro x ⟨k, t, y, hy, rfl⟩
    exact hK k t y hy
  have hb := isOneForm_ofForm g ho hA hB ha.1
  have hb' := isOneForm_oneForm hO hb
  have h1 := hval _ ⟨InstantonKnot.Official.isSmooth_toForm _ _ _ _ hb', fun _ _ =>
    FlatModel.spin_re _⟩
  rw [InstantonKnot.Official.ofForm_toForm (I := I) (metric hO g) (isOriented_atlas hO ho)
    (fun p => p.convex_domain) (isConnection_oneForm hO hB) hb', ← oneForm_add,
    eval_datum hO χ L ⟨_, (χ.loop ⟨0, hl⟩ 0 0).2⟩ (GaugeAnalysis.isConnection_add hB hb)] at h1
  have h2 := funext (hform _ hb)
  rw [toForm_ofForm g hA P ha.2] at h2
  have h3 (i : s) := ((S i).holonomy_map h rfl (a ∘ RegularPart.val)).trans
    (congrArg (S i).holonomy h2.symm)
  rw [h1, hQ']
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hQ i a, h3]

/-- **Perturbations** are the functions of smooth slice terms, whose majorants do not depend on the
values in a set which the solid tori avoid. -/
theorem exists_sliceTerm_eval (π : InstantonWeb.Perturbation A U w) :
    ∃ Q : SliceTerm (quaternionBundle g ho hA hB),
      (Q.IsSmoothTerm ∧ ∀ K', AllAvoid π K' → DependsOn Q.majorant.toFun K'ᶜ) ∧
        ∀ a, (quaternionBundle g ho hA hB).IsConnection a →
          Q.function a = π.eval L (B + ofForm g hA P a) := by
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

end FurtherProofs.Orbifold.Official
