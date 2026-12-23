/-
Good perturbations can be small.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Data
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.SmallTerm

/-!
# Small good perturbations

For every metric of a manifold with an oriented frame there are arbitrarily small perturbations for
which critical connections and gradient lines are regular.

## Main result

* `FurtherProofs.InstantonKnot.Marked.exists_isGoodUpTo_isSmall`: small perturbations.
-/

open scoped Manifold ContDiff
open Set InstantonWeb GaugeAnalysis
open InstantonFloer.Admissible (IsPositiveAtlas)

noncomputable section

namespace FurtherProofs.InstantonKnot.Marked

open Official

/-- **Good perturbations can be small.** -/
theorem exists_isGoodUpTo_isSmall (A : Marked)
    (e : InstantonFloer.Closed.OrientedFrame A.orientation) [MeasurableSpace A.Y] [BorelSpace A.Y]
    {B : BifoldAtlas 3 (𝓡 3) A.Y (∅ : Set A.Y)} (g : BifoldMetric B)
    (hp : IsPositiveAtlas A.orientation B) (ho : B.IsOriented) (c : MarkedConnection B univ A.curve)
    {ε : ℝ} (hε : 0 < ε) : ∃ π : InstantonWeb.Perturbation B univ A.curve, IsGoodUpTo g π 5 ∧
      ∀ S : SliceTerm (quaternionBundle g ho (fun i => (hp i).1) c.isConnection),
        IsTermOf g ho (fun i => (hp i).1) π c.spin c.isConnection S → S.IsSmall ε := by
  have hA := fun i => (hp i).1
  have hw := A.isTransverseCurve
  obtain ⟨N, D, hDK, hD⟩ := exists_frequently_isNondegenerate (K := ∅) e g hp ho hw
    (by rwa [union_empty]) fun c => A.hasNoParallel ho g c
  choose R hR hRD using fun j => exists_isSmoothTerm g ho hA [(1, D j)] c.spin c.isConnection
  obtain ⟨a, ha, haε⟩ :=
    (hD.and_eventually (SliceTerm.eventually_isSmall_combination R (half_pos hε))).exists
  obtain ⟨π', S', -, -, -, h, hS', δ, hδ, hδS⟩ := exists_isTermOf_isGoodUpTo_append (K := ∅) e ho hA
    hw (by rwa [union_empty]) (List.forall_iff_forall_mem.2 (List.forall_mem_ofFn_iff.2 hDK)) c
    (fun α hα => ha ⟨c.bundle, α, hα.1, c.spin, c.isMarking⟩ hα)
    (SliceTerm.isSmoothTerm_combination a fun j => (hR j).1)
    (isTermOf_combination g ho hA c.spin D a c.isConnection hRD)
    (p := fun S => ∃ δ < ε, S.IsSmall δ) ⟨_, half_lt_self hε, haε⟩
    (fun _ _ h ⟨δ, hδ, hS⟩ => ⟨δ, hδ, hS.congr fun X _ => (h X).symm⟩)
    (fun S ⟨δ, hδ, hS⟩ n R =>
      (SliceTerm.eventually_isSmall_combination R (half_pos (sub_pos.2 hδ))).mono fun a ha =>
        ⟨_, by linarith, hS.add ha⟩) 5
  refine ⟨_, h, fun S hS => (hδS.mono hδ.le).congr fun X hX => ?_⟩
  have hY := isConnection_add c.isConnection (isOneForm_ofForm g ho hA c.isConnection hX.1)
  have hYX := toForm_ofForm (I := 𝓡 3) g ho hA c.bundle hX.2
  rw [← add_sub_cancel_left c.form (ofForm g ho hA c.bundle X)] at hYX
  rw [← hYX, hS _ hY, hS' _ hY]

end FurtherProofs.InstantonKnot.Marked
