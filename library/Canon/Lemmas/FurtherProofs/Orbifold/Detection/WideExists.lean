/-
Perturbations by cylinder functions with regular instantons over an orbifold, in a trivialisation.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Detection.WideInstantons
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceCoefficients
import Canon.Lemmas.FurtherProofs.Orbifold.Good.GenericSeries
import Canon.InstantonFloer.Closed.Perturbation

/-!
# Regular instantons by cylinder functions in a trivialisation

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.Trivialization.IsWide.exists_isRegularWith_empty`: a
  series of cylinder functions makes all instantons regular.
-/

open scoped Manifold Quaternion NNReal
open Set Manifold MeasureTheory TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame Form)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [IsNearlyDouble (𝓡 3) X]
  [T2Space X] [CompactSpace X] [SecondCountableTopology X] [ConnectedSpace X] [MeasurableSpace X]
  [BorelSpace X] {T : MetricFrame (𝓡 3) X 3} {U : Opens (RegularPart (𝓡 3) X)}
  {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o} {F : QuaternionBundle T}
  {V : F.Trivialization e} {S : SliceTerm F}

/-- **Regular instantons.**  Let all critical connections be non-degenerate.  Then there are
cylinder functions over the part, such that a series of them with small coefficients, added to the
perturbation, makes all instantons regular and does not change the critical connections. -/
theorem QuaternionBundle.Trivialization.IsWide.exists_isRegularWith_empty (h : V.IsWide)
    (hS : S.IsRegular) (hS' : S.IsSmoothTerm) :
    ∃ (D : ℕ → CylinderData U) (B : ℕ → ℝ≥0), ∀ w : ℕ → ℝ≥0, (∀ i, 0 < w i) →
      (Summable fun i => w i * B i) → ∃ (c : ℕ → ℝ) (W : SliceTerm F),
        (∀ i, |c i| ≤ w i) ∧ W.IsSmoothTerm ∧
          (∀ a, F.IsConnection a →
            HasSum (fun i => c i * (D i).eval e (V.connection a)) (W.function a)) ∧
          (S + W).IsRegular ∧ (∀ Y, (S + W).IsCritical Y ↔ S.IsCritical Y) ∧
          ∀ A, (S + W).IsInstanton A → (S + W).IsRegularWith ∅ A := by
  obtain ⟨D, R, hR, hD⟩ := h.exists_isRegularWith_range hS
  obtain ⟨B, hB⟩ := hS.exists_isSeries_isRegularWith_empty hS' fun i =>
    (hR i).1.toIsDirection
  obtain ⟨v, M, hv, -, hM⟩ := SliceTerm.exists_forall_tsum (fun i => (hR i).1.isSmoothTerm) 0
  refine ⟨D, B, fun w hw hwB => ?_⟩
  obtain ⟨c, W, hc, hW, hWc, h1, h2, h3⟩ := hB (fun i => min (w i) (v i))
    (fun i => lt_min (hw i) (hv i))
    (NNReal.summable_of_le (fun i => mul_le_mul' (min_le_left _ _) le_rfl) hwB) fun c hc => by
      obtain ⟨W, hW, -, -, h⟩ := hM c fun i =>
        NNReal.coe_le_coe.1 ((hc i).trans (NNReal.coe_le_coe.2 (min_le_right _ _)))
      exact ⟨W, hW, fun hA => (h _ hA).1, fun x hA => (h _ hA).2.1 x,
        fun x hA ha => (h _ hA).2.2 _ ha x⟩
  refine ⟨c, W, fun i => (hc i).trans (NNReal.coe_le_coe.2 (min_le_left _ _)), hW,
    fun a ha => (hWc.hasSum_function ha).congr_fun fun i => by rw [(hR i).2 a ha], h1, h2,
    fun A hA => h3 A hA (hD _ (SliceTerm.isSmoothTerm_ofField (hS'.add hW)) h1 h2 A hA)⟩

end FurtherProofs.Orbifold
