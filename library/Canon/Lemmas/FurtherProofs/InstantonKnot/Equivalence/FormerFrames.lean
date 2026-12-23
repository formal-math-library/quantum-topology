/-
Families of equations in the frames of a metric, and in the given frames.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.OtherFrames
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Perturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.One
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.RelativeOne

/-!
# Families of equations in the former frames

A bundle over a manifold is given with the frames of one metric and with those of another one, which
is changed on a compact set.  Each family of equations in the frames of the second metric is one in
the given frames.

## Main result

* `FurtherProofs.InstantonKnot.Family.exists_former`: **the family in the given frames**.
-/

open scoped Manifold ContDiff Quaternion Topology Matrix
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {K : Set M} [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace M] [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}
  {G : T.Stretch}

/-- Terms which only depend on the connection on the fibres, for another metric. -/
theorem Perturbation.IsLocalOver.stretch [BoundarylessManifold I M] [SigmaCompactSpace M]
    [T2Space M] {P : Perturbation F} {π : M → ℝ} (hP : P.IsLocalOver π) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : (P.stretch hK h).IsLocalOver π :=
  fun f g x hfg => congrArg (_ * · : ENNReal → ENNReal) (hP f g x hfg)

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- A family over a bundle which is equal to the given one. -/
private theorem Family.exists_of_eq {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
    (h : (⟨_, F⟩ : Σ T : MetricFrame I M 4, QuaternionBundle T) = ⟨_, F'⟩) (P : Family F Λ) :
    ∃ P' : Family F' Λ, P'.core = P.core ∧ (∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x) ∧
      P'.term = P.term ∧ P'.fixedTerm.toFun = P.fixedTerm.toFun ∧
        P'.fixedTerm.support = P.fixedTerm.support ∧ ∀ π,
          (P.fixedTerm.IsLocalOver π → P'.fixedTerm.IsLocalOver π) ∧
            ((∀ m, (P.localTerm m).IsLocalOver π) → ∀ m, (P'.localTerm m).IsLocalOver π) := by
  cases h
  exact ⟨P, rfl, fun _ _ => rfl, rfl, rfl, rfl, fun _ => ⟨id, id⟩⟩

variable [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

/-- **The family in the given frames.** -/
theorem Family.exists_former (P : Family (F.stretch G) Λ) (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) : ∃ P' : Family F Λ, P'.core = P.core ∪ K ∧
      (∀ l x, (P'.metric l).toFun x = (P.metric l).toFun x * G.toFun x) ∧
      (∀ l A, P'.term l A = P.term l (G.components A)) ∧
      (∀ A, P'.fixedTerm.toFun A = P.fixedTerm.toFun (G.components A)) ∧
        P'.fixedTerm.support = P.fixedTerm.support ∧ ∀ π,
          (P.fixedTerm.IsLocalOver π → P'.fixedTerm.IsLocalOver π) ∧
            ((∀ m, (P.localTerm m).IsLocalOver π) → ∀ m, (P'.localTerm m).IsLocalOver π) := by
  have h' (x) (hx : x ∉ K) : (G.relative 1).toFun x = 1 := G.relative_toFun_eq_one _ (h x hx).symm
  obtain ⟨P', h1, h2, h3, h4, h5, h6⟩ :=
    exists_of_eq (F.stretch_relative_one G) (P.stretch hK h')
  have h7 (A : M → FormSpace) : (G.relative 1).components (G.components A) = A := by
    rw [G.relative_components]
    exact funext fun x => MetricFrame.Stretch.components_of_eq_one _ A rfl
  refine ⟨P', h1, fun l x => (h2 l x).trans ?_, fun l A => ?_, fun A => ?_, h5, fun π =>
    ⟨fun h => (h6 π).1 (h.stretch hK h'), fun h => (h6 π).2 fun m => (h m).stretch hK h'⟩⟩
  · show (P.metric l).toFun x * (1 * (G.toFun x)⁻¹)⁻¹ = _
    rw [one_mul, Matrix.nonsing_inv_nonsing_inv _ (G.det_pos x).ne'.isUnit]
  · rw [h3, ← P.term_stretch hK h', h7]
  · rw [h4]
    exact (congrArg _ (h7 A).symm).trans (P.fixedTerm.stretch_toFun hK h' (G.components A))

end FurtherProofs.InstantonKnot
