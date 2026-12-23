/-
Limits of approximate solutions of the perturbed equation of anti-self-duality.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framed.Solution
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.RoughTerms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Slice.WeakCurvature

/-!
# Limits of approximate solutions

A form which is a limit of smooth connections in `L²` on compact sets has a term for each
perturbation.  It solves the perturbed equation if this term is minus its self-dual curvature.  This
is so if the connections solve the equation up to errors which tend to zero.

## Main definition

* `FurtherProofs.InstantonKnot.Perturbation.IsLimitSolution P A₀`: the equation for limits of
  connections.

## Main results

* `FurtherProofs.InstantonKnot.Perturbation.isLimitSolution_of_convergesLocally`: limits of
  approximate solutions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold MeasureTheory Filter
open FurtherProofs.PropertyP (ConvergesLocally FormSpace selfDualForm)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T} {A₀ : M → FormSpace}

/-- The form `A₀`, a limit of smooth connections, solves the equation `F⁺ + P A₀ = 0`. -/
def Perturbation.IsLimitSolution (P : Perturbation F) (A₀ : M → FormSpace) : Prop :=
  ∃ κ, P.IsTerm A₀ κ ∧ F.HasSelfDualCurvature A₀ (-κ)

variable {P : Perturbation F} [T2Space M] [BoundarylessManifold I M]

/-- Solutions. -/
theorem QuaternionBundle.IsSolution.isLimitSolution (h : F.IsSolution P.toFun A₀) :
    P.IsLimitSolution A₀ := by
  have hA := h.isConnection
  refine ⟨P.toFun A₀, Perturbation.isTerm_toFun hA, fun _ => A₀, fun _ => hA, fun K hK =>
    .const (hA.1.memLp_restrict 2 hK), ?_⟩
  have h1 : selfDualForm (F.selfDualCurvature A₀) = -P.toFun A₀ := by
    funext x
    ext i : 1
    refine Fin.cases ?_ (fun i => ?_) i
    · exact (neg_eq_zero.2 (P.apply_zero x hA)).symm
    · exact eq_neg_of_add_eq_zero_left (h.selfDualCurvature_add i x)
  simp only [h1]
  exact fun K hK => .const ((P.isSmooth hA).neg.memLp_restrict 1 hK)

/-- **Limits of approximate solutions.** -/
theorem Perturbation.isLimitSolution_of_convergesLocally [SigmaCompactSpace M]
    {a : ℕ → M → FormSpace} (ha : ∀ m, F.IsConnection (a m)) (h : ConvergesLocally 2 T.volume a A₀)
    (h0 : ConvergesLocally 1 T.volume
      (fun m => selfDualForm (F.selfDualCurvature (a m)) + P.toFun (a m)) 0) :
    P.IsLimitSolution A₀ := by
  obtain ⟨κ, hκ⟩ := P.exists_isTerm ha h
  have h1 : ConvergesLocally 2 T.volume (fun m => P.toFun (a m)) κ := fun K hK => by
    obtain ⟨L, hL, hLK⟩ := P.exists_eLpNorm_sub_le hK
    have h2 : MemLp κ 2 (T.volume.restrict K) := by
      obtain ⟨B, -, -, hB⟩ := hκ
      exact (hB K hK).2.1
    refine ⟨fun m => (P.isSmooth (ha m)).memLp_restrict 2 hK, h2, ?_⟩
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.const_mul (h L hL).2.2 (Or.inr ENNReal.coe_ne_top))
      (fun _ => zero_le) fun m => hLK _ _ _ _ (isTerm_toFun (ha m)) hκ
  refine ⟨κ, hκ, a, ha, h, fun K hK => ?_⟩
  refine ((h0 K hK).add ((PropertyP.ConvergesLocally.of_two h1 K hK).clm
    (-ContinuousLinearMap.id ℝ FormSpace))).congr (fun m => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
  · simp
  · simp

end FurtherProofs.InstantonKnot
