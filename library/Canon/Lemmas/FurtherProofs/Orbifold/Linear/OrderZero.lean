/-
The part of order zero of an operator on the smooth sections over a closed manifold.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Flow.Core
import Canon.Lemmas.FurtherProofs.Orbifold.Equation.SmoothJets
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Operator
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.TestSections
import Canon.Lemmas.FurtherProofs.Orbifold.Sobolev.Trace
import Canon.Lemmas.SpectralFlow.CompactResolvent.WeakSolution

/-!
# Parts of order zero

## Main definitions

* `FurtherProofs.Orbifold.SmoothSection.jet`: a smooth section as a section of class `L²_1`.
* `FurtherProofs.Orbifold.IsExtension β K D`: the part of order zero of `D` is `K`.

## Main results

* `FurtherProofs.Orbifold.hasCore_jet`: the smooth sections are a core.
* `FurtherProofs.Orbifold.IsParallelSymbol.exists_isExtension`: the part of order zero
  exists.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold MeasureTheory Module
open FarTopology.InstantonClosed
open SpectralFlow (CompactResolvent)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [OrbifoldSpace I N] [T2Space N] [CompactSpace N]
  [MeasurableSpace N] [BorelSpace N] {n : ℕ} {T : MetricFrame I N n} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {F : MetricBundle T V}

namespace SmoothSection

/-- A smooth section over a closed manifold as a section of class `L²_1`. -/
def jet (v : SmoothSection F) : F.jets :=
  (v.isSmooth.exists_isJet (.of_compactSpace _)).choose

theorem isJet_jet (v : SmoothSection F) : F.IsJet v.jet.1 v :=
  (v.isSmooth.exists_isJet (.of_compactSpace _)).choose_spec

theorem jetValue_jet (v : SmoothSection F) : F.jetValue v.jet = toLp F v :=
  Lp.ext (v.isJet_jet.fst_ae_eq.trans v.coeFn_toLp.symm)

theorem denseRange_toLp : DenseRange (toLp F) := by
  refine (F.denseRange_jetValue.comp F.denseRange_smoothJet F.jetValue.continuous).mono ?_
  rintro _ ⟨w, rfl⟩
  have hw := MetricBundle.isJet_smoothJet w
  exact ⟨.mk F w.1 hw.isSmooth,
    Lp.ext ((mk F w.1 hw.isSmooth).coeFn_toLp.trans hw.fst_ae_eq.symm)⟩

end SmoothSection

/-- **The smooth sections are a core.** -/
theorem hasCore_jet {L : F.jets →L[ℝ] Lp V 2 T.volume} (hL : CompactResolvent F.jetValue L) :
    HasCore F.jetValue L (SmoothSection.jet (F := F)) := fun f g h =>
  hL.exists_eq_of_forall_inner fun J => by
    refine MetricBundle.jets_induction (P := fun J => ⟪f, L J⟫ = ⟪g, F.jetValue J⟫)
      (isClosed_eq (by fun_prop) (by fun_prop)) (fun J w _ hJ => ?_) J
    have h1 : J = (SmoothSection.mk F w hJ.isSmooth).jet :=
      Subtype.ext (hJ.eq (SmoothSection.mk F w hJ.isSmooth).isJet_jet)
    rw [h1]
    exact h _

variable {β : Fin n → V →L[ℝ] V} {K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume}
  {D : End ℝ (SmoothSection F)}

/-- On the smooth sections the operator of Dirac type with the symbol `β` and the part `K` of order
zero is `D`. -/
def IsExtension (β : Fin n → V →L[ℝ] V) (K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume)
    (D : End ℝ (SmoothSection F)) : Prop :=
  ∀ (J : F.jets) (v : SmoothSection F), F.IsJet J.1 v → F.diracOperator β K J =ᵐ[T.volume] D v

/-- **The part of order zero exists** if the operator differs from one with a parallel symbol by a
bounded map. -/
theorem IsParallelSymbol.exists_isExtension (h : IsParallelSymbol F F β) {C : ℝ}
    (hD : ∀ v, ‖D v - h.operator v‖ ≤ C * ‖v‖) : ∃ K, IsExtension β K D := by
  let t := (SmoothSection.toLp F).toLinearMap
  obtain ⟨K, hK⟩ : ∃ K : Lp V 2 T.volume →L[ℝ] Lp V 2 T.volume, ∀ v,
      K (SmoothSection.toLp F v) = SmoothSection.toLp F (D v - h.operator v) :=
    ⟨(t ∘ₗ (D - h.operator)).extendOfNorm t, LinearMap.extendOfNorm_eq SmoothSection.denseRange_toLp
      ⟨C, fun v => ((SmoothSection.toLp F).norm_map _).trans_le ((hD v).trans_eq
        (congrArg (C * ·) ((SmoothSection.toLp F).norm_map v).symm))⟩⟩
  refine ⟨K, fun J v hJ => ?_⟩
  have h1 : F.jetValue J = SmoothSection.toLp F v := Lp.ext (hJ.fst_ae_eq.trans v.coeFn_toLp.symm)
  rw [F.diracOperator_eq_add, h1, hK]
  filter_upwards [Lp.coeFn_add (F.diracOperator β 0 J) (SmoothSection.toLp F (D v - h.operator v)),
    hJ.coeFn_diracOperator β, SmoothSection.coeFn_toLp (D v - h.operator v)] with y h3 h4 h5
  rw [h3, Pi.add_apply, h4, h5, SmoothSection.coe_sub, Pi.sub_apply, h.operator_apply,
    add_sub_cancel]

namespace IsExtension

variable (h : IsExtension β K D)
include h

theorem perturbed_jet (v : SmoothSection F) :
    perturbed F.jetValue (F.diracOperator β 0) K v.jet = SmoothSection.toLp F (D v) := by
  refine Lp.ext (Filter.EventuallyEq.trans ?_ ((h v.jet v v.isJet_jet).trans
    (SmoothSection.coeFn_toLp _).symm))
  rw [F.diracOperator_eq_add]
  rfl

/-- The part of order zero of a symmetric operator is symmetric. -/
theorem mem_symmOps (hF : CompactResolvent F.jetValue (F.diracOperator β 0)) (hD : D.IsSymmetric) :
    K ∈ symmOps (Lp V 2 T.volume) := by
  refine (SmoothSection.denseRange_toLp (F := F)).induction_on₂
    (isClosed_eq (by fun_prop) (by fun_prop)) fun v w => ?_
  have h1 := hF.symm v.jet w.jet
  have h2 := hD v w
  rw [← LinearIsometry.inner_map_map (SmoothSection.toLp F), ← h.perturbed_jet, perturbed_apply,
    ← LinearIsometry.inner_map_map (SmoothSection.toLp F), ← h.perturbed_jet, perturbed_apply,
    SmoothSection.jetValue_jet, SmoothSection.jetValue_jet, inner_add_left, inner_add_right] at h2
  rw [SmoothSection.jetValue_jet, SmoothSection.jetValue_jet] at h1
  exact add_left_cancel (h1 ▸ h2)

end IsExtension

end FurtherProofs.Orbifold
