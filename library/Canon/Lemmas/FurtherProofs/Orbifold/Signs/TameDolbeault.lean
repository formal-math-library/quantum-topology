/-
The operator `∂̄ + ∂̄*` over a four-orbifold with ends in Sobolev spaces.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ProdParallel
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.DolbeaultParts
import Canon.Lemmas.FurtherProofs.Orbifold.Signs.TameDeformation

/-!
# The operator `∂̄ + ∂̄*` and the linearised equation

Over a four-orbifold with cylindrical ends the operator `∂̄ + ∂̄*` differs from the linearised
equation of anti-self-duality by a term of order zero, which is bounded in the Sobolev norms of each
order.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.TwoForm.dolbeaultPart_sub_mem`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_isTame_dolbeaultPart`: **the difference.**
-/

open scoped NNReal
open MeasureTheory
open FurtherProofs.InstantonKnot (ImaginaryForm fieldForm scalarPart)
open FurtherProofs.PropertyP (FormSpace approximable)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [MeasurableSpace M]
  [BorelSpace M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

/-- **The operator `∂̄ + ∂̄*`** differs from the linearised equation by a limit of operators of
finite rank if the complex linear part of the equation does. -/
theorem TwoForm.dolbeaultPart_sub_mem {w : F.TwoForm}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : w.complexPart L - L ∈
      approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume)) :
    w.dolbeaultPart L - L ∈
      approximable F.imaginaryForms.jets (Lp (ImaginaryForm 4) 2 T.volume) := by
  rw [w.dolbeaultPart_eq, add_sub_right_comm, ← neg_sub (w.complexPart L),
    ContinuousLinearMap.comp_neg]
  exact add_mem h (neg_mem (PropertyP.comp_mem_approximable _ h))

namespace Ends

variable [T2Space M] {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {κ : Type*} [Finite κ] {N : κ → SliceDatum J}
  {ε : κ → ℝ} {W : F.Ends N ε}

omit [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] in
private theorem isParallel_scalarPart (F : QuaternionBundle T) :
    IsParallel F.values F.values (scalarPart : FormSpace →ₗ[ℝ] FormSpace) := by
  have h : IsParallel F.values F.values .id := ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩
  refine (congrArg (IsParallel _ _) (LinearMap.ext fun a => PiLp.ext fun i => ?_)).mp
    (IsParallel.sub h F.isParallel_selfDualPart)
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [InstantonKnot.scalarPart_apply, PropertyP.selfDualPart_apply_zero]
  · simp [InstantonKnot.scalarPart_apply, PropertyP.selfDualPart_apply_succ]

/-- **The function** of a pair loses no regularity. -/
private theorem isTame_functionPart (k : ℕ) : Orbifold.IsTame W.valueClass W.valueClass W.valueSize
    W.valueSize k 1 (functionPart.compLpL 2 T.volume) := fun u => by
  have h (m : ℕ) (x : M) : F.values.orderSize m (fun y => scalarPart (u.1 y)) x ≤
      F.values.orderSize m u.1 x := (isParallel_scalarPart F).orderSize_le
    InstantonKnot.norm_scalarPart_le m u.2.1 x
  have hv : (fun x => scalarPart (u.1 x)) ∈ W.decayingValues := by
    refine ⟨(isParallel_scalarPart F).isSmooth u.2.1, fun x i => ?_, ?_⟩
    · simp only [InstantonKnot.scalarPart_apply]
      exact Fin.cases (u.2.2.1 x 0) (fun _ => rfl) i
    · obtain ⟨δ, hδ, hd⟩ := u.2.2.2
      exact ⟨δ, hδ, fun m => (hd m).imp fun C hC x => (h m x).trans (hC x)⟩
  refine ⟨⟨_, hv⟩, Lp.ext ?_, fun m _ => ?_⟩
  · filter_upwards [functionPart.coeFn_compLpL (W.valueClass u), toForm_valueClass u,
      toForm_valueClass (W := W) ⟨_, hv⟩] with x h1 h2 h3
    refine InstantonKnot.toForm.injective ?_
    rw [h1, toForm_functionPart, h2, h3]
  · rw [NNReal.coe_one, one_mul]
    exact ENNReal.toReal_mono (eLpNorm_orderSize_ne_top W m u.2.2.2) (eLpNorm_mono_enorm (h m))

/-- **The operator `∂̄ + ∂̄*`** differs from the linearised equation by a term of order zero if the
complex linear part of the equation does. -/
theorem exists_isTame_dolbeaultPart {w : F.TwoForm}
    (hw : (MetricBundle.trivial T ℝ).values.IsSmooth fun x => fieldForm (w.toFun x))
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ x, (MetricBundle.trivial T ℝ).values.orderSize m
      (fun x => fieldForm (w.toFun x)) x ≤ C) {k : ℕ} {K : ℝ≥0}
    {L : F.imaginaryForms.jets →L[ℝ] Lp (ImaginaryForm 4) 2 T.volume}
    (h : Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K (w.complexPart L - L)) :
    ∃ K', Orbifold.IsTame W.formJet W.valueClass W.formSize W.valueSize k K'
      (w.dolbeaultPart L - L) := by
  obtain ⟨K₁, h₁⟩ := exists_isTame_lpStructure (W := W) hw hb k
  have h₂ := isTame_functionPart (W := W) k
  refine ⟨_, (congrArg (Orbifold.IsTame _ _ _ _ _ _) ?_).mp
    (h.add (((h₂.add (h₁.comp (h₂.comp h₁))).comp h).smul (-1)))⟩
  rw [w.dolbeaultPart_eq, ← neg_sub (w.complexPart L) L, ContinuousLinearMap.comp_neg, neg_one_smul]
  abel

end Ends

end FurtherProofs.Orbifold.QuaternionBundle
