/-
The torsion of a connection and the covariant derivative of a symplectic form, in the proofs and
officially.
-/
import Canon.Lemmas.RozanskyWitten.Symmetry
import Canon.Published2.HolomorphicConnection.CovariantDerivative
import Canon.Published2.RozanskyWitten.SymplecticTensors

/-!
# Two tensors of rank three

Let `Γ` be a connection on the holomorphic tangent bundle of a complex manifold with a holomorphic
symplectic form `σ`.  The proofs write the torsion of `Γ`, with its vector index lowered, and the
covariant derivative of `σ` in charts.

## Main results

* `Published2.Links.RozanskyWitten.loweredTorsion_inChart`: the official torsion with lowered index
  is the opposite of `RozanskyWitten.torsionInChart`, in every chart.
* `Published2.Links.RozanskyWitten.covariantDerivative_twoForm_inChart`: the official covariant
  derivative of `σ` is `RozanskyWitten.derivInChart` with the first two slots exchanged, in every
  chart.
-/

open Manifold RozanskyWitten
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Published2.Links.RozanskyWitten

variable {m : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coord m) X]
  [IsManifold 𝓘(ℂ, Coord m) ω X]
  {σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ}
  {Γ : X → Coord m →L[ℂ] Coord m →L[ℂ] Coord m}

/-- **The torsion with lowered index**, read in any chart, is the opposite of the tensor of the
proofs, which is made with the exchanged arguments. -/
theorem loweredTorsion_inChart (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    tensorFieldInChart a (Published2.RozanskyWitten.loweredTorsion σ Γ hΓ) z =
      -torsionInChart σ Γ a z := by
  have h : Published2.RozanskyWitten.loweredTorsion σ Γ hΓ = fun x =>
      -torsionInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x) := by
    funext x
    ext v
    have e (u : Coord m) := map_sub (pairing (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x) (v 0))
      (Γ x (v 1) (v 2)) u
    simp only [torsionInChart, christoffelInChart_self, twoFormInChart_center, sub_apply,
      permTensor_apply, neg_sub]
    exact e (Γ x (v 2) (v 1))
  rw [h, tensorFieldInChart_of_family (F := fun a z => -torsionInChart σ Γ a z) (fun _ _ _ hz v =>
    congrArg Neg.neg (torsionInChart_eq_chartChange hz v)) hz]

/-- The symplectic form as a form of degree zero with values in the covariant tensors of rank
two. -/
noncomputable def twoFormTensor
    (σ : (x : X) → TangentSpace 𝓘(ℂ, Coord m) x [⋀^Fin 2]→L[ℂ] ℂ) :
    (x : X) → TangentSpace 𝓘(ℝ, Coord m) x [⋀^Fin 0]→L[ℝ] CovariantTensor (Coord m) 2 := fun x =>
  show Coord m [⋀^Fin 0]→L[ℝ] CovariantTensor (Coord m) 2 from
    ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord m) (Fin 0)
      (show Coord m [⋀^Fin 2]→L[ℂ] ℂ from σ x).toContinuousMultilinearMap

/-- The symplectic form as a tensor valued form, read in a chart. -/
private theorem tensorFormInChart_twoFormTensor (a : X) (z : Coord m) :
    tensorFormInChart a (twoFormTensor σ) z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord m) (Fin 0)
        (twoFormInChart a σ z).toContinuousMultilinearMap :=
  ContinuousAlternatingMap.ext fun _ => ContinuousMultilinearMap.ext fun _ => rfl

/-- A holomorphic symplectic form is a smooth form of degree zero with values in tensors. -/
theorem isSmoothTensorForm_twoFormTensor (hσ : IsNondegenerateHolomorphicTwoForm σ) :
    IsSmoothTensorForm (twoFormTensor σ) := by
  refine ⟨fun x u j => j.elim0, fun a z hz => ContDiffAt.contDiffWithinAt ?_⟩
  rw [funext (tensorFormInChart_twoFormTensor a)]
  have h1 := ((ContinuousAlternatingMap.toContinuousMultilinearMapCLM
    ℂ).contDiff.contDiffAt.comp z (contDiffAt_twoFormInChart hσ hz)).restrict_scalars ℝ
  exact (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Coord m) (CovariantTensor (Coord m) 2)
    (Fin 0)).contDiff.contDiffAt.comp z (h1.of_le le_top)

/-- **The covariant derivative of the symplectic form**, read in any chart, is the tensor of the
proofs with the first two slots exchanged: the official one has the direction of the derivative in
the first slot, the one of the proofs in the second. -/
theorem covariantDerivative_twoForm_inChart (hσ : IsNondegenerateHolomorphicTwoForm σ)
    (hΓ : IsConnectionOneZero Γ) {a : X} {z : Coord m}
    (hz : z ∈ (extChartAt 𝓘(ℂ, Coord m) a).target) :
    tensorFormInChart a (HolomorphicConnection.covariantDerivative Γ hΓ (twoFormTensor σ)
        (isSmoothTensorForm_twoFormTensor hσ)) z =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord m) (Fin 0)
        (permTensor (Equiv.swap 0 1) (derivInChart σ Γ a z)) := by
  have h : HolomorphicConnection.covariantDerivative Γ hΓ (twoFormTensor σ)
      (isSmoothTensorForm_twoFormTensor hσ) = fun x =>
        show Coord m [⋀^Fin 0]→L[ℝ] CovariantTensor (Coord m) 3 from
          ContinuousAlternatingMap.constOfIsEmpty ℝ (Coord m) (Fin 0)
            (permTensor (Equiv.swap 0 1) (derivInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x))) := by
    funext x
    have hx := mem_extChartAt_target (I := 𝓘(ℂ, Coord m)) x
    have hd := ((contDiffAt_twoFormInChart hσ hx).differentiableAt (by simp)).hasFDerivAt
    let T : (Coord m [⋀^Fin 2]→L[ℂ] ℂ) →L[ℂ] CovariantTensor (Coord m) 2 :=
      ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℂ
    let L := (ContinuousAlternatingMap.constOfIsEmptyLIE ℝ (Coord m) (CovariantTensor (Coord m) 2)
      (Fin 0)).toLinearIsometry.toContinuousLinearMap
    have hD : fderiv ℝ (tensorFormInChart x (twoFormTensor σ)) (extChartAt 𝓘(ℂ, Coord m) x x) =
        L.comp ((T.comp (fderiv ℂ (twoFormInChart x σ)
          (extChartAt 𝓘(ℂ, Coord m) x x))).restrictScalars ℝ) := by
      rw [funext (tensorFormInChart_twoFormTensor x)]
      exact (L.hasFDerivAt.comp _ ((T.hasFDerivAt.comp _ hd).restrictScalars ℝ)).fderiv
    refine ContinuousAlternatingMap.ext (M := Coord m) fun u =>
      ContinuousMultilinearMap.ext fun v => ?_
    refine (HolomorphicConnection.derivativeAt_apply _ _ _ u v).trans ?_
    rw [hD]
    let s : Coord m [⋀^Fin 2]→L[ℂ] ℂ := σ x
    set S := fderiv ℂ (twoFormInChart x σ) (extChartAt 𝓘(ℂ, Coord m) x x) with hS
    have h1 (w : Coord m) : L.comp ((T.comp S).restrictScalars ℝ) w u (Fin.tail v) =
      S w ![v 1, v 2] := congrArg (S w) (funext fun i => by fin_cases i <;> rfl)
    have h2 : ∑ i, twoFormTensor σ x u (Function.update (Fin.tail v) i (Γ x (v 0) (v i.succ))) =
        s ![Γ x (v 0) (v 1), v 2] + s ![v 1, Γ x (v 0) (v 2)] := by
      rw [Fin.sum_univ_two]
      exact congrArg₂ (fun a b => s a + s b) (funext fun i => by fin_cases i <;> rfl)
        (funext fun i => by fin_cases i <;> rfl)
    have h3 : permTensor (Equiv.swap 0 1)
        (derivInChart σ Γ x (extChartAt 𝓘(ℂ, Coord m) x x)) v =
          S (v 0) ![v 1, v 2] + (s ![v 2, Γ x (v 0) (v 1)] - s ![v 1, Γ x (v 0) (v 2)]) := by
      rw [permTensor_apply, derivInChart, christoffelInChart_self, twoFormInChart_center,
        add_apply, derivTensor_apply]
      rfl
    have h4 : s ![v 2, Γ x (v 0) (v 1)] = -s ![Γ x (v 0) (v 1), v 2] :=
      (congrArg s (funext fun i => by fin_cases i <;> rfl)).trans
        (s.map_swap ![Γ x (v 0) (v 1), v 2] (show (0 : Fin 2) ≠ 1 by decide))
    have h5 : S (Complex.I • v 0) ![v 1, v 2] = Complex.I * S (v 0) ![v 1, v 2] := by
      rw [map_smul]
      rfl
    rw [h1, h1, h5, ← mul_assoc, Complex.I_mul_I]
    refine (congrArg (_ - ·) h2).trans (Eq.trans ?_ h3.symm)
    rw [h4]
    ring
  rw [h]
  refine ContinuousAlternatingMap.ext fun u => ?_
  exact tensorFieldInChart_of_family (F := fun a z => permTensor (Equiv.swap 0 1)
    (derivInChart σ Γ a z)) (fun _ _ _ hz v => derivInChart_eq_chartChange hσ hz _) hz

end Published2.Links.RozanskyWitten
