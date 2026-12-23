/-
The form of a graph of a kernel as a form of top degree on configurations.
-/
import Canon.Gauge.LoopContribution
import Canon.Lemmas.Jacobi.PointClusters.WedgeForm
import Canon.Lemmas.Manifold3.KKT.Stokes.FamilyBound
import Canon.Lemmas.Manifold3.KKT.Anomaly.EdgeForm
import Canon.Lemmas.Gauge.AxelrodSinger.Stokes.Configurations

/-!
# The form of a graph as a form of top degree

The wedge product of one two-form for each edge is alternating in the vectors, so linear maps of
the factors multiply it, and hence the form of a graph of a kernel, by their determinants.

## Main results

* `Gauge.AxelrodSinger.isLinearTopForm_edgeWedge`;
* `Gauge.AxelrodSinger.isLinearTopForm_graphForm`.

This file contains lemmas and auxiliary definitions only.
-/

open Module
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

open Jacobi.Diagram (IsLinearTopForm slotVector)

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {m : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The wedge product of one two-form for each edge is a form of top degree. -/
theorem isLinearTopForm_edgeWedge (D : Jacobi.Diagram (Fin m) Empty)
    (η : Fin m × Fin 3 → (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) :
    IsLinearTopForm fun x u => D.edgeWedge η x fun a t => slotVector t u a := by
  intro x u T
  set β : Fin m × Fin 3 → (Fin m → E₃) →ₗ[ℝ] (Fin m → E₃) →ₗ[ℝ] ℝ := fun h =>
    (Manifold3.KKT.twoFormBilin
      ((show (E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ from η h (x h.1, x (D.slotPair h).1))
        |>.compContinuousLinearMap ((ContinuousLinearMap.proj h.1).prod
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => E₃)
            (D.slotPair h).1)))).toLinearMap₁₂
  set A := ((2 : ℝ) ^ D.tailSlots.card)⁻¹ •
    Manifold3.KKT.edgeForm (Jacobi.PointClusters.slotPair_involutive D)
      (Jacobi.PointClusters.mem_tailSlots_iff D) β
  have hA : ∀ w : Fin m × Fin 3 → E₃, (D.edgeWedge η x fun a t => slotVector t w a) =
      A fun a => Pi.single a.1 (w a) := by
    intro w
    rw [AlternatingMap.smul_apply, Manifold3.KKT.edgeForm_apply, smul_eq_mul,
      Jacobi.Diagram.edgeWedge]
    refine congrArg _ (Finset.sum_congr rfl fun σ _ => congrArg _
      (Finset.prod_congr rfl fun h _ => ?_))
    have e : ∀ a t, slotVector t w a = (Pi.single a.1 (w a) : Fin m → E₃) t := fun a t => by
      simp only [slotVector, Pi.single_apply, eq_comm]
    refine Eq.trans ?_ (Manifold3.KKT.twoFormBilin_apply _ _ _).symm
    refine congrArg (η h (x h.1, x (D.slotPair h).1)) (funext fun i => ?_)
    fin_cases i <;> exact Prod.ext (e _ _) (e _ _)
  have h := Manifold3.KKT.isLinearTopForm_alternating (fun _ : Fin m → Unit => A)
    (fun _ => ()) u T
  simp only at h ⊢
  rw [hA, hA]
  exact h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {P : PrincipalBundle G M}

/-- The form of a graph of a kernel is a form of top degree. -/
theorem isLinearTopForm_graphForm (D : Jacobi.Diagram (Fin m) Empty) (B : LinearMap.BilinForm ℝ E)
    (b : Basis (Fin (finrank ℝ E)) ℝ E)
    (L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
      (E →L[ℝ] E →L[ℝ] ℝ))
    (q : M → P.E) :
    IsLinearTopForm fun x u => graphForm I D B b L q x fun a t => slotVector t u a := by
  intro x u T
  simp only [graphForm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := isLinearTopForm_edgeWedge D
    (fun h => kernelComponent L q (b (c h)) (b (c (D.slotPair h)))) x u T
  simp only at h
  rw [h, mul_left_comm]

end Gauge.AxelrodSinger

end
