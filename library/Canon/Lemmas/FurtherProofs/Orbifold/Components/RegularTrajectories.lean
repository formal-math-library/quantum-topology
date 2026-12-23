/-
Regular trajectories over the components of a three-orbifold.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.Components.SliceParts
import Canon.Lemmas.FurtherProofs.Orbifold.Components.Trajectory
import Canon.Lemmas.FurtherProofs.Orbifold.Trajectory.Constant

/-!
# Regular trajectories over the components

A trajectory over a component of a closed three-orbifold and a critical connection over the other
components are a trajectory over the orbifold, and both have the same index.  So the trajectories of
small index over the components are regular if those over the orbifold are so.

## Main result

* `FurtherProofs.Orbifold.SliceDatum.isRegularTo_component`: **regular solutions** on the
  cylinders over the components.
-/

open scoped Manifold Quaternion NNReal
open Function Module
open FurtherProofs.InstantonKnot (headForm pathForm)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold.SliceDatum

section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  [J.Boundaryless] {N : SliceDatum J}

/-- The linearised equation over the components. -/
private theorem operator_component [Fintype (ConnectedComponents N.Slice)] (hl : N.term.IsLocal)
    {A : ℝ × N.Slice → FormSpace} {A' : ∀ k, ℝ × (N.component k).Slice → FormSpace}
    (h : ∀ k, A ∘ Prod.map id (N.inclusion k) = A' k) (hA : N.bundle.cylinder.theory.IsField A)
    (hA' : ∀ k, (N.component k).bundle.cylinder.theory.IsField (A' k))
    (hf : ∀ k, ((N.component k).operator (A' k)).IsFredholm) :
    (Surjective (N.operator A) ↔ ∀ k, Surjective ((N.component k).operator (A' k))) ∧
      (N.operator A).toLinearMap.index =
        ∑ k, ((N.component k).operator (A' k)).toLinearMap.index := by
  obtain rfl := funext h
  choose C₀ hC₀ using fun k => (N.component k).frame.exists_isSobolevPiece_cylinder
  obtain ⟨C₁, hC₁⟩ := N.frame.exists_isSobolevPiece_cylinder
  have h1 (k) := (N.component k).bundle.cylinder.imaginaryForms.isEmbedded (hC₀ k)
  have h2 := N.bundle.cylinder.imaginaryForms.isEmbedded hC₁
  simp only [fun k => operator_eq (hA' k) (h1 k), operator_eq hA h2] at hf ⊢
  have h3 := (areLocalParts_inclusion hl).areRestrictions
  exact ⟨h3.surjective_sliceDeriv_iff h2 h1 hA.1 hA.2 (fun k => (hA' k).1) (fun k => (hA' k).2),
    h3.index_sliceDeriv h2 h1 hA.1 hA.2 (fun k => (hA' k).1) (fun k => (hA' k).2) hf⟩

/-- Trajectories over the components are regular. -/
private theorem surjective_sliceDeriv_component (hE : finrank ℝ E = 3) (hl : N.term.IsLocal)
    (hr : N.term.IsRegular) [Nonempty N.CriticalClass] {n : ℤ}
    (h : ∀ {X Y b}, N.term.IsTrajectory X Y b → ∀ (hc : N.bundle.cylinder.IsConnection (pathForm b))
      (hb : ∃ K, ∀ p, ‖pathForm b p‖ ≤ K) {C : ℝ≥0}
      (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
        (N.term.line.sliceDeriv hc hb hC 0).toLinearMap.index ≤ n →
          Surjective (N.term.line.sliceDeriv hc hb hC 0))
    {k : ConnectedComponents N.Slice} {X Y : (N.component k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    {b : ℝ → (N.component k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hb : (N.component k).term.IsTrajectory X Y b)
    (hc : (N.component k).bundle.cylinder.IsConnection (pathForm b))
    (hb' : ∃ K, ∀ p, ‖pathForm b p‖ ≤ K) {C : ℝ≥0}
    (hC : (N.component k).bundle.cylinder.imaginaryForms.IsEmbedded C)
    (hn : ((N.component k).perturbation.sliceDeriv hc hb' hC 0).toLinearMap.index ≤ n) :
    Surjective ((N.component k).perturbation.sliceDeriv hc hb' hC 0) := by
  classical
  have := Fintype.ofFinite (ConnectedComponents N.Slice)
  obtain ⟨A, hA⟩ := (Classical.arbitrary N.CriticalClass).out
  have hrk := isRegular_component hl hr
  have hAk := (isCritical_iff_component hl).1 hA
  rw [← operator_eq ⟨hc, hb'⟩ hC] at hn ⊢
  -- the trajectory over the component `k`, and the critical connection over the other ones
  let x (Z : (N.component k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) :
      ∀ l, (N.component l).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    update (fun l => A ∘ N.inclusion l) k Z
  let a : ∀ l, ℝ → (N.component l).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ] :=
    update (fun l _ => A ∘ N.inclusion l) k b
  have ha (l) : (N.component l).term.IsTrajectory (x X l) (x Y l) (a l) := by
    rcases eq_or_ne l k with rfl | hlk
    · simpa [x, a] using hb
    · simpa [x, a, hlk] using (hAk l).isTrajectory
  have ht : N.term.IsTrajectory (glue (x X)) (glue (x Y)) fun t => glue fun l => a l t :=
    (areLocalParts_inclusion hl).isTrajectory_iff.2 fun l => by simpa using ha l
  have hF := isField_pathForm hE ht
  obtain ⟨h1, h2⟩ := operator_component hl (A := pathForm fun t => glue fun l => a l t)
    (A' := fun l => pathForm (a l)) (fun l => funext fun p => congrArg (headForm 3 ℍ[ℝ])
      (congrFun (glue_comp_inclusion (fun l => a l p.1) l) p.2)) hF
    (fun l => isField_pathForm hE (ha l)) fun l => (ha l).isFredholm_operator hE (hrk l)
  obtain ⟨C₀, hC₀⟩ := N.frame.exists_isSobolevPiece_cylinder
  have hC₁ := N.bundle.cylinder.imaginaryForms.isEmbedded hC₀
  have h3 := h ht hF.1 hF.2 hC₁
  have h4 : N.term.line.sliceDeriv hF.1 hF.2 hC₁ 0 = N.operator _ := (operator_eq hF hC₁).symm
  rw [h4, h1, h2, Fintype.sum_eq_single k fun l hlk => by
    simpa [a, hlk] using index_operator_constant (hrk l) (hAk l)] at h3
  simpa [a] using h3 (by simpa [a] using hn) k

end

variable {N : SliceDatum (𝓡 3)}

/-- **The solutions on the cylinders over the components are regular** if the trajectories over the
whole slice are so. -/
theorem isRegularTo_component (hl : N.term.IsLocal) (hr : N.term.IsRegular)
    [Nonempty N.CriticalClass] {n : ℤ}
    (h : ∀ {X Y b}, N.term.IsTrajectory X Y b → ∀ (hc : N.bundle.cylinder.IsConnection (pathForm b))
      (hb : ∃ K, ∀ p, ‖pathForm b p‖ ≤ K) {C : ℝ≥0}
      (hC : N.bundle.cylinder.imaginaryForms.IsEmbedded C),
        (N.term.line.sliceDeriv hc hb hC 0).toLinearMap.index ≤ n →
          Surjective (N.term.line.sliceDeriv hc hb hC 0)) (k : ConnectedComponents N.Slice)
    (x : ∀ i, (Sum.elim (fun _ : Fin 1 => N.component k)
      (fun _ : Fin 1 => N.component k) i).CriticalClass) :
    (N.component k).perturbation.problem.IsRegularTo
      {z | z.2 ∈ (N.component k).cylinder.withLimits x} n :=
  SliceDatum.isRegularTo finrank_euclideanSpace_fin (isRegular_component hl hr k)
    (surjective_sliceDeriv_component finrank_euclideanSpace_fin hl hr h) x

end FurtherProofs.Orbifold.SliceDatum
