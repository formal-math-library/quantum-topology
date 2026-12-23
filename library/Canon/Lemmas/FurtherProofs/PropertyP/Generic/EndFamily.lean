/-
Families of equations on framed four-manifolds with torus ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndCurvature
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.EndPair
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.ClassIndex
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.TorusEnds
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.EndFredholm

/-!
# Fredholm families on manifolds with torus ends

On a manifold with torus ends, on which the perturbations vanish far out, the equations near a
connection are a Fredholm family, and the index is that of the deformation operator of the
connection.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.isFredholm_linearisation`: the index at the solutions.
* `FurtherProofs.PropertyP.IsEndSystem.isFredholmFamily`: manifolds with torus ends.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G]
  {κ : Type*} [Fintype κ] {Q : κ → Perturbation (I := I) e q}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Λ → Perturbation (I := I) e q}
  {c : κ → Λ → ℝ} (hP : IsPerturbationPath P Q c) (hdom : ∀ t, (P t).HasCompactDomain)
  (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
  {C : ℝ≥0} (ht : IsTwist e q) (hC : IsEmbedded he q C)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hA : IsConnection I q A₀)
  (hm : MemLp (deformationPotential he A₀) ∞ (frameVolume e)) {τ : M → ℝ}

include hdom

/-- **The index at the solutions** is that at the connection `A₀`. -/
theorem SolutionSpace.isFredholm_linearisation (hτ : IsExhaustion e τ)
    (hτG : ∀ (g : G) (x : M), τ (g • x) = τ x) (z : SolutionSpace he P A₀)
    (h : (deformationOperator ht hA hm).IsFredholm) :
    (z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _).IsFredholm ∧
      (z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _).toLinearMap.index =
        (deformationOperator ht hA hm).toLinearMap.index := by
  obtain ⟨N, hN'⟩ := hN
  obtain ⟨K, hK⟩ := hA₀
  have h1 : z.linearisation hP ⟨N, hN'⟩ ⟨K, hK⟩ ht hC hd ∘L .inr ℝ Λ _ =
      sliceDeriv (P z.time) ht z.isSolution.isConnection
        (z.memLp_deformationPotential ⟨N, hN'⟩ ⟨K, hK⟩) hC hd 0 := by
    ext x
    simp [linearisation, pathDeriv]
  rw [h1]
  exact isFredholm_of_sub_mem_approximable h
    (z.isNear.sliceDeriv_sub_mem_approximable hτ hτG hN' hK ht _ hA _ hm hC hd (hdom _))

/-- **Equations on a manifold with torus ends** are a Fredholm family, whose index is that of the
deformation operator of the connection `A₀`. -/
theorem IsEndSystem.isFredholmFamily [PreconnectedSpace (MulAction.orbitRel.Quotient G M)]
    {ν : Type*} [Finite ν] [Nonempty ν] {Φ : ν → TorusEnd e G} (hτ : IsEndSystem τ Φ)
    (hE : finrank ℝ E = 4) (hq : HasNoInvariants q) {R : ℝ}
    (hR : ∀ t, (P t).support ⊆ {x | τ x ≤ R}) :
    IsFredholmFamily hP hN hA₀ ht hC hd (deformationOperator ht hA hm).toLinearMap.index := by
  have key : ∀ z : SolutionSpace he P A₀, (deformationOperator ht hA hm).IsFredholm := fun z => by
    have hz := z.isSolution.isConnection
    have hm' := z.memLp_deformationPotential hN hA₀
    obtain ⟨K', hK'⟩ := z.exists_norm_form_le hA₀
    obtain ⟨N, hN'⟩ := hN
    obtain ⟨K, hK⟩ := hA₀
    obtain ⟨g, g', hg⟩ := (Φ (Classical.arbitrary ν)).exists_anticommute ht hq
    have h1 := hτ.isFredholm_deformationOperator ht hg hN' hz hm' fun ε hε =>
      hτ.exists_norm_curvature_le ht hq hz z.isSolution.integrable ⟨R, fun x hx i => by
        have h := z.isSolution.selfDualCurvature_add i x
        rwa [(P z.time).eq_zero i fun hx' => hx.not_ge (hR _ hx'), add_zero] at h⟩ hε
    have h2 := sub_mem ((IsNear.refl z.form).sliceDeriv_sub_mem_approximable (hτ.isExhaustion he)
      hτ.smul hN' hK' ht hz hz hm' hm' hC hd (hdom z.time))
        (z.isNear.sliceDeriv_sub_mem_approximable (hτ.isExhaustion he) hτ.smul hN' hK ht hz hA hm'
          hm hC hd (hdom z.time))
    rw [sub_sub_sub_cancel_left] at h2
    exact (isFredholm_of_sub_mem_approximable h1.1 h2).1
  exact
  { exists_hasGap := fun z => z.exists_hasGap hτ ht hq hR
    exists_isSmoothJet := fun z => ⟨1, one_pos, fun s J _ _ h =>
      z.exists_isSmoothJet hτ hN hA₀ hC hd hE ht hP h⟩
    isFredholm := fun z => (z.isFredholm_linearisation hP hdom hN hA₀ ht hC hd hA hm
      (hτ.isExhaustion he) hτ.smul (key z)).1
    index_eq := fun z => (z.isFredholm_linearisation hP hdom hN hA₀ ht hC hd hA hm
      (hτ.isExhaustion he) hτ.smul (key z)).2 }

end FurtherProofs.PropertyP
