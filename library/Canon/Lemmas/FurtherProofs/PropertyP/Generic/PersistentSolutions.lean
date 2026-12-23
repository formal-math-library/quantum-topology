/-
Regular solutions of the equations with parameters persist.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Count
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BoundedZeros

/-!
# Regular solutions persist

If the linearised equation is onto at a solution, then the equations with nearby parameters have
solutions, too.

## Main results

* `FurtherProofs.PropertyP.SolutionSpace.eventually_exists_time_eq`
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Module

noncomputable section

namespace FurtherProofs.PropertyP.SolutionSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {A₀ : Fin 4 → M → ℍ[ℝ]} {κ Λ : Type*} [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [CompleteSpace Λ]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {τ : M → ℝ}

/-- **Regular solutions persist** for nearby parameters. -/
theorem eventually_exists_time_eq (hP : IsPerturbationPath P Q c) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (z : SolutionSpace he P A₀) (ht : IsTwist e q) (hE : finrank ℝ E = 4) (hτ : IsExhaustion e τ)
    (hτt : HasTranslations e τ) {S : ℝ≥0} (hS : IsSobolevPiece I e univ S)
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)}
    (hD : IsLinearization he (P z.time) z.form D) (hs : Function.Surjective D) :
    ∀ᶠ s in 𝓝 z.time, ∃ y : SolutionSpace he P A₀, y.time = s := by
  have hN := hτt.exists_structureFunction_le he (hτ.isCompact_le 1)
  have hC : IsEmbedded he q _ := fun J => hτ.eLpNorm_four_le hS J.1
  have hd : DenseRange (smoothJet (twistForm q) imaginaryForms he) := denseRange_smoothJet ht
    ht.isIsometricAction_twistForm.isTwistedProjection hτ
  set L := z.linearisation hP hN hA₀ ht hC hd
  have h1 : HasStrictFDerivAt (fun x => (x.1, z.equation hP hN hA₀ ht hC hd x))
      ((ContinuousLinearMap.fst ℝ Λ _).prod L) 0 :=
    hasStrictFDerivAt_fst.prodMk ((contDiff_pathMap hP ht _ hC hd _ _).contDiffAt.hasStrictFDerivAt'
      (hasFDerivAt_pathMap hP ht _ hC hd _ _) one_ne_zero)
  have h2 : D = sliceDeriv (P z.time) ht z.isSolution.isConnection
      (z.memLp_deformationPotential hN hA₀) hC hd 0 :=
    hD.eq hd (isLinearization_sliceDeriv _ _ _ _ _)
  have h3 : ((ContinuousLinearMap.fst ℝ Λ _).prod L).range = ⊤ :=
    LinearMap.range_eq_top.2 fun y => by
      obtain ⟨J, hJ⟩ := hs (y.2 - L (y.1, 0))
      refine ⟨(y.1, J), Prod.ext rfl ?_⟩
      have h4 : L (0, J) = D J := by
        rw [h2]
        simp [L, linearisation, pathDeriv]
      have h5 : ((y.1, J) : Λ × _) = (y.1, 0) + (0, J) := by simp
      show L (y.1, J) = y.2
      rw [h5, map_add, h4, hJ, add_sub_cancel]
  have h4 := h1.map_nhds_eq_of_surj h3
  have h5 : z.equation hP hN hA₀ ht hC hd 0 = 0 := by
    refine (pathMap_inl hP ht _ hC hd _ _ 0).trans ?_
    simp
  rw [Prod.fst_zero, h5] at h4
  have h6 : Tendsto (fun s => (s - z.time, (0 : TwistedLp (twistForm q) imaginaryForms 2
      (frameVolume e)))) (𝓝 z.time) (𝓝 (0, 0)) :=
    (Continuous.tendsto' (by fun_prop) _ _ (by rw [sub_self]))
  rw [← h4] at h6
  filter_upwards [h6 (image_mem_map univ_mem)] with s hs
  obtain ⟨x, -, hx⟩ := hs
  obtain ⟨h7, h8⟩ := Prod.mk.inj hx
  obtain ⟨w, hw⟩ := z.exists_isSmoothJet_of_equation_eq_zero hP hN hA₀ ht hC hd h8 hE hτ hS
  obtain ⟨y, hy, -⟩ := z.exists_of_equation_eq_zero hP hN hA₀ ht hC hd hw
    (z.exists_norm_le_of_equation_eq_zero hP hN hA₀ ht hC hd hw h8 hτt hτ.contMDiff.continuous
      hτ.isCompact_le) h8
  exact ⟨y, hy.trans (by rw [h7, add_sub_cancel])⟩

end FurtherProofs.PropertyP.SolutionSpace
