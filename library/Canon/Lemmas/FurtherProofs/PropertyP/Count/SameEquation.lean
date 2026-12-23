/-
Perturbations with the same values have the same solutions with insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.GeneralPosition
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.Terms

/-!
# Perturbations with the same values

General position and the number of solutions with insertions only depend on the values of the
perturbation.

## Main results

* `FurtherProofs.PropertyP.isLinearization_congr`: the linearised equation.
* `FurtherProofs.PropertyP.insertionCount_congr_perturbation`: the number of solutions.
* `FurtherProofs.PropertyP.IsInGeneralPosition.congr`: general position.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]
  {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M] [Fintype G]
  {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ} {P P' : Perturbation (I := I) e q}
  (h : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsConnection I q A → P'.toFun A = P.toFun A)
  {A A₀ : Fin 4 → M → ℍ[ℝ]} (ht : IsTwist e q) {K₀ : ℝ≥0} (hK₀ : IsEmbedded he q K₀)
  (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he))

include h

omit [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] in
theorem isSolution_congr : IsSolution he P' A ↔ IsSolution he P A :=
  ⟨fun hA => hA.congr (h hA.isConnection).symm, fun hA => hA.congr (h hA.isConnection)⟩

include ht hK₀ hd

/-- **The linearised equation** only depends on the values of the perturbation. -/
theorem isLinearization_congr (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e))
    {D : TwistedJets (twistForm q) imaginaryForms he →L[ℝ]
      TwistedLp (twistForm q) imaginaryForms 2 (frameVolume e)} :
    IsLinearization he P' A D ↔ IsLinearization he P A D := by
  have h1 : sliceDeriv P' ht hA hm hK₀ hd 0 = sliceDeriv P ht hA hm hK₀ hd 0 := by
    ext1 J
    simp [sliceDeriv, perturbationDeriv_congr ht hA hK₀ hd h]
  have h2 := isLinearization_sliceDeriv (P := P') ht hA hm hK₀ hd
  have h3 := isLinearization_sliceDeriv (P := P) ht hA hm hK₀ hd
  exact ⟨fun hD => hD.eq hd h2 ▸ h1 ▸ h3, fun hD => hD.eq hd h3 ▸ h1 ▸ h2⟩

variable {ι κ Φ : Type*} [Fintype ι] [Fintype κ] [NormedAddCommGroup Φ] [NormedSpace ℂ Φ]
  {C : Insertions e G ι κ Φ} {x : ι → M}

omit [Fintype ι] in
private theorem isInsertionLinearization_congr (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    IsInsertionLinearization (he := he) P' C A x = IsInsertionLinearization P C A x :=
  funext₂ fun _ _ => propext
    ⟨fun hl => ⟨(isLinearization_congr h ht hK₀ hd hA hm).1 hl.1, hl.2⟩,
      fun hl => ⟨(isLinearization_congr h ht hK₀ hd hA hm).2 hl.1, hl.2⟩⟩

/-- **Regular solutions** of the equation and the conditions. -/
theorem isRegularInsertion_congr (hA : IsConnection I q A)
    (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    IsRegularInsertion he P' C A x ↔ IsRegularInsertion he P C A x := by
  rw [IsRegularInsertion, isInsertionLinearization_congr h ht hK₀ hd hA hm, IsRegularInsertion]

/-- **The sign of a solution** of the equation and the conditions. -/
theorem insertionSign_congr_perturbation {s : M → ℍ[ℝ]} (hs : IsComplexField he G s)
    (hA : IsConnection I q A) (hm : MemLp (deformationPotential he A) ∞ (frameVolume e)) :
    insertionSign P' C A x ht hs = insertionSign P C A x ht hs := by
  unfold insertionSign IsRegularInsertion
  rw [isInsertionLinearization_congr h ht hK₀ hd hA hm]

/-- **The number of solutions with insertions** only depends on the values of the perturbation. -/
theorem insertionCount_congr_perturbation {s : M → ℍ[ℝ]} (hs : IsComplexField he G s) {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ C, ∀ i x, ‖A₀ i x‖ ≤ C) :
    insertionCount P' C A₀ ht hs = insertionCount P C A₀ ht hs := by
  have h1 : insertionsNear he P' C A₀ = insertionsNear he P C A₀ := by
    ext z
    exact and_congr_left fun _ => and_congr_left fun _ => isSolution_congr h
  let r (S : Set ((Fin 4 → M → ℍ[ℝ]) × (ι → M))) : Setoid S :=
    { r := fun z w => IsGaugeEquivalent e q z.1.1 w.1.1 ∧ z.1.2 = w.1.2
      iseqv := ⟨fun _ => ⟨.refl _, rfl⟩, fun h => ⟨h.1.symm, h.2.symm⟩,
        fun h h' => ⟨h.1.trans h'.1, h.2.trans h'.2⟩⟩ }
  have key : ∀ {S S' : Set ((Fin 4 → M → ℍ[ℝ]) × (ι → M))}, S = S' →
      ∀ σ σ' : (Fin 4 → M → ℍ[ℝ]) × (ι → M) → ℤ, (∀ z ∈ S, σ z = σ' z) →
        ∑ᶠ c : Quotient (r S), σ c.out.1 = ∑ᶠ c : Quotient (r S'), σ' c.out.1 := by
    rintro S _ rfl σ σ' hσ
    exact finsum_congr fun c => hσ _ c.out.2
  refine key h1 (fun z => insertionSign P' C z.1 z.2 ht hs)
    (fun z => insertionSign P C z.1 z.2 ht hs) fun z hz => ?_
  obtain ⟨b, hb⟩ := hz.1.2.exists_norm_le_of_bounded hA₀
  exact insertionSign_congr_perturbation h ht hK₀ hd hs hz.1.1.isConnection
    (memLp_top_deformationPotential (fun i => (hz.1.1.isConnection i).1.continuous) hN hb)

/-- **General position** only depends on the values of the perturbation. -/
theorem IsInGeneralPosition.congr {C : Insertions e G ι κ ℂ} {N : ℝ}
    (hN : ∀ x i j k, |structureFunction he i j k x| ≤ N) (hG : IsInGeneralPosition he P C) :
    IsInGeneralPosition he P' C := by
  have hm : ∀ {A : Fin 4 → M → ℍ[ℝ]}, IsSolution he P' A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      MemLp (deformationPotential he A) ∞ (frameVolume e) := fun hA ⟨b, hb⟩ =>
    memLp_top_deformationPotential (fun i => (hA.isConnection i).1.continuous) hN hb
  exact ⟨fun hA hb hD => hG.two_mul_card_le ((isSolution_congr h).1 hA) hb
      ((isLinearization_congr h ht hK₀ hd hA.isConnection (hm hA hb)).1 hD),
    fun hA hb hD hx h0 hi => (isRegularInsertion_congr h ht hK₀ hd hA.isConnection (hm hA hb)).2
      (hG.isRegularInsertion ((isSolution_congr h).1 hA) hb
        ((isLinearization_congr h ht hK₀ hd hA.isConnection (hm hA hb)).1 hD) hx h0 hi)⟩

end FurtherProofs.PropertyP
