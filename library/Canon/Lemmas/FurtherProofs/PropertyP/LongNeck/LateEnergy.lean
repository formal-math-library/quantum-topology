/-
The energy of solutions on a half of a twisted space with small late terms.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.TermChange
import Canon.Lemmas.FurtherProofs.PropertyP.EndTerm.FurtherEnergy
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NeckRegions

/-!
# Small late terms

To the first perturbation of a half one adds small terms in strips of tori after a given time.  The
charge of the solutions is bounded below, and it bounds their energy before this time, whatever this
time is.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.lateChanges L hf Ψ T P`: the perturbations which differ
  from `P` by small terms.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.eventually_addTerms_mem_lateChanges`: further small terms.
* `FurtherProofs.PropertyP.TwistedHalf.IsStartTerm.exists_mem_solutionsAt`: the energy.
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [BoundarylessManifold J N]
  [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  (L : TwistedHalf f A c) [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  (hf : IsLocalFrameOn J E' ∞ f univ) {κ : Type*} (Ψ : κ → TorusColumn J N (Fin 2 → ℤˣ)) (T : ℝ)
  (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)

/-- The perturbations of the half `L` which differ from `P` by terms in the strips over the columns
`Ψ` after the time `T`, such that the difference has norm less than one. -/
def lateChanges : Set (Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist) :=
  {P' | L.IsLateChange hf Ψ T P P' ∧ ∃ b < 1, ((-1 : ℝ) • P + P').IsBoundedBy b}

variable {L hf Ψ T P} {P' : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}

theorem self_mem_lateChanges : P ∈ L.lateChanges hf Ψ T P :=
  ⟨.refl, 0, one_pos, fun B _ => by
    have h1 : ((-1 : ℝ) • P + P).toFun B = 0 := by
      rw [Perturbation.add_toFun, Perturbation.smul_toFun]
      simp
    have h2 : selfDualForm (0 : Fin 3 → L.toPiece → ℍ[ℝ]) = 0 := by
      ext y i : 2
      exact Fin.cases rfl (fun i => rfl) i
    simp [h1, h2]⟩

/-- **Small multiples of further terms** may be added. -/
theorem eventually_addTerms_mem_lateChanges (h : P' ∈ L.lateChanges hf Ψ T P) {ν : Type*}
    [Fintype ν] {R : ν → FiniteTerm (𝓡 4) L.toPiece.frame pairTwist}
    (hR : ∀ m, R m ∈ L.lateTerms hf Ψ T) :
    ∀ᶠ w in 𝓝 (0 : ν → ℝ), P'.addTerms (fun m => (R m).1) w ∈ L.lateChanges hf Ψ T P := by
  obtain ⟨h1, b, hb, h2⟩ := h
  choose β hβ using fun m => Perturbation.exists_isBoundedBy (R m).2
  have h3 : ∀ᶠ w : ν → ℝ in 𝓝 0, b + ∑ m, ‖w m‖₊ * β m < 1 := by
    refine ContinuousAt.eventually_lt (g := fun _ => 1) (Continuous.continuousAt ?_)
      continuousAt_const (by simpa)
    fun_prop
  filter_upwards [h3] with w hw
  refine ⟨h1.addTerms hR w, _, hw, (h2.addTerms hβ w).congr fun _ => ?_⟩
  simp only [Perturbation.add_toFun, Perturbation.addTerms_toFun, add_assoc]

variable [MeasurableSpace E'] [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] {S : SliceTerm hf pairTwist} {V : Set N}

/-- **The energy of solutions with small late terms**: the charge is bounded below, and it bounds
the energy before the time at which the terms begin, whatever this time is. -/
theorem IsStartTerm.exists_mem_solutionsAt (hP : L.IsStartTerm S V P) (ht : IsTwist f pairTwist)
    {ι : Type*} {x : ι → Fin 3 → N → ℍ[ℝ]} (hx : S.IsQuietSystem x) {β : ℝ}
    (hβ : ∀ B, IsConnection J pairTwist B → |S.function B| ≤ β) (a : ℝ) :
    ∃ E₀ : ℝ, ∀ ⦃T T' P' B⦄, 1 ≤ T → T < T' → P' ∈ L.lateChanges hf Ψ T' P →
      IsSolution L.toPiece.isLocalFrameOn P' B → -E₀ ≤ charge L.toPiece.isLocalFrameOn B ∧
        (charge L.toPiece.isLocalFrameOn B ≤ a →
          B ∈ solutionsAt L.toPiece.isLocalFrameOn P L.neckTime (Icc 1 T) E₀) := by
  have hs := L.continuous_neckTime.measurable
  obtain ⟨ε, hε, D, hD⟩ := hx.exists_isBoundedOnNecks ht
  obtain ⟨E₀, hE₀⟩ := L.isProductEnd.exists_forall_setIntegral_energyDensity_le
    (he := L.toPiece.isLocalFrameOn) L.toPiece.isTwist ht hs hP.isEndTerm hP.support_subset
    (contDiff_startCut.of_le (by simp)) monotone_startCut
    (fun t => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩)
    (fun t ht => startCut_eq_one ht) hβ hε hD a 1
  refine ⟨E₀, fun T T' P' B hT hT' ⟨h1, b, hb, h2⟩ hB => ?_⟩
  have h3 : ∀ i y, L.neckTime y ≤ T → P'.toFun B i y = P.toFun B i y := fun i y hy =>
    h1.toFun_eq_of_lt B i (lt_of_le_of_lt hy hT')
  obtain ⟨h4, h5⟩ := hE₀ B (((-1 : ℝ) • P + P').toFun B) T hB.isConnection hB.integrable
    (fun i y => by
      have h4 := hB.selfDualCurvature_add i y
      simpa [Perturbation.add_toFun, Perturbation.smul_toFun, add_assoc] using h4)
    (fun i y hy => by simp [Perturbation.add_toFun, Perturbation.smul_toFun, h3 i y hy]) hT
    ((h2 hB.isConnection).trans (by exact_mod_cast hb.le))
  refine ⟨h4, fun ha => ⟨hB.isConnection, hB.integrable.integrableOn, ?_, fun y hy i => ?_⟩⟩
  · exact (setIntegral_mono_set hB.integrable.integrableOn
      (.of_forall fun y => energyDensity_nonneg _ B y) (.of_forall fun y hy => hy.2)).trans (h5 ha)
  · rw [← h3 i y hy.2]
    exact hB.selfDualCurvature_add i y

end FurtherProofs.PropertyP.TwistedHalf
