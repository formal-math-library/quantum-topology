/-
Families of equations on a half of a long neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.RegularFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Invariance.BoundedZeros
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularHalf

/-!
# Fredholm families on a half of a long neck

On a half of a long neck, let the index of the linearised equation at a solution be given by its
charge and by its limit on the neck.  Then the equations near a solution are a Fredholm family.

## Main result

* `FurtherProofs.PropertyP.IsQuietHalf.isFredholmFamily`
-/

open scoped Manifold ContDiff Quaternion Topology NNReal ENNReal
open Set Manifold MeasureTheory Filter Module
open ContinuousLinearMap (IsFredholm)

noncomputable section

namespace FurtherProofs.PropertyP

private abbrev E₄ := EuclideanSpace ℝ (Fin 4)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E₄ H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [BoundarylessManifold J N] [CompactSpace N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] [Fintype G] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {e : Fin 4 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E₄ ∞ e univ}
  {s τ τ₁ σ : M → ℝ} {S : SliceTerm hf q} {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {ν : Type*} [Fintype ν] {Q : ν → Perturbation (I := I) e q}
  {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Λ → Perturbation (I := I) e q}
  {c : ν → Λ → ℝ} {A₀ : Fin 4 → M → ℍ[ℝ]} {C : ℝ≥0} {m : κ → ℝ} {a : ℝ}

/-- **Equations on a half** whose index is given by the charge and by the limit on the neck are a
Fredholm family. -/
theorem IsQuietHalf.isFredholmFamily (hP : IsPerturbationPath P Q c)
    (hH : ∀ t, IsQuietHalf he (P t) τ₁ s τ S x R j)
    (hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N) (hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K)
    (ht : IsTwist e q) (hC : IsEmbedded he q C)
    (hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)) (hσ : HasTranslations e σ)
    (hσc : Continuous σ) (hσK : ∀ r, IsCompact {x | σ x ≤ r})
    (hm : ∀ k k', IsGaugeEquivalent f q (x k) (x k') → m k = m k')
    (hindex : ∀ ⦃t A D k⦄, IsSolution he (P t) A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      IsAsymptotic q hf R j A (x k) → IsLinearization he (P t) A D →
        IsFredholm D ∧ (D.toLinearMap.index : ℝ) = a + 2 * charge he A + m k)
    {t₀ : Λ} (hA : IsSolution he (P t₀) A₀) {k : κ} (hk : IsAsymptotic q hf R j A₀ (x k)) {n : ℤ}
    (hn : (n : ℝ) = a + 2 * charge he A₀ + m k) : IsFredholmFamily hP hN hA₀ ht hC hd n := by
  have hs := (hH t₀).isNeckTimeFunction.contMDiff.continuous.measurable
  have ht' := (hH t₀).isTwist_slice
  have hx := fun k => ((hH t₀).isQuietSystem.isCritical k).1
  have hlin : ∀ z : SolutionSpace he P A₀, IsLinearization he (P z.time) z.form
      (z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _) := fun z => by
    have h1 : z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _ = sliceDeriv (P z.time) ht
        z.isSolution.isConnection (z.memLp_deformationPotential hN hA₀) hC hd 0 := by
      ext x
      simp [SolutionSpace.linearisation, pathDeriv]
    rw [h1]
    exact isLinearization_sliceDeriv ht z.isSolution.isConnection _ hC hd
  have key : ∀ z : SolutionSpace he P A₀,
      IsFredholm (z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _) ∧
        (z.linearisation hP hN hA₀ ht hC hd ∘L .inr ℝ Λ _).toLinearMap.index = n := fun z => by
    have hz := z.isSolution
    obtain ⟨k', hk'⟩ := (hH z.time).isQuietSystem.exists_isNearSlice (hH t₀).isProductEnd ht ht' hs
      (hH z.time).isEndTerm hz.isConnection hz.integrable (c := 0) fun y _ i =>
        hz.selfDualCurvature_add i y
    obtain ⟨h1, h2⟩ := hindex hz (z.exists_norm_form_le hA₀) hk' (hlin z)
    have h3 := z.isNear.charge_eq (he := he) (hH t₀).isExhaustion hz.isConnection hA.isConnection
      hz.integrable hA.integrable
    have h4 := hm k' k ((hH t₀).isProductEnd.isGaugeEquivalent_of_isNear hf he ht ht' hs
      hz.isConnection hA.isConnection z.isNear (hx k') (hx k) hk' hk)
    rw [h3, h4, ← hn] at h2
    exact ⟨h1, Int.cast_injective h2⟩
  obtain ⟨C', hC'⟩ := (hH t₀).exists_isSobolevPiece
  exact
  { exists_hasGap := fun z => (hH z.time).exists_hasGap z.isSolution
    exists_isSmoothJet := fun z => ⟨1, one_pos, fun s J _ _ h => by
      obtain ⟨w, hw⟩ := z.exists_isSmoothJet_of_equation_eq_zero hP hN hA₀ ht hC hd h (by simp)
        (hH t₀).isExhaustion hC'
      exact ⟨w, hw, z.exists_norm_le_of_equation_eq_zero hP hN hA₀ ht hC hd hw h hσ hσc hσK⟩⟩
    isFredholm := fun z => (key z).1
    index_eq := fun z => (key z).2 }

end FurtherProofs.PropertyP
