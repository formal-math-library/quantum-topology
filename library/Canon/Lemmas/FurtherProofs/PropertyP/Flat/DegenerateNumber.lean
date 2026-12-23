/-
The number of solutions on spaces with circles which have infinitely many flat connections.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Count.Finite
import Canon.Lemmas.FurtherProofs.PropertyP.Count.FreeTerms
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleNumber
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.SmallMultiple

/-!
# Spaces with infinitely many flat connections

On a space with circles the number of solutions without insertions is zero if there are infinitely
many classes of flat connections with trivial ends.  Then the connection zero is not regular, and
the equation with a small perturbation on an end has no solutions without charge.

## Main results

* `FurtherProofs.PropertyP.IsCircleMotion.number_eq_zero_of_not_injective`: the number is zero if
  the connection zero is not regular.
* `FurtherProofs.PropertyP.IsCircleMotion.number_eq_zero`: infinitely many flat connections.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

variable {X : TwistedSpace} {p : Fin 4} {ℓ : ℝ} {γ γ' : Fin 2 → ℤˣ} {Ξ : ℝ → X → X}
  {h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → X → ℍ[ℝ])}
  {hm0 : MemLp (deformationPotential X.isLocalFrameOn 0) ∞ (frameVolume X.frame)}

attribute [local instance] isEmpty_fin_length_nil

/-- **The number is zero if the connection zero is not regular.** -/
theorem IsCircleMotion.number_eq_zero_of_not_injective
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ'))
    (hinj : ¬Function.Injective (deformationOperator X.isTwist h0 hm0)) : number X [] = 0 := by
  rw [injective_iff_map_eq_zero] at hinj
  push Not at hinj
  obtain ⟨J, hJ, hJ0⟩ := hinj
  have hg := (X.ends ⟨0, hX.1⟩).step_ne_zero X.isTwist (g := γ) (h := γ') (by rw [hγ, neg_neg])
  obtain ⟨ψ, hψ, R, hR, w, hRk, hRw, hψR⟩ := h.exists_orthogonal hX hp hγ hJ hJ0 ⟨0, hX.1⟩ le_rfl hg
  obtain ⟨δ, hδ, hpos⟩ := h.exists_forall_charge_pos hX hp hγ le_rfl hg hRk hR hRw hψ hψR
  replace hpos := hpos (δ / 2) ⟨half_pos hδ, half_lt_self hδ⟩
  set P := (δ / 2) • R
  obtain ⟨N, hN⟩ := X.exists_structureFunction_le
  obtain ⟨K₀, hK₀⟩ := X.exists_isEmbedded
  have hc0 : charge X.isLocalFrameOn (0 : Fin 4 → X → ℍ[ℝ]) = 0 := by
    simp [charge, chargeDensity, curvature_zero]
  have hz0 : IsFlatConnection X 0 := .of_isNear_zero h0 (.refl _) (curvature_zero _)
  have hind : ∀ {A D}, IsSolution X.isLocalFrameOn P A → (∃ K, ∀ i x, ‖A i x‖ ≤ K) →
      IsLinearization X.isLocalFrameOn P A D → 0 < D.toLinearMap.index := fun {A D} hA hAb hD => by
    have h1 := (hp.index_eq hX.1 (hRk.hasCompactDomain.smul _) hA.isConnection hAb hA.integrable
      ⟨4, fun x hx i => by
        have h1 := hA.selfDualCurvature_add i x
        rwa [P.eq_zero i fun hx' => ?_, add_zero] at h1
        obtain ⟨y, hy, rfl⟩ := hRk.support_subset hx'
        rw [X.isEndSystem.toIsTorusTime.apply_coord _ (by linarith [hy.1])] at hx
        linarith [hy.2]⟩ hD).2
    have h2 := hpos A hA
    exact_mod_cast h1.symm ▸ (by positivity : 0 < 2 * charge X.isLocalFrameOn A)
  let C : Insertions X.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place X.toPiece)).length) (Fin 0) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have hC : IsCountData X [] P C 0 :=
  { hasCompactDomain := hRk.hasCompactDomain.smul _
    exists_isSlicedBy := ⟨_, _, (hRk.isSlicedBy (S := default) X.isEndSystem.toIsTorusTime
      (le_refl (0 : ℝ)) (a := 2 - 1) (by norm_num) subset_rfl).smul _⟩
    isAdmissible := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      isEmptyElim⟩
    isAt := ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim,
      fun {i} => isEmptyElim i, fun {i} => isEmptyElim i⟩
    exists_isFreePart := ⟨_, hX.isFreePart.diff_beam (T := 0) le_rfl (subset_univ _)
      (a := 2 - 1) (by norm_num) ⟨0, hX.1⟩ (subset_union_of_subset_right
        (hRk.support_subset_beam _ (by norm_num)) _), isEmptyElim⟩
    isInGeneralPosition :=
      { two_mul_card_le := fun {A x J D} hA hAb hD _ => by
          rw [Finset.eq_empty_of_isEmpty J, Finset.card_empty, Nat.cast_zero, mul_zero]
          exact (hind hA hAb hD).le
        isRegularInsertion := fun {A x D} hA hAb hD _ _ hD0 => by
          have h1 := hind hA hAb hD
          rw [hD0, Fintype.card_eq_zero, Nat.cast_zero, mul_zero] at h1
          exact absurd h1 (lt_irrefl _) }
    isTrivialFarOut := isTrivialFarOut_zero X
    exists_index_eq := ⟨_, isLinearization_deformationOperator X.isTwist h0 hm0, by
      have h1 := hp.index_eq_charge hX hz0.isSolution hz0.exists_norm_le
        (isLinearization_deformationOperator X.isTwist h0 hm0)
      rw [hc0, mul_zero] at h1
      rw [List.length_nil, Nat.cast_zero, mul_zero]
      exact_mod_cast h1⟩ }
  rw [← hC.insertionCount_eq hX List.Pairwise.nil, insertionCount_eq_sum X.isTwist hK₀
      X.denseRange_smoothJet hC.isAdmissible X.isComplexField hC.hasCompactDomain X.isExhaustion hN
      ⟨0, fun i x => by simp⟩ (R := (∅ : Finset Empty)) (f := isEmptyElim) (by simp) fun z hz => ?_,
    Finset.sum_empty]
  have h1 := hpos _ hz.1.1
  rw [hz.1.2.charge_eq X.isExhaustion hz.1.1.isConnection h0 hz.1.1.integrable
    hz0.isSolution.integrable, hc0] at h1
  exact absurd h1 (lt_irrefl _)

/-- **The number is zero if there are infinitely many classes of flat connections.** -/
theorem IsCircleMotion.number_eq_zero
    (h : IsCircleMotion (𝓡 4) X.frame univ p ℓ γ Ξ) (hX : X.IsConnected)
    (hp : IsParallelField X.isLocalFrameOn p)
    (hγ : pairTwist γ' * pairTwist γ = -(pairTwist γ * pairTwist γ')) {κ : Type*} [Infinite κ]
    {B : κ → Fin 4 → X → ℍ[ℝ]} (hB : ∀ k, IsFlatConnection X (B k))
    (hB' : ∀ k l, IsGaugeEquivalent X.frame pairTwist (B k) (B l) → k = l) : number X [] = 0 := by
  refine h.number_eq_zero_of_not_injective (h0 := isConnection_zero _)
    (hm0 := memLp_deformationPotential_zero X) hX hp hγ fun hinj => ?_
  let C : Insertions X.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place X.toPiece)).length) (Fin 0) ℂ :=
    ⟨isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim, isEmptyElim⟩
  have := (h.isCountData_nil hX hp hγ hinj C).finite_quotient hX (c := 0) fun A D hA hAb hD => by
    rw [hp.index_eq_charge hX hA hAb hD, zero_add]
  choose A hA hA0 hAB using fun k => (hB k).exists_isNear hX
  refine Infinite.not_finite (α := κ) (.of_injective (fun k => (⟦⟨(A k, isEmptyElim),
    ⟨(hA k).isSolution, hA0 k⟩, isEmptyElim, Subsingleton.elim _ _⟩⟧ : Quotient (insertionSetoid
      X.isLocalFrameOn 0 C 0))) fun k l hkl => hB' k l ?_)
  have h1 : IsGaugeEquivalent X.frame pairTwist (A k) (A l) := (Quotient.exact hkl).1
  exact (hAB k).trans (h1.trans (hAB l).symm)

end FurtherProofs.PropertyP
