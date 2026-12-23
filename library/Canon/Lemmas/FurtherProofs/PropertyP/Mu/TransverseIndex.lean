/-
The index of a Fredholm family of equations at transverse and at regular insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.GenericInsertions

/-!
# The index at transverse insertions

Insertions cut the dimension of the space of solutions down, so they are transverse only if the
index of the equation and the number of parameters are large enough.  If they are just large enough
without parameters, transverse insertions are regular.

## Main results

* `FurtherProofs.PropertyP.IsFredholmFamily.card_mul_finrank_le`: a lower bound for the index.
* `FurtherProofs.PropertyP.IsFredholmFamily.isRegularInsertion_iff_isTransverse`: regular and
  transverse insertions.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open MeasureTheory Set Filter Manifold Function Module

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M] [Fintype G] {κ Λ T : Type*}
  [Fintype κ] [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [NormedAddCommGroup T] [NormedSpace ℝ T]
  {P : Λ → Perturbation (I := I) e q} {Q : κ → Perturbation (I := I) e q} {c : κ → Λ → ℝ}
  {hP : IsPerturbationPath P Q c}
  {hN : ∃ N, ∀ x i j k, |structureFunction he i j k x| ≤ N} {A₀ : Fin 4 → M → ℍ[ℝ]}
  {hA₀ : ∃ K, ∀ i x, ‖A₀ i x‖ ≤ K} {C₁ : ℝ≥0} [ht : Fact (IsTwist e q)] {hC₁ : IsEmbedded he q C₁}
  {hd : DenseRange (smoothJet (twistForm q) imaginaryForms he)} {y : SolutionSpace he P A₀}

variable {ι κ' Φ : Type*} [Fintype ι] [Fintype κ'] [NormedAddCommGroup Φ]
  {F : ι → κ' → Set M} {W : Λ → ι → κ' → M → ℝ}
  {C : Insertions e G ι κ' Φ} {φ : Λ → ι → M → Φ} {a : T →L[ℝ] Λ} {x : ι → M} {m : ℤ}

private theorem finrank_condition_eq (ι Φ : Type*) [Fintype ι] [NormedAddCommGroup Φ]
    [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ] : (finrank ℝ (ι → ℍ[ℝ] × Φ) : ℤ) =
      finrank ℝ (ι → ℍ[ℝ]) + Fintype.card ι * finrank ℝ Φ := by
  simp [finrank_pi_fintype, Quaternion.finrank_eq_four, mul_add]

namespace IsFredholmFamily

section Real

variable [NormedSpace ℝ Φ] [FiniteDimensional ℝ Φ]

/-- **Transverse insertions need a large index.** -/
theorem card_mul_finrank_le [FiniteDimensional ℝ Λ] [FiniteDimensional ℝ T]
    (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd m) (hc : ∀ m, ContDiff ℝ 2 (c m))
    (hC : C.IsFamily 2 F W φ) (hCP : ∀ i, ∀ᶠ t in 𝓝 y.time, Disjoint (C.region i) (P t).support)
    (hx : ∀ i, x i ∈ C.region i) (hy : y.IsTransverse hP hN hA₀ hC₁ hd C W φ a x) :
    (Fintype.card ι * finrank ℝ Φ : ℤ) ≤ m + finrank ℝ T := by
  obtain ⟨D, hD⟩ := h.exists_eq_familyDeriv hc (Surjective.of_comp hy.surjective_linearisation) hC
    hCP hx
  have h1 := (SolutionSpace.surjective_conditionOperator_iff_isTransverse hP hN hA₀ hC₁ hd
    hC.isOpen_region hCP hD).2 hy
  obtain ⟨h2, h3⟩ := isFredholm_conditionOperator (D := D) (a := a) (h.isFredholm y)
  rw [h.index_eq y, finrank_condition_eq] at h3
  have h4 := LinearMap.index_of_surjective (f := (conditionOperator
    (y.linearisation hP hN hA₀ ht.out hC₁ hd) D a).toLinearMap) h1
  omega

end Real

section Complex

variable [NormedSpace ℂ Φ] [FiniteDimensional ℝ Φ]

/-- **Regular insertions** are the transverse insertions for fixed parameters if the index is
minimal. -/
theorem isRegularInsertion_iff_isTransverse [FiniteDimensional ℝ Λ]
    (h : IsFredholmFamily hP hN hA₀ ht.out hC₁ hd m)
    (hm : m = Fintype.card ι * finrank ℝ Φ) (hc : ∀ m, ContDiff ℝ 2 (c m))
    (hC : C.IsFamily 2 F W φ) (hCP : ∀ i, ∀ᶠ t in 𝓝 y.time, Disjoint (C.region i) (P t).support)
    (hx : ∀ i, x i ∈ C.region i) :
    IsRegularInsertion he (P y.time) (C.vary (W y.time) (φ y.time)) y.form x ↔
      y.IsTransverse hP hN hA₀ hC₁ hd C W φ (0 : T →L[ℝ] Λ) x := by
  set L := y.linearisation hP hN hA₀ ht.out hC₁ hd
  set D₀ := L ∘L .inr ℝ Λ _
  have h0 : D₀ = sliceDeriv (P y.time) ht.out y.isSolution.isConnection
      (y.memLp_deformationPotential hN hA₀) hC₁ hd 0 := by
    ext x
    simp [D₀, L, SolutionSpace.linearisation, pathDeriv]
  have h1 : IsLinearization he (P y.time) y.form D₀ :=
    h0 ▸ isLinearization_sliceDeriv _ _ _ _ _
  constructor
  · rintro ⟨⟨D, l⟩, hl, hinv⟩
    obtain rfl : D = D₀ := hl.isLinearization.eq hd h1
    obtain ⟨h2, -, h3⟩ := isInvertible_border_iff.1 hinv
    refine ⟨fun z => ?_, fun v => ?_⟩
    · obtain ⟨J, hJ⟩ := h2 z
      exact ⟨(0, J), hJ⟩
    · obtain ⟨J, ξ, hJ, hv⟩ := h3 v
      obtain ⟨w, hw⟩ := y.exists_hasValueOn hP hN hA₀ hC₁ hd hC.isOpen_region hCP hJ
      refine ⟨0, J, w, ξ, hJ, hw, ?_⟩
      have h4 := hl.eq_derivForm hJ hw
      dsimp only at h4 hv
      rw [zero_apply, Insertions.familyDeriv_zero, ← hv, h4]
  · intro hy
    have h2 : Surjective D₀ := fun z => by
      obtain ⟨⟨t, J⟩, hJ⟩ := hy.surjective_linearisation z
      exact ⟨J, hJ⟩
    have h3 : Surjective L := fun z => by
      obtain ⟨J, hJ⟩ := h2 z
      exact ⟨(0, J), hJ⟩
    obtain ⟨D, hD⟩ := h.exists_eq_familyDeriv hc h3 hC hCP hx
    have h4 : Surjective (conditionOperator L D (0 : (Fin 0 → ℝ) →L[ℝ] Λ)) := by
      refine (SolutionSpace.surjective_conditionOperator_iff_isTransverse hP hN hA₀ hC₁ hd
        hC.isOpen_region hCP hD).2 ⟨fun z => ?_, fun v => ?_⟩
      · obtain ⟨J, hJ⟩ := h2 z
        exact ⟨(0, J), hJ⟩
      · obtain ⟨t, J, w, ξ, hJ, hw, hv⟩ := hy.exists_eq v
        exact ⟨0, J, w, ξ, hJ, hw, hv⟩
    obtain ⟨h5, h6⟩ := isFredholm_conditionOperator (L := L) (D := D)
      (a := (0 : (Fin 0 → ℝ) →L[ℝ] Λ)) (h.isFredholm y)
    rw [show (L ∘L .inr ℝ Λ _).toLinearMap.index = m from h.index_eq y, finrank_condition_eq, hm,
      finrank_fin_fun] at h6
    have h7 : Injective (conditionOperator L D (0 : (Fin 0 → ℝ) →L[ℝ] Λ)) := by
      have h8 := LinearMap.index_of_surjective (f := (conditionOperator L D
        (0 : (Fin 0 → ℝ) →L[ℝ] Λ)).toLinearMap) h4
      have h9 := h5.finite_ker
      refine LinearMap.ker_eq_bot.1 (Submodule.finrank_eq_zero.1 ?_)
      omega
    -- the conditions for fixed parameters
    have hl : ∀ {J w} ξ, D₀ J = 0 → (∀ i, HasValueOn J (C.region i) w) → D ((0, J), ξ) =
        (C.vary (W y.time) (φ y.time)).derivForm q y.form (components w) x +
          (C.vary (W y.time) (φ y.time)).derivPoints q y.form x ξ := fun {J w} ξ hJ hw =>
      (hD (0, J) w ξ hJ hw).trans (Insertions.familyDeriv_zero ..)
    have hl' : ∀ J ξ, D₀ J = 0 → (D ∘L .inl ℝ _ _ ∘L .inr ℝ Λ _) J +
        (C.vary (W y.time) (φ y.time)).derivPoints q y.form x ξ = D ((0, J), ξ) := fun J ξ hJ => by
      obtain ⟨w, hw⟩ := y.exists_hasValueOn hP hN hA₀ hC₁ hd hC.isOpen_region hCP hJ
      refine (congrArg (· + _) (hl 0 hJ hw)).trans ?_
      rw [map_zero, add_zero, hl ξ hJ hw]
    refine ⟨(D₀, D ∘L .inl ℝ _ _ ∘L .inr ℝ Λ _), ⟨h1, fun {J w} hJ hw => ?_⟩,
      isInvertible_border_iff.2 ⟨h2, fun J ξ hJ hJξ => ?_, fun v => ?_⟩⟩
    · exact (hl 0 hJ hw).trans (by rw [map_zero, add_zero])
    · have h8 : ((ξ, (0 : Fin 0 → ℝ)), J) = 0 :=
        h7 ((Prod.ext hJ ((hl' J ξ hJ).symm.trans hJξ)).trans (map_zero _).symm)
      exact ⟨congrArg Prod.snd h8, congrArg (fun u => u.1.1) h8⟩
    · obtain ⟨t, J, w, ξ, hJ, hw, hv⟩ := hy.exists_eq v
      exact ⟨J, ξ, hJ, (hl' J ξ hJ).trans ((hD (0, J) w ξ hJ hw).trans hv)⟩

end Complex

end IsFredholmFamily

end FurtherProofs.PropertyP
