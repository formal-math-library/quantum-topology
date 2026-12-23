/-
The levels of the Kontsevich integral: increasing or decreasing order, and levels of a slab.
-/
import Canon.Lemmas.Kontsevich.MirrorImage

/-!
# The domain of integration of the Kontsevich integral

The integrand of the Kontsevich integral of a link does not depend on the order in which the
levels are listed, and it vanishes as soon as one of the levels is not critical and does not lie
strictly between two heights of the link: at such a level the link has no point. So the integral
over the decreasing sequences of regular levels is also the integral over the increasing ones, and
the integral over the sequences of non-critical levels of any slab that contains the link.

## Main results

* `Kontsevich.integral.integrand_eq_zero_of_not_between`: the integrand vanishes when a level is
  not critical and not strictly between two heights of the link.
* `Kontsevich.integral.integrand_comp_rev`: the integrand at the levels listed in the opposite
  order.
* `Kontsevich.integral.setIntegral_strictMono_eq_strictAnti`: integrating over increasing or over
  decreasing sequences of levels taken in a measurable set gives the same result.
* `Kontsevich.integral.setIntegral_eq_setIntegral_levels`: a measurable set of decreasing
  sequences of non-critical levels that contains the regular ones gives the integral over the
  regular ones.
* `Kontsevich.integral.setIntegral_noncritical_eq_setIntegral_levels`: the integral over the
  increasing sequences of non-critical heights of a measurable set that contains the regular
  levels of a knot is the integral over the decreasing sequences of regular levels;
  `Kontsevich.integral.setIntegral_slab_eq_setIntegral_levels` is the case of a slab `a < t < b`
  that contains the knot.
-/

open scoped Manifold

noncomputable section

namespace Kontsevich

open ChordDiagram MeasureTheory Set

variable {n : ℕ}

/-! ### Levels without chords -/

/-- At a level that is not critical and does not lie strictly between two heights of a link, the
link has no horizontal chord: a point of the link at that level would be a highest or a lowest
point of its component, hence critical. -/
theorem integral.not_isChord_of_not_between
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {t : ℝ}
    (hcrit : ∀ (i : Fin n) (s : ℝ), L.height i s = t → deriv (L.height i) s ≠ 0)
    (hbet : ¬ ∃ p q : Fin n × ℝ, L.height p.1 p.2 < t ∧ t < L.height q.1 q.2)
    (q : (Fin n × ℝ) × (Fin n × ℝ)) : ¬ integral.IsChord L t q := by
  intro hq
  have h1 : L.height q.1.1 q.1.2 = t := hq.2.2.1
  by_cases hlow : ∃ p : Fin n × ℝ, L.height p.1 p.2 < t
  · obtain ⟨p, hp⟩ := hlow
    have hmax : ∀ s, L.height q.1.1 s ≤ L.height q.1.1 q.1.2 := by
      intro s
      rw [h1]
      by_contra h
      exact hbet ⟨p, (q.1.1, s), hp, not_le.1 h⟩
    exact hcrit _ _ h1 (IsLocalMax.deriv_eq_zero (Filter.Eventually.of_forall hmax))
  · have hmin : ∀ s, L.height q.1.1 q.1.2 ≤ L.height q.1.1 s := by
      intro s
      rw [h1]
      by_contra h
      exact hlow ⟨(q.1.1, s), not_le.1 h⟩
    exact hcrit _ _ h1 (IsLocalMin.deriv_eq_zero (Filter.Eventually.of_forall hmin))

/-- The integrand of the Kontsevich integral vanishes at a sequence of levels one of which is not
critical and does not lie strictly between two heights of the link: there is no pairing. -/
theorem integral.integrand_eq_zero_of_not_between
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) {m : ℕ}
    (D : OnCircles n) {τ : Fin m → ℝ} (j : Fin m)
    (hcrit : ∀ (i : Fin n) (s : ℝ), L.height i s = τ j → deriv (L.height i) s ≠ 0)
    (hbet : ¬ ∃ p q : Fin n × ℝ, L.height p.1 p.2 < τ j ∧ τ j < L.height q.1 q.2) :
    integral.integrand L m D τ = 0 := by
  unfold integral.integrand
  have h : integral.pairings L D τ = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro P ⟨hP, -⟩
    exact integral.not_isChord_of_not_between L hcrit hbet _ (hP j)
  rw [h]
  exact finsum_mem_empty

/-! ### The order of the levels -/

/-- The integrand of the Kontsevich integral at pairwise different levels does not depend on the
order in which the levels are listed: listing the chords of a pairing in the opposite order is a
bijection between the pairings, with the same diagram and the same weight. -/
theorem integral.integrand_comp_rev
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) {τ : Fin m → ℝ} (hτ : Function.Injective τ) :
    integral.integrand L m D (fun j => τ j.rev) = integral.integrand L m D τ := by
  unfold integral.integrand
  have hτ' : Function.Injective fun j : Fin m => τ j.rev := hτ.comp Fin.rev_injective
  refine finsum_mem_eq_of_bijOn (fun (P : Fin m → (Fin n × ℝ) × (Fin n × ℝ)) (j : Fin m) =>
    P j.rev) ⟨?_, ?_, ?_⟩ fun P _ => ?_
  · rintro P ⟨hP, hD⟩
    refine ⟨fun j => ?_, ?_⟩
    · have h1 := hP j.rev
      simpa only [Fin.rev_rev] using h1
    · rw [← hD]
      exact integral.ofEndpoints_rev L hτ' hP
  · intro P _ Q _ h
    funext j
    have h1 := congrFun h j.rev
    simpa using h1
  · rintro Q ⟨hQ, hD⟩
    refine ⟨fun j => Q j.rev, ⟨fun j => hQ j.rev, ?_⟩, ?_⟩
    · rw [← hD]
      exact integral.ofEndpoints_rev L hτ hQ
    · funext j
      simp
  · unfold integral.weight
    exact (Equiv.prod_comp Fin.revPerm _).symm

/-- Listing a sequence of `m` levels in the opposite order, as a measurable equivalence. -/
def integral.reverseLevels (m : ℕ) : (Fin m → ℝ) ≃ᵐ (Fin m → ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : Fin m => ℝ) Fin.revPerm

/-- The `j`-th level of the reversed sequence is the level number `m - 1 - j`. -/
theorem integral.reverseLevels_apply (m : ℕ) (τ : Fin m → ℝ) (j : Fin m) :
    integral.reverseLevels m τ j = τ j.rev := by
  have h := MeasurableEquiv.piCongrLeft_apply_apply Fin.revPerm (β := fun _ : Fin m => ℝ) τ j.rev
  simp only [Fin.revPerm_apply, Fin.rev_rev] at h
  exact h

/-- The strictly decreasing sequences of levels taken in a measurable set form a measurable
set. -/
theorem integral.measurableSet_strictAnti_mem (m : ℕ) {Q : Set ℝ} (hQ : MeasurableSet Q) :
    MeasurableSet {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, τ j ∈ Q} := by
  have h : {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, τ j ∈ Q} =
      (⋂ i : Fin m, ⋂ j : Fin m, {τ : Fin m → ℝ | i < j → τ j < τ i}) ∩
        ⋂ j : Fin m, (fun τ : Fin m → ℝ => τ j) ⁻¹' Q := by
    ext τ
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_preimage]
    exact ⟨fun h => ⟨fun i j hij => h.1 hij, h.2⟩, fun h => ⟨fun i j hij => h.1 i j hij, h.2⟩⟩
  rw [h]
  refine MeasurableSet.inter (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_)
    (MeasurableSet.iInter fun j => hQ.preimage (measurable_pi_apply j))
  by_cases hij : i < j
  · simp only [hij, forall_true_left]
    exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
  · simp [hij]

/-- The integral of the integrand of the Kontsevich integral over the strictly increasing
sequences of levels taken in a measurable set is its integral over the strictly decreasing
ones. -/
theorem integral.setIntegral_strictMono_eq_strictAnti
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) {Q : Set ℝ} (hQ : MeasurableSet Q) :
    ∫ τ in {τ : Fin m → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ Q}, integral.integrand L m D τ
      = ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, τ j ∈ Q}, integral.integrand L m D τ := by
  have hpre : {τ : Fin m → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ Q}
      = integral.reverseLevels m ⁻¹' {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, τ j ∈ Q} := by
    ext τ
    simp only [mem_ofPred_eq, mem_preimage]
    refine and_congr ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
      ⟨fun h j => ?_, fun h j => ?_⟩
    · rw [integral.reverseLevels_apply, integral.reverseLevels_apply]
      exact h (Fin.rev_lt_rev.2 hij)
    · have h1 := h (Fin.rev_lt_rev.2 hij)
      rwa [integral.reverseLevels_apply, integral.reverseLevels_apply, Fin.rev_rev,
        Fin.rev_rev] at h1
    · rw [integral.reverseLevels_apply]
      exact h j.rev
    · have h1 := h j.rev
      rwa [integral.reverseLevels_apply, Fin.rev_rev] at h1
  have hmeas : MeasurableSet {τ : Fin m → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ Q} := by
    rw [hpre]
    exact (integral.measurableSet_strictAnti_mem m hQ).preimage
      (integral.reverseLevels m).measurable
  have hfun : ∀ τ ∈ {τ : Fin m → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ Q},
      integral.integrand L m D τ = integral.integrand L m D (integral.reverseLevels m τ) := by
    intro τ hτ
    have h1 : integral.reverseLevels m τ = fun j => τ j.rev :=
      funext fun j => integral.reverseLevels_apply m τ j
    rw [h1, integral.integrand_comp_rev L m D hτ.1.injective]
  rw [setIntegral_congr_fun hmeas hfun, hpre]
  exact (volume_measurePreserving_piCongrLeft (fun _ : Fin m => ℝ)
    Fin.revPerm).setIntegral_preimage_emb (integral.reverseLevels m).measurableEmbedding _ _

/-! ### Levels of a slab -/

/-- A measurable set of strictly decreasing sequences of non-critical levels that contains all
the sequences of regular levels gives the same integral as the regular ones: the integrand
vanishes at the other sequences. -/
theorem integral.setIntegral_eq_setIntegral_levels
    (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n) (m : ℕ)
    (D : OnCircles n) {S : Set (Fin m → ℝ)} (hS : MeasurableSet S)
    (hsub : integral.levels L m ⊆ S) (hanti : ∀ τ ∈ S, StrictAnti τ)
    (hcrit : ∀ τ ∈ S, ∀ (j : Fin m) (i : Fin n) (s : ℝ),
      L.height i s = τ j → deriv (L.height i) s ≠ 0) :
    ∫ τ in S, integral.integrand L m D τ
      = ∫ τ in integral.levels L m, integral.integrand L m D τ := by
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero hS hsub fun τ hτ => ?_
  have hex : ∃ j, ¬ integral.IsRegularLevel L (τ j) := by
    by_contra h
    exact hτ.2 ⟨hanti τ hτ.1, fun j => not_not.1 fun hj => h ⟨j, hj⟩⟩
  obtain ⟨j, hj⟩ := hex
  exact integral.integrand_eq_zero_of_not_between L D j (hcrit τ hτ.1 j)
    fun hb => hj ⟨hb, hcrit τ hτ.1 j⟩

/-- The heights of a measurable set that are not critical values of the height on a knot form a
measurable set. -/
theorem integral.measurableSet_noncritical
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {U : Set ℝ}
    (hU : MeasurableSet U) :
    MeasurableSet {t : ℝ | t ∈ U ∧ ∀ s : ℝ, K.height 0 s = t → deriv (K.height 0) s ≠ 0} := by
  have h : {t : ℝ | t ∈ U ∧ ∀ s : ℝ, K.height 0 s = t → deriv (K.height 0) s ≠ 0}
      = U ∩ {t : ℝ | ∃ (i : Fin 1) (s : ℝ), K.height i s = t ∧ deriv (K.height i) s = 0}ᶜ := by
    ext t
    simp only [mem_ofPred_eq, mem_inter_iff, mem_compl_iff, not_exists, not_and]
    refine and_congr Iff.rfl ⟨fun h i s hs => ?_, fun h s hs => h 0 s hs⟩
    rw [Subsingleton.elim i 0] at hs ⊢
    exact h s hs
  rw [h]
  exact hU.inter (integral.isClosed_setOf_criticalValue K).isOpen_compl.measurableSet

/-- Let `U` be a measurable set of heights that contains the regular levels of a knot. The
integral of the integrand of the Kontsevich integral over the strictly increasing sequences of
heights of `U` that are not critical values is its integral over the strictly decreasing
sequences of regular levels. -/
theorem integral.setIntegral_noncritical_eq_setIntegral_levels
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {U : Set ℝ}
    (hU : MeasurableSet U) (hreg : ∀ t, integral.IsRegularLevel K t → t ∈ U) (m : ℕ)
    (D : OnCircles 1) :
    ∫ τ in {τ : Fin m → ℝ | StrictMono τ ∧ ∀ j, τ j ∈ U ∧
        ∀ s : ℝ, K.height 0 s = τ j → deriv (K.height 0) s ≠ 0}, integral.integrand K m D τ
      = ∫ τ in integral.levels K m, integral.integrand K m D τ := by
  have hQ := integral.measurableSet_noncritical K hU
  have h1 := integral.setIntegral_strictMono_eq_strictAnti K m D hQ
  simp only [mem_ofPred_eq] at h1
  rw [h1]
  refine integral.setIntegral_eq_setIntegral_levels K m D
    (integral.measurableSet_strictAnti_mem m hQ) ?_ (fun τ hτ => hτ.1) ?_
  · rintro τ ⟨hτ, hτreg⟩
    exact ⟨hτ, fun j => ⟨hreg _ (hτreg j), fun s hs => (hτreg j).2 0 s hs⟩⟩
  · intro τ hτ j i s hs
    rw [Subsingleton.elim i 0] at hs ⊢
    exact (hτ.2 j).2 s hs

/-- A regular level of a knot lies in every slab `a < t < b` that contains the knot. -/
theorem integral.IsRegularLevel.mem_Ioo
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1} {a b t : ℝ}
    (ht : integral.IsRegularLevel K t) (hK : ∀ s : ℝ, a < K.height 0 s ∧ K.height 0 s < b) :
    t ∈ Ioo a b := by
  obtain ⟨⟨p, q, hp, hq⟩, -⟩ := ht
  rw [Subsingleton.elim p.1 0] at hp
  rw [Subsingleton.elim q.1 0] at hq
  exact ⟨(hK p.2).1.trans hp, hq.trans (hK q.2).2⟩

/-- For a knot inside the slab `a < t < b`, the integral of the integrand of the Kontsevich
integral over the strictly increasing sequences of heights of the slab that are not critical
values is its integral over the strictly decreasing sequences of regular levels. -/
theorem integral.setIntegral_slab_eq_setIntegral_levels
    (K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1) {a b : ℝ}
    (hK : ∀ s : ℝ, a < K.height 0 s ∧ K.height 0 s < b) (m : ℕ) (D : OnCircles 1) :
    ∫ τ in {τ : Fin m → ℝ | StrictMono τ ∧ ∀ j, (a < τ j ∧ τ j < b) ∧
        ∀ s : ℝ, K.height 0 s = τ j → deriv (K.height 0) s ≠ 0}, integral.integrand K m D τ
      = ∫ τ in integral.levels K m, integral.integrand K m D τ :=
  integral.setIntegral_noncritical_eq_setIntegral_levels K measurableSet_Ioo
    (fun _ ht => ht.mem_Ioo hK) m D

end Kontsevich

end
