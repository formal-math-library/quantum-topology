/-
Solutions on halves of twisted spaces which tend to the connection zero.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Charge.EqualCharge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedSystem
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SolutionFamily

/-!
# Solutions which tend to the connection zero

The neck is the only end of a connected half of a twisted space, and the perturbation is in general
position.  Solutions of charge zero whose limit is gauge equivalent to the connection zero have
transforms which tend to it, and they are exactly the solutions near the connection zero.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.HasRegularLimit.exists_zero`: the transform.
* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionFamily.gaugeTransform`: other representatives of
  the solutions.
* `FurtherProofs.PropertyP.TwistedHalf.IsRegularData.exists_isSolutionFamily_zero`: the solutions
  near the connection zero.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

section Zero

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x}
  (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 4)) ∞ e univ)

/-- The connection zero has no energy. -/
theorem integrable_energyDensity_zero : Integrable (energyDensity he 0) (frameVolume e) := by
  have h : energyDensity he 0 = 0 := funext fun x => by simp [energyDensity, curvature_zero]
  exact h ▸ integrable_zero _ _ _

/-- The connection zero has no charge. -/
theorem charge_zero : charge he 0 = 0 := by
  have h : chargeDensity he 0 = 0 := funext fun x => by simp [chargeDensity, curvature_zero]
  simp [charge, h]

variable {he}

/-- Solutions near the connection zero have no charge. -/
theorem charge_eq_zero_of_isNear [T2Space M] [SigmaCompactSpace M] [I.Boundaryless]
    {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {τ : M → ℝ} (hτ : IsExhaustion e τ)
    {P : Perturbation (I := I) e q} {A : Fin 4 → M → ℍ[ℝ]} (hA : IsSolution he P A)
    (h : IsNear e A 0) : charge he A = 0 := by
  have h0 : IsConnection I q (0 : Fin 4 → M → ℍ[ℝ]) := isConnection_zero _
  rw [h.charge_eq (he := he) hτ hA.isConnection h0 hA.integrable (integrable_energyDensity_zero he),
    charge_zero]

end Zero

namespace TwistedHalf

variable {E' H' N : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [MulAction (Fin 2 → ℤˣ) N] {f : Fin 3 → (y : N) → TangentSpace J y}
  {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]} {ϑ : Type}
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [J.Boundaryless]
  [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] [Fintype ϑ]
  {hf : IsLocalFrameOn J E' ∞ f univ} {L : TwistedHalf f A c} [MeasurableSpace L.toPiece]
  [BorelSpace L.toPiece] {κ : Type} {x : κ → Fin 3 → N → ℍ[ℝ]} {m : κ → ℝ} {V : Set N} {a : ℝ}
  {S : SliceTerm hf pairTwist} {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}

section Limit

variable {ι : Type*} [Fintype ι] {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ}
  {β : Fin 3 → N → ℍ[ℝ]} {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {p : ι → L.toPiece}

/-- **Solutions of charge zero** whose limit is trivial have a transform which tends to the
connection zero. -/
theorem HasRegularLimit.exists_zero [PreconnectedSpace L.toPiece]
    (h : L.HasRegularLimit P C β ξ B p) (hτ : IsExhaustion L.toPiece.frame L.neckTime)
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (hC : C.IsAdmissible P) (hβ : S.IsCritical β) (hβ0 : IsGaugeEquivalent f pairTwist β 0)
    (hc : charge L.toPiece.isLocalFrameOn B = 0) : ∃ g ∈ gaugeGroup (𝓡 4) pairTwist,
      L.HasRegularLimit P C 0 0 (gaugeTransform L.toPiece.frame g B) p ∧
        IsNear L.toPiece.frame (gaugeTransform L.toPiece.frame g B) 0 := by
  obtain ⟨v, hv, hvβ⟩ := hβ0
  have he := L.toPiece.isLocalFrameOn
  have ht := L.toPiece.isTwist
  have ht' := hL.isTwist_slice
  have hj := L.isProductEnd
  have hB := h.isRegularToward.isSolution
  have h0 : IsConnection (𝓡 4) pairTwist (0 : Fin 4 → L.toPiece → ℍ[ℝ]) := isConnection_zero _
  obtain ⟨g, hg, hlim⟩ := hj.exists_hasExpLimit_of_charge_eq he hf ht ht' hτ
    L.isNeckTimeFunction.smul hB.isConnection h0 hβ.1 hB.integrable
    (integrable_energyDensity_zero he) (hc.trans (charge_zero he).symm) hv h.hasExpLimit
    ⟨1, one_pos, 0, fun x _ i => by simp [hvβ]⟩
  rw [hvβ] at hlim
  have hβ' : S.IsCritical 0 := hvβ ▸ hβ.gaugeTransform ht' hv
  have hX : ∀ t, 1 ≤ t → IsConstantAt A L.neck (0 : Fin 4 → L.toPiece → ℍ[ℝ])
      (0 : Fin 3 → N → ℍ[ℝ]) t := fun t _ => hj.isProductPart.isConstantAt_of_apply_eq fun y i => by
    simp
  have hB' := hB.gaugeTransform hg ht
  obtain ⟨T, K, hK⟩ := hj.exists_forall_norm_le hβ'.1 hlim.hasFormLimit
  obtain ⟨K', hK'⟩ := (hτ.isCompact_le T).exists_bound_of_continuousOn
    (continuous_pi fun i => (hB'.isConnection i).1.continuous).continuousOn
  have hgK : ∀ i y, ‖gaugeTransform L.toPiece.frame g B i y‖ ≤ max K K' := fun i y => by
    rcases le_or_gt (L.neckTime y) T with hy | hy
    · exact ((norm_le_pi_norm (fun i => gaugeTransform L.toPiece.frame g B i y) i).trans
        (hK' y hy)).trans (le_max_right _ _)
    · exact (hK y hy i).trans (le_max_left _ _)
  obtain ⟨N₀, hN₀⟩ := hL.exists_structureFunction_le
  obtain ⟨C₁, hC₁⟩ := hL.exists_isSobolevPiece
  have hlim' := hL.hasEndLimit hB'.isConnection hβ' hlim h0 hX
  have h2 : ∀ y, ‖toForm (gaugeTransform L.toPiece.frame g B - 0) y‖ ≤ 4 * max K K' := fun y => by
    rw [sub_zero]
    refine (norm_le_sum_norm _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ =>
      hgK i y).trans_eq (by simp))
  refine ⟨g, hg, ⟨⟨hB', ⟨_, hgK⟩, h.isRegularToward.exists_hasGap.imp fun _ hK =>
    hK.gaugeTransform ht hg, hlim', h.isRegularToward.mem_domain, ?_,
    h.isRegularToward.isRegular.gaugeTransform ht
      (hL.isExhaustion.isEmbedded he hC₁ _) (denseRange_smoothJet ht
        ht.isIsometricAction_twistForm.isTwistedProjection hL.isExhaustion) hN₀ hC hB.isConnection
          h.isRegularToward.exists_norm_le hg ⟨_, hgK⟩ h.isRegularToward.value_eq_zero⟩, hlim, hX⟩,
    ?_, 4 * max K K', h2⟩
  · rw [hC.value_gaugeTransform ht he hB.isConnection hg, h.isRegularToward.value_eq_zero, map_zero]
  · have h1 : {y | 0 < L.neckTime y}ᶜ = {y | L.neckTime y ≤ 0} := by
      ext y
      simp
    have := isLocallyFiniteMeasure_frameVolume he
    have : IsFiniteMeasure ((frameVolume L.toPiece.frame).restrict {y | L.neckTime y ≤ 0}) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact (hτ.isCompact_le 0).measure_lt_top⟩
    rw [← indicator_self_add_compl {y | 0 < L.neckTime y} (toForm _), h1]
    refine hlim'.memLp.add ((memLp_indicator_iff_restrict (hτ.isCompact_le 0).measurableSet).2
      (.of_bound (((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        ((hB'.isConnection.sub h0) i).1.continuous)).aestronglyMeasurable) (4 * max K K')
          (.of_forall h2)))

end Limit

/-- **Solutions near the connection zero** have a trivial limit. -/
theorem isAsymptotic_of_mem_solutionsNear (hS : S.IsQuietSystem x) (ht : IsTwist f pairTwist)
    (hP : P.IsEndTerm S L.neckTime A L.neck fun _ => 1) {k₀ : κ}
    (hk₀ : IsGaugeEquivalent f pairTwist (x k₀) 0) {B : Fin 4 → L.toPiece → ℍ[ℝ]}
    (hB : B ∈ solutionsNear L.toPiece.isLocalFrameOn P 0) :
    IsAsymptotic pairTwist hf A L.neck B (x k₀) := by
  obtain ⟨hB, hB0⟩ := hB
  obtain ⟨k, hk⟩ := hS.exists_isNearSlice L.isProductEnd L.toPiece.isTwist ht
    L.continuous_neckTime.measurable hP hB.isConnection hB.integrable (c := 0)
      fun y _ i => hB.selfDualCurvature_add i y
  have h1 : productForm A L.neck (0 : Fin 4 → L.toPiece → ℍ[ℝ]) = 0 := by
    funext i y
    simp [productForm]
  have h2 : IsAsymptotic pairTwist hf A L.neck (0 : Fin 4 → L.toPiece → ℍ[ℝ]) 0 := fun ε hε =>
    ⟨1, one_pos, fun t _ => ⟨⟨1, one_mem _, fun i y => by
      rw [gaugeTransform_one, h1]
      simpa using hε.le⟩, fun y => by
        rw [h1]
        simpa [energyDensity, curvature_zero] using hε.le⟩⟩
  exact IsAsymptotic.of_isGaugeEquivalent hk ((L.isProductEnd.isGaugeEquivalent_of_isNear hf
    L.toPiece.isLocalFrameOn L.toPiece.isTwist ht L.continuous_neckTime.measurable hB.isConnection
      (isConnection_zero _) hB0 (hS.isCritical _).1 (isConnection_zero _) hk h2).trans hk₀.symm)

variable [Finite κ] {l : List (Place L.toPiece)}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin l.length) ϑ ℂ} {Z : Type} [Fintype Z]
  {k : Z → κ} {z : Z → (Fin 4 → L.toPiece → ℍ[ℝ]) × (Fin l.length → L.toPiece)}
  {ξ ξ' : Z → Fin 4 → L.toPiece → ℍ[ℝ]} {w w' : Z → N → ℍ[ℝ]}

omit [J.Boundaryless] [T2Space N] [CompactSpace N] [Finite κ] in
/-- **Other representatives** of the solutions. -/
theorem IsSolutionFamily.gaugeTransform (h : L.IsSolutionFamily S V x m a P C k z ξ w)
    {g : Z → L.toPiece → ℍ[ℝ]} (hg : ∀ s, g s ∈ gaugeGroup (𝓡 4) pairTwist)
    (hw : ∀ s, w' s ∈ gaugeGroup J pairTwist)
    (hlim : ∀ s, L.HasRegularLimit P C (PropertyP.gaugeTransform f (w' s) (x (k s))) (ξ' s)
      (PropertyP.gaugeTransform L.toPiece.frame (g s) (z s).1) (z s).2) :
    L.IsSolutionFamily S V x m a P C k
      (fun s => (PropertyP.gaugeTransform L.toPiece.frame (g s) (z s).1, (z s).2)) ξ' w' := by
  classical
  have h1 : ∀ s, ∃ b, 2 * b + m (k s) - a = 2 * (Fintype.card (Fin l.length) : ℝ) := fun s =>
    ⟨(2 * (Fintype.card (Fin l.length) : ℝ) + a - m (k s)) / 2, by ring⟩
  have h2 : ∀ s s', k s = k s' → IsGaugeEquivalent L.toPiece.frame pairTwist (z s).1 (z s').1 →
      (z s).2 = (z s').2 → s = s' := fun s s' hk hz hp => by
    obtain ⟨b, hb⟩ := h1 s
    obtain ⟨h3, h4⟩ := h.isSolutionSystem _ b hb
    have h5 : z s ∈ ({s' | k s' = k s} : Finset Z).image z :=
      Finset.mem_image_of_mem _ (by simp)
    exact h.injective hk ((h4 _ (h3 _ h5)).unique ⟨h5, .refl _, rfl⟩
      ⟨Finset.mem_image_of_mem _ (by simp [hk]), hz, hp⟩)
  refine ⟨h.isRegularData, fun {s s'} hk hz => ?_, fun k' b hb => ?_, hw, hlim⟩
  · obtain ⟨hz, hp⟩ := Prod.ext_iff.1 hz
    exact h2 s s' hk (IsGaugeEquivalent.trans ⟨g s, hg s, hz⟩ (.symm ⟨g s', hg s', rfl⟩)) hp
  obtain ⟨h3, h4⟩ := h.isSolutionSystem k' b hb
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and] at h3 h4 ⊢
  refine ⟨?_, fun z₀ hz₀ => ?_⟩
  · rintro _ ⟨s, rfl, rfl⟩
    obtain ⟨h5, -, h6, h7, h8, -⟩ := h3 _ ⟨s, rfl, rfl⟩
    have h9 := (hlim s).isRegularToward
    exact ⟨h9.isSolution, h9.exists_norm_le, h6.gaugeTransform L.isProductEnd
      L.toPiece.isLocalFrameOn L.toPiece.isTwist h5.isConnection (hg s),
      (charge_gaugeTransform (hg s) h5.isConnection).trans h7, h8, h9.value_eq_zero⟩
  · obtain ⟨_, ⟨⟨s, rfl, rfl⟩, h5, h6⟩, -⟩ := h4 z₀ hz₀
    refine ⟨_, ⟨⟨s, rfl, rfl⟩, h5.trans ⟨g s, hg s, rfl⟩, h6⟩, ?_⟩
    rintro _ ⟨⟨s', hs', rfl⟩, h7, h8⟩
    rw [h2 s' s hs' ((IsGaugeEquivalent.trans ⟨g s', hg s', rfl⟩ h7.symm).trans h5)
      (h8.symm.trans h6)]

/-- **The solutions near the connection zero** are those whose limit is trivial, if the neck is the
only end. -/
theorem IsRegularData.exists_isSolutionFamily_zero [PreconnectedSpace L.toPiece]
    {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) (Fin ([] : List (Place L.toPiece)).length) ϑ ℂ}
    (hP : L.IsRegularData S V x m a [] P C) (hS : S.IsNeckSystem V x m) (ht : IsTwist f pairTwist)
    (hL : ∀ U : Set L.toPiece, IsClopen U → U.Nonempty → ∃ y ∈ U, 1 < L.endTime y)
    (hτ : IsExhaustion L.toPiece.frame L.neckTime) {k₀ : κ} {v : N → ℍ[ℝ]}
    (hv : v ∈ gaugeGroup J pairTwist) (hk₀ : PropertyP.gaugeTransform f v (x k₀) = 0)
    (hm : m k₀ = a) (h0 : (solutionsNear L.toPiece.isLocalFrameOn P 0).Nonempty) :
    ∃ (Z : Type) (_ : Fintype Z) (k : Z → κ) (z : _) (ξ : _) (w : _),
      L.IsSolutionFamily S V x m a P C k z ξ w ∧ (∃ s, k s = k₀) ∧ ∀ s, k s = k₀ →
        ξ s = 0 ∧ w s = v ∧ (z s).1 ∈ solutionsNear L.toPiece.isLocalFrameOn P 0 := by
  classical
  have he := L.toPiece.isLocalFrameOn
  have hj := L.isProductEnd
  have hq := hP.isCountData.isQuietHalf ht hS.isQuietSystem hL
  obtain ⟨Z, _, k, z, ξ, w, h⟩ := hP.exists_isSolutionFamily hS ht hL
  have hc : ∀ s, k s = k₀ → charge he (z s).1 = 0 := fun s hs => by
    obtain ⟨h1, -⟩ := h.isSolutionSystem k₀ 0 (by simp [hm])
    exact (h1 _ (Finset.mem_image_of_mem _ (by simp [hs]))).2.2.2.1
  have h1 : ∀ s, ∃ g ∈ gaugeGroup (𝓡 4) pairTwist, ∃ ξ', ∃ w' ∈ gaugeGroup J pairTwist,
      L.HasRegularLimit P C (PropertyP.gaugeTransform f w' (x (k s))) ξ'
        (PropertyP.gaugeTransform L.toPiece.frame g (z s).1) (z s).2 ∧
      (k s = k₀ → ξ' = 0 ∧ w' = v ∧ IsNear L.toPiece.frame
        (PropertyP.gaugeTransform L.toPiece.frame g (z s).1) 0) := fun s => by
    by_cases hs : k s = k₀
    · have hw := h.mem_gaugeGroup s
      obtain ⟨g, hg, h3, h4⟩ := (h.hasRegularLimit s).exists_zero hτ hq
        hP.isGenericHalf.isAdmissible ((hS.isQuietSystem.isCritical _).gaugeTransform ht hw)
        (.trans (.symm ⟨w s, hw, rfl⟩) ⟨v, hv, hs ▸ hk₀⟩) (hc s hs)
      refine ⟨g, hg, 0, v, hv, ?_, fun _ => ⟨rfl, rfl, h4⟩⟩
      rwa [hs, hk₀]
    · refine ⟨1, one_mem _, ξ s, w s, h.mem_gaugeGroup s, ?_, fun h => (hs h).elim⟩
      rw [gaugeTransform_one]
      exact h.hasRegularLimit s
  choose g hg ξ' w' hw' hlim h2 using h1
  refine ⟨Z, _, k, _, ξ', w', h.gaugeTransform hg hw' hlim, ?_, fun s hs => ⟨(h2 s hs).1,
    (h2 s hs).2.1, (hlim s).isRegularToward.isSolution, (h2 s hs).2.2⟩⟩
  obtain ⟨B, hB, hB0⟩ := h0
  obtain ⟨_, ⟨h3, -⟩, -⟩ := (h.isSolutionSystem k₀ 0 (by simp [hm])).2 (B, finZeroElim) ⟨hB,
    hB0.exists_norm_le_of_bounded ⟨0, by simp⟩, isAsymptotic_of_mem_solutionsNear hS.isQuietSystem
      ht hP.isCountData.isEndTerm ⟨v, hv, hk₀⟩ ⟨hB, hB0⟩, charge_eq_zero_of_isNear hτ hB hB0, nofun,
    funext nofun⟩
  obtain ⟨s, hs, -⟩ := Finset.mem_image.1 h3
  exact ⟨s, (Finset.mem_filter.1 hs).2⟩

end TwistedHalf

end FurtherProofs.PropertyP
