/-
Solutions near each other on a half without torus ends have transforms with a common limit.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.LateHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MatchedFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearGauge
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteadyLimit

/-!
# Common limits of solutions

Regular solutions on a half without torus ends, which are near each other, have transforms with the
same limit on the neck, and the relative signs of these are the same.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.HasRegularLimit.exists_gaugeTransform_later`: a solution
  near a transform of another one has a transform with the limit of the other one.
* `FurtherProofs.PropertyP.TwistedHalf.exists_hasRegularLimit_of_isSignedList`
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

section Later

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {L : TwistedHalf f A c} {β : Fin 3 → N → ℍ[ℝ]} {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {b r : ℝ≥0}

/-- The slices of the neck with a later start. -/
private theorem later_neck_eq (t : ℝ) (y : N) :
    (L.later r).neck (t, y) = (L.later b).neck (t + (r - b), y) := by
  rw [later_neck, later_neck, show t + (r - b) + 2 + b = t + 2 + r by ring]

/-- Forms which do not depend on the time, on a neck with a later start. -/
private theorem isConstantAt_later (hbr : b ≤ r)
    (h : ∀ t, 1 ≤ t → IsConstantAt A (L.later b).neck ξ β t) {t : ℝ} (ht : 1 ≤ t) :
    IsConstantAt A (L.later r).neck ξ β t := by
  have h1 : (b : ℝ) ≤ r := hbr
  have h2 : ∀ i y, productForm A (L.later r).neck ξ i (t, y) =
      productForm A (L.later b).neck ξ i (t + (r - b), y) := fun i y => by
    simp only [productForm, later_neck_eq (r := r) (b := b)]
  intro y
  simpa only [h2] using h (t + (r - b)) (by linarith) y

/-- Limits on a neck with a later start. -/
private theorem hasExpLimit_later [CompactSpace N] (hbr : b ≤ r) (hB : ∀ i, Continuous (B i))
    (hβ : ∀ i, Continuous (β i))
    (h : HasExpLimit (L.later b).neckTime A (L.later b).neck B β) :
    HasExpLimit (L.later r).neckTime A (L.later r).neck B β := by
  obtain ⟨δ, hδ, K, hK⟩ := h
  refine (L.later r).isProductEnd.hasExpLimit (K := |K|) (T := 1) hB hβ hδ fun z hz i => ?_
  have h1 : (b : ℝ) ≤ r := hbr
  obtain ⟨y, hy⟩ := (L.later r).isProductEnd.exists_eq (one_pos.trans_le hz)
  set t := (L.later r).neckTime z
  have h2 : (L.later b).neck (t + (r - b), y) = z := by rw [← later_neck_eq, hy]
  have h3 : 0 < t + (r - b) := by linarith
  have h4 : (L.later b).neckTime z = t + (r - b) :=
    h2 ▸ (L.later b).isProductEnd.height (t + (r - b), y) h3
  have h5 : ((L.later r).neck.symm z).2 = y := by
    rw [← hy, (L.later r).neck.left_inv ((L.later r).isProductEnd.mem_source (p := (t, y))
      (one_pos.trans_le hz))]
  have h6 : ((L.later b).neck.symm z).2 = y := by
    rw [← h2, (L.later b).neck.left_inv ((L.later b).isProductEnd.mem_source (p := (_, y)) h3)]
  have h7 := hK z (by linarith) i
  rw [h6] at h7
  rw [h5]
  refine h7.trans (mul_le_mul (le_abs_self K) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    (abs_nonneg K))
  nlinarith

end Later

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [T2Space N] [Nonempty N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ : Type*} {ϑ : Type} [Fintype ϑ] {ι : Type*} [Fintype ι]
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {S : SliceTerm hf pairTwist} {x : κ → Fin 3 → N → ℍ[ℝ]} {k : κ}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {w w₁ : N → ℍ[ℝ]}
  {ξ ξ₁ B B₁ : Fin 4 → L.toPiece → ℍ[ℝ]} {p p₁ : ι → L.toPiece} {b : ℝ≥0}

/-- **The limit of a solution may be changed** to that of a solution near one of its transforms. -/
theorem HasRegularLimit.exists_gaugeTransform_later (h0 : IsExhaustion L.toPiece.frame L.neckTime)
    (hL : ∀ r ≥ b, IsQuietHalf L.toPiece.isLocalFrameOn P L.time (L.later r).neckTime
      (L.later r).endTime S x A (L.later r).neck) (hC : C.IsAdmissible P)
    (hw : w ∈ gaugeGroup J pairTwist) (hw₁ : w₁ ∈ gaugeGroup J pairTwist)
    (h : (L.later b).HasRegularLimit P C (gaugeTransform f w (x k)) ξ B p)
    (h₁ : (L.later b).HasRegularLimit P C (gaugeTransform f w₁ (x k)) ξ₁ B₁ p₁)
    {v : L.toPiece → ℍ[ℝ]} (hv : v ∈ gaugeGroup (𝓡 4) pairTwist)
    (hn : IsNear L.toPiece.frame (gaugeTransform L.toPiece.frame v B₁) B) :
    ∃ v' ∈ gaugeGroup (𝓡 4) pairTwist, (∀ z, ‖v' z - v z‖ ≤ 1) ∧ ∃ r₀, ∀ r ≥ r₀,
      (L.later r).HasRegularLimit P C (gaugeTransform f w (x k)) ξ
        (gaugeTransform L.toPiece.frame v' B₁) p₁ := by
  have he := L.toPiece.isLocalFrameOn
  have ht := L.toPiece.isTwist
  have hq := hL b le_rfl
  have ht' := hq.isTwist_slice
  have hE := (L.later b).isProductEnd
  have hs := fun r : ℝ≥0 => (L.later r).isNeckTimeFunction.contMDiff.continuous
  have hx := (hq.isQuietSystem.isCritical k).1
  obtain ⟨m, hm⟩ := h₁.isRegularToward.hasEndLimit.exists_norm_le
  have hend := h.isRegularToward.hasEndLimit.of_isNear (hs b).measurable hn
  obtain ⟨m', hm'⟩ := hend.exists_norm_le
  obtain ⟨γ, hγ, hγx, T, hT⟩ := hE.exists_norm_sub_le_half (hs b) hf he ht' hx
    (fun φ hφ hφ0 hφt hφx => hq.isQuietSystem.eq_zero k φ
      ⟨hφ, HasCompactSupport.of_compactSpace φ, hφ0, hφt⟩ hφx) hw₁ hw
    h₁.isRegularToward.isSolution.isConnection
    (h₁.isRegularToward.isSolution.isConnection.gaugeTransform ht he hv)
    h₁.isRegularToward.hasEndLimit.isConnection h.isRegularToward.hasEndLimit.isConnection
    h₁.isConstantAt h.isConstantAt h₁.isRegularToward.hasEndLimit.memLp hend.memLp hm hm' hv rfl
  obtain ⟨v', hv', hvv', T', hT'⟩ := hE.exists_gaugeGroup_eq (hs b) ht ht' hv hγ hT
  refine ⟨v', hv', hvv', b + T'.toNNReal, fun r hr => ?_⟩
  have hbr : b ≤ r := (le_add_right le_rfl).trans hr
  have hr' : (b : ℝ) + T' ≤ r := by
    have h1 : ((b + T'.toNNReal : ℝ≥0) : ℝ) ≤ r := hr
    rw [NNReal.coe_add] at h1
    linarith [Real.le_coe_toNNReal T']
  have hβ := (hq.isQuietSystem.isCritical k).gaugeTransform ht' hw
  have hβ₁ := (hq.isQuietSystem.isCritical k).gaugeTransform ht' hw₁
  have hB₁ := h₁.isRegularToward.isSolution.isConnection
  have huv : ∀ t y, 1 ≤ t → v' ((L.later r).neck (t, y)) = γ y := fun t y h1 => by
    rw [later_neck_eq (b := b)]
    exact hT' _ (by linarith) y
  have hξ := fun t => isConstantAt_later hbr h.isConstantAt (t := t)
  have hlim := (hasExpLimit_later hbr (fun i => (hB₁ i).1.continuous)
    (fun i => (hβ₁.1 i).1.continuous) h₁.hasExpLimit).gaugeTransform (L.later r).isProductEnd he hf
    ht ht' (hs r) hB₁ hβ₁.1 hv' hγ huv
  rw [hγx] at hlim
  have hend' := (hL r hbr).hasEndLimit (hB₁.gaugeTransform ht he hv') hβ hlim
    h.isRegularToward.hasEndLimit.isConnection hξ
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨N₀, hN⟩ := L.exists_structureFunction_le
  have h2 := h₁.isRegularToward.gaugeTransform ht (hs b).measurable
    (L.isExhaustion.isEmbedded he hS₁ pairTwist) (denseRange_smoothJet ht
      ht.isIsometricAction_twistForm.isTwistedProjection L.isExhaustion) hN hC hv' ?_
  · exact ⟨{ h2 with hasEndLimit := hend' }, hlim, hξ⟩
  -- the transform is bounded
  obtain ⟨T₂, K₂, hK₂⟩ := (L.later r).isProductEnd.exists_forall_norm_le hβ.1 hlim.hasFormLimit
  obtain ⟨K, hK⟩ := (h0.isCompact_le (r + 2 + max T₂ 0)).exists_bound_of_continuousOn
    (continuous_pi fun i => (hB₁.gaugeTransform ht he hv' i).1.continuous).continuousOn
  refine ⟨max K K₂, fun i z => ?_⟩
  rcases le_or_gt (L.neckTime z) (r + 2 + max T₂ 0) with hz | hz
  · exact ((norm_le_pi_norm (fun i => gaugeTransform L.toPiece.frame v' B₁ i z) i).trans
      (hK z hz)).trans (le_max_left _ _)
  · refine (hK₂ z ?_ i).trans (le_max_right _ _)
    show T₂ < lateTime (L.neckTime z - r)
    rw [lateTime_of_ge (by linarith [le_max_right T₂ 0])]
    linarith [le_max_left T₂ 0]

/-- **A list of solutions near each other** on a half without torus ends has transforms with the
same limit on the neck, and with the same relative signs. -/
theorem exists_hasRegularLimit_of_isSignedList (h0 : IsExhaustion L.toPiece.frame L.neckTime)
    (hL : ∀ r ≥ b, IsQuietHalf L.toPiece.isLocalFrameOn P L.time (L.later r).neckTime
      (L.later r).endTime S x A (L.later r).neck) (hC : C.IsAdmissible P)
    (happ : ∀ {B B'}, IsSolution L.toPiece.isLocalFrameOn P B →
      IsSolution L.toPiece.isLocalFrameOn P B' → (∃ K, ∀ i y, ‖B i y‖ ≤ K) →
      (∃ K, ∀ i y, ‖B' i y‖ ≤ K) → IsNear L.toPiece.frame B' B → ∀ {D D'},
        IsLinearization L.toPiece.isLocalFrameOn P B D →
          IsLinearization L.toPiece.isLocalFrameOn P B' D' → D' - D ∈ approximable _ _)
    {α : Type*} [Finite α] [Nonempty α] {A₀ : Fin 4 → L.toPiece → ℍ[ℝ]}
    (hA₀ : ∃ K, ∀ i y, ‖A₀ i y‖ ≤ K) {B : α → Fin 4 → L.toPiece → ℍ[ℝ]} {y : α → ι → L.toPiece}
    {ε : α → ℤ} (hs : IsSignedList L.toPiece.isLocalFrameOn P C A₀ B y ε)
    (hk : ∀ i, IsAsymptotic pairTwist hf A L.neck (B i) (x k)) :
    ∃ w ∈ gaugeGroup J pairTwist, ∃ (ξ : Fin 4 → L.toPiece → ℍ[ℝ])
      (B' : α → Fin 4 → L.toPiece → ℍ[ℝ]),
      (∀ i, IsGaugeEquivalent L.toPiece.frame pairTwist (B i) (B' i)) ∧
      (∀ i j, IsNear L.toPiece.frame (B' i) (B' j)) ∧
      (∀ i j, HasRelativeSign L.toPiece.isLocalFrameOn P C (B' i) (y i) (B' j) (y j)
        (ε i * ε j)) ∧ ∃ r₀, ∀ r ≥ r₀, ∀ i,
          (L.later r).HasRegularLimit P C (gaugeTransform f w (x k)) ξ (B' i) (y i) := by
  have he := L.toPiece.isLocalFrameOn
  have ht := L.toPiece.isTwist
  have hq := hL b le_rfl
  have hsol := fun i => (hs.mem i).1.1
  have hbdd := fun i => (hs.mem i).1.2.exists_norm_le_of_bounded hA₀
  have hBB : ∀ i j, IsNear L.toPiece.frame (B i) (B j) := fun i j =>
    (hs.mem i).1.2.trans (hs.mem j).1.2.symm
  obtain ⟨S₁, hS₁⟩ := L.exists_isSobolevPiece_univ
  obtain ⟨N₀, hN⟩ := L.exists_structureFunction_le
  have hK₀ := L.isExhaustion.isEmbedded he hS₁ pairTwist
  have hd := denseRange_smoothJet (he := he) ht ht.isIsometricAction_twistForm.isTwistedProjection
    L.isExhaustion
  choose w₁ hw₁ ξ₁ B₁ hB₁ using fun i => TwistedHalf.exists_hasRegularLimit (L := L.later b) hq hC
    (z := (B i, y i)) (k := k) ⟨hsol i, hbdd i,
      (isAsymptotic_later (hsol i).isConnection b).2 (hk i), rfl, (hs.mem i).2⟩
    (hs.isRegularInsertion i)
  choose g hg hgB using fun i => (hB₁ i).1
  -- the transforms of all solutions by the gauge transformation of the first one
  set i₀ := Classical.arbitrary α
  set u := g i₀
  have hu : u ∈ gaugeGroup (𝓡 4) pairTwist := hg i₀
  have huB : ∀ i, IsNear L.toPiece.frame (gaugeTransform L.toPiece.frame u (B i)) (B₁ i₀) :=
    fun i => hgB i₀ ▸ (hBB i i₀).gaugeTransform hu
  set v : α → L.toPiece → ℍ[ℝ] := fun i => (fun z => (g i z)⁻¹) * u
  have hv : ∀ i, v i ∈ gaugeGroup (𝓡 4) pairTwist := fun i =>
    mul_mem (inv_mem_gaugeGroup (hg i)) hu
  have hvB : ∀ i, gaugeTransform L.toPiece.frame (v i) (B₁ i) =
      gaugeTransform L.toPiece.frame u (B i) := fun i => by
    rw [gaugeTransform_mul ((inv_mem_gaugeGroup (hg i)).1.mdifferentiable (by simp))
      (hu.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup (inv_mem_gaugeGroup (hg i))),
      gaugeTransform_inv_eq (hg i) (hgB i)]
  choose v' hv' hvv' r₀ hr₀ using fun i => (hB₁ i₀).2.exists_gaugeTransform_later h0 hL hC (hw₁ i₀)
    (hw₁ i) (hB₁ i).2 (hv i) ((hvB i).symm ▸ huB i)
  obtain ⟨r₁, hr₁⟩ := (finite_range r₀).bddAbove
  set r₂ := max r₁ b
  have hr₂ := fun i => (hr₀ i r₂ ((hr₁ ⟨i, rfl⟩).trans (le_max_left _ _))).isRegularToward
  have hs₂ := (L.later r₂).isNeckTimeFunction.contMDiff.continuous
  have hs0 : IsCompact {z | (L.later r₂).neckTime z ≤ 0} := by
    refine (h0.isCompact_le (r₂ + 2)).of_isClosed_subset (isClosed_le hs₂ continuous_const)
      fun z hz => ?_
    have h1 := mt lateTime_pos_iff.2 (not_lt.2 hz)
    show L.neckTime z ≤ r₂ + 2
    linarith
  have hBc := fun i => (hr₂ i).isSolution.isConnection
  have hnear := fun i j => (hr₂ i).hasEndLimit.isNear (hr₂ j).hasEndLimit hs₂ hs0 (hBc i) (hBc j)
  refine ⟨w₁ i₀, hw₁ i₀, ξ₁ i₀, fun i => gaugeTransform L.toPiece.frame (v' i) (B₁ i), fun i =>
    (hB₁ i).1.trans ⟨_, hv' i, rfl⟩, hnear, fun i j => ?_, r₁, fun r hr i =>
      hr₀ i r ((hr₁ ⟨i, rfl⟩).trans hr)⟩
  -- the solutions, and their transforms by the first gauge transformation
  have hX : ∀ i, IsRegularToward he P C (L.later r₂).neckTime (B i₀) (B i) (y i) := fun i => {
    isSolution := hsol i
    exists_norm_le := hbdd i
    exists_hasGap := hq.exists_hasGap (hsol i)
    hasEndLimit := (hsol i₀).hasEndLimit hs₂.measurable (hBB i i₀)
    mem_domain := (hs.mem i).2.1
    value_eq_zero := (hs.mem i).2.2
    isRegular := hs.isRegularInsertion i }
  have hU := fun i => (hX i).gaugeTransform ht hs₂.measurable hK₀ hd hN hC hu
    ((huB i).exists_norm_le_of_bounded (hB₁ i₀).2.isRegularToward.exists_norm_le)
  have h1 : ∀ i j, HasRelativeSign he P C (gaugeTransform L.toPiece.frame u (B i)) (y i)
      (gaugeTransform L.toPiece.frame u (B j)) (y j) (ε i * ε j) := fun i j =>
    ((hs.isRegularInsertion i).hasRelativeSign (hs.isRegularInsertion j) ht hC hK₀ hd hN
      (hsol i).isConnection (hsol j).isConnection (hbdd i) (hbdd j)
      (happ (hsol i) (hsol j) (hbdd i) (hbdd j) (hBB j i)) (hs.relSign_eq i j)).gaugeTransform ht
        hK₀ hd hN hC (hX i) (hX j) hu (hU i) (hU j) (happ (hU i).isSolution (hU j).isSolution
          (hU i).exists_norm_le (hU j).exists_norm_le ((hBB j i).gaugeTransform hu))
  -- the last transformations are near one
  have h2 : ∀ i, HasRelativeSign he P C (gaugeTransform L.toPiece.frame u (B i)) (y i)
      (gaugeTransform L.toPiece.frame (v' i) (B₁ i)) (y i) 1 := fun i => by
    have hv1 := inv_mem_gaugeGroup (hv i)
    have h3 : gaugeTransform L.toPiece.frame ((fun z => (v i z)⁻¹) * v' i)
        (gaugeTransform L.toPiece.frame u (B i)) =
          gaugeTransform L.toPiece.frame (v' i) (B₁ i) := by
      rw [gaugeTransform_mul (hv1.1.mdifferentiable (by simp))
        ((hv' i).1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup hv1),
        gaugeTransform_inv_eq (hv i) (hvB i)]
    have h4 := (hB₁ i₀).2.isRegularToward.hasEndLimit.mono (s' := (L.later r₂).neckTime)
      hs₂.measurable fun z => monotone_lateTime
        (sub_le_sub_left (NNReal.coe_le_coe.2 (le_max_right r₁ b)) _)
    have h5 := (h4.of_isNear hs₂.measurable (huB i)).isNear (hr₂ i).hasEndLimit hs₂ hs0
      (hU i).isSolution.isConnection (hBc i)
    rw [← h3] at h5 ⊢
    refine (hU i).hasRelativeSign_gaugeTransform ht hK₀ hd hN hC hs₂.measurable
      (mul_mem hv1 (hv' i)) (fun z => ?_) h5.symm happ
    rw [Pi.mul_apply, ← inv_mul_cancel₀ (ne_zero_of_mem_gaugeGroup (hv i) z), ← mul_sub, norm_mul,
      norm_inv, (hv i).2.1, inv_one, one_mul]
    exact hvv' i z
  simpa using ((h2 i).symm.trans (h1 i j) (hU i).isRegular).trans (h2 j) (hU j).isRegular

end FurtherProofs.PropertyP.TwistedHalf
