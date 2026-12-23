/-
All pairs of solutions on the halves of a twisted space which fit together.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.ReversedTerm
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GaugeSign
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.GluingFamily
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.HalfConvergence
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.MatchedForms
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.RegularHalf

/-!
# Pairs of solutions with the same limit

Regular solutions on both halves of a twisted space, which tend to the same critical point on the
neck up to gauge transformations, have transforms with the same limit.  The ways to identify the
limits are given by signs on the components of the neck, up to signs which come from the halves.

## Main definition

* `FurtherProofs.PropertyP.TwistedHalf.HasRegularLimit`: regular solutions with a limit.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsUnion.exists_hasRegularLimit`: pairs of solutions.
* `FurtherProofs.PropertyP.TwistedHalf.exists_isGluingFamily`: all pairs.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {hf : IsLocalFrameOn J E' ∞ f univ} {κ κ' : Type*} {ϑ : Type} [Fintype ϑ]
  {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- The solution `B` with insertions at the points `p` is regular, and on the neck it tends to the
connection `ξ`, which is there the connection `β` on the slices. -/
structure HasRegularLimit (L : TwistedHalf f A c) [MeasurableSpace L.toPiece]
    [BorelSpace L.toPiece] (P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist)
    (C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ) (β : Fin 3 → N → ℍ[ℝ])
    (ξ B : Fin 4 → L.toPiece → ℍ[ℝ]) (p : ι → L.toPiece) : Prop where
  isRegularToward : IsRegularToward L.toPiece.isLocalFrameOn P C L.neckTime ξ B p
  hasExpLimit : HasExpLimit L.neckTime A L.neck B β
  isConstantAt (t : ℝ) : 1 ≤ t → IsConstantAt A L.neck ξ β t

variable {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {S : SliceTerm hf pairTwist} {x : κ → Fin 3 → N → ℍ[ℝ]}
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {β : Fin 3 → N → ℍ[ℝ]}
  {ξ B : Fin 4 → L.toPiece → ℍ[ℝ]} {p : ι → L.toPiece}

/-- **Limits of regular solutions**, after a gauge transformation. -/
theorem exists_hasRegularLimit [T2Space N]
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (hC : C.IsAdmissible P) {k : κ} {b : ℝ} {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (ι → L.toPiece)}
    (hz : z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b)
    (hreg : IsRegularInsertion L.toPiece.isLocalFrameOn P C z.1 z.2) :
    ∃ w ∈ gaugeGroup J pairTwist, ∃ ξ B, IsGaugeEquivalent L.toPiece.frame pairTwist z.1 B ∧
      L.HasRegularLimit P C (gaugeTransform f w (x k)) ξ B z.2 := by
  obtain ⟨w, hw, ξ, B, h1, h2, h3, h4⟩ := hL.exists_isRegularToward hC hz hreg
  exact ⟨w, hw, ξ, B, h1, h4, h2, h3⟩

/-- **Regular solutions with other limits.** -/
theorem HasRegularLimit.exists_gaugeTransform (h : L.HasRegularLimit P C β ξ B p)
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (hC : C.IsAdmissible P) (hβ : IsConnection J pairTwist β) {u : L.toPiece → ℍ[ℝ]}
    (hu : u ∈ gaugeGroup (𝓡 4) pairTwist) {v : N → ℍ[ℝ]} (hv : v ∈ gaugeGroup J pairTwist)
    (huv : ∀ t y, 1 ≤ t → u (L.neck (t, y)) = v y) :
    ∃ u' ∈ gaugeGroup (𝓡 4) pairTwist, (∀ t y, 1 ≤ t → u' (L.neck (t, y)) = v y) ∧
      L.HasRegularLimit P C (gaugeTransform f v β) (gaugeTransform L.toPiece.frame u' ξ)
        (gaugeTransform L.toPiece.frame u' B) p := by
  have hs := L.isNeckTimeFunction.contMDiff.continuous
  have hB := h.isRegularToward.isSolution.isConnection
  obtain ⟨u', hu', huv', h1⟩ := hL.exists_isRegularToward_gaugeTransform hC h.isRegularToward hβ
    h.hasExpLimit hu hv huv
  exact ⟨u', hu', huv', h1, h.hasExpLimit.gaugeTransform L.isProductEnd L.toPiece.isLocalFrameOn hf
    L.toPiece.isTwist hL.isTwist_slice hs hB hβ hu' hv huv', fun t ht =>
      L.isProductEnd.isConstantAt_gaugeTransform L.toPiece.isLocalFrameOn L.toPiece.isTwist hs
        h.isRegularToward.hasEndLimit.isConnection h.isConstantAt hu' hv huv' ht⟩

variable {R : TwistedHalf (fun i y => -f i y) (fun y => -A y) c} [MeasurableSpace R.toPiece]
  [BorelSpace R.toPiece] {hf' : IsLocalFrameOn J E' ∞ (fun i y => -f i y) univ}
  {S' : SliceTerm hf' pairTwist} {x' : κ' → Fin 3 → N → ℍ[ℝ]}
  {P' : Perturbation (I := 𝓡 4) R.toPiece.frame pairTwist}
  {C' : Insertions R.toPiece.frame (Fin 2 → ℤˣ) ι' ϑ ℂ}
  {η B' : Fin 4 → R.toPiece → ℍ[ℝ]} {p' : ι' → R.toPiece} {X : TwistedSpace}
  {i : OpenPartialHomeomorph L.toPiece X} {k : OpenPartialHomeomorph R.toPiece X} {T : ℝ}
  {w₁ w₂ : N → ℍ[ℝ]}

/-- **Pairs of regular solutions.**  Regular solutions on both halves, which tend to transforms of
the same connection on the neck, have transforms with the same limit, one for each way `γ` to
identify the limits. -/
theorem IsUnion.exists_hasRegularLimit (h : L.IsUnion R X i k T) (hX : X.IsConnected)
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (hR : IsQuietHalf R.toPiece.isLocalFrameOn P' R.time R.neckTime R.endTime S' x'
      (fun y => -A y) R.neck) (hC : C.IsAdmissible P) (hC' : C'.IsAdmissible P')
    (hβ : IsConnection J pairTwist β) (hw₁ : w₁ ∈ gaugeGroup J pairTwist)
    (hw₂ : w₂ ∈ gaugeGroup J pairTwist)
    (hB : L.HasRegularLimit P C (gaugeTransform f w₁ β) ξ B p)
    (hB' : R.HasRegularLimit P' C' (-gaugeTransform f w₂ β) η B' p') {γ : N → ℤˣ}
    (hγ : γ ∈ signFunctions N) :
    ∃ u ∈ gaugeGroup (𝓡 4) pairTwist, ∃ v ∈ gaugeGroup (𝓡 4) pairTwist,
      (∀ t t' y, 1 ≤ t → 1 ≤ t' → w₁ y * u (L.neck (t, y)) =
        ((γ y : ℤ) : ℝ) • (w₂ y * v (R.neck (t', y)))) ∧ ∃ w ∈ gaugeGroup J pairTwist,
      L.HasRegularLimit P C (gaugeTransform f w β) (gaugeTransform L.toPiece.frame u ξ)
        (gaugeTransform L.toPiece.frame u B) p ∧
      R.HasRegularLimit P' C' (-gaugeTransform f w β) (gaugeTransform R.toPiece.frame v η)
        (gaugeTransform R.toPiece.frame v B') p' := by
  have ht := hL.isTwist_slice
  have hg := mul_mem (inv_mem_gaugeGroup hw₁) (sign_smul_mem_gaugeGroup hγ hw₂)
  obtain ⟨u, hu, v, hv, w, hw, huv⟩ := h.exists_eq_mul hX hg
  obtain ⟨u', hu', huw, h1⟩ := hB.exists_gaugeTransform hL hC (hβ.gaugeTransform ht hf hw₁) hu
    (mul_mem hg hw) fun t y ht => (huv t y ht).1
  obtain ⟨v', hv', hvw, h2⟩ := hB'.exists_gaugeTransform hR hC'
    (IsConnection.neg (hβ.gaugeTransform ht hf hw₂)) hv hw fun t y ht => (huv t y ht).2
  have hmul : ∀ {w₂ : N → ℍ[ℝ]}, w₂ ∈ gaugeGroup J pairTwist → ∀ {w}, w ∈ gaugeGroup J pairTwist →
      gaugeTransform f w (gaugeTransform f w₂ β) = gaugeTransform f (w₂ * w) β := fun hw₂ w hw =>
    (gaugeTransform_mul (hw₂.1.mdifferentiable (by simp)) (hw.1.mdifferentiable (by simp))
      (ne_zero_of_mem_gaugeGroup hw₂) _).symm
  have hw : w₁ * ((fun y => (w₁ y)⁻¹) * (fun y => ((γ y : ℤ) : ℝ) • w₂ y) * w) =
      fun y => ((γ y : ℤ) : ℝ) • (w₂ * w) y := by
    funext y
    simp [← mul_assoc, mul_inv_cancel₀ (ne_zero_of_mem_gaugeGroup hw₁ y)]
  refine ⟨u', hu', v', hv', fun t t' y ht ht' => ?_, w₂ * w, mul_mem hw₂ ‹_›, ?_, ?_⟩
  · rw [huw t y ht, hvw t' y ht']
    exact congrFun hw y
  · rw [hmul hw₁ (mul_mem hg ‹_›), hw, gaugeTransform_sign_smul hγ.1] at h1
    exact h1
  · rw [gaugeTransform_neg_frame, hmul hw₂ ‹_›] at h2
    exact h2

omit [J.Boundaryless] [CompactSpace N] in
/-- **Equivalent pairs** of transforms differ by signs which come from the halves. -/
theorem exists_signFunction_eq_mul
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (hR : IsQuietHalf R.toPiece.isLocalFrameOn P' R.time R.neckTime R.endTime S' x'
      (fun y => -A y) R.neck) (hB : ∃ K, HasGap (I := 𝓡 4) L.toPiece.frame pairTwist B K)
    (hB' : ∃ K, HasGap (I := 𝓡 4) R.toPiece.frame pairTwist B' K)
    (hw₂ : w₂ ∈ gaugeGroup J pairTwist) {γ γ' : N → ℤˣ}
    {u u' g : L.toPiece → ℍ[ℝ]} {v v' h : R.toPiece → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 4) pairTwist)
    (hu' : u' ∈ gaugeGroup (𝓡 4) pairTwist) (hg : g ∈ gaugeGroup (𝓡 4) pairTwist)
    (hv : v ∈ gaugeGroup (𝓡 4) pairTwist) (hv' : v' ∈ gaugeGroup (𝓡 4) pairTwist)
    (hh : h ∈ gaugeGroup (𝓡 4) pairTwist)
    (huv : ∀ t t' y, 1 ≤ t → 1 ≤ t' → w₁ y * u (L.neck (t, y)) =
      ((γ y : ℤ) : ℝ) • (w₂ y * v (R.neck (t', y))))
    (huv' : ∀ t t' y, 1 ≤ t → 1 ≤ t' → w₁ y * u' (L.neck (t, y)) =
      ((γ' y : ℤ) : ℝ) • (w₂ y * v' (R.neck (t', y))))
    (hgB : gaugeTransform L.toPiece.frame g (gaugeTransform L.toPiece.frame u B) =
      gaugeTransform L.toPiece.frame u' B)
    (hhB : gaugeTransform R.toPiece.frame h (gaugeTransform R.toPiece.frame v B') =
      gaugeTransform R.toPiece.frame v' B')
    (hgh : ∃ t₀, ∀ t ≥ t₀, ∀ y, ‖g (L.neck (t, y)) - h (R.neck (t, y))‖ ≤ 1) :
    ∃ α ∈ signFunctions L.toPiece, ∃ β ∈ signFunctions R.toPiece,
      ∀ y, γ y = α (L.neck (1, y)) * β (R.neck (1, y)) * γ' y := by
  obtain ⟨χ, hχ⟩ := hL.exists_isSlowCutoff
  obtain ⟨χ', hχ'⟩ := hR.exists_isSlowCutoff
  obtain ⟨K, hB⟩ := hB
  obtain ⟨K', hB'⟩ := hB'
  obtain ⟨α, hα, hα'⟩ := hB.exists_sign_smul_eq L.toPiece.isLocalFrameOn L.toPiece.isTwist hχ hu hu'
    hg hgB
  obtain ⟨β, hβ, hβ'⟩ := hB'.exists_sign_smul_eq R.toPiece.isLocalFrameOn R.toPiece.isTwist hχ' hv
    hv' hh hhB
  obtain ⟨t₀, ht₀⟩ := hgh
  refine ⟨α, hα, β, hβ, fun y => ?_⟩
  set t := max t₀ 1
  have ht : 1 ≤ t := le_max_right _ _
  rw [← L.apply_neck_eq hα.1 (one_pos.trans_le ht), ← R.apply_neck_eq hβ.1 (one_pos.trans_le ht)]
  set a := L.neck (t, y)
  set b := R.neck (t, y)
  have h1 := ht₀ t (le_max_left _ _) y
  have h2 : ((α a : ℤ) : ℝ) • ((γ' y : ℤ) : ℝ) • (w₂ y * v' b) =
      ((γ y : ℤ) : ℝ) • (w₂ y * v b * g a) := by
    rw [← huv' t t y ht ht, ← mul_smul_comm, ← hα' a, ← mul_assoc, huv t t y ht ht, smul_mul_assoc]
  have h3 : ((β b : ℤ) : ℝ) • (w₂ y * v' b) = w₂ y * v b * h b := by
    rw [← mul_smul_comm, ← hβ' b, mul_assoc]
  have h4 : (((α a : ℤ) : ℝ) * ((γ' y : ℤ) : ℝ) - ((γ y : ℤ) : ℝ) * ((β b : ℤ) : ℝ)) •
      (w₂ y * v' b) = ((γ y : ℤ) : ℝ) • (w₂ y * v b * (g a - h b)) := by
    rw [sub_smul, mul_smul, h2, mul_smul, h3, mul_sub, smul_sub]
  have h5 := congrArg norm h4
  have h6 : ‖((γ y : ℤ) : ℝ)‖ = 1 := by
    rcases Int.units_eq_one_or (γ y) with h | h <;> simp [h]
  rw [norm_smul, norm_smul, h6, norm_mul, norm_mul, norm_mul, hw₂.2.1, hv'.2.1, hv.2.1, one_mul,
    mul_one, one_mul, one_mul] at h5
  have h7 := h5.trans_le h1
  rw [Real.norm_eq_abs] at h7
  exact (by decide : ∀ a b c d : ℤˣ, |(a * d - c * b : ℤ)| ≤ 1 → c = a * b * d) _ _ _ _
    (by exact_mod_cast h7)

variable [T2Space N]

omit [Fintype ι] in
/-- **Equivalent solutions** have the same limit. -/
theorem eq_of_isGaugeEquivalent
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (hx : ∀ k k', IsGaugeEquivalent f pairTwist (x k) (x k') → k = k') {k k' : κ} {b b' : ℝ}
    {z z' : (Fin 4 → L.toPiece → ℍ[ℝ]) × (ι → L.toPiece)}
    (hz : z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b)
    (hz' : z' ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k') b')
    (h : IsGaugeEquivalent L.toPiece.frame pairTwist z.1 z'.1) : k = k' := by
  obtain ⟨g, hg, h⟩ := h
  have h1 := IsAsymptotic.gaugeTransform L.isProductEnd L.toPiece.isLocalFrameOn L.toPiece.isTwist
    hz.2.2.1 hz.1.isConnection hg
  rw [h] at h1
  exact hx _ _ (L.isProductEnd.isGaugeEquivalent_of_isNear hf L.toPiece.isLocalFrameOn
    L.toPiece.isTwist hL.isTwist_slice L.isNeckTimeFunction.contMDiff.continuous.measurable
    hz'.1.isConnection hz'.1.isConnection (.refl _) (hL.isQuietSystem.isCritical k).1
    (hL.isQuietSystem.isCritical k').1 h1 hz'.2.2.1)

variable {m : κ → ℝ} {a₁ a₂ : ℝ} {F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (ι → L.toPiece))}
  {G : κ → Finset ((Fin 4 → R.toPiece → ℍ[ℝ]) × (ι' → R.toPiece))}
  {ξ₁ B₁ : ∀ k, F k → Fin 4 → L.toPiece → ℍ[ℝ]} {ξ₂ B₂ : ∀ k, G k → Fin 4 → R.toPiece → ℍ[ℝ]}

/-- **All pairs of solutions which fit together.** -/
theorem exists_isGluingFamily [Nonempty N] (h : L.IsUnion R X i k T) (hX : X.IsConnected)
    (hx : ∀ k k', IsGaugeEquivalent f pairTwist (x k) (x k') → k = k')
    (hL : IsQuietHalf L.toPiece.isLocalFrameOn P L.time L.neckTime L.endTime S x A L.neck)
    (hR : IsQuietHalf R.toPiece.isLocalFrameOn P' R.time R.neckTime R.endTime S' (fun k => -x k)
      (fun y => -A y) R.neck) (hC : C.IsAdmissible P) (hC' : C'.IsAdmissible P')
    (hF : ∀ k b, 2 * b + m k - a₁ = 2 * (Fintype.card ι : ℝ) →
      (∀ z ∈ F k, z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b) ∧
      ∀ z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C (x k) b,
        ∃! w, w ∈ F k ∧ IsGaugeEquivalent L.toPiece.frame pairTwist z.1 w.1 ∧ z.2 = w.2)
    (hG : ∀ k b, 2 * b - m k - a₂ = 2 * (Fintype.card ι' : ℝ) →
      (∀ z ∈ G k, z ∈ insertionsToward R.toPiece.isLocalFrameOn P' hf' (fun y => -A y) R.neck C'
        (-x k) b) ∧
      ∀ z ∈ insertionsToward R.toPiece.isLocalFrameOn P' hf' (fun y => -A y) R.neck C' (-x k) b,
        ∃! w, w ∈ G k ∧ IsGaugeEquivalent R.toPiece.frame pairTwist z.1 w.1 ∧ z.2 = w.2)
    {w₁ : ∀ k, F k → N → ℍ[ℝ]} {w₂ : ∀ k, G k → N → ℍ[ℝ]}
    (hw₁ : ∀ k a, w₁ k a ∈ gaugeGroup J pairTwist) (hw₂ : ∀ k b, w₂ k b ∈ gaugeGroup J pairTwist)
    (hB₁ : ∀ k a, IsGaugeEquivalent L.toPiece.frame pairTwist a.1.1 (B₁ k a) ∧
      L.HasRegularLimit P C (gaugeTransform f (w₁ k a) (x k)) (ξ₁ k a) (B₁ k a) a.1.2)
    (hB₂ : ∀ k b, IsGaugeEquivalent R.toPiece.frame pairTwist b.1.1 (B₂ k b) ∧
      R.HasRegularLimit P' C' (-gaugeTransform f (w₂ k b) (x k)) (ξ₂ k b) (B₂ k b) b.1.2) :
    ∃ (Γ : Finset (N → ℤˣ)) (u : (Σ k, F k × G k × Γ) → L.toPiece → ℍ[ℝ])
      (v : (Σ k, F k × G k × Γ) → R.toPiece → ℍ[ℝ]) (w : (Σ k, F k × G k × Γ) → N → ℍ[ℝ]),
      ↑Γ ⊆ (signFunctions N : Set (N → ℤˣ)) ∧
      Γ.card * Nat.card (signFunctions L.toPiece) * Nat.card (signFunctions R.toPiece) =
        2 * Nat.card (signFunctions N) ∧
      (∀ j, u j ∈ gaugeGroup (𝓡 4) pairTwist ∧ v j ∈ gaugeGroup (𝓡 4) pairTwist ∧
        ∀ t t' y, 1 ≤ t → 1 ≤ t' → w₁ j.1 j.2.1 y * u j (L.neck (t, y)) =
          ((j.2.2.2.1 y : ℤ) : ℝ) • (w₂ j.1 j.2.2.1 y * v j (R.neck (t', y)))) ∧
      (∀ j, w j ∈ gaugeGroup J pairTwist ∧ L.HasRegularLimit P C (gaugeTransform f (w j) (x j.1))
          (gaugeTransform L.toPiece.frame (u j) (ξ₁ j.1 j.2.1))
          (gaugeTransform L.toPiece.frame (u j) (B₁ j.1 j.2.1)) j.2.1.1.2 ∧
        R.HasRegularLimit P' C' (-gaugeTransform f (w j) (x j.1))
          (gaugeTransform R.toPiece.frame (v j) (ξ₂ j.1 j.2.2.1))
          (gaugeTransform R.toPiece.frame (v j) (B₂ j.1 j.2.2.1)) j.2.2.1.1.2) ∧
      L.IsGluingFamily R hf hf' x m a₁ a₂ P P' C C'
        (fun j => gaugeTransform L.toPiece.frame (u j) (ξ₁ j.1 j.2.1))
        (fun j => gaugeTransform L.toPiece.frame (u j) (B₁ j.1 j.2.1)) (fun j => j.2.1.1.2)
        (fun j => gaugeTransform R.toPiece.frame (v j) (ξ₂ j.1 j.2.2.1))
        (fun j => gaugeTransform R.toPiece.frame (v j) (B₂ j.1 j.2.2.1)) fun j => j.2.2.1.1.2 := by
  obtain ⟨-, -, -, Γ, hΓ, hΓ', hcard⟩ := h.exists_finset_signFunctions hX
  choose u hu v hv huv w hw hξ hη using fun j : Σ k, F k × G k × Γ =>
    h.exists_hasRegularLimit hX hL hR hC hC' (hL.isQuietSystem.isCritical j.1).1 (hw₁ j.1 j.2.1)
      (hw₂ j.1 j.2.2.1) (hB₁ j.1 j.2.1).2 (hB₂ j.1 j.2.2.1).2 (hΓ j.2.2.2.2)
  refine ⟨Γ, u, v, w, hΓ, hcard, fun j => ⟨hu j, hv j, huv j⟩, fun j => ⟨hw j, hξ j, hη j⟩,
    fun j => (hξ j).isRegularToward, fun j => (hη j).isRegularToward, fun j n t t' y ht ht' => ?_,
    ?_, ?_⟩
  · rw [L.isProductEnd.isProductPart.apply_eq_of_isConstantAt ((hξ j).isConstantAt t ht),
      R.isProductEnd.isProductPart.apply_eq_of_isConstantAt ((hη j).isConstantAt t' ht')]
    simp
  · rintro ⟨k, a, b, γ⟩ ⟨k', a', b', γ'⟩ g h hg hh hga hhb hp hp' hgh
    dsimp only at hga hhb hp hp'
    have hF' := fun k => hF k ((2 * (Fintype.card ι : ℝ) + a₁ - m k) / 2) (by ring)
    have hG' := fun k => hG k ((2 * (Fintype.card ι' : ℝ) + a₂ + m k) / 2) (by ring)
    have h1 : IsGaugeEquivalent L.toPiece.frame pairTwist a.1.1 a'.1.1 :=
      (hB₁ k a).1.trans (.trans ⟨_, hu _, rfl⟩ (.trans ⟨g, hg, hga⟩
        (.trans (.symm ⟨_, hu _, rfl⟩) (hB₁ k' a').1.symm)))
    have h2 : IsGaugeEquivalent R.toPiece.frame pairTwist b.1.1 b'.1.1 :=
      (hB₂ k b).1.trans (.trans ⟨_, hv _, rfl⟩ (.trans ⟨h, hh, hhb⟩
        (.trans (.symm ⟨_, hv _, rfl⟩) (hB₂ k' b').1.symm)))
    obtain rfl := eq_of_isGaugeEquivalent hL hx ((hF' k).1 _ a.2) ((hF' k').1 _ a'.2) h1
    obtain rfl : a = a' := Subtype.ext (((hF' k).2 _ ((hF' k).1 _ a.2)).unique
      ⟨a.2, .refl _, rfl⟩ ⟨a'.2, h1, hp⟩)
    obtain rfl : b = b' := Subtype.ext (((hG' k).2 _ ((hG' k).1 _ b.2)).unique
      ⟨b.2, .refl _, rfl⟩ ⟨b'.2, h2, hp'⟩)
    obtain ⟨α, hα, β, hβ, h3⟩ := exists_signFunction_eq_mul hL hR
      (hB₁ k a).2.isRegularToward.exists_hasGap (hB₂ k b).2.isRegularToward.exists_hasGap
      (hw₂ k b) (hu _) (hu _) hg (hv _) (hv _) hh (huv ⟨k, a, b, γ⟩) (huv ⟨k, a, b, γ'⟩) hga hhb
      (hgh 1 one_pos)
    obtain rfl : γ = γ' := Subtype.ext ((hΓ' γ.1 (hΓ γ.2)).unique
      ⟨γ.2, 1, one_mem _, 1, one_mem _, by simp⟩ ⟨γ'.2, α, hα, β, hβ, h3⟩)
    rfl
  · intro k b₁ b₂ z₁ z₂ h1 h2 hz₁ hz₂
    obtain ⟨a, ⟨haF, ha, hap⟩, -⟩ := (hF k b₁ h1).2 z₁ hz₁
    obtain ⟨b, ⟨hbG, hb, hbp⟩, -⟩ := (hG k b₂ h2).2 z₂ hz₂
    refine ⟨B₁ k ⟨a, haF⟩, B₂ k ⟨b, hbG⟩, w₁ k ⟨a, haF⟩, w₂ k ⟨b, hbG⟩, ha.trans (hB₁ k ⟨a, haF⟩).1,
      hb.trans (hB₂ k ⟨b, hbG⟩).1, hw₁ _ _, hw₂ _ _, (hB₁ k ⟨a, haF⟩).2.hasExpLimit.hasFormLimit,
      (hB₂ k ⟨b, hbG⟩).2.hasExpLimit.hasFormLimit, fun γ hγ => ?_⟩
    obtain ⟨γ', ⟨hγ', α, hα, β, hβ, h3⟩, -⟩ := hΓ' γ hγ
    set j : Σ k, F k × G k × Γ := ⟨k, ⟨a, haF⟩, ⟨b, hbG⟩, ⟨γ', hγ'⟩⟩ with hj
    refine ⟨j, _, sign_smul_mem_gaugeGroup hα (hu j), _, sign_smul_mem_gaugeGroup hβ (hv j),
      fun t t' y ht ht' => ?_, (gaugeTransform_sign_smul hα.1 _ _).symm,
      (gaugeTransform_sign_smul hβ.1 _ _).symm, hap.symm, hbp.symm⟩
    rw [mul_smul_comm, mul_smul_comm, huv j t t' y ht ht', smul_smul, smul_smul, h3,
      L.apply_neck_eq hα.1 (one_pos.trans_le ht), R.apply_neck_eq hβ.1 (one_pos.trans_le ht')]
    have h4 : ((β (R.neck (1, y)) : ℤ) : ℝ) * ((β (R.neck (1, y)) : ℤ) : ℝ) = 1 := by
      exact_mod_cast Int.units_coe_mul_self (β (R.neck (1, y)))
    congr 1
    push_cast
    linear_combination -((α (L.neck (1, y)) : ℤ) : ℝ) * ((γ' y : ℤ) : ℝ) * h4

end FurtherProofs.PropertyP.TwistedHalf
