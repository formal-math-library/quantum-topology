/-
Symmetries of the equation on a half, and the solutions which tend to a limit on the neck.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SignedHalf
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.UnionNumber

/-!
# Symmetries and representatives of the solutions

A symmetry of the equation on a half carries the solutions which tend to a connection on the neck to
the solutions which tend to its transform.  So it gives a bijection of their classes.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsSymmetry.mem_insertionsToward`: transforms of solutions.
* `FurtherProofs.PropertyP.TwistedHalf.IsSolutionSystem.exists_bijective`: the bijection.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter Function

noncomputable section

namespace FurtherProofs.PropertyP

section Forms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} {e : ι → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {w : M → ℍ[ℝ]} {A B : ι → M → ℍ[ℝ]}

/-- **Signed fields** carry equivalent connections to equivalent connections. -/
theorem IsSignedField.isGaugeEquivalent [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]
    (hq : ∀ g, q g ≠ 0) (hw : IsSignedField I q univ w) (h : IsGaugeEquivalent e q A B) :
    IsGaugeEquivalent e q (signedTransform e w A) (signedTransform e w B) := by
  obtain ⟨u, hu, rfl⟩ := h
  have h1 := hw.conj_mem_gaugeGroup hq hu
  refine ⟨_, h1, ?_⟩
  rw [← signedTransform_of_mem_gaugeGroup h1, ← signedTransform_of_mem_gaugeGroup hu,
    ← hw.signedTransform_mul (isSignedField_of_mem_gaugeGroup hq h1 univ),
    ← (isSignedField_of_mem_gaugeGroup hq hu univ).signedTransform_mul hw]
  congr 1
  funext x
  simp [← mul_assoc, hw.ne_zero x]

end Forms

section Asymptotic

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {M G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E' ∞ f univ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : ℝ × N → M} {B : Fin 4 → M → ℍ[ℝ]}
  {X Y : Fin 3 → N → ℍ[ℝ]}

/-- Equivalent limits on the neck. -/
theorem IsAsymptotic.of_isGaugeEquivalent (h : IsAsymptotic q hf R j B X)
    (hXY : IsGaugeEquivalent f q X Y) : IsAsymptotic q hf R j B Y := fun ε hε => by
  obtain ⟨v, hv, rfl⟩ := hXY
  obtain ⟨a, ha, h1⟩ := h ε hε
  refine ⟨a, ha, fun t ht => ⟨?_, (h1 t ht).energyDensity_le⟩⟩
  obtain ⟨w, hw, hwX⟩ := (h1 t ht).exists_gauge
  refine ⟨w * v, mul_mem hw hv, fun i y => (hwX i y).trans' (le_of_eq ?_)⟩
  rw [gaugeTransform_mul (hw.1.mdifferentiable (by simp)) (hv.1.mdifferentiable (by simp))
    (ne_zero_of_mem_gaugeGroup hw), ← signedTransform_of_mem_gaugeGroup hv,
    ← signedTransform_of_mem_gaugeGroup hv, signedTransform_sub, norm_mul, norm_mul, norm_inv,
    hv.2.1, inv_one, one_mul, mul_one]

end Asymptotic

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] {e : Fin 4 → (x : M) → TangentSpace I x} {G : Type*} [Group G] [MulAction G M]
  {q : G → ℍ[ℝ]} {τ : M → ℝ} {A B : Fin 4 → M → ℍ[ℝ]}

/-- Connections which agree far out have trivial ends or not. -/
theorem HasTrivialEnds.congr (h : HasTrivialEnds e q τ A) (hτ : Continuous τ) {r : ℝ}
    (hB : ∀ x, r < τ x → ∀ i, B i x = A i x) : HasTrivialEnds e q τ B := by
  obtain ⟨u, R, hu, h2, C, hC⟩ := h
  have h1 (x) (hx : max r R < τ x) : toForm (PropertyP.gaugeTransform e u B) x =
      toForm (PropertyP.gaugeTransform e u A) x := by
    ext i : 1
    rw [toForm_apply, toForm_apply, PropertyP.gaugeTransform, PropertyP.gaugeTransform,
      hB x ((le_max_left _ _).trans_lt hx)]
  have h3 : {x | max r R < τ x} ⊆ {x | R < τ x} := fun x (hx : max r R < τ x) =>
    (le_max_right r R).trans_lt hx
  refine ⟨u, max r R, fun x hx => hu x (h3 hx), (memLp_congr_ae (ae_restrict_of_forall_mem
    (isOpen_lt continuous_const hτ).measurableSet h1)).2
      (h2.mono_measure (Measure.restrict_mono h3 le_rfl)), C, fun x hx => ?_⟩
  rw [h1 x hx]
  exact hC x (h3 hx)

end Ends

namespace TwistedHalf

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {A : N → Matrix (Fin 4) (Fin 4) ℝ} {c : N → ℍ[ℝ]}
  {ι : Type*} {ϑ : Type}
  {L : TwistedHalf f A c} [MeasurableSpace L.toPiece] [BorelSpace L.toPiece]
  {P : Perturbation (I := 𝓡 4) L.toPiece.frame pairTwist}
  {C : Insertions L.toPiece.frame (Fin 2 → ℤˣ) ι ϑ ℂ} {w : L.toPiece → ℍ[ℝ]} {θ : N → ℍ[ℝ]}

/-- The inverse of a symmetry. -/
theorem IsSymmetry.inv (hw : L.IsSymmetry P C w) : L.IsSymmetry P C fun x => (w x)⁻¹ where
  isSignedField := hw.isSignedField.inv
  exists_norm_le := by
    obtain ⟨K, hK⟩ := hw.exists_norm_le
    refine ⟨K, fun i y => (hK i y).trans' (le_of_eq ?_)⟩
    have h1 := signedTransform_sub (e := L.toPiece.frame) (fun x => (w x)⁻¹)
      (signedTransform L.toPiece.frame w 0) 0 i y
    rw [hw.isSignedField.signedTransform_inv, Pi.zero_apply, Pi.zero_apply, zero_sub,
      sub_zero] at h1
    rw [← norm_neg, h1]
    simp [hw.isSignedField.norm_eq_one y]
  commutesWith D hD i x := by
    have h1 := hw.isSignedField.inv.isConnection L.toPiece.isTwist L.toPiece.isLocalFrameOn hD
    have h2 := hw.commutesWith h1 i x
    have h3 : signedTransform L.toPiece.frame w
        (signedTransform L.toPiece.frame (fun x => (w x)⁻¹) D) = D := by
      simpa using hw.isSignedField.inv.signedTransform_inv (e := L.toPiece.frame) D
    rw [h3] at h2
    rw [h2]
    simp [← mul_assoc, hw.isSignedField.ne_zero x]
  exists_isLocalGauge i := by
    obtain ⟨u, hu, hwu⟩ := hw.exists_isLocalGauge i
    exact ⟨_, hu.inv, fun y hy => (hwu y hy).imp (by rw [·]) fun h => by rw [h, inv_neg]⟩

variable [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [T2Space N] {hf : IsLocalFrameOn J E' ∞ f univ}
  [Fintype ϑ] (hw : L.IsSymmetry P C w) (hC : C.IsAdmissible P)
  (hθ : IsSignedField J pairTwist univ θ)
  (hwθ : ∀ t y, 0 < t → w (L.neck (t, y)) = θ y ∨ w (L.neck (t, y)) = -θ y)
include hw hC hθ hwθ

/-- **Transforms of solutions** with insertions which tend to a limit. -/
theorem IsSymmetry.mem_insertionsToward {X Y : Fin 3 → N → ℍ[ℝ]}
    (hXY : IsGaugeEquivalent f pairTwist (signedTransform f θ X) Y) {b : ℝ}
    {z : (Fin 4 → L.toPiece → ℍ[ℝ]) × (ι → L.toPiece)}
    (hz : z ∈ insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C X b) :
    (signedTransform L.toPiece.frame w z.1, z.2) ∈
      insertionsToward L.toPiece.isLocalFrameOn P hf A L.neck C Y b := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hz
  have ht := L.toPiece.isTwist
  have he := L.toPiece.isLocalFrameOn
  exact ⟨hw.isSignedField.isSolution ht he hw.commutesWith h1, hw.exists_norm_signedTransform_le h2,
    (h3.signedTransform L.isProductEnd hθ hwθ he ht hw.isSignedField h1.isConnection
      ).of_isGaugeEquivalent hXY,
    (hw.isSignedField.charge_signedTransform he h1.isConnection).trans h4, h5,
    hw.value_signedTransform hC h1.isConnection (fun i => hC.domain_subset i (h5 i)) h6⟩

/-- **The bijection of the classes of solutions** which a symmetry gives. -/
theorem IsSolutionSystem.exists_bijective [Fintype ι] {κ : Type*} {x : κ → Fin 3 → N → ℍ[ℝ]}
    {m : κ → ℝ} {a : ℝ} {F : κ → Finset ((Fin 4 → L.toPiece → ℍ[ℝ]) × (ι → L.toPiece))}
    (hF : L.IsSolutionSystem hf x m a P C F) {k k₀ : κ} (hm : m k = m k₀)
    (hX : IsGaugeEquivalent f pairTwist (signedTransform f θ (x k₀)) (x k)) :
    ∃ φ : F k → F k₀, Bijective φ ∧ ∀ z, IsGaugeEquivalent L.toPiece.frame pairTwist z.1.1
      (signedTransform L.toPiece.frame w (φ z).1.1) ∧ z.1.2 = (φ z).1.2 := by
  have hq := L.toPiece.isTwist.ne_zero
  have hw' := hw.isSignedField
  obtain ⟨h1, h2⟩ := hF k ((2 * (Fintype.card ι : ℝ) + a - m k₀) / 2) (by rw [hm]; ring)
  obtain ⟨h3, h4⟩ := hF k₀ ((2 * (Fintype.card ι : ℝ) + a - m k₀) / 2) (by ring)
  have hX' : IsGaugeEquivalent f pairTwist (signedTransform f (fun y => (θ y)⁻¹) (x k)) (x k₀) := by
    have h5 := hθ.inv.isGaugeEquivalent hq hX.symm
    rwa [hθ.signedTransform_inv] at h5
  have key (z : F k) := h4 _ (hw.inv.mem_insertionsToward hC hθ.inv (fun t y ht =>
    (hwθ t y ht).imp (by rw [·]) fun h => by rw [h, inv_neg]) hX' (h1 z.1 z.2))
  choose φ hφ using fun z => (key z).exists
  have hφ' (z : F k) : IsGaugeEquivalent L.toPiece.frame pairTwist z.1.1
      (signedTransform L.toPiece.frame w (φ z).1) := by
    have h5 := hw'.isGaugeEquivalent hq (hφ z).2.1
    have h6 := hw'.inv.signedTransform_inv (e := L.toPiece.frame) z.1.1
    simp only [inv_inv] at h6
    rwa [h6] at h5
  refine ⟨fun z => ⟨φ z, (hφ z).1⟩, ⟨fun z z' hz => ?_, fun y => ?_⟩, fun z =>
    ⟨hφ' z, (hφ z).2.2⟩⟩
  · have h5 : φ z = φ z' := congrArg Subtype.val hz
    exact Subtype.ext ((h2 z.1 (h1 z.1 z.2)).unique ⟨z.2, .refl _, rfl⟩
      ⟨z'.2, (hφ' z).trans (h5 ▸ (hφ' z').symm), (hφ z).2.2.trans (h5 ▸ (hφ z').2.2.symm)⟩)
  · obtain ⟨z, hz, hz1, hz2⟩ := (h2 _ (hw.mem_insertionsToward hC hθ hwθ hX (h3 y.1 y.2))).exists
    have h5 := hw'.inv.isGaugeEquivalent hq (hz1.trans (hφ' ⟨z, hz⟩))
    rw [hw'.signedTransform_inv, hw'.signedTransform_inv] at h5
    exact ⟨⟨z, hz⟩, Subtype.ext ((h4 y.1 (h3 y.1 y.2)).unique
      ⟨(hφ ⟨z, hz⟩).1, h5, hz2.trans (hφ ⟨z, hz⟩).2.2⟩ ⟨y.2, .refl _, rfl⟩)⟩

end TwistedHalf

end FurtherProofs.PropertyP
