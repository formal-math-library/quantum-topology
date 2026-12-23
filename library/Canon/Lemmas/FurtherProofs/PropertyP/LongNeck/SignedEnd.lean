/-
Transforms by functions which are defined up to sign on product ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.FormLimit
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.SignedSolution

/-!
# Signed fields on product ends

Let a signed field on a product end not depend on the time, up to signs.  Then the limit of the
transform of a connection is the transform of its limit by the signed field on the slices.

## Main results

* `FurtherProofs.PropertyP.IsProductEnd.signedTransform_sub_eq`: the distance from the limit.
* `FurtherProofs.PropertyP.IsAsymptotic.signedTransform`: limits of transforms.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal NNReal
open Set Manifold Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x} {τ : M → ℝ}
  {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M} {w : M → ℍ[ℝ]}
  {θ : N → ℍ[ℝ]} (h : IsProductEnd G f e τ R j) (hθ : IsSignedField J q univ θ)
  (hwθ : ∀ t y, 0 < t → w (j (t, y)) = θ y ∨ w (j (t, y)) = -θ y)
include h hθ hwθ

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The transform on the end. -/
theorem IsProductEnd.signedTransform_eq (A : Fin 4 → M → ℍ[ℝ]) {t : ℝ} (ht : 0 < t) (y : N)
    (i : Fin 4) : signedTransform e w A i (j (t, y)) = (θ y)⁻¹ * A i (j (t, y)) * θ y +
      ∑ l : Fin 3, R y l.succ i • signedTransform f θ 0 l y := by
  obtain ⟨v, hv, hv1, hθv, hA⟩ := hθ.exists_eventuallyEq (e := f) y
  have h0 : ∀ z, v z ≠ 0 := fun z => norm_ne_zero_iff.1 (by simp [hv1])
  have hp := h.mem_source (p := (t, y)) ht
  have hx : j (t, y) ∈ j.target := j.map_source hp
  have hs : ContinuousAt (fun z => (j.symm z).2) (j (t, y)) :=
    continuousAt_snd.comp (j.continuousAt_symm hx)
  have hy : (j.symm (j (t, y))).2 = y := by rw [j.left_inv hp]
  rw [PropertyP.signedTransform_eq (u := fun z => v (j.symm z).2)
    (hv.continuous.continuousAt.comp hs) (h0 _), h.gaugeTransform_eq_add hv (w := 1)
      (by rwa [h.height (t, y) ht]) (.of_forall fun z => (one_mul _).symm) mdifferentiableAt_const
        one_ne_zero, gaugeTransform_one, hy]
  · have h1 : ∀ l, signedTransform f θ 0 l y = (v y)⁻¹ * frameDeriv f l v y := fun l => by
      rw [(hA 0 l).eq_of_nhds, gaugeTransform, Pi.zero_apply, Pi.zero_apply, mul_zero, zero_mul,
        zero_add]
    simp only [h1, Finset.mul_sum, mul_smul_comm]
    rcases hθv.self_of_nhds with h2 | h2 <;> simp [h2, inv_neg]
  · have h1 : Tendsto (fun z => (j.symm z).2) (𝓝 (j (t, y))) (𝓝 y) := by
      simpa only [ContinuousAt, hy] using hs
    filter_upwards [h1.eventually hθv, j.open_target.mem_nhds hx] with z hz hz'
    have h2 : 0 < (j.symm z).1 := (h.source_eq.subset (j.map_target hz')).1
    have h3 := hwθ _ (j.symm z).2 h2
    rw [Prod.mk.eta, j.right_inv hz'] at h3
    rcases h3 with h3 | h3 <;> rcases hz with hz | hz <;> simp [h3, hz]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- **The distance of the transform from the transform of the limit.** -/
theorem IsProductEnd.signedTransform_sub_eq (A : Fin 4 → M → ℍ[ℝ]) (β : Fin 3 → N → ℍ[ℝ]) {t : ℝ}
    (ht : 0 < t) (y : N) (i : Fin 4) : signedTransform e w A i (j (t, y)) -
      ∑ l : Fin 3, R y l.succ i • signedTransform f θ β l y =
        (θ y)⁻¹ * (A i (j (t, y)) - ∑ l : Fin 3, R y l.succ i • β l y) * θ y := by
  have h1 : ∀ l, signedTransform f θ β l y = (θ y)⁻¹ * β l y * θ y + signedTransform f θ 0 l y :=
    fun l => by
      have h2 := signedTransform_sub (e := f) θ β 0 l y
      rw [Pi.zero_apply, Pi.zero_apply, sub_zero] at h2
      rw [← h2, sub_add_cancel]
  simp only [h.signedTransform_eq hθ hwθ A ht y i, h1, smul_add, Finset.sum_add_distrib,
    mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Exponential limits of transforms. -/
theorem HasExpLimit.signedTransform {A : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]}
    (hA : HasExpLimit τ R j A β) :
    HasExpLimit τ R j (signedTransform e w A) (signedTransform f θ β) := by
  obtain ⟨δ, hδ, K, hK⟩ := hA
  refine ⟨δ, hδ, K, fun x hx i => (hK x hx i).trans' (le_of_eq ?_)⟩
  have hx0 : 0 < τ x := one_pos.trans_le hx
  obtain ⟨y, hy⟩ := h.exists_eq hx0
  have hy' : j.symm x = (τ x, y) := by
    conv_lhs => rw [← hy, j.left_inv (h.mem_source (p := (τ x, y)) hx0)]
  have h1 := h.signedTransform_sub_eq hθ hwθ A β hx0 y i
  rw [hy] at h1
  rw [hy', h1, norm_mul, norm_mul, norm_inv, hθ.norm_eq_one, inv_one, one_mul, mul_one]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- Transforms of constant forms. -/
theorem IsConstantAt.signedTransform {X : Fin 4 → M → ℍ[ℝ]} {β : Fin 3 → N → ℍ[ℝ]} {t : ℝ}
    (ht : 0 < t) (hX : IsConstantAt R j X β t) :
    IsConstantAt R j (signedTransform e w X) (signedTransform f θ β) t :=
  h.isProductPart.isConstantAt_of_apply_eq fun y i => by
    have h1 := h.signedTransform_sub_eq hθ hwθ X β ht y i
    rwa [h.isProductPart.apply_eq_of_isConstantAt hX y i, sub_self, mul_zero, zero_mul,
      sub_eq_zero] at h1

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- The slices of the transform. -/
theorem IsProductEnd.productForm_signedTransform (A : Fin 4 → M → ℍ[ℝ]) {t : ℝ} (ht : 0 < t)
    (y : N) (i : Fin 3) : productForm R j (signedTransform e w A) i.succ (t, y) =
      signedTransform f θ (fun i y => productForm R j A i.succ (t, y)) i y := by
  have h1 := signedTransform_sub (e := f) θ (fun i y => productForm R j A i.succ (t, y)) 0 i y
  rw [Pi.zero_apply, Pi.zero_apply, sub_zero, sub_eq_iff_eq_add] at h1
  have h2 : ∑ k, R y i.succ k • ∑ l : Fin 3, R y l.succ k • signedTransform f θ 0 l y =
      signedTransform f θ 0 i y := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, sum_row_mul_row (h.turn_mem y), Fin.succ_inj, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  rw [h1, ← h2]
  simp only [productForm, h.signedTransform_eq hθ hwθ A ht y, smul_add, Finset.sum_add_distrib,
    Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]

/-- **Limits of transforms** on late slices. -/
theorem IsAsymptotic.signedTransform [SigmaCompactSpace M] [BoundarylessManifold I M]
    {hf : IsLocalFrameOn J E' ∞ f univ} (he : IsLocalFrameOn I E ∞ e univ) (ht : IsTwist e q)
    (hw : IsSignedField I q univ w) {A : Fin 4 → M → ℍ[ℝ]} {X : Fin 3 → N → ℍ[ℝ]}
    (hA : IsConnection I q A) (hX : IsAsymptotic q hf R j A X) :
    IsAsymptotic q hf R j (signedTransform e w A) (signedTransform f θ X) := fun ε hε => by
  obtain ⟨a, ha, h1⟩ := hX ε hε
  refine ⟨a, ha, fun t hta => ⟨?_, fun y => ?_⟩⟩
  · obtain ⟨v, hv, hvX⟩ := (h1 t hta).exists_gauge
    have hv' := hθ.conj_mem_gaugeGroup ht.ne_zero hv
    refine ⟨_, hv', fun i y => ?_⟩
    have h2 : θ * (fun y => (θ y)⁻¹ * v y * θ y) = v * θ := funext fun y => by
      simp [← mul_assoc, hθ.ne_zero y]
    simp only [h.productForm_signedTransform hθ hwθ A (ha.trans_le hta)]
    have h3 := isSignedField_of_mem_gaugeGroup ht.ne_zero hv univ
    rw [← signedTransform_of_mem_gaugeGroup hv', ← hθ.signedTransform_mul
      (isSignedField_of_mem_gaugeGroup ht.ne_zero hv' univ), h2, h3.signedTransform_mul hθ,
      signedTransform_of_mem_gaugeGroup hv, signedTransform_sub, norm_mul, norm_mul, norm_inv,
      hθ.norm_eq_one, inv_one, one_mul, mul_one]
    exact hvX i y
  · have h2 := (h1 t hta).energyDensity_le y
    have h3 : ∀ {B : Fin 4 → M → ℍ[ℝ]}, IsConnection I q B →
        energyDensity (isLocalFrameOn_cylinderFrame hf) (productForm R j B) (t, y) =
          energyDensity he B (j (t, y)) := fun hB =>
      h.energyDensity_productForm hf he (ha.trans_le hta) fun i =>
        (hB i).1.mdifferentiable (by simp) _
    rw [h3 hA] at h2
    rwa [h3 (hw.isConnection ht he hA), hw.energyDensity_signedTransform he fun i => (hA i).1]

end FurtherProofs.PropertyP
