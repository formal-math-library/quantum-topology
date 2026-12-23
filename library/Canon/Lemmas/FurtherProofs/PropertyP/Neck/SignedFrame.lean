/-
Gauge transformations up to sign on the product of a circle and a surface of genus two.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Mu.TrivialField
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.NeckRotation

/-!
# Signs of flat connections and gauge transformations up to sign

A flat connection on the product of a circle and a surface of genus two is the transform of the
trivial one by a gauge transformation which is defined up to sign.  This transformation multiplies
the signs of all flat connections by those of the given one.

## Main results

* `FurtherProofs.PropertyP.IsFrameAlong.mul_signedTransform`: parallel frames of the transform.
* `FurtherProofs.PropertyP.IsNeckFrame.exists_isSignedField`: the transformation.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold Filter FurtherProofs.PropertyP.Local

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.PropertyP

section Frame

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x} {A : ι → M → ℍ[ℝ]}
  {G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]} {he : IsLocalFrameOn I E ∞ e univ}
  {w : M → ℍ[ℝ]} {p : P → M} {W : Set P} {g k : P → ℍ[ℝ]}

omit [NormedSpace ℝ P] in
/-- Continuous functions which are equal up to sign are so with one sign near each point. -/
private theorem eventuallyEq_or {f h : P → ℍ[ℝ]} {x : P} (hf : ContinuousAt f x)
    (hh : ContinuousAt h x) (h0 : f x ≠ 0) (hfh : ∀ᶠ y in 𝓝 x, f y = h y ∨ f y = -h y) :
    f =ᶠ[𝓝 x] h ∨ f =ᶠ[𝓝 x] fun y => -h y := by
  have h2 : f x + f x ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero h0
  rcases hfh.self_of_nhds with h1 | h1
  · left
    have h2 : (f + h) x ≠ 0 := by rwa [Pi.add_apply, ← h1]
    filter_upwards [hfh, (hf.add hh).eventually_ne h2] with y h3 h4
    exact h3.resolve_right fun h5 => h4 (by rw [Pi.add_apply, h5, neg_add_cancel])
  · right
    have h2 : (f - h) x ≠ 0 := by rwa [Pi.sub_apply, ← neg_neg (h x), ← h1, sub_neg_eq_add]
    filter_upwards [hfh, (hf.sub hh).eventually_ne h2] with y h3 h4
    exact h3.resolve_left fun h5 => h4 (by rw [Pi.sub_apply, h5, sub_self])

/-- **Parallel frames of the transform** by a gauge transformation which is defined up to sign. -/
theorem IsFrameAlong.mul_signedTransform (hW : IsOpen W) (hp : ContMDiffOn 𝓘(ℝ, P) I ∞ p W)
    (hw : IsSignedField I q univ w) (hg : ContDiffOn ℝ ∞ g W)
    (hwg : ∀ x ∈ W, w (p x) = (g x)⁻¹ ∨ w (p x) = -(g x)⁻¹)
    (hk : IsFrameAlong (ContinuousLinearMap.id ℝ P) (formPullback he p A) W k) :
    IsFrameAlong (ContinuousLinearMap.id ℝ P) (formPullback he p (signedTransform e w A)) W
      fun x => g x * k x := by
  have hg1 : ∀ x ∈ W, ‖g x‖ = 1 := fun x hx => by
    rw [← inv_inj, ← norm_inv, inv_one, ← hw.norm_eq_one (p x)]
    rcases hwg x hx with h | h <;> rw [h]
    rw [norm_neg]
  refine ⟨hg.mul hk.contDiffOn, fun x hx => by rw [norm_mul, hg1 x hx, hk.norm_eq_one x hx,
    one_mul], fun x s hx => ?_⟩
  obtain ⟨u, hu, hu1, hwu, hA⟩ := hw.exists_eventuallyEq (e := e) (p x)
  have hpx := hp.contMDiffAt (hW.mem_nhds hx)
  have hgx := hg.contDiffAt (hW.mem_nhds hx)
  have hg0 : g x ≠ 0 := norm_ne_zero_iff.1 (by simp [hg1 x hx])
  have hf : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, ℍ[ℝ]) ∞ (u ∘ p) x := (hu (p x)).comp x hpx
  have h0 : (u ∘ p) x ≠ 0 := norm_ne_zero_iff.1 (by simp [hu1])
  have h1 : ∀ᶠ y in 𝓝 x, (u ∘ p) y = (g y)⁻¹ ∨ (u ∘ p) y = -(g y)⁻¹ := by
    filter_upwards [hpx.continuousAt.eventually hwu, hW.mem_nhds hx] with y h2 h3
    rcases h2 with h2 | h2 <;> rcases hwg y h3 with h4 | h4 <;> rw [h2] at h4
    · exact .inl h4
    · exact .inr h4
    · exact .inr (neg_eq_iff_eq_neg.1 h4)
    · exact .inl (neg_inj.1 h4)
  have h2 : formPullback he p (signedTransform e w A) x =
      gaugeForm (u ∘ p) (formPullback he p A) x := by
    rw [← formPullback_gaugeTransform (hpx.mdifferentiableAt (by simp))
      (hu.mdifferentiable (by simp) _)]
    refine ContinuousLinearMap.ext fun v => ?_
    simp only [formPullback_apply, (hA A _).eq_of_nhds]
  have hd : HasFDerivAt g (fderiv ℝ g x) x := (hgx.differentiableAt (by simp)).hasFDerivAt
  have h3 : gaugeForm (u ∘ p) (formPullback he p A) x s =
      (g x * formPullback he p A x s - fderiv ℝ g x s) * (g x)⁻¹ := by
    have h4 := (hasFDerivAt_inv' (𝕜 := ℝ) hg0).comp x hd
    have h5 : fderiv ℝ g⁻¹ x s = -((g x)⁻¹ * fderiv ℝ g x s * (g x)⁻¹) :=
      (DFunLike.congr_fun h4.fderiv s).trans (by simp)
    rw [gaugeForm_apply]
    rcases eventuallyEq_or hf.continuousAt (hgx.continuousAt.inv₀ hg0) h0 h1 with h6 | h6
    · rw [h6.fderiv_eq, h6.self_of_nhds, h5]
      simp only [Pi.inv_apply, inv_inv, mul_neg, sub_mul, mul_assoc, mul_inv_cancel_left₀ hg0]
      abel
    · rw [h6.fderiv_eq, h6.self_of_nhds, fderiv_fun_neg, neg_apply, h5]
      simp only [Pi.inv_apply, inv_neg, inv_inv, neg_neg, neg_mul, mul_neg, sub_mul, mul_assoc,
        mul_inv_cancel_left₀ hg0]
      abel
  have hdk : HasFDerivAt k (fderiv ℝ k x) x :=
    ((hk.contDiffOn.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have h7 := hk.fderiv_eq x s hx
  rw [ContinuousLinearMap.id_apply] at h7
  have h8 : fderiv ℝ (fun y => g y * k y) x s = g x * fderiv ℝ k x s + fderiv ℝ g x s * k x := by
    have h9 := (hd.mul' hdk).fderiv
    exact DFunLike.congr_fun h9 s
  rw [h2, ContinuousLinearMap.id_apply, h3, h8, h7]
  simp only [mul_neg, sub_mul, mul_assoc, inv_mul_cancel_left₀ hg0]
  abel

end Frame

section Neck

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  {G : Type*} [CommGroup G] [MulAction G N] {d d' : Fin 3 → G} {up low : ℝ × ℂ → N}
  {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {he : IsLocalFrameOn I E ∞ e univ} {A B : ι → N → ℍ[ℝ]} {s s' : Fin 3 → ℤˣ}
  {g g' k k' : ℝ × ℂ → ℍ[ℝ]} {w : N → ℍ[ℝ]}

/-- Frames on a sheet, which the translations change up to sign. -/
private theorem IsGlobalFrame.mul_signedTransform {p : ℝ × ℂ → N} (hp : IsSheet I d p)
    (hq : ∀ g, q g ≠ 0) (hw : IsSignedField I q univ w) {α : ℝ × ℂ → ℝ × ℂ →L[ℝ] ℍ[ℝ]}
    {h h' : Fin 3 → ℍ[ℝ]} {σ σ' : Fin 3 → ℤˣ} (hσ : ∀ i, h i = (σ i : ℤ) • (q (d i))⁻¹)
    (hσ' : ∀ i, h' i = (σ' i : ℤ) • (q (d i))⁻¹) (hg : IsGlobalFrame (q ∘ d) α h g)
    (hwg : ∀ x ∈ sheet, w (p x) = (g x)⁻¹ ∨ w (p x) = -(g x)⁻¹)
    (hk : IsGlobalFrame (q ∘ d) (formPullback he p B) h' k) :
    IsGlobalFrame (q ∘ d) (formPullback he p (signedTransform e w B))
      (fun i => ((σ i * σ' i : ℤˣ) : ℤ) • (q (d i))⁻¹) fun x => g x * k x := by
  have key : ∀ i a b, (q ∘ d) i * a * h i * ((q ∘ d) i * b * h' i) =
      (q ∘ d) i * (a * b) * (((σ i * σ' i : ℤˣ) : ℤ) • (q (d i))⁻¹) := fun i a b => by
    rw [hσ, hσ']
    simp only [Function.comp_apply, mul_smul_comm, smul_mul_assoc, smul_smul]
    simp [mul_assoc, hq (d i), mul_comm (σ' i : ℤ)]
  exact ⟨hk.isFrameAlong.mul_signedTransform isOpen_sheet hp.contMDiffOn hw
    hg.isFrameAlong.contDiffOn hwg, fun x hx => by rw [hg.add_time x hx, hk.add_time x hx, key],
    fun x hx => by rw [hg.add_one x hx, hk.add_one x hx, key],
    fun x hx => by rw [hg.add_I x hx, hk.add_I x hx, key]⟩

/-- **Flat connections and gauge transformations up to sign**: a transformation which carries the
trivial connection to the connection `A` multiplies the signs by those of `A`. -/
theorem IsNeckFrame.exists_isSignedField (hN : IsGenusTwoNeck I d d' up low) (ht : IsTwist e q)
    (hA : IsConnection I q A) (h : IsNeckFrame he q d d' up low A s g g') :
    ∃ w, IsSignedField I q univ w ∧ signedTransform e w 0 = A ∧ ∀ {B s' k k'},
      IsNeckFrame he q d d' up low B s' k k' → IsNeckFrame he q d d' up low (signedTransform e w B)
        (s * s') (fun x => g x * k x) fun x => g' x * k' x := by
  obtain ⟨T, hT, hup, hlow⟩ := h.exists_isTrivialisation hN ht hA
  obtain ⟨w, hw, hTw, hwA⟩ := hT.exists_isSignedField ht.norm_eq_one fun i => (hA i).2.1
  have key : ∀ {y : N} {c : ℍ[ℝ]}, ‖c‖ = 1 → T y = unitRotation c → w y = c⁻¹ ∨ w y = -c⁻¹ :=
    fun hc hy => eq_or_eq_neg_of_forall_conj (hw.norm_eq_one _) (by rw [norm_inv, hc, inv_one])
      fun v => by rw [← hTw, hy, unitRotation_apply, star_eq_inv_of_norm hc, inv_inv]
  refine ⟨w, hw, hwA, fun {B s' k k'} hB => ⟨?_, ?_, fun t z hz => by
    rw [h.ring t z hz, hB.ring t z hz]⟩⟩
  · have h1 := h.up.mul_signedTransform hN.isSheet_up ht.ne_zero hw (σ := ![1, s 0, s 1])
      (σ' := ![1, s' 0, s' 1]) (fun i => by fin_cases i <;> simp) (fun i => by
        fin_cases i <;> simp) (fun x hx => key (h.up.isFrameAlong.norm_eq_one x hx) (hup x hx))
          hB.up
    convert h1 using 1
    funext i
    fin_cases i <;> simp
  · have h1 := h.low.mul_signedTransform hN.isSheet_low ht.ne_zero hw (σ := ![1, s 2, 1])
      (σ' := ![1, s' 2, 1]) (fun i => by fin_cases i <;> simp) (fun i => by
        fin_cases i <;> simp) (fun x hx => key (h.low.isFrameAlong.norm_eq_one x hx) (hlow x hx))
          hB.low
    convert h1 using 1
    funext i
    fin_cases i <;> simp

end Neck

end FurtherProofs.PropertyP
