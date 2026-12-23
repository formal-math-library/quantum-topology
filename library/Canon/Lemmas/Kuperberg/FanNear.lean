/-
Discs and fans near a base point, carried by local diffeomorphisms.
-/
import Canon.Kuperberg.Presentation
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Fans near a base point

The condition `Kuperberg.IsPresentedFraming.IsFanNear` on a fan near the base point of a circle
depends on the frame field near this point only, and injective local diffeomorphisms carry it along,
as they do with the condition `Kuperberg.IsPresentedFraming.IsNeatAt` on a disc.

## Main results

* `Kuperberg.IsPresentedFraming.IsNeatAt.map`: smooth discs under a local diffeomorphism.
* `Kuperberg.IsPresentedFraming.IsFanNear.map`: the condition under a local diffeomorphism.
* `Kuperberg.IsPresentedFraming.IsFanNear.congr`: frame fields which agree near the point.
-/

open scoped Manifold ContDiff Topology
open Set Filter

namespace Kuperberg.IsPresentedFraming

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace M'] [ChartedSpace B' M']

/-- The differential of a function after a local diffeomorphism. -/
theorem mfderiv_comp_localDiffeomorph {j : M → M'} {q : M} (hj : IsLocalDiffeomorphAt I I' ∞ j q)
    (g : M' → ℝ) (w : TangentSpace I q) :
    mfderiv I 𝓘(ℝ, ℝ) (g ∘ j) q w = mfderiv I' 𝓘(ℝ, ℝ) g (j q) (mfderiv I I' j q w) := by
  by_cases hg : MDifferentiableAt I' 𝓘(ℝ, ℝ) g (j q)
  · rw [mfderiv_comp q hg (hj.mdifferentiableAt (by simp))]
    rfl
  · have h : ¬MDifferentiableAt I 𝓘(ℝ, ℝ) (g ∘ j) q := fun h => hg <| by
      have h₁ : hj.localInverse (j q) = q := hj.localInverse_left_inv hj.localInverse_mem_target
      have h₂ : MDifferentiableAt I' 𝓘(ℝ, ℝ) ((g ∘ j) ∘ hj.localInverse) (j q) :=
        MDifferentiableAt.comp (j q) (by rwa [h₁]) (hj.localInverse_mdifferentiableAt (by simp))
      refine h₂.congr_of_eventuallyEq ?_
      filter_upwards [hj.localInverse_eventuallyEq_right] with y hy
      exact congrArg g hy.symm
    rw [mfderiv_zero_of_not_mdifferentiableAt hg, mfderiv_zero_of_not_mdifferentiableAt h]
    rfl

/-- The gradient of a function after a map which carries the frame field. -/
theorem frameGradient_comp {j : M → M'} {q : M} (hj : IsLocalDiffeomorphAt I I' ∞ j q)
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ v, G (j q) v = mfderiv I I' j q (F q v)) (g : M' → ℝ) :
    frameGradient G g (j q) = frameGradient F (g ∘ j) q :=
  funext fun i => by
    rw [frameGradient, frameGradient, hG, mfderiv_comp_localDiffeomorph hj]

/-- The gradient of a square. -/
theorem frameGradient_sq (F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p)
    {f : M → ℝ} {p : M} (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f p) :
    frameGradient F (f ^ 2) p = (2 * f p) • frameGradient F f p := by
  have h := hf.hasMFDerivAt.mul hf.hasMFDerivAt
  funext i
  rw [frameGradient, sq, h.mfderiv]
  exact (show ∀ x y : ℝ, x * y + x * y = 2 * x * y from fun x y => by ring) (f p) _

/-- A function with non-zero differential, carried by a local diffeomorphism. -/
theorem contMDiffAt_comp_localInverse {j : M → M'} {p : M} (hd : IsLocalDiffeomorphAt I I' ∞ j p)
    {f : M → ℝ} (hf : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f p) (hf' : mfderiv I 𝓘(ℝ, ℝ) f p ≠ 0) :
    ContMDiffAt I' 𝓘(ℝ, ℝ) ∞ (f ∘ hd.localInverse) (j p) ∧
      mfderiv I' 𝓘(ℝ, ℝ) (f ∘ hd.localInverse) (j p) ≠ 0 := by
  have h₁ : hd.localInverse (j p) = p := hd.localInverse_left_inv hd.localInverse_mem_target
  refine ⟨ContMDiffAt.comp (j p) (by rwa [h₁]) hd.localInverse_contMDiffAt, fun h0 => hf' ?_⟩
  ext w
  have h₂ := mfderiv_comp_localDiffeomorph hd (f ∘ hd.localInverse) w
  rw [h0, Filter.EventuallyEq.mfderiv_eq (f₁ := (f ∘ hd.localInverse) ∘ j) (f := f)
    (hd.localInverse_eventuallyEq_left.mono fun x hx => congrArg f hx)] at h₂
  exact h₂

/-- **An injective local diffeomorphism** carries a smooth disc of a handlebody to one of the image
of the handlebody. -/
theorem IsNeatAt.map {j : M → M'} {U : Set M} (hU : IsOpen U)
    (hj : ∀ q ∈ U, IsLocalDiffeomorphAt I I' ∞ j q) (hinj : InjOn j U) {H S D : Set M}
    (hH : H ⊆ U) {S' : Set M'} (hS : ∀ q ∈ U, j q ∈ S' ↔ q ∈ S) (hD : D ⊆ U) {p : M} (hp : p ∈ U)
    (h : IsNeatAt I H S D p) : IsNeatAt I' (j '' H) S' (j '' D) (j p) := by
  obtain ⟨f, hf, hf', hdisc, hc⟩ := h
  have hd := hj p hp
  have ht : Tendsto hd.localInverse (𝓝 (j p)) (𝓝 p) := by
    have h₁ := hd.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [hd.localInverse_left_inv hd.localInverse_mem_target] at h₁
  obtain ⟨h₁, h₂⟩ := contMDiffAt_comp_localInverse hd hf hf'
  refine ⟨_, h₁, h₂, ?_, fun hp' => ?_⟩
  · filter_upwards [ht.eventually hdisc, ht (hU.mem_nhds hp), hd.localInverse_eventuallyEq_right]
      with q' hq hqU hq' hB
    have hjq : j (hd.localInverse q') = q' := hq'
    have key : ∀ {V : Set M}, V ⊆ U → (q' ∈ j '' V ↔ hd.localInverse q' ∈ V) := fun hV =>
      ⟨fun ⟨x, hx, hxq⟩ => hinj (hV hx) hqU (hxq.trans hjq.symm) ▸ hx, fun h => ⟨_, h, hjq⟩⟩
    rw [key hD]
    exact hq ((key hH).1 hB)
  · obtain ⟨c, hc, hcS, hc0, hcd⟩ := hc ((hS p hp).1 hp')
    have hcU : ∀ t, c t ∈ U := fun t => hH (hcS t).1
    refine ⟨j ∘ c, fun t => (hj _ (hcU t)).contMDiffAt.comp t (hc t), fun t =>
      ⟨mem_image_of_mem j (hcS t).1, (hS _ (hcU t)).2 (hcS t).2⟩, congrArg j hc0, ?_⟩
    have h₃ : Tendsto c (𝓝 0) (𝓝 p) := hc0 ▸ (hc 0).continuousAt.tendsto
    have h₄ : (f ∘ hd.localInverse) ∘ j ∘ c =ᶠ[𝓝 0] f ∘ c :=
      (h₃.eventually hd.localInverse_eventuallyEq_left).mono fun t ht => congrArg f ht
    rwa [h₄.deriv_eq]

/-- **An injective local diffeomorphism** which carries one frame field to the other carries a fan
near a base point to a fan near the image of this point. -/
theorem IsFanNear.map {j : M → M'} {U : Set M} (hU : IsOpen U)
    (hj : ∀ q ∈ U, IsLocalDiffeomorphAt I I' ∞ j q) (hinj : InjOn j U)
    {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q}
    (hG : ∀ q ∈ U, ∀ v, G (j q) v = mfderiv I I' j q (F q v)) {H S : Set M} (hH : H ⊆ U)
    {S' : Set M'} (hS : ∀ q ∈ U, j q ∈ S' ↔ q ∈ S) {ε : ℝ} {Θ : EuclideanSpace ℝ (Fin 3) → M}
    (hΘ : ContinuousOn Θ {v | 0 ≤ ε * v 2}) (hΘU : ∀ v, 0 ≤ ε * v 2 → Θ v ∈ U)
    (hΘd : ∀ v, 0 < ε * v 2 → MDifferentiableAt (𝓡 3) I Θ v) {p : M} (hp : p ∈ U)
    (h : IsFanNear F H S ε Θ p) : IsFanNear G (j '' H) S' ε (j ∘ Θ) (j p) := by
  obtain ⟨f, hf, hf', hdisc, hfan⟩ := h
  have hd := hj p hp
  set ψ := hd.localInverse with hψ
  have h₁ : ψ (j p) = p := hd.localInverse_left_inv hd.localInverse_mem_target
  have hψj : ψ ∘ j =ᶠ[𝓝 p] id := hd.localInverse_eventuallyEq_left
  have hc : Tendsto ψ (𝓝 (j p)) (𝓝 p) := by
    have h₂ : Tendsto ψ (𝓝 (j p)) (𝓝 (ψ (j p))) :=
      hd.localInverse_contMDiffAt.continuousAt.tendsto
    rwa [h₁] at h₂
  obtain ⟨hfψ, hfψ'⟩ := contMDiffAt_comp_localInverse hd hf hf'
  refine ⟨f ∘ ψ, hfψ, hfψ', ?_, fun x hx hxp => ?_⟩
  · filter_upwards [hc.eventually hdisc, hc (hU.mem_nhds hp), hd.localInverse_eventuallyEq_right]
      with q' hq hqU hq' hB hv
    have hjq : j (ψ q') = q' := hq'
    obtain ⟨⟨x, hx, hxq⟩, hxS⟩ := hB
    obtain rfl : x = ψ q' := hinj (hH hx) hqU (hxq.trans hjq.symm)
    refine hq ⟨hx, fun hs => hxS (hjq ▸ (hS _ hqU).2 hs)⟩ ?_
    rintro ⟨v, hv', hvq⟩
    exact hv ⟨v, hv', (congrArg j hvq).trans hjq⟩
  · have hx' : 0 ≤ ε * x 2 := by rw [hx, mul_zero]
    have hΘx : Θ x = p := hinj (hΘU x hx') hp hxp
    have ht : Tendsto Θ (𝓝[{v | 0 < ε * v 2}] x) (𝓝 p) := by
      rw [← hΘx]
      exact (hΘ x hx').mono_left (nhdsWithin_mono x fun v (hv : 0 < ε * v 2) => hv.le)
    filter_upwards [hfan x hx hΘx, ht.eventually hψj.eventually_nhds, self_mem_nhdsWithin]
      with v hv hvψ hv0
    have hvU := hΘU v (le_of_lt hv0)
    have hvel : fanVelocity G (j ∘ Θ) v = fanVelocity F Θ v := by
      rw [fanVelocity, fanVelocity,
        mfderiv_comp v ((hj _ hvU).mdifferentiableAt (by simp)) (hΘd v hv0)]
      change (G (j (Θ v))).symm _ = _
      rw [LinearEquiv.symm_apply_eq, hG _ hvU, LinearEquiv.apply_symm_apply]
      rfl
    have hgrad : frameGradient G ((f ∘ ψ) ^ 2) (j (Θ v)) = frameGradient F (f ^ 2) (Θ v) := by
      rw [frameGradient_comp (hj _ hvU) (hG _ hvU)]
      funext i
      have h₂ : ((f ∘ ψ) ^ 2) ∘ j =ᶠ[𝓝 (Θ v)] f ^ 2 :=
        hvψ.mono fun x hx => congrArg (fun y => f y ^ 2) hx
      rw [frameGradient, frameGradient, h₂.mfderiv_eq]
      rfl
    rwa [hvel, Function.comp_apply, hgrad]

/-- The condition depends on the frame field near the point only. -/
theorem IsFanNear.congr {F G : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
    {H S : Set M} {ε : ℝ} {Θ : EuclideanSpace ℝ (Fin 3) → M}
    (hΘ : ContinuousOn Θ {v | 0 ≤ ε * v 2}) {p : M} (h : IsFanNear F H S ε Θ p)
    (hFG : ∀ᶠ q in 𝓝 p, G q = F q) : IsFanNear G H S ε Θ p := by
  obtain ⟨f, hf, hf', hdisc, hfan⟩ := h
  refine ⟨f, hf, hf', hdisc, fun x hx hxp => ?_⟩
  have ht : Tendsto Θ (𝓝[{v | 0 < ε * v 2}] x) (𝓝 p) := by
    rw [← hxp]
    exact (hΘ x (by simp [hx])).mono_left (nhdsWithin_mono x fun v (hv : 0 < ε * v 2) => hv.le)
  filter_upwards [hfan x hx hxp, ht.eventually hFG] with v hv hvG
  have h₁ : frameGradient G (f ^ 2) (Θ v) = frameGradient F (f ^ 2) (Θ v) := by
    funext i
    rw [frameGradient, frameGradient, hvG]
  have h₂ : fanVelocity G Θ v = fanVelocity F Θ v := by
    rw [fanVelocity, fanVelocity, hvG]
  rwa [h₁, h₂]

end Kuperberg.IsPresentedFraming
