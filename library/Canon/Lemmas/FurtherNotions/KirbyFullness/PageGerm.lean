/-
Bands are straightened near a page by isotopies with compact support.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedFamilyFibre
import Canon.Lemmas.FurtherNotions.KirbyFullness.CurveGerms
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Straightening bands near a page

The pages of `ℝ × ℝ²` are the planes `{r} × ℝ²`.  Germs of bands whose cores cross one page
transversely at distinct points are carried, by one isotopy with compact support which keeps this
page, to germs of product bands `(s, t) ↦ (r (s, t), γ t)`, for any given curves `γ`.

First the bands become products `(s, t) ↦ (r (s, t), X t)`, where `X` is the curve in which the band
meets the page: this isotopy fixes the page.  Then the curves are moved, on all pages near
the given one alike.

## Main results

* `FurtherNotions.KirbyFullness.exists_isSupportedFamily_page`.
-/

open Set Function Filter Module Topology Metric
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbyFullness

open Manifold

variable {ι : Type*} {r₀ : ℝ}

/-- Bands that cross a page become products near it, by an isotopy that fixes the page. -/
theorem exists_isSupportedFamily_product [Finite ι] {O : Set (ℝ × E2)} (hO : IsOpen O)
    {X : ι → ℝ × ℝ → E2} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    (hd : ∀ i, Injective (fderiv ℝ (fun z : ℝ × ℝ => (z.1, X i z)) (r₀, 0)))
    (h0 : Injective fun i => X i (r₀, 0)) (hm : ∀ i, (r₀, X i (r₀, 0)) ∈ O) :
    ∃ Θ, IsSupportedFamily O Θ ∧ (∀ t x, Θ t (r₀, x) = (r₀, x)) ∧
      ∀ i, ∀ᶠ z in 𝓝 (r₀, 0), Θ 1 (z.1, X i z) = (z.1, X i (r₀, z.2)) := by
  let p : ι → ℝ × E2 := fun i => (r₀, X i (r₀, 0))
  obtain ⟨V, hV, hdisj⟩ := (finite_range p).t2_separation
  have hp : Injective p := fun i j h => h0 (congrArg Prod.snd h)
  choose h hh hhX using fun i => exists_contDiff_leftInverse
    (g := fun z : ℝ × ℝ => (z.1, X i z)) (p := (r₀, 0))
    (Eventually.of_forall fun z => (contDiff_fst.prodMk (hX i)).contDiffAt) (hd i)
  let g : ι → ℝ × E2 → E2 := fun i y => X i (r₀, (h i y).2) - X i (y.1, (h i y).2)
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    ((hX i).comp (contDiff_const.prodMk (contDiff_snd.comp (hh i)))).sub
      ((hX i).comp (contDiff_fst.prodMk (contDiff_snd.comp (hh i))))
  have hg0 : ∀ i x, g i (r₀, x) = 0 := fun i x => sub_self _
  have key : ∀ i, ∃ Θ, IsSupportedFamily (O ∩ V (p i)) Θ ∧ (∀ t x, Θ t (r₀, x) = (r₀, x)) ∧
      ∀ᶠ z in 𝓝 (r₀, 0), Θ 1 (z.1, X i z) = (z.1, X i (r₀, z.2)) := by
    intro i
    let f : ℝ → ℝ × E2 → ℝ × E2 := fun s y => (y.1, y.2 + s • g i y)
    have hfix : ∀ s, ∀ y ∈ {y : ℝ × E2 | y.1 = r₀}, f s y = y := by
      rintro s ⟨_, x⟩ rfl
      show (_, x + s • g i (_, x)) = _
      rw [hg0, smul_zero, add_zero]
    have hD : ∀ x, fderiv ℝ (g i) (p i) (0, x) = 0 := fun x => by
      have h1 : HasFDerivAt (fun x => g i (r₀, x))
          ((fderiv ℝ (g i) (p i)).comp (ContinuousLinearMap.inr ℝ ℝ E2)) (p i).2 :=
        ((hg i).differentiable (by simp) (p i)).hasFDerivAt.comp (p i).2
          (hasFDerivAt_prodMk_right r₀ (p i).2)
      have h2 : HasFDerivAt (fun x => g i (r₀, x)) (0 : E2 →L[ℝ] E2) (p i).2 := by
        simp only [hg0]
        exact hasFDerivAt_const _ _
      exact congrArg (fun L : E2 →L[ℝ] E2 => L x) (h1.unique h2)
    have hder : ∀ s, Bijective (fderiv ℝ (f s) (p i)) := fun s => by
      have hf' : HasFDerivAt (f s) ((ContinuousLinearMap.fst ℝ ℝ E2).prod
          (ContinuousLinearMap.snd ℝ ℝ E2 + s • fderiv ℝ (g i) (p i))) (p i) :=
        hasFDerivAt_fst.prodMk (hasFDerivAt_snd.add
          (((hg i).differentiable (by simp) _).hasFDerivAt.const_smul s))
      rw [hf'.fderiv]
      have hi : Injective ((ContinuousLinearMap.fst ℝ ℝ E2).prod
          (ContinuousLinearMap.snd ℝ ℝ E2 + s • fderiv ℝ (g i) (p i))) := by
        refine (injective_iff_map_eq_zero _).2 ?_
        rintro ⟨a, x⟩ h
        obtain ⟨rfl, h2⟩ := Prod.mk.inj h
        simpa [hD] using h2
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
    obtain ⟨Θ, τ, hΘ, -, -, hΘ0, -, -, hτ, -, hΘf⟩ := exists_supportedFamily_extending_fixing
      (K := {p i}) (O := O ∩ V (p i)) (f := f) isCompact_singleton isOpen_univ (subset_univ _)
      (ContDiff.contDiffOn ((contDiff_fst.comp contDiff_snd).prodMk
        ((contDiff_snd.comp contDiff_snd).add (contDiff_fst.smul ((hg i).comp contDiff_snd)))))
      (fun y _ => by simp [f]) (hO.inter (hV _).2) isOpen_empty (fun _ _ hy => hy.1.elim)
      (fun _ _ => injOn_singleton _ _) (fun s _ y hy => mem_singleton_iff.1 hy ▸ hder s)
      (fun s _ y hy => Or.inl (by
        rw [mem_singleton_iff.1 hy, hfix s _ rfl]
        exact ⟨hm i, (hV _).1⟩))
      (isClosed_eq continuous_fst continuous_const) (fun s _ y hy => hfix s y hy.1)
      (fun _ _ _ _ h => h)
    refine ⟨Θ, hΘ, fun t x => hΘ0 t _ rfl, ?_⟩
    rw [nhdsSet_singleton] at hΘf
    have hc : Tendsto (fun z : ℝ × ℝ => (z.1, X i z)) (𝓝 (r₀, 0)) (𝓝 (p i)) :=
      (continuous_fst.prodMk (hX i).continuous).continuousAt
    filter_upwards [hc.eventually hΘf, hhX i] with z h1 h2
    rw [h1 1, hτ]
    show (z.1, X i z + (1 : ℝ) • (X i (r₀, (h i (z.1, X i z)).2) -
      X i (z.1, (h i (z.1, X i z)).2))) = _
    rw [h2, one_smul, add_sub_cancel]
  choose Θ hΘ hΘ0 hΘX using key
  obtain ⟨Ξ, hΞ, h⟩ := exists_supportedFamily_iUnion (fun i j hij => (hdisj (mem_range_self i)
    (mem_range_self j) (hp.ne hij)).mono inter_subset_right inter_subset_right) hΘ
  refine ⟨Ξ, hΞ.mono (iUnion_subset fun i => inter_subset_left), fun t x => ?_, fun i => ?_⟩
  · by_cases hx : (r₀, x) ∈ ⋃ i, O ∩ V (p i)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
      rw [h i t _ hi, hΘ0]
    · exact hΞ.eq_of_notMem t hx
  · have hc : Tendsto (fun z : ℝ × ℝ => (z.1, X i z)) (𝓝 (r₀, 0)) (𝓝 (p i)) :=
      (continuous_fst.prodMk (hX i).continuous).continuousAt
    filter_upwards [hΘX i, hc.eventually ((hO.inter (hV _).2).mem_nhds ⟨hm i, (hV _).1⟩)]
      with z h1 h2
    rw [h i 1 _ h2, h1]

variable {J : Set ℝ} {U : Set E2}

/-- Products of curves near a page are carried to others by an isotopy that keeps all pages. -/
theorem exists_isSupportedFamily_levels [Finite ι] (hJ : IsOpen J) (hr : r₀ ∈ J) (hU : IsOpen U)
    (hc : IsPreconnected U) {X Y : ι → ℝ → E2} (hX : ∀ i, ContDiff ℝ ∞ (X i))
    (hY : ∀ i, ContDiff ℝ ∞ (Y i)) (hX0 : Injective fun i => X i 0)
    (hY0 : Injective fun i => Y i 0) (hXU : ∀ i, X i 0 ∈ U) (hYU : ∀ i, Y i 0 ∈ U)
    (hX' : ∀ i, deriv (X i) 0 ≠ 0) (hY' : ∀ i, deriv (Y i) 0 ≠ 0) :
    ∃ Θ, IsSupportedFamily (J ×ˢ U) Θ ∧ (∀ t z, (Θ t z).1 = z.1) ∧
      ∀ i, ∀ᶠ z : ℝ × ℝ in 𝓝 (r₀, 0), Θ 1 (z.1, X i z.2) = (z.1, Y i z.2) := by
  obtain ⟨Θ, hΘ, h⟩ := exists_isSupportedFamily_curves hU hc hX hY hX0 hY0 hXU hYU hX' hY'
  obtain ⟨β, hβ, -, hβ1, C, hC, hCJ, hβ0⟩ :=
    exists_contDiff_eq_one_near (isCompact_singleton (x := r₀)) hJ (singleton_subset_iff.2 hr)
  rw [nhdsSet_singleton] at hβ1
  refine ⟨_, hΘ.fibre_snd hβ hC hCJ hβ0, fun _ _ => rfl, fun i => ?_⟩
  filter_upwards [continuous_fst.continuousAt.eventually hβ1,
    continuous_snd.continuousAt.eventually (h i)] with z h1 h2
  show (z.1, Θ (1 * β z.1) (X i z.2)) = _
  rw [h1, mul_one, h2]

/-- **Straightening near a page.**  Let the germs `b i` of bands at the points `(s, 0)`, `s = σ i`,
cross the page `r = r₀` transversely at distinct points.  An isotopy with compact support, which
keeps this page, carries them to products with given curves `γ i`. -/
theorem exists_isSupportedFamily_page [Finite ι] (hJ : IsOpen J) (hr : r₀ ∈ J) (hU : IsOpen U)
    (hc : IsPreconnected U) {b : ι → ℝ × ℝ → ℝ × E2} {σ : ι → ℝ}
    (hb : ∀ i, ∀ᶠ q in 𝓝 (σ i, 0), ContDiffAt ℝ ∞ (b i) q)
    (hd : ∀ i, Injective (fderiv ℝ (b i) (σ i, 0)))
    (hd1 : ∀ i, (fderiv ℝ (b i) (σ i, 0) (1, 0)).1 ≠ 0) (h1 : ∀ i, (b i (σ i, 0)).1 = r₀)
    (h2 : Injective fun i => (b i (σ i, 0)).2) (hbU : ∀ i, (b i (σ i, 0)).2 ∈ U)
    {γ : ι → ℝ → E2} (hγ : ∀ i, ContDiff ℝ ∞ (γ i)) (hγ0 : Injective fun i => γ i 0)
    (hγU : ∀ i, γ i 0 ∈ U) (hγ' : ∀ i, deriv (γ i) 0 ≠ 0) :
    ∃ Θ, IsSupportedFamily (J ×ˢ U) Θ ∧ (∀ t z, (Θ t z).1 = r₀ ↔ z.1 = r₀) ∧
      ∀ i, ∀ᶠ q in 𝓝 (σ i, 0), Θ 1 (b i q) = ((b i q).1, γ i q.2) := by
  let R : ι → ℝ × ℝ → ℝ × ℝ := fun i q => ((b i q).1, q.2)
  have hR : ∀ i, ∀ᶠ q in 𝓝 (σ i, 0), ContDiffAt ℝ ∞ (R i) q := fun i => (hb i).mono fun q hq =>
    (contDiff_fst.contDiffAt.comp q hq).prodMk contDiff_snd.contDiffAt
  have hR0 : ∀ i, R i (σ i, 0) = (r₀, 0) := fun i => Prod.ext (h1 i) rfl
  have hRd : ∀ i, HasFDerivAt (R i) (((ContinuousLinearMap.fst ℝ ℝ E2).comp
      (fderiv ℝ (b i) (σ i, 0))).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (σ i, 0) := fun i =>
    (hasFDerivAt_fst.comp _ (((hb i).self_of_nhds).differentiableAt (by simp)).hasFDerivAt).prodMk
      hasFDerivAt_snd
  have hRi : ∀ i, Injective (fderiv ℝ (R i) (σ i, 0)) := fun i => by
    rw [(hRd i).fderiv]
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, c⟩ h
    obtain ⟨h3, rfl⟩ := Prod.mk.inj h
    have h4 : a * (fderiv ℝ (b i) (σ i, 0) (1, 0)).1 = 0 := by
      rw [show ((a, 0) : ℝ × ℝ) = a • (1, 0) by simp, map_smul] at h3
      exact h3
    rw [(mul_eq_zero.1 h4).resolve_right (hd1 i)]
    rfl
  choose G hG hGR using fun i => exists_contDiff_leftInverse (hR i) (hRi i)
  choose ξ hξ hξb using fun i => Hadamard.exists_contDiff_eventuallyEq_of_contDiffAt
    ((hb i).mono fun q hq => contDiff_snd.contDiffAt.comp q hq)
  let X : ι → ℝ × ℝ → E2 := fun i z => ξ i (G i z)
  have hX : ∀ i, ContDiff ℝ ∞ (X i) := fun i => (hξ i).comp (hG i)
  have hbX : ∀ i, ∀ᶠ q in 𝓝 (σ i, 0), b i q = ((R i q).1, X i (R i q)) := fun i => by
    filter_upwards [hGR i, hξb i] with q h3 h4
    refine Prod.ext rfl ?_
    show (b i q).2 = ξ i (G i (R i q))
    rw [h3, h4]
    rfl
  have hX0 : ∀ i, X i (r₀, 0) = (b i (σ i, 0)).2 := fun i => by
    rw [(hbX i).self_of_nhds, hR0]
  have hD : ∀ i, HasFDerivAt (fun z : ℝ × ℝ => (z.1, X i z))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (X i) (r₀, 0))) (r₀, 0) := fun i =>
    hasFDerivAt_fst.prodMk ((hX i).differentiable (by simp) _).hasFDerivAt
  have hDi : ∀ i, Injective (fderiv ℝ (fun z : ℝ × ℝ => (z.1, X i z)) (r₀, 0)) := fun i => by
    have e : fderiv ℝ (b i) (σ i, 0) = (fderiv ℝ (fun z : ℝ × ℝ => (z.1, X i z)) (r₀, 0)).comp
        (fderiv ℝ (R i) (σ i, 0)) := by
      rw [EventuallyEq.fderiv_eq (hbX i), (hRd i).fderiv, (hD i).fderiv]
      have h := hD i
      generalize (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (fderiv ℝ (X i) (r₀, 0)) = D at h ⊢
      rw [← hR0 i] at h
      exact (h.comp _ (hRd i)).fderiv
    refine fun v w hvw => ?_
    obtain ⟨v, rfl⟩ := LinearMap.injective_iff_surjective.1 (hRi i) v
    obtain ⟨w, rfl⟩ := LinearMap.injective_iff_surjective.1 (hRi i) w
    exact congrArg _ (hd i (by rw [e]; exact hvw))
  have hX0i : Injective fun i => X i (r₀, 0) := by
    simp only [hX0]
    exact h2
  have hX0U : ∀ i, X i (r₀, 0) ∈ U := fun i => by
    rw [hX0]
    exact hbU i
  obtain ⟨Θ₁, hΘ₁, hfix, hΘX⟩ := exists_isSupportedFamily_product (hJ.prod hU) hX hDi hX0i
    fun i => ⟨hr, hX0U i⟩
  have hX' : ∀ i, deriv (fun t => X i (r₀, t)) 0 ≠ 0 := fun i h => by
    have h3 : fderiv ℝ (X i) (r₀, 0) (0, 1) = 0 := by
      rw [← h]
      exact (((hX i).differentiable (by simp) (r₀, 0)).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
        ((hasDerivAt_const (0 : ℝ) r₀).prodMk (hasDerivAt_id (0 : ℝ)))).deriv.symm
    have h4 := hDi i
    rw [(hD i).fderiv] at h4
    have h5 : ((0, 1) : ℝ × ℝ) = 0 := h4 (by simp [h3])
    simpa using congrArg Prod.snd h5
  obtain ⟨Θ₂, hΘ₂, hlev, hΘγ⟩ := exists_isSupportedFamily_levels hJ hr hU hc
    (X := fun i t => X i (r₀, t)) (fun i => (hX i).comp (contDiff_const.prodMk contDiff_id)) hγ
    hX0i hγ0 hX0U hγU hX' hγ'
  refine ⟨_, hΘ₂.comp hΘ₁, fun t z => ?_, fun i => ?_⟩
  · rw [hlev]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have e : Θ₁ t z = (r₀, (Θ₁ t z).2) := Prod.ext h rfl
      rw [(hΘ₁.bijective t).1 (e.trans (hfix t _).symm)]
    · obtain ⟨_, x⟩ := z
      rw [show (_, x) = (r₀, x) from Prod.ext h rfl, hfix]
  · have hRc : Tendsto (R i) (𝓝 (σ i, 0)) (𝓝 (r₀, 0)) := by
      rw [← hR0 i]
      exact (hR i).self_of_nhds.continuousAt
    filter_upwards [hbX i, hRc.eventually (hΘX i), hRc.eventually (hΘγ i)] with q h3 h4 h5
    rw [h3, h4, h5]

end FurtherNotions.KirbyFullness

end
