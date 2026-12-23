/-
Images of ribbon discs under maps that preserve the distance from the centre.
-/
import Canon.Knot.RibbonKnot
import Canon.Lemmas.Manifold.AdaptedChart
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TypeCompact
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Images of ribbon discs

A map of a ribbon disc that is injective on it and that agrees, near each of its points, with a
smooth map of `ℝ⁴` with injective differential which preserves the norm, carries it to a ribbon
disc.  The map need not extend to a diffeomorphism of the ball, nor to a map of a whole
neighbourhood of the disc.

## Main results

* `Knot.IsRibbonDisc.image_of_eventually_norm_eq`: the image is a ribbon disc.
-/

open scoped Manifold ContDiff Topology
open Metric Set Filter

namespace Knot

variable {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
  {S : Set (EuclideanSpace ℝ (Fin 4))} {g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)}

/-- A map of a compact set that agrees near each of its points with a local diffeomorphism of
`ℝ⁴` and is injective on the set: near every point it is an open partial homeomorphism, smooth in
both directions, which preserves the norm and under which the image of the set corresponds to the
set. -/
theorem exists_openPartialHomeomorph_image (hS : IsCompact S) (hinj : InjOn g S)
    (hloc : ∀ p ∈ S, ∃ (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (W : Set (EuclideanSpace ℝ (Fin 4))), IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
        Function.Injective (fderiv ℝ f p) ∧ (∀ x ∈ W, ‖f x‖ = ‖x‖) ∧ EqOn g f (S ∩ W))
    {p : EuclideanSpace ℝ (Fin 4)} (hp : p ∈ S) :
    ∃ e : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin 4)) (EuclideanSpace ℝ (Fin 4)),
      p ∈ e.source ∧ e p = g p ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target ∧
      (∀ y ∈ e.target, ‖e.symm y‖ = ‖y‖) ∧ ∀ y ∈ e.target, y ∈ g '' S ↔ e.symm y ∈ S := by
  obtain ⟨f, W, hW, hpW, hf, hfi, hn, heq⟩ := hloc p hp
  have hcont : ContinuousOn g S := fun q hq => by
    obtain ⟨f', W', hW', hqW', hf', -, -, heq'⟩ := hloc q hq
    have h1 : ContinuousWithinAt f' S q :=
      (hf'.continuousOn.continuousAt (hW'.mem_nhds hqW')).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (heq' ⟨hq, hqW'⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW'.mem_nhds hqW')] with x hx hxW
    exact heq' ⟨hx, hxW⟩
  let A : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ f p : _ →ₗ[ℝ] _) hfi).toContinuousLinearEquiv
  have hA : (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) = fderiv ℝ f p :=
    ContinuousLinearMap.ext fun u => rfl
  have hfd : HasFDerivAt f (A : EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)) p := by
    rw [hA]
    exact ((hf.contDiffAt (hW.mem_nhds hpW)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨e₀, hpe, heW, hcoe, hsm, hsm'⟩ :=
    Manifold.exists_openPartialHomeomorph_contDiffOn hW hpW hf hfd
  have hC : IsCompact (g '' (S \ e₀.source)) :=
    (hS.diff e₀.open_source).image_of_continuousOn (hcont.mono sdiff_subset)
  set O := (g '' (S \ e₀.source))ᶜ with hO
  have hOo : IsOpen O := hC.isClosed.isOpen_compl
  have hgp : g p = e₀ p := (heq ⟨hp, hpW⟩).trans (hcoe p).symm
  have hpO : e₀ p ∈ O := by
    rintro ⟨q, ⟨hq, hqs⟩, hqe⟩
    exact hqs (hinj hq hp (hqe.trans hgp.symm) ▸ hpe)
  set e := (e₀.symm.restrOpen O hOo).symm with he
  have hsrc : e.target = e₀.target ∩ O := rfl
  have hsymm : ∀ y, e.symm y = e₀.symm y := fun y => rfl
  have hpsrc : p ∈ e.source := by
    refine ⟨?_, ?_⟩
    · exact hpe
    · exact hpO
  refine ⟨e, hpsrc, hgp.symm, ?_, ?_, ?_, ?_⟩
  · exact hsm.mono fun x hx => hx.1
  · exact hsm'.mono fun x hx => hx.1
  · rintro y ⟨hy, -⟩
    have h1 := hn _ (heW (e₀.map_target hy))
    rw [← hcoe, e₀.right_inv hy] at h1
    exact h1.symm
  · rintro y ⟨hy, hyO⟩
    constructor
    · rintro ⟨q, hq, rfl⟩
      have hqs : q ∈ e₀.source := by
        by_contra hne
        exact hyO ⟨q, ⟨hq, hne⟩, rfl⟩
      rw [hsymm, show g q = e₀ q from (heq ⟨hq, heW hqs⟩).trans (hcoe q).symm, e₀.left_inv hqs]
      exact hq
    · intro hyS
      rw [hsymm] at hyS
      refine ⟨_, hyS, ?_⟩
      rw [heq ⟨hyS, heW (e₀.map_target hy)⟩, ← hcoe, e₀.right_inv hy]

/-- **Images of ribbon discs.**  A map of a ribbon disc that is injective on it and agrees near
each of its points with a smooth map of `ℝ⁴` which has an injective differential and preserves the
norm carries it to a ribbon disc of every knot whose points are the images of the points of the
knot. -/
theorem IsRibbonDisc.image_of_eventually_norm_eq (h : IsRibbonDisc K S) (hinj : InjOn g S)
    (hloc : ∀ p ∈ S, ∃ (f : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4))
      (W : Set (EuclideanSpace ℝ (Fin 4))), IsOpen W ∧ p ∈ W ∧ ContDiffOn ℝ ∞ f W ∧
        Function.Injective (fderiv ℝ f p) ∧ (∀ x ∈ W, ‖f x‖ = ‖x‖) ∧ EqOn g f (S ∩ W))
    (hK : Subtype.val '' K'.carrier = g '' (Subtype.val '' K.carrier)) :
    IsRibbonDisc K' (g '' S) := by
  obtain ⟨⟨hchart, hbd, htype⟩, h0, hnd, hmax⟩ := h
  have hScomp : IsCompact S := isCompact_iff_compactSpace.2 (Surface.IsOfType.compactSpace htype)
  have hgn : ∀ q ∈ S, ‖g q‖ = ‖q‖ := fun q hq => by
    obtain ⟨f, W, hW, hqW, -, -, hn, heq⟩ := hloc q hq
    rw [heq ⟨hq, hqW⟩, hn q hqW]
  have hlocal := fun p (hp : p ∈ S) => exists_openPartialHomeomorph_image hScomp hinj hloc hp
  have hcont : ContinuousOn g S := fun q hq => by
    obtain ⟨f, W, hW, hqW, hf, -, -, heq⟩ := hloc q hq
    have h1 : ContinuousWithinAt f S q :=
      (hf.continuousOn.continuousAt (hW.mem_nhds hqW)).continuousWithinAt
    refine h1.congr_of_eventuallyEq ?_ (heq ⟨hq, hqW⟩)
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (hW.mem_nhds hqW)] with x hx hxW
    exact heq ⟨hx, hxW⟩
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨e, hpe, hep, hse, hse', hne, hme⟩ := hlocal p hp
    obtain ⟨φ, hps, hφ, hφ', hB, hS⟩ := hchart p hp
    have key : ∀ (A A' : Set (EuclideanSpace ℝ (Fin 4))) (H : Set (EuclideanSpace ℝ (Fin 4))),
        φ '' (φ.source ∩ A) = φ.target ∩ H → (∀ y ∈ e.target, y ∈ A' ↔ e.symm y ∈ A) →
        (e.symm.trans φ) '' ((e.symm.trans φ).source ∩ A') = (e.symm.trans φ).target ∩ H := by
      intro A A' H hAH hA'
      ext z
      constructor
      · rintro ⟨y, ⟨⟨hy, hy'⟩, hyA⟩, rfl⟩
        refine ⟨(e.symm.trans φ).map_source ⟨hy, hy'⟩, ?_⟩
        have h1 : φ (e.symm y) ∈ φ '' (φ.source ∩ A) :=
          mem_image_of_mem φ ⟨hy', (hA' y hy).1 hyA⟩
        rw [hAH] at h1
        exact h1.2
      · rintro ⟨hz, hzH⟩
        refine ⟨(e.symm.trans φ).symm z, ⟨(e.symm.trans φ).map_target hz, ?_⟩,
          (e.symm.trans φ).right_inv hz⟩
        obtain ⟨hz1, hz2⟩ := hz
        have h1 : z ∈ φ '' (φ.source ∩ A) := hAH.symm ▸ ⟨hz1, hzH⟩
        obtain ⟨x, ⟨hxs, hxA⟩, rfl⟩ := h1
        have hx : φ.symm (φ x) ∈ e.source := hz2
        rw [φ.left_inv hxs] at hx
        show e (φ.symm (φ x)) ∈ A'
        rw [φ.left_inv hxs, hA' _ (e.map_source hx), e.left_inv hx]
        exact hxA
    refine ⟨e.symm.trans φ, ?_, ?_, ?_, key _ _ _ hB fun y hy => ?_, key _ _ _ hS hme⟩
    · refine ⟨hep ▸ e.map_source hpe, ?_⟩
      show e.symm (g p) ∈ φ.source
      rw [← hep, e.left_inv hpe]
      exact hps
    · exact hφ.comp (hse'.mono fun y hy => hy.1) fun y hy => hy.2
    · exact hse.comp (hφ'.mono fun y hy => hy.1) fun y hy => hy.2
    · rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, hne y hy]
  · rw [hK, ← hbd]
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      exact ⟨q, ⟨hq, by rwa [mem_sphere_zero_iff_norm, ← hgn q hq, ← mem_sphere_zero_iff_norm]⟩, rfl⟩
    · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
      exact ⟨⟨q, hq, rfl⟩, by rwa [mem_sphere_zero_iff_norm, hgn q hq, ← mem_sphere_zero_iff_norm]⟩
  · have : CompactSpace S := isCompact_iff_compactSpace.1 hScomp
    exact Surface.IsOfType.of_homeomorph htype (Continuous.homeoOfEquivCompactToT2
      (f := Equiv.Set.imageOfInjOn g S hinj)
      ((continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _))
  · rintro ⟨q, hq, hq0⟩
    exact h0 (norm_eq_zero.1 ((hgn q hq).symm.trans (by rw [hq0, norm_zero])) ▸ hq)
  · intro V φ hV hφ hmaps q hq hqinj hcrit
    obtain ⟨p, hp, hpq⟩ := hmaps hq
    obtain ⟨e, hpe, hep, hse, hse', hne, hme⟩ := hlocal p hp
    have hqt : φ q ∈ e.target := by rw [← hpq, ← hep]; exact e.map_source hpe
    set V' := V ∩ φ ⁻¹' e.target with hV'def
    have hV' : IsOpen V' := hφ.continuousOn.isOpen_inter_preimage hV e.open_target
    have hq' : q ∈ V' := ⟨hq, hqt⟩
    have hψ : ContDiffOn ℝ ∞ (e.symm ∘ φ) V' :=
      hse'.comp (hφ.mono inter_subset_left) fun r hr => hr.2
    have hmaps' : MapsTo (e.symm ∘ φ) V' S := fun r hr => (hme _ hr.2).1 (hmaps hr.1)
    have hfun : φ =ᶠ[𝓝 q] fun r => e ((e.symm ∘ φ) r) := by
      filter_upwards [hV'.mem_nhds hq'] with r hr using (e.right_inv hr.2).symm
    have hψinj : Function.Injective (fderiv ℝ (e.symm ∘ φ) q) := by
      have hd : DifferentiableAt ℝ e ((e.symm ∘ φ) q) :=
        (hse.contDiffAt (e.open_source.mem_nhds (e.map_target hqt))).differentiableAt (by simp)
      have hd' : DifferentiableAt ℝ (e.symm ∘ φ) q :=
        (hψ.contDiffAt (hV'.mem_nhds hq')).differentiableAt (by simp)
      have hc := fderiv_comp q hd hd'
      rw [show (e ∘ (e.symm ∘ φ)) = fun r => e ((e.symm ∘ φ) r) from rfl, ← hfun.fderiv_eq] at hc
      rw [hc, ContinuousLinearMap.coe_comp] at hqinj
      exact hqinj.of_comp
    have hnorm : (fun r => ‖φ r‖) =ᶠ[𝓝 q] fun r => ‖(e.symm ∘ φ) r‖ := by
      filter_upwards [hV'.mem_nhds hq'] with r hr using (hne _ hr.2).symm
    rw [(hnorm.fderiv (𝕜 := ℝ)).fderiv_eq]
    exact hnd V' _ hV' hψ hmaps' q hq' hψinj ((hnorm.fderiv_eq (𝕜 := ℝ)) ▸ hcrit)
  · rintro _ ⟨p, hp, rfl⟩ hp1 hloc'
    refine hmax p hp (hgn p hp ▸ hp1) ?_
    have ht : Tendsto g (𝓝[S] p) (𝓝[g '' S] g p) :=
      (hcont p hp).tendsto_nhdsWithin (mapsTo_image g S)
    filter_upwards [ht.eventually hloc', self_mem_nhdsWithin] with x hx hxS
    rwa [hgn x hxS, hgn p hp] at hx

end Knot
