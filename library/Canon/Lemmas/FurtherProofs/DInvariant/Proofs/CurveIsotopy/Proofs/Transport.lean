import Canon.Bridge.Proofs.Kuperberg.NodeOrientation
import Canon.Bridge.Proofs.Surface.CutSystem.Reduce
import Canon.Lemmas.Surface.NormalCurve
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Open pieces of a surface

An injective local diffeomorphism carries isotopies with compact support forwards, and curves,
homotopies and bands that lie in its image backwards.

## Main results

* `FurtherProofs.DInvariant.CurveIsotopy.exists_isotopy_of_injective`
* `FurtherProofs.DInvariant.CurveIsotopy.exists_lift_curve`
-/

noncomputable section

open Set Function Filter Topology Surface Canon

open scoped Manifold ContDiff

namespace FurtherProofs.DInvariant.CurveIsotopy

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'} {G F : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [TopologicalSpace F] [ChartedSpace H' F] {f : G → F}

/-- A family of maps with compact support, carried over, is smooth. -/
theorem contMDiff_extend [T2Space F] (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f)
    {φ : ℝ → G → G} (hφ : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × G => φ p.1 p.2) {K : Set G}
    (hK : IsCompact K) (hfix : ∀ t, ∀ x ∉ K, φ t x = x) :
    ContMDiff (𝓘(ℝ).prod J) J ∞ fun p : ℝ × F => extend f (f ∘ φ p.1) id p.2 := by
  rintro ⟨t, y⟩
  by_cases hy : y ∈ range f
  · obtain ⟨x, rfl⟩ := hy
    have h := (hf.contMDiff.comp hφ).contMDiffAt.comp (t, f x) (contMDiffAt_fst.prodMk
      ((hf x).localInverse_contMDiffAt.comp (t, f x) contMDiffAt_snd))
    refine h.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((hf x).localInverse.open_source.mem_nhds (hf x).localInverse_mem_source)] with p hp
    conv_lhs => rw [← (hf x).localInverse_right_inv hp]
    exact hi.extend_apply _ _ _
  · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      ((hK.image hf.contMDiff.continuous).isClosed.isOpen_compl.mem_nhds
        fun h => hy (image_subset_range f K h))] with p hp
    by_cases hr : ∃ x, f x = p.2
    · obtain ⟨x, hx⟩ := hr
      rw [← hx, hi.extend_apply, comp_apply, hfix _ _ fun h => hp (hx ▸ mem_image_of_mem f h)]
    · exact extend_apply' _ _ _ hr

/-- An isotopy with compact support is carried over by an injective local diffeomorphism. -/
theorem exists_isotopy_of_injective [T2Space F] (hf : IsLocalDiffeomorph I J ∞ f)
    (hi : Injective f) {U : Set G} {h : G → G} (hh : IsIsotopicToIdIn I U h) :
    ∃ k, IsIsotopicToIdIn J (f '' U) k ∧ ∀ x, k (f x) = f (h x) := by
  obtain ⟨Φ, hΦ, hΦ', h0, rfl, K, hK, hKU, hfix⟩ := hh
  have hfix' : ∀ t, ∀ x ∉ K, (Φ t).symm x = x := fun t x hx => by
    conv_lhs => rw [← hfix t x hx]
    exact (Φ t).symm_apply_apply x
  have hs := contMDiff_extend hf hi hΦ hK hfix
  have hs' := contMDiff_extend hf hi (φ := fun t => (Φ t).symm) hΦ' hK hfix'
  have hinv : ∀ {α β : G → G}, LeftInverse α β →
      LeftInverse (extend f (f ∘ α) id) (extend f (f ∘ β) id) := fun h y => by
    by_cases hr : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hi.extend_apply, comp_apply, hi.extend_apply, comp_apply, h]
    · rw [extend_apply' _ _ _ hr, id, extend_apply' _ _ _ hr, id]
  refine ⟨extend f (f ∘ Φ 1) id, ⟨fun t =>
    { toFun := extend f (f ∘ Φ t) id
      invFun := extend f (f ∘ (Φ t).symm) id
      left_inv := hinv (Φ t).symm_apply_apply
      right_inv := hinv (Φ t).apply_symm_apply
      contMDiff_toFun := hs.comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun := hs'.comp (contMDiff_const.prodMk contMDiff_id) }, hs, hs', fun y => ?_,
    rfl, f '' K, hK.image hf.contMDiff.continuous, image_mono hKU, fun t y hy => ?_⟩,
    fun x => hi.extend_apply _ _ _⟩
  · show extend f (f ∘ Φ 0) id y = y
    by_cases hr : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hi.extend_apply, comp_apply, h0]
    · exact extend_apply' _ _ _ hr
  · show extend f (f ∘ Φ t) id y = y
    by_cases hr : ∃ x, f x = y
    · obtain ⟨x, rfl⟩ := hr
      rw [hi.extend_apply, comp_apply, hfix _ _ fun h => hy (mem_image_of_mem f h)]
    · exact extend_apply' _ _ _ hr

/-- An injective local diffeomorphism has a smooth inverse on its image. -/
theorem exists_leftInverse [Nonempty G] (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f) :
    ∃ g : F → G, LeftInverse g f ∧ ∀ x, IsLocalDiffeomorphAt J I ∞ g (f x) := by
  let Φ := IsLocalDiffeomorphOn.toPartialDiffeomorphOfInjOn (I := I) (J := J) (n := ∞) (f := f)
    (U := univ) (fun x => hf x) hi.injOn isOpen_univ
  exact ⟨Φ.symm, fun x => Φ.left_inv trivial, fun x =>
    ⟨Φ.symm, Φ.map_source (x := x) trivial, fun _ _ => rfl⟩⟩

/-- A curve in the image of an injective local diffeomorphism comes from a curve. -/
theorem exists_lift_curve (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f)
    (γ : SimpleClosedCurve J F) (hγ : γ.range ⊆ range f) :
    ∃ δ : SimpleClosedCurve I G, ∀ t, f (δ t) = γ t := by
  choose c hc using fun t => hγ ⟨t, rfl⟩
  have : Nonempty G := ⟨c 0⟩
  obtain ⟨g, hg, hgd⟩ := exists_leftInverse hf hi
  have hgc : ∀ t, g (γ t) = c t := fun t => by
    rw [← hg (c t), hc]
  have hd : ∀ t, IsLocalDiffeomorphAt J I ∞ g (γ t) := fun t => by
    have := hgd (c t)
    rwa [hc] at this
  refine ⟨⟨g ∘ γ.toFun, fun t => (hd t).contMDiffAt.comp t (γ.contMDiff_toFun t),
    fun t => congrArg g (γ.periodic t), fun s t h => γ.injective_mod s t ?_, fun t h => ?_⟩,
    fun t => (congrArg f (hgc t)).trans (hc t)⟩
  · have h' : c s = c t := by rw [← hgc, ← hgc]; exact h
    rw [← hc, ← hc, h']
  · rw [mfderiv_comp t ((hd t).contMDiffAt.mdifferentiableAt (by simp))
      (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
    exact γ.immersion t (((hd t).mfderivToContinuousLinearEquiv (by simp)).map_eq_zero_iff.1 h)

/-- A band in the image of an injective local diffeomorphism comes from a band. -/
theorem exists_lift_band (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f) {e : ℝ × ℝ → F}
    (he : IsAnnularBand J e) (her : range e ⊆ range f) :
    ∃ e' : ℝ × ℝ → G, IsAnnularBand I e' ∧ ∀ q, f (e' q) = e q := by
  choose c hc using fun q => her ⟨q, rfl⟩
  have : Nonempty G := ⟨c 0⟩
  obtain ⟨g, hg, hgd⟩ := exists_leftInverse hf hi
  have hfg : ∀ q, f (g (e q)) = e q := fun q => by rw [← hc q, hg]
  have hd : ∀ q, IsLocalDiffeomorphAt J I ∞ g (e q) := fun q => by
    have := hgd (c q)
    rwa [hc] at this
  refine ⟨g ∘ e, ⟨fun q => (hd q).contMDiffAt.comp q (he.contMDiff q),
    fun x s => congrArg g (he.periodic x s), fun p q h => he.injective_mod p q ?_, fun q => ?_⟩,
    hfg⟩
  · rw [← hfg p, ← hfg q]
    exact congrArg f h
  · rw [mfderiv_comp q ((hd q).contMDiffAt.mdifferentiableAt (by simp))
      (he.contMDiff.mdifferentiableAt (by simp))]
    exact (((hd q).mfderivToContinuousLinearEquiv (by simp)).bijective).comp
      (he.bijective_mfderiv q)

/-- A homotopy in the image of an injective local diffeomorphism comes from a homotopy. -/
theorem loopHomotopic_lift (hf : IsLocalDiffeomorph I J ∞ f) (hi : Injective f) {α β : ℝ → G}
    {η : ℝ × ℝ → F} (hη : Continuous η) (h0 : ∀ t, η (0, t) = f (α t))
    (h1 : ∀ t, η (1, t) = f (β t)) (hp : ∀ u t, η (u, t + 1) = η (u, t))
    (hr : ∀ q, η q ∈ range f) : LoopHomotopic α β := by
  have : Nonempty G := ⟨α 0⟩
  obtain ⟨g, hg, hgd⟩ := exists_leftInverse hf hi
  refine ⟨g ∘ η, continuous_iff_continuousAt.2 fun q => ?_, fun t => ?_, fun t => ?_,
    fun u t => congrArg g (hp u t)⟩
  · obtain ⟨x, hx⟩ := hr q
    exact (hx ▸ (hgd x).contMDiffAt.continuousAt).comp hη.continuousAt
  · rw [comp_apply, h0, hg]
  · rw [comp_apply, h1, hg]

end FurtherProofs.DInvariant.CurveIsotopy
