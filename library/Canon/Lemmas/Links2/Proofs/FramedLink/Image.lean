/-
Images of framed links given by curves with a vector field and of framed links made of annuli.
-/
import Canon.Bridge.Proofs.Skein.Union
import Canon.Lemmas.Links2.Proofs.FramedLink.Basic
import Canon.Other.Proofs.Lemmas.Skein.FramedLinkMapAt
import Canon.Published2.FramedLinks.Operations

/-!
# Images of framed links

The image of a `Canon.FramedLink`, a family of closed curves with a vector field, is taken with the
differential of the map.  The official image `Published2.FramedLinks.pushforward` of a union of
disjoint annuli is the image of this set.  If annuli thicken a family of curves, the images of the
annuli thicken the image of the family.

## Main results

* `Published2.Links.FramedLink.Thickens.pushforward`: images respect thickening.
* `Published2.Links.FramedLink.Thickens.map`: the case of `Canon.FramedLink.map`, for immersions.
* `Published2.Links.FramedLink.exists_thickens_mapAt`: the case of `Canon.FramedLink.mapAt`, for
  maps that are local diffeomorphisms along the link only.
-/

open Set Function Topology Filter
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open _root_.Skein Published2.FramedLinks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map that is smooth near the annuli swept out by a family of bands, injective on them,
immersive at their points and sends these to interior points carries the family, changed far from
the annuli, to a family of bands. -/
theorem exists_isBandFamily_image {n : ℕ} {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b)
    {f : M → N} (hf : ∀ᶠ x in 𝓝ˢ (bandSet b), ContMDiffAt I J ∞ f x) (hinj : InjOn f (bandSet b))
    (hd : ∀ x ∈ bandSet b, Injective (mfderiv I J f x))
    (hint : ∀ x ∈ bandSet b, J.IsInteriorPoint (f x)) :
    ∃ b' : Fin n → ℝ × ℝ → N, IsBandFamily J b' ∧ f '' bandSet b = bandSet b' ∧
      ∀ i s t, |t| ≤ 1 → b' i =ᶠ[𝓝 (s, t)] fun p => f (b i p) := by
  obtain ⟨U, hU, hLU, hfU⟩ := eventually_nhdsSet_iff_exists.1 hf
  have hmem : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ bandSet b := fun i s t ht => ⟨i, s, t, ht, rfl⟩
  choose ε hε hεU using fun i => exists_wider_strip (hb.1 i).continuous (hb.2.1 i) hU
    fun s t ht => hLU (hmem i s t ht)
  choose φ hφ hφ1 hφε using fun i => exists_squeeze (hε i)
  have hφt : ∀ i t, |t| ≤ 1 → φ i t = t := fun i t ht => (hφ1 i t ht).self_of_nhds
  have hsq : ∀ i s t, |t| ≤ 1 →
      (fun p : ℝ × ℝ => f (b i (p.1, φ i p.2))) =ᶠ[𝓝 (s, t)] fun p => f (b i p) :=
    fun i s t ht => by
      filter_upwards [(continuous_snd.tendsto (s, t)).eventually (hφ1 i t ht)] with p hp
      rw [show φ i p.2 = p.2 from hp]
  refine ⟨fun i p => f (b i (p.1, φ i p.2)), ⟨fun i p => ?_, fun i s t => ?_, fun i s t ht => ?_,
    fun i j s t s' t' ht ht' h => ?_, fun i s t ht => ?_⟩, ?_, hsq⟩
  · have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, φ i p.2) :=
      contDiff_fst.prodMk ((hφ i).comp contDiff_snd)
    exact ContMDiffAt.comp (I' := I) p (hfU _ (hεU i _ _ (hφε i _)))
      (((hb.1 i).comp h1.contMDiff) p)
  · simp only [hb.2.1]
  · rw [(hsq i s t ht).mfderiv_eq, show mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun p => f (b i p)) (s, t) =
      (mfderiv I J f (b i (s, t))).comp (mfderiv 𝓘(ℝ, ℝ × ℝ) I (b i) (s, t)) from
      mfderiv_comp (s, t) ((hfU _ (hLU (hmem i s t ht))).mdifferentiableAt (by simp))
        ((hb.1 i).mdifferentiableAt (by simp))]
    exact (hd _ (hmem i s t ht)).comp (hb.2.2.1 i s t ht)
  · simp only [hφt i t ht, hφt j t' ht'] at h
    exact hb.2.2.2.1 i j s t s' t' ht ht' (hinj (hmem i s t ht) (hmem j s' t' ht') h)
  · simp only [hφt i t ht]
    exact hint _ (hmem i s t ht)
  · ext y
    constructor
    · rintro ⟨_, ⟨i, s, t, ht, rfl⟩, rfl⟩
      exact ⟨i, s, t, ht, by simp only [hφt i t ht]⟩
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨b i (s, t), ⟨i, s, t, ht, rfl⟩, by simp only [hφt i t ht]⟩

variable [IsManifold I ∞ M] [IsManifold J ∞ N] [T2Space N]

/-- **Images respect thickening.**  If annuli thicken the framed link `L`, then the official image
of the annuli under a map `f` thickens the framed link with the images of the curves and of the
vectors of `L` under `f` and its differential. -/
theorem Thickens.pushforward {K : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M}
    (h : Thickens K L) {f : M → N} (hf : ∀ᶠ x in 𝓝ˢ (K : Set M), ContMDiffAt I J ∞ f x)
    (hinj : InjOn f K) (hd : ∀ x ∈ K, Injective (mfderiv I J f x))
    (hint : ∀ x ∈ K, J.IsInteriorPoint (f x))
    (hL' : Canon.IsFramedLinkBand fun i t => tangentMap I J f (L.band i t)) :
    Thickens (FramedLinks.pushforward K f hf hinj hd hint) ⟨L.numComponents, _, hL'⟩ := by
  obtain ⟨b, hb, hK, hL⟩ := h
  have hmem : ∀ x, x ∈ K ↔ x ∈ bandSet b := fun x => by rw [← hK]; rfl
  obtain ⟨b', hb', hfb, hbb'⟩ := exists_isBandFamily_image (J := J) hb (f := f) (by rwa [← hK])
    (by rwa [← hK]) (fun x hx => hd x ((hmem x).2 hx)) (fun x hx => hint x ((hmem x).2 hx))
  refine ⟨b', hb', ?_, fun i t => ?_⟩
  · rw [← hfb, ← hK]
    rfl
  · have h0 : b i (t, 0) ∈ bandSet b := ⟨i, t, 0, by simp, rfl⟩
    have hfb : MDifferentiableAt I J f (b i (t, 0)) :=
      (hf.self_of_nhdsSet _ ((hmem _).2 h0)).mdifferentiableAt (by simp)
    have hev := hbb' i t 0 (by simp)
    change tangentMap 𝓘(ℝ, ℝ × ℝ) J (b' i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ =
      tangentMap I J f (L.band i t)
    rw [← hL, ← tangentMap_comp_at
      (⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))
      hfb ((hb.1 i).mdifferentiableAt (by simp))]
    exact Bundle.TotalSpace.ext hev.self_of_nhds
      (heq_of_eq (DFunLike.congr_fun hev.mfderiv_eq _))

/-- **Images under immersions agree**: if annuli thicken the framed link `L` and `f` is an injective
immersion that sends the annuli to the interior, then the official image of the annuli thickens the
image of `L` in the sense of `Canon.FramedLink.map`. -/
theorem Thickens.map {K : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M}
    (h : Thickens K L) {f : M → N} (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) (hint : ∀ x ∈ K, J.IsInteriorPoint (f x)) :
    Thickens (FramedLinks.pushforward K f (.of_forall hf) hinj.injOn (fun x _ => himm x) hint)
      (L.map hf hinj himm) :=
  h.pushforward _ _ _ _ _

variable [T2Space M] [FiniteDimensional ℝ E]

/-- A framed link in the interior of the manifold has a thickening in every neighbourhood. -/
theorem exists_thickens_subset {L : Canon.FramedLink I M}
    (hL : ∀ x ∈ L.image, I.IsInteriorPoint x) {U : Set M} (hU : IsOpen U) (hLU : L.image ⊆ U) :
    ∃ K : _root_.Skein.FramedLink I M, Thickens K L ∧ (K : Set M) ⊆ U := by
  obtain ⟨b, hb, hbL⟩ := OtherBridge.exists_isGermOf hL
  obtain ⟨ε, hε, hfam⟩ := OtherBridge.exists_pos_forall_isBandFamily hb
  obtain ⟨δ, hδ, hδU⟩ := OtherBridge.exists_pos_forall_bandSet_thinBand_subset
    (fun i => (hb.1 i).continuous) hb.2.1 hU fun i s => by
      rw [show b i (s, 0) = (L.band i s).proj from congrArg Bundle.TotalSpace.proj (hbL i s)]
      exact hLU (L.proj_band_mem_image i s)
  have hw : 0 < min ε δ := lt_min hε hδ
  have hs := isBandFamily_squashBand hw (hfam _ hw (min_le_left _ _))
  refine ⟨⟨_, _, _, hs, rfl⟩, ⟨_, hs, rfl, fun i t => ?_⟩, ?_⟩
  · rw [← hbL]
    refine (OtherBridge.tangentMap_core_eq_iff _ i t _).2
      ⟨?_, OtherBridge.mfderiv_squashBand i (hb.1 i) _ t _⟩
    simp [OtherBridge.squashBand, tangentMap]
  · refine Subset.trans ?_ (hδU _ hw (min_le_right _ _))
    rintro _ ⟨i, s, t, -, rfl⟩
    refine ⟨i, s, OtherBridge.squash (min ε δ) t / min ε δ, ?_, ?_⟩
    · rw [abs_div, abs_of_pos hw, div_le_one hw]
      exact OtherBridge.abs_squash_le hw t
    · rw [thinBand_apply, mul_div_cancel₀ _ hw.ne']
      rfl

/-- **Images of framed links agree**: for a framed link `L` in the interior of a manifold and an
injective map `f` that is a local diffeomorphism along `L`, there are annuli that thicken `L` and
whose official image under `f` is defined and thickens the image of `L` in the sense of
`Canon.FramedLink.mapAt`. -/
theorem exists_thickens_mapAt {L : Canon.FramedLink I M} (hL : ∀ x ∈ L.image, I.IsInteriorPoint x)
    {f : M → N} (hinj : Injective f)
    (hf : ∀ i t, IsLocalDiffeomorphAt I J ∞ f (L.band i t).proj) :
    ∃ (K : _root_.Skein.FramedLink I M) (h₁ : ∀ᶠ x in 𝓝ˢ (K : Set M), ContMDiffAt I J ∞ f x)
      (h₂ : ∀ x ∈ K, Injective (mfderiv I J f x)) (h₃ : ∀ x ∈ K, J.IsInteriorPoint (f x)),
      Thickens K L ∧
        Thickens (FramedLinks.pushforward K f h₁ hinj.injOn h₂ h₃) (L.mapAt hinj hf) := by
  have hU : IsOpen {x | IsLocalDiffeomorphAt I J ∞ f x} := isOpen_iff_mem_nhds.2
    fun x ⟨Φ, hx, hΦ⟩ => mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨K, hKL, hKU⟩ := exists_thickens_subset hL hU fun x hx => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact hf i t
  refine ⟨K, mem_nhdsSet_iff_forall.2 fun x hx => ?_, fun x hx => ?_, fun x hx => ?_, hKL, ?_⟩
  · filter_upwards [hU.mem_nhds (hKU hx)] with y hy
    exact hy.contMDiffAt
  · exact ((hKU hx).mfderivToContinuousLinearEquiv (by simp)).injective
  · exact ((hKU hx).isInteriorPoint_iff (by simp)).1 (isInteriorPoint_of_mem hx)
  · exact hKL.pushforward _ _ _ _ _

end Published2.Links.FramedLink
