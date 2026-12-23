/-
Disjoint unions of framed links and maps of their isotopy classes, for the two notions of a framed
link.
-/
import Canon.Lemmas.Links2.Proofs.FramedLink.Image
import Canon.Lemmas.Skein.BallExistence
import Canon.Lemmas.Skein.BandLengthwise
import Canon.Lemmas.Skein.ComponentCount
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.LocalReparam

/-!
# Disjoint unions of framed links and maps of their classes

The framed links of the proofs are families of curves with a vector field, and the official ones are
unions of annuli, which thicken them (`Published2.Links.FramedLink.Thickens`).  Annuli thicken a
link as soon as they thicken one with the same framed points.  The operations on the two notions
agree.

## Main results

* `Published2.Links.FramedLink.thickens_disjointUnion_iff`: disjoint unions of framed links.
* `Published2.Links.FramedLink.classEquiv_map`: the maps of isotopy classes induced by embeddings.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.FramedLink

open Published2.FramedLinks
open _root_.Skein (IsBandFamily bandSet bandSet_append)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The curves of a framed link run inside the annuli that thicken it. -/
theorem Thickens.image_subset {K : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M}
    (h : Thickens K L) : L.image ⊆ K := by
  obtain ⟨b, -, hK, hL⟩ := h
  intro x hx
  obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
  rw [hK, ← hL]
  exact ⟨i, t, 0, by simp, rfl⟩

/-- Disjoint annuli that thicken two framed links thicken the union of the links. -/
theorem Thickens.union {K₁ K₂ : _root_.Skein.FramedLink I M} {L₁ L₂ : Canon.FramedLink I M}
    (h₁ : Thickens K₁ L₁) (h₂ : Thickens K₂ L₂) (hK : Disjoint (K₁ : Set M) K₂)
    (hL : Disjoint L₁.image L₂.image) : Thickens (disjointUnion K₁ K₂ hK) (L₁.union L₂ hL) := by
  obtain ⟨b₁, hb₁, e₁, t₁⟩ := h₁
  obtain ⟨b₂, hb₂, e₂, t₂⟩ := h₂
  refine ⟨Fin.append b₁ b₂, hb₁.append hb₂ (e₁ ▸ e₂ ▸ hK), ?_, fun i t => ?_⟩
  · exact (congrArg₂ _ e₁ e₂).trans (bandSet_append _ _).symm
  · show _ = Fin.append L₁.band L₂.band i t
    induction i using Fin.addCases with
    | left i => rw [Fin.append_left, Fin.append_left, t₁]
    | right i => rw [Fin.append_right, Fin.append_right, t₂]

omit [IsManifold I ∞ M] in
/-- The derivative of a map of the plane in the second direction. -/
private theorem mfderiv_across {f : ℝ × ℝ → M} {s : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (s, 0)) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (s, 0) ((0 : ℝ), (1 : ℝ)) : E) =
      mfderiv 𝓘(ℝ) I (fun a : ℝ => f (s, a)) 0 (1 : ℝ) := by
  have h : HasFDerivAt (fun a : ℝ => (s, a)) (ContinuousLinearMap.inr ℝ ℝ ℝ) 0 :=
    hasFDerivAt_prodMk_right s 0
  exact (congrArg (fun A : ℝ →L[ℝ] E => A 1)
    (hf.hasMFDerivAt.comp (0 : ℝ) h.hasMFDerivAt).mfderiv).symm

/-- Annuli that thicken a framed link thicken every link with the same framed points. -/
theorem Thickens.of_support_eq {K : _root_.Skein.FramedLink I M}
    {L L' : Canon.FramedLink I M} (h : Thickens K L) (hL : L.support = L'.support) :
    Thickens K L' := by
  have := K.t2Space
  obtain ⟨b, hb, hK, ht⟩ := h
  choose σ hσ using Canon.FramedLink.exists_component_of_support_subset hL.symm.subset
  choose τ hτ using Canon.FramedLink.exists_component_of_support_subset hL.subset
  have hστ : ∀ i, τ (σ i) = i := fun i => by
    obtain ⟨t, ht⟩ := hτ (σ i) (hσ i ⟨0, rfl⟩)
    exact (L'.isFramedLinkBand.injective _ _ t 0 ht).1
  have hτσ : ∀ j, σ (τ j) = j := fun j => by
    obtain ⟨t, ht⟩ := hσ (τ j) (hτ j ⟨0, rfl⟩)
    exact (L.isFramedLinkBand.injective _ _ t 0 ht).1
  choose u d hu hsm hd hshift using fun i => L'.exists_reparam i (σ i) (hσ i)
  have hd1 : ∀ i, d i = 1 ∨ d i = -1 := fun i => (hd i).imp And.left And.left
  have hdd : ∀ i, d i * d i = 1 := fun i => by rcases hd1 i with h | h <;> rw [h] <;> norm_num
  have hper : ∀ i x, d i * u i (x + 1) = d i * u i x + 1 := fun i x => by
    rw [hshift, mul_add, hdd]
  have key := ((hb.reindex (σ := σ) (LeftInverse.injective hστ)).mulSign hd1).comp_lengthwise
    (ρ := fun i s => d i * u i s) (fun i => contDiff_const.mul (hsm i)) hper (fun i x => by
      rw [deriv_const_mul _ ((hsm i).differentiable (by simp) x)]
      rcases hd i with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> linarith [h' x])
  have hdu : ∀ i s, d i * (d i * u i s) = u i s := fun i s => by rw [← mul_assoc, hdd, one_mul]
  simp only [hdu] at key
  refine ⟨_, key, ?_, fun i t => ?_⟩
  · rw [hK]
    ext x
    constructor
    · rintro ⟨j, s, t, ht, rfl⟩
      obtain ⟨s', hs'⟩ := SmoothReparam.surjective_of_add_one (ρ := fun s => d (τ j) * u (τ j) s)
        (continuous_const.mul (hsm (τ j)).continuous) (hper (τ j)) (d (τ j) * s)
      refine ⟨τ j, s', t, ht, ?_⟩
      have : u (τ j) s' = s := by
        rw [← hdu, show d (τ j) * u (τ j) s' = _ from hs', ← mul_assoc, hdd, one_mul]
      simp only [this, hτσ]
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨σ i, u i s, t, ht, rfl⟩
  · have hz : L'.band i t = L.band (σ i) (u i t) :=
      L.eq_band_of_mem_support (hL ▸ mem_iUnion.2 ⟨i, t, rfl⟩) (hu i t).symm
    rw [hz, ← ht]
    refine (_root_.Skein.OtherBridge.tangentMap_core_eq_iff (fun i p => b (σ i) (u i p.1, p.2)) i t
      _).2 ⟨rfl, ?_⟩
    exact (mfderiv_across ((key.1 i).mdifferentiableAt (by simp))).trans
      (mfderiv_across (s := u i t) ((hb.1 (σ i)).mdifferentiableAt (by simp))).symm

/-- The components of a link in one of two disjoint unions of annuli that together thicken it. -/
private theorem exists_sublink {K₁ K₂ : _root_.Skein.FramedLink I M} {L : Canon.FramedLink I M}
    {b : Fin L.numComponents → ℝ × ℝ → M} (hb : IsBandFamily I b)
    (hK : Disjoint (K₁ : Set M) K₂) (hs : (K₁ ∪ K₂ : Set M) = bandSet b)
    (ht : ∀ i t, tangentMap 𝓘(ℝ, ℝ × ℝ) I (b i) ⟨(t, 0), ((0 : ℝ), (1 : ℝ))⟩ = L.band i t) :
    ∃ L₁ : Canon.FramedLink I M, Thickens K₁ L₁ ∧
      L₁.support = ⋃ i ∈ {i | b i (0, 0) ∈ K₁}, range (L.band i) := by
  have := K₁.t2Space
  have hband : ∀ i s t, |t| ≤ 1 → (b i (s, t) ∈ K₁ ↔ b i (0, 0) ∈ K₁) := fun i s t ht => by
    have h0 : b i (0, 0) ∈ _root_.Skein.band b i := ⟨(0, 0), ⟨mem_univ _, by simp⟩, rfl⟩
    have h1 : b i (s, t) ∈ _root_.Skein.band b i := ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, rfl⟩
    have h2 : _root_.Skein.band b i ⊆ (K₁ ∪ K₂ : Set M) := by
      rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      rw [hs]
      exact ⟨i, s, t, abs_le.2 ht, rfl⟩
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 (hb.isConnected_band i).isPreconnected
      _ _ K₁.isClosed_coe K₂.isClosed_coe h2 (by rw [hK.inter_eq, inter_empty]) with h | h
    exacts [iff_of_true (h h1) (h h0),
      iff_of_false (disjoint_right.1 hK (h h1)) (disjoint_right.1 hK (h h0))]
  let e := (Finite.equivFin {i // b i (0, 0) ∈ K₁}).symm
  have he : Injective fun j => (e j).1 := Subtype.val_injective.comp e.injective
  refine ⟨⟨_, fun j => L.band (e j), fun _ => L.isFramedLinkBand.smooth _,
    fun _ => L.isFramedLinkBand.periodic _,
    fun _ _ s t h => (L.isFramedLinkBand.injective _ _ s t h).imp (fun h => he h) id,
    fun _ => L.isFramedLinkBand.independent _⟩, ⟨_, hb.reindex he, ?_, fun j => ht _⟩, ?_⟩
  · ext x
    constructor
    · intro hx
      obtain ⟨i, s, t, ht, rfl⟩ := hs.subset (.inl hx)
      exact ⟨e.symm ⟨i, (hband i s t ht).1 hx⟩, s, t, ht, by simp⟩
    · rintro ⟨j, s, t, ht, rfl⟩
      exact (hband _ s t ht).2 (e j).2
  · ext v
    simp only [Canon.FramedLink.support, mem_iUnion]
    exact ⟨fun ⟨j, h⟩ => ⟨e j, (e j).2, h⟩, fun ⟨i, hi, h⟩ => ⟨e.symm ⟨i, hi⟩, by simpa using h⟩⟩

/-- **Disjoint unions.**  Let `K₁` and `K₂` be disjoint unions of annuli in a Hausdorff manifold.
The links that the official disjoint union of `K₁` and `K₂` thickens are exactly the disjoint
unions, in the sense of the proofs, of a link that `K₁` thickens and a link that `K₂` thickens. -/
theorem thickens_disjointUnion_iff {K₁ K₂ : _root_.Skein.FramedLink I M}
    (hK : Disjoint (K₁ : Set M) K₂) {L : Canon.FramedLink I M} :
    Thickens (disjointUnion K₁ K₂ hK) L ↔
      ∃ L₁ L₂, Thickens K₁ L₁ ∧ Thickens K₂ L₂ ∧ L₁.IsDisjointUnion L₂ L := by
  constructor
  · rintro ⟨b, hb, hs, ht⟩
    obtain ⟨L₁, h₁, e₁⟩ := exists_sublink hb hK hs ht
    obtain ⟨L₂, h₂, e₂⟩ := exists_sublink hb hK.symm ((union_comm _ _).trans hs) ht
    refine ⟨L₁, L₂, h₁, h₂, hK.mono h₁.image_subset h₂.image_subset, ?_⟩
    have hu : {i | b i (0, 0) ∈ K₁} ∪ {i | b i (0, 0) ∈ K₂} = univ :=
      eq_univ_of_forall fun i => hs.superset ⟨i, 0, 0, by simp, rfl⟩
    rw [e₁, e₂, ← biUnion_union, hu, biUnion_univ, Canon.FramedLink.support]
  · rintro ⟨L₁, L₂, h₁, h₂, hL, hs⟩
    exact (h₁.union h₂ hK hL).of_support_eq ((L₁.support_union L₂ hL).trans hs.symm)

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold J ∞ N] [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space M] [T2Space N]
  [BoundarylessManifold I M] [BoundarylessManifold J N]

/-- **Maps of isotopy classes.**  Let `f` be a smooth injective immersion of oriented
three-manifolds without boundary.  The map of the isotopy classes of framed links that `f` induces
is the same for the links of the proofs and for the official ones. -/
theorem classEquiv_map (o : Canon.ManifoldOrientation I M) (hE : Module.finrank ℝ E = 3)
    (o' : Canon.ManifoldOrientation J N) (hE' : Module.finrank ℝ E' = 3) {f : M → N}
    (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))
    (c : Canon.LinkClass I M) :
    classEquiv o' hE' (c.map hf hinj himm) =
      classMap f hf hinj himm (fun _ _ => BoundarylessManifold.isInteriorPoint)
        (classEquiv o hE c) := by
  obtain ⟨L, rfl⟩ := Quotient.exists_rep c
  obtain ⟨K, hK⟩ := exists_thickens L
  refine (classEquiv_mk o' hE' (hK.map hf hinj himm
    fun _ _ => BoundarylessManifold.isInteriorPoint)).trans ?_
  change _ = classMap f hf hinj himm _ (classEquiv o hE (Canon.LinkClass.mk L))
  rw [classEquiv_mk o hE hK]
  rfl

end Published2.Links.FramedLink
