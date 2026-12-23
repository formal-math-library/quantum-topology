/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.RelKauffman.Directed
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.Relative.ArcTwist
import Canon.Lemmas.Skein.Relative.UnionRest

/-!
# The framing relation for relative framed links

In the relative Kauffman bracket skein module of a region of an oriented 3-manifold, one positive
twist of the framing of a relative framed link multiplies its class by `-A³`, whether the twisted
component is closed or has end points.

For a component with end points this is
`Skein.Directed.RelSkeinModule.mk_eq_neg_pow_three_smul_of_arcTwist`.  A twist of a closed component
takes place in the complement of the rectangles of the link, where the framing relation of the skein
module of an oriented 3-manifold applies.

## Main results

* `FurtherTheory.exists_isFramingTwist_opens`: a twist of a closed component of a relative framed
  link as a twist of a framed link in the complement of the other components.
* `FurtherTheory.isRelLink_of_twist`: a twist keeps the directions of the framed points.
* `FurtherTheory.mk_eq_neg_pow_three_smul_of_isRelFramingTwist`: the framing relation.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheory

open Skein Skein.StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W}

/-- Let `b` be pairwise disjoint annuli in the open set `U` which an oriented coordinate ball in `U`
meets in a flat strip cut across one of them.  Then some framed links `K` and `K'` of `U` are the
union of the annuli and this union with the flat strip replaced by the twisted strip, and `K'` is
obtained from `K` by a positive twist of the framing. -/
theorem exists_isFramingTwist_opens {n : ℕ} {b : Fin n → ℝ × ℝ → W} (hb : IsBandFamily I b)
    {U : TopologicalSpace.Opens W} (hbU : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ U)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ) (hφU : φ '' standardBall ⊆ U)
    (hstrip : IsCrossStrip b φ flatStrip)
    (hin : bandSet b ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall)) :
    ∃ K K' : FramedLink I U, IsFramingTwist (o.restrictOpens U) K K' ∧
      Subtype.val '' (K : Set U) = bandSet b ∧ Subtype.val '' (K' : Set U) =
        (bandSet b \ φ '' standardBall) ∪ φ '' (twistedStrip '' stripDomain ∩ standardBall) := by
  obtain ⟨ψ, hψ, hψφ⟩ := hφ.exists_opens hφU
  obtain ⟨c, hc, hcb⟩ := hb.exists_opens hbU
  have himg : ∀ T ⊆ standardBall, Subtype.val '' (ψ '' T) = φ '' T := fun T hT => by
    rw [image_image]
    exact image_congr fun x hx => hψφ x (hT hx)
  have hcset : Subtype.val '' bandSet c = bandSet b := image_val_bandSet hcb
  have hstrip' : IsCrossStrip c ψ flatStrip := by
    obtain ⟨i, t₀, c₀, e, hc₀, he, hs⟩ := hstrip
    refine ⟨i, t₀, c₀, e, hc₀, he, fun t ht s hs' => Subtype.ext ?_⟩
    have hes : |e * s| ≤ 1 := by
      rw [abs_mul, he, one_mul]
      exact abs_le.2 hs'
    rw [hcb i _ _ hes, hs t ht s hs']
    exact (hψφ _ (flat_mem_standardBall (abs_le.2 ht) (abs_le.2 hs'))).symm
  have hin' : bandSet c ∩ ψ '' standardBall = ψ '' (flatStrip '' stripDomain ∩ standardBall) := by
    refine Subtype.val_injective.image_injective ?_
    rw [image_inter Subtype.val_injective, hcset, himg _ subset_rfl, himg _ inter_subset_right, hin]
  obtain ⟨b', i₀, t₀, c₀, e, hw, hset⟩ := exists_isWide hc hψ hstrip' hin'
  set K' := surgeryLink hw (isStripOn_twistedStrip (Fin.elim0 : Fin 0 → _)) with hK'
  have hcoe : (K' : Set U) = (bandSet c \ ψ '' standardBall) ∪
      ψ '' (twistedStrip '' stripDomain ∩ standardBall) := by
    rw [hK', coe_surgeryLink, stripSet, iUnion_of_empty, union_empty, ← twistedStrip_image_inter,
      hset]
  refine ⟨⟨bandSet c, n, c, hc, rfl⟩, K',
    ⟨ψ, hψ, ⟨n, c, hc, rfl, hstrip'⟩, hin', ?_, ?_⟩, hcset, ?_⟩
  · rw [hcoe, union_inter_distrib_right, sdiff_inter_self, empty_union, inter_eq_left]
    exact image_mono inter_subset_right
  · rw [hcoe, union_sdiff_distrib, sdiff_sdiff, union_self,
      sdiff_eq_empty.2 (image_mono inter_subset_right), union_empty]
    rfl
  · rw [hcoe, image_union, image_sdiff Subtype.val_injective, hcset, himg _ subset_rfl,
      himg _ inter_subset_right]

variable {N : Set W} {k : ℕ} {ξ : Fin k → ℝ → W} {n m : ℕ} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W} {L L' : Set W} {φ : EuclideanSpace ℝ (Fin 3) → W}

/-- **A twist of a closed component takes place in the complement of the rectangles.**  Let the
relative framed link `L`, with the bands `b`, `a`, and the set `L'` coincide outside the image of
the standard ball under an oriented coordinate ball; inside, let `L` be the image of the flat strip,
a piece cut across an annulus of `L`, and `L'` the image of the twisted strip.  Then `L` and `L'`
are unions of the rectangles with framed links of the complement of the rectangles which differ by a
twist of the framing. -/
theorem exists_isFramingTwist_compl (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N)
    (hp : IsRelLinkParam I N ξ b a) (hL : L = bandSet b ∪ arcSet a)
    (hstrip : IsCrossStrip b φ flatStrip)
    (hin : L ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall))
    (hin' : L' ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall))
    (hout : L \ φ '' standardBall = L' \ φ '' standardBall) :
    ∃ (U : TopologicalSpace.Opens W) (K K' : FramedLink I U), (U : Set W) ⊆ interior N \ arcSet a ∧
      IsFramingTwist (o.restrictOpens U) K K' ∧ Subtype.val '' (K : Set U) ∪ arcSet a = L ∧
        Subtype.val '' (K' : Set U) ∪ arcSet a = L' := by
  -- the ball misses the rectangles
  have hφa : ∀ x ∈ φ '' standardBall, x ∉ arcSet a := by
    rintro x hx ⟨j, s', t', hs0, hs1, ht', he'⟩
    have h1 : x ∈ L ∩ φ '' standardBall :=
      ⟨hL ▸ Or.inr ⟨j, s', t', hs0, hs1, ht', he'⟩, hx⟩
    rw [hin, flatStrip_image_inter] at h1
    obtain ⟨_, ⟨⟨t, s⟩, ⟨ht, hs⟩, rfl⟩, hx'⟩ := h1
    obtain ⟨i, t₀, c, e, -, he, hb⟩ := hstrip
    refine hp.2.2.2.2.2.1 i j (t₀ + c * t) (e * s) ?_ (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩
      ((hb t ht s hs).trans (hx'.trans he'.symm))
    rw [abs_mul, he, one_mul]
    exact abs_le.2 hs
  let U : TopologicalSpace.Opens W :=
    ⟨interior N \ arcSet a, isOpen_interior.sdiff hp.isClosed_arcSet⟩
  have hbU : ∀ i s t, |t| ≤ 1 → b i (s, t) ∈ U := fun i s t ht => by
    refine ⟨hp.2.1 i s t ht, ?_⟩
    rintro ⟨j, s', t', hs0, hs1, ht', he⟩
    exact hp.2.2.2.2.2.1 i j s t ht (s', t') ⟨⟨hs0, hs1⟩, abs_le.1 ht'⟩ he.symm
  have hdisj : arcSet a ∩ φ '' standardBall = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hφa x hx.2 hx.1
  have hinb : bandSet b ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall) := by
    rw [← hin, hL, union_inter_distrib_right, hdisj, union_empty]
  obtain ⟨K, K', ht, hK, hK'⟩ := exists_isFramingTwist_opens (o := o) hp.1 (U := U) hbU hφ
    (fun x hx => ⟨hφN hx, hφa x hx⟩) hstrip hinb
  refine ⟨U, K, K', subset_rfl, ht, by rw [hK, hL], ?_⟩
  have h0 := sdiff_union_inter L' (φ '' standardBall)
  rw [← hout, hL, union_sdiff_distrib, sdiff_eq_self_iff_disjoint.2
    (disjoint_iff_inter_eq_empty.2 ((inter_comm _ _).trans hdisj))] at h0
  rw [hK', ← hin', union_right_comm, h0]

/-- **A twist keeps the directions of the framed points.**  A positive twist of the framing of a
relative framed link, made in a coordinate ball on a piece of one of its bands, gives a relative
framed link for the same directions of the framed points. -/
theorem isRelLink_of_twist (hφ : IsOrientedBall o φ) (hφN : φ '' standardBall ⊆ interior N)
    (hp : IsRelLinkParam I N ξ b a) (hL : L = bandSet b ∪ arcSet a)
    (hstrip : IsCrossStrip b φ flatStrip ∨ IsArcCrossStrip a φ flatStrip)
    (hin : L ∩ φ '' standardBall = φ '' (flatStrip '' stripDomain ∩ standardBall))
    (hin' : L' ∩ φ '' standardBall = φ '' (twistedStrip '' stripDomain ∩ standardBall))
    (hout : L \ φ '' standardBall = L' \ φ '' standardBall) : Directed.IsRelLink I N ξ L' := by
  rcases hstrip with hstrip | ⟨j₀, t₀, c, e, hc, he, hs⟩
  · obtain ⟨U, K, K', hU, -, -, rfl⟩ :=
      exists_isFramingTwist_compl hφ hφN hp hL hstrip hin hin' hout
    obtain ⟨n', c, hc, hKc⟩ := K'.exists_bands
    have hKc : (K' : Set U) = bandSet c := hKc
    refine ⟨n', m, fun i p => c i p, a, ⟨hc.comp_of_preserves contMDiff_subtype_val
      Subtype.val_injective (o.restrictOpens_preserves U), fun i s t _ => (hU (c i (s, t)).2).1,
      hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, fun i j s t _ p hp' heq => (hU (c i (s, t)).2).2 ?_,
      hp.2.2.2.2.2.2⟩, ?_⟩
    · exact ⟨j, p.1, p.2, hp'.1.1, hp'.1.2, abs_le.2 hp'.2, heq.symm⟩
    · rw [hKc, bandSet_comp]
  · have hw : ArcSurgery.IsArcWide I o N ξ b a φ j₀ t₀ c e :=
      ⟨hp, hφ, hφN, hc, he, hs, by rw [← hL, hin, flatStrip_image_inter]; rfl⟩
    have e2 : L' = ArcSurgery.surgerySet b a φ j₀ t₀ c e twistedStrip Fin.elim0 := by
      rw [ArcSurgery.surgerySet_eq hw (isStripOn_twistedStrip _), stripSet, iUnion_of_empty,
        union_empty,
        ← twistedStrip_image_inter, ← hin', ← hL, hout]
      exact (sdiff_union_inter _ _).symm
    rw [e2]
    exact ArcSurgery.isRelLink_surgerySet hw (isStripOn_twistedStrip _)

/-- **The framing relation for relative framed links.**  If the relative framed link `L'` is
obtained from `L` by one positive twist of the framing of a component, closed or with end points,
then `[L'] = -A³ [L]` in the relative Kauffman bracket skein module. -/
theorem mk_eq_neg_pow_three_smul_of_isRelFramingTwist (h : Directed.IsRelFramingTwist o N ξ L L')
    (R : Type*) [CommRing R] (A : Rˣ) :
    Directed.RelSkeinModule.mk o N ξ R A L' =
      -((A : R) ^ 3 • Directed.RelSkeinModule.mk o N ξ R A L) := by
  obtain ⟨-, φ, hφ, hφN, ⟨n, m, b, a, hp, hL, hstrip | hstrip⟩, hin, hin', hout⟩ := h
  · obtain ⟨U, K, K', hU, ht, rfl, rfl⟩ :=
      exists_isFramingTwist_compl hφ hφN hp hL hstrip hin hin' hout
    obtain ⟨f, hf⟩ := Directed.RelSkeinModule.exists_unionArcs_opens o R A hp hU
    have key := congrArg f (SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist _ R A ht)
    rwa [map_neg, map_smul, hf, hf] at key
  · exact Directed.RelSkeinModule.mk_eq_neg_pow_three_smul_of_arcTwist o R A hφ hφN hp hL hstrip
      hin hin' hout

end FurtherTheory
