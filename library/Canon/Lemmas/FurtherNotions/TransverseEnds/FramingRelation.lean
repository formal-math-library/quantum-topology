/-
The framing relation in the relative skein module.
-/
import Canon.Lemmas.FurtherTheory.RelFramingRelation
import Canon.Lemmas.FurtherNotions.TransverseEnds.ModuleMap
import Canon.Lemmas.FurtherNotions.TransverseEnds.Regions
import Canon.Skein.RelativeKauffman

/-!
# The framing relation in the relative skein module

One positive twist of the framing of a relative framed link multiplies its class in the relative
Kauffman bracket skein module by `-A³`.  The twisted link respects the directions of the framed
points which the given one respects, so this follows from the relation for the bands that respect
given directions (`FurtherTheory.mk_eq_neg_pow_three_smul_of_isRelFramingTwist`).

## Main results

* `FurtherNotions.TransverseEnds.exists_sign_isRelFramingTwist`: common directions for a twist.
* `FurtherNotions.TransverseEnds.IsPushable.mk_eq_neg_pow_three_smul`: the framing relation in a region
  which can be pushed inwards near its framed points.
* `FurtherNotions.TransverseEnds.mk_eq_neg_pow_three_smul_univ`: the framing relation in a manifold.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {o : Manifold.Orientation I W} {N K : Set W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {L L' : Set W}

/-- **Common directions for a twist.**  A relative framed link and the same link with one positive
twist of the framing respect common directions of the framed points. -/
theorem exists_sign_isRelFramingTwist (h : IsRelFramingTwist o N ξ L L') :
    ∃ δ : Fin k → ℝ, (∀ i, |δ i| = 1) ∧
      Directed.IsRelFramingTwist o N (fun i t => ξ i (δ i * t)) L L' := by
  obtain ⟨-, φ, hφ, hφN, ⟨n, m, b, a, ⟨⟨δ, hδ, hp⟩, -⟩, hL, hs⟩, h1, h2, h3⟩ := h
  exact ⟨δ, hδ, FurtherTheory.isRelLink_of_twist hφ hφN hp hL hs h1 h2 h3, φ, hφ, hφN,
    ⟨n, m, b, a, hp, hL, hs⟩, h1, h2, h3⟩

variable [FiniteDimensional ℝ E]

/-- **The framing relation** in a region which can be pushed inwards near its framed points: one
positive twist of the framing of a relative framed link multiplies its class by `-A³`. -/
theorem IsPushable.mk_eq_neg_pow_three_smul (hN : IsPushable I N K) (hξ : IsFramedPoints I N ξ)
    (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K) (h : IsRelFramingTwist o N ξ L L') (R : Type*)
    [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk o N ξ R A L' = -((A : R) ^ 3 • RelSkeinModule.mk o N ξ R A L) := by
  obtain ⟨δ, hδ, hd⟩ := exists_sign_isRelFramingTwist h
  obtain ⟨Φ, hΦ⟩ := hN.exists_linearMap hξ hK hδ o R A
  have key := congrArg Φ (FurtherTheory.mk_eq_neg_pow_three_smul_of_isRelFramingTwist hd R A)
  obtain ⟨hL', φ, -, -, ⟨n, m, b, a, hb, hL, -⟩, -⟩ := id h
  obtain ⟨hd', φ', -, -, ⟨n', m', b', a', hp, hLp, -⟩, -⟩ := id hd
  rwa [map_neg, map_smul, hΦ L' hd' hL', hΦ L ⟨n', m', b', a', hp, hLp⟩ ⟨n, m, b, a, hb, hL⟩] at key

/-- **The framing relation** for relative framed links in a manifold: one positive twist of the
framing multiplies the class by `-A³`. -/
theorem mk_eq_neg_pow_three_smul_univ (hξ : IsFramedPoints I univ ξ)
    (h : IsRelFramingTwist o univ ξ L L') (R : Type*) [CommRing R] (A : Rˣ) :
    RelSkeinModule.mk o univ ξ R A L' = -((A : R) ^ 3 • RelSkeinModule.mk o univ ξ R A L) := by
  have hcomp : IsCompact (⋃ i, ξ i '' Icc (-1) 1) :=
    isCompact_iUnion fun i => isCompact_Icc.image_of_continuousOn (hξ.1 i).continuousOn
  exact (isPushable_univ hcomp).mk_eq_neg_pow_three_smul hξ
    (fun i t ht => mem_iUnion.2 ⟨i, t, ht, rfl⟩) h R A

end FurtherNotions.TransverseEnds
