/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.SLnInjective.PictureLift
import Canon.Lemmas.FurtherTheorems.SLnInjective.PositionEndsPort
import Canon.Lemmas.Skein.SLnCut.PlugWeb

/-!
# The framed points of a web near straight ends

Near an end which is straight in the chart at the port of a boundary edge a web has the picture of a
straight strand.

## Main results

* `FurtherTheorems.SLnInjective.IsLineEnd.framedPointsAt_eq`: the oriented framed points there.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Bundle

noncomputable section

namespace FurtherTheorems.SLnInjective

open Skein Skein.SLnCut Skein.WallTangle Skein.WebPicture

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- The oriented framed points of two curves with the same framed point and opposite directions. -/
theorem framedPointsAt_eq_reverseDirection {F G : ℝ → TangentBundle J M} {s s' : Set ℝ}
    {t t' r : ℝ} (h : F t = G t') (hr : 0 < r)
    (hv : @Eq E (curveVelocity F s t) (-(r • (show E from curveVelocity G s' t')))) :
    framedPointsAt F s t = reverseDirection (framedPointsAt G s' t') := by
  have hp : (F t).proj = (G t').proj := congrArg TotalSpace.proj h
  have h2 : @Eq E (F t).2 (G t').2 :=
    congrArg (fun p : TangentBundle J M => (show E from p.2)) h
  set v : E := curveVelocity F s t with hvF
  set v' : E := curveVelocity G s' t' with hvG
  replace hv : v = -(r • v') := hv
  have hc : ∀ a : ℝ, (a / r) • v = -(a • v') := fun a => by
    rw [hv, smul_neg, smul_smul, div_mul_cancel₀ a hr.ne']
  have hc' : ∀ a : ℝ, a • v = -((a * r) • v') := fun a => by
    rw [hv, smul_neg, smul_smul]
  ext ⟨p, u, w⟩
  constructor
  · rintro ⟨a, b, c, ha, hb, hx⟩
    obtain ⟨rfl, hx'⟩ := Sigma.mk.inj hx
    obtain ⟨hu, hw⟩ := Prod.ext_iff.1 (eq_of_heq hx')
    refine ⟨a * r, b, -(c * r), mul_pos ha hr, hb, tangentPair_ext hp ?_ ?_⟩
    · exact (congrArg (- · : E → E) (hu.trans (hc' a))).trans (neg_neg _)
    · exact (hw.trans (congrArg₂ (fun v w : E => b • v + w) h2 (hc' c))).trans
        (congrArg (b • (show E from (G t').2) + · : E → E) (neg_smul (c * r) v').symm)
  · rintro ⟨a, b, c, ha, hb, hx⟩
    obtain ⟨rfl, hx'⟩ := Sigma.mk.inj hx
    obtain ⟨hu, hw⟩ := Prod.ext_iff.1 (eq_of_heq hx')
    refine ⟨a / r, b, -c / r, div_pos ha hr, hb, tangentPair_ext hp.symm ?_ ?_⟩
    · exact ((neg_neg (show E from u)).symm.trans (congrArg (- · : E → E) hu)).trans (hc a).symm
    · refine hw.trans (congrArg₂ (fun v w : E => b • v + w) h2.symm ?_)
      refine Eq.trans ?_ (hc (-c)).symm
      show c • v' = -(-c • v')
      rw [neg_smul, neg_neg]

/-- The images of the oriented framed points at a time. -/
theorem image_framedPointsAt {Φ : M → N} {F : ℝ → TangentBundle J M} {s : Set ℝ} {t : ℝ}
    (hΦ : MDifferentiableAt J J' Φ (F t).proj)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) s t) :
    tangentPairMap Φ '' framedPointsAt F s t =
      framedPointsAt (fun t => tangentMap J J' Φ (F t)) s t := by
  ext x
  constructor
  · rintro ⟨y, ⟨a, b, c, ha, hb, rfl⟩, rfl⟩
    refine ⟨a, b, c, ha, hb, ?_⟩
    rw [curveVelocity_tangentMap hΦ hF hs]
    simp [tangentPairMap, tangentMap]
    exact ⟨rfl, rfl⟩
  · rintro ⟨a, b, c, ha, hb, rfl⟩
    refine ⟨_, ⟨a, b, c, ha, hb, rfl⟩, ?_⟩
    rw [curveVelocity_tangentMap hΦ hF hs]
    simp [tangentPairMap, tangentMap]
    exact ⟨rfl, rfl⟩

end General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  {F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {b : Bool} {a h ρ : ℝ} {ξ : ℝ → ℝ}
  {ch : OpenPartialHomeomorph S (EuclideanHalfSpace 2)} {κ : EuclideanSpace ℝ (Fin 2) → S}
  {ε : Fin 3 → ℝ}

/-- **The oriented framed points near a straight end** are those of a straight strand. -/
theorem IsLineEnd.framedPointsAt_eq (hl : IsLineEnd ch F b a h ρ ξ)
    (hch : ∀ q ∈ ch.target, ch.symm q = κ q.1) (hh : heightTilt ε a = h)
    (hΦ : ∀ p : EuclideanHalfSpace 2 × ℝ, p.1.1 1 = a → MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart κ ε) p) {t : ℝ} (ht : t ∈ endTimes b ρ) :
    framedPointsAt F (Icc 0 1) t = oriented (!b) (tangentPairMap (halfThickChart κ ε) ''
      framedPointsAt (halfCurve (fun t => t) (fun _ => a) fun _ => 0) (Ici 0) (ξ t)) := by
  set H := halfCurve (fun t => t) (fun _ => a) fun _ => 0 with hH
  set G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun r =>
    tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (halfThickChart κ ε) (H r) with hG
  have hξ : ∀ r ∈ endTimes b ρ, ξ r ∈ Ici (0 : ℝ) := fun r hr => (hl.mem r hr).1
  have hcoe : ∀ r : ℝ, 0 ≤ r → (halfPoint r a).1 = !₂[r, a] := fun r hr =>
    (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hr)
  have hΦH : ∀ r : ℝ, 0 ≤ r → MDifferentiableAt ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (halfThickChart κ ε) (H r).proj := fun r hr => hΦ _ (by
    show (halfPoint r a).1 1 = a
    rw [hcoe r hr]
    rfl)
  have hHd : ∀ r ∈ Ici (0 : ℝ), MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun r => (H r).proj) (Ici 0) r := fun r hr => by
    have h1 : ContDiff ℝ ∞ fun r : ℝ => ((!₂[r, a], 0) : ModelVec) := by
      refine (contDiff_euclidean.2 fun i => ?_).prodMk contDiff_const
      fin_cases i
      exacts [contDiff_id, contDiff_const]
    exact (contMDiffOn_modelPoint_comp h1.contDiffOn (fun t ht => ht) r hr).mdifferentiableWithinAt
      (by simp)
  -- the edge is the image of the strand
  have hFG : ∀ r ∈ endTimes b ρ, F r = G (ξ r) := fun r hr => by
    have h0 := hξ r hr
    have h1 : G (ξ r) = upAt (halfThickChart κ ε (halfPoint (ξ r) a, 0)) :=
      tangentMap_halfThickChart (hΦH _ h0)
    rw [h1, hl.eq_upAt r hr]
    refine congrArg upAt (Prod.ext ?_ ?_)
    · exact hch _ (hl.mem r hr).2
    · show h = 0 + heightTilt ε ((halfPoint (ξ r) a).1 1)
      rw [hcoe _ h0, zero_add]
      exact hh.symm
  have hρ1 : ρ ≤ 1 := hl.lt_half.le.trans (by norm_num)
  have hT := uniqueDiffOn_endTimes (b := b) hρ1
  have hd := (hl.contDiffOn.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hv : @Eq (EuclideanSpace ℝ (Fin 2) × ℝ) (curveVelocity F (Icc 0 1) t)
      (derivWithin ξ (endTimes b ρ) t • (show EuclideanSpace ℝ (Fin 2) × ℝ from
        curveVelocity G (Ici 0) (ξ t))) := by
    refine (curveVelocity_endTimes F ht).symm.trans ((curveVelocity_congr ht fun r hr =>
      congrArg TotalSpace.proj (hFG r hr)).trans ?_)
    exact curveVelocity_reparam (F := G) ((hΦH _ (hξ t ht)).comp_mdifferentiableWithinAt
      (f := fun r => (H r).proj) _ (hHd _ (hξ t ht))) hd hξ (hT t ht).uniqueMDiffWithinAt
  rw [image_framedPointsAt (hΦH _ (hξ t ht)) (hHd _ (hξ t ht))
    (uniqueDiffOn_Ici 0 _ (hξ t ht)).uniqueMDiffWithinAt]
  have hpos := hl.deriv_pos t ht
  cases b
  · exact framedPointsAt_congr (hFG t ht) (by simpa [endSign, endTime] using hpos) hv
  · refine framedPointsAt_eq_reverseDirection (r := -derivWithin ξ (endTimes true ρ) t) (hFG t ht)
      ?_ (hv.trans ?_)
    · norm_num [endSign, endTime] at hpos
      exact neg_pos.2 hpos
    · rw [neg_smul, neg_neg]

end FurtherTheorems.SLnInjective
