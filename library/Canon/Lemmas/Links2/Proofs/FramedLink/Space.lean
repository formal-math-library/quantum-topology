/-
Framed links of space: curves with a vector field, and the shift against the blackboard framing.
-/
import Canon.Lemmas.CGP.ZeroFramedClosure
import Canon.Lemmas.Links2.Proofs.Knot.SpatialFramedLink
import Canon.Other.Proofs.Knot.Framed.Sphere
import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot
import Canon.Other.Proofs.Lemmas.Skein.SpaceBracket.Framing
import Canon.Published2.BlackboardFraming

/-!
# Framed links of space

The framed links of the manifold `ℝ³` in the proofs are the official framed links of `ℝ³`, with any
number of components, after the change of parameter `t ↦ t / 2π`.

## Main results

* `Published2.Links.FramedLink.spaceEquiv`: the framed links of space correspond.
* `Published2.Links.FramedLink.isSpaceKnot_iff`,
  `Published2.Links.FramedLink.spaceEquiv_spaceKnot_iff`: framed knots given by a curve and a vector
  field.
* `Published2.Links.FramedLink.isFramingShift_iff`: the number of twists by which the framing
  exceeds the blackboard framing.
-/

open scoped Manifold ContDiff
open Real Canon.Skein Canon.Skein.SpaceBracket Canon.Skein.WritheForm

noncomputable section

namespace Published2.Links.FramedLink

open Published2.BlackboardFraming

/-- A framed link of the manifold `ℝ³` in the proofs is the same as an official framed link of `ℝ³`
with any number of components.  The curves and the fields are the same, with period `1` in the
proofs and period `2π` in the official framed links. -/
def spaceEquiv : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ≃
    Σ n, Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  Equiv.trans ⟨toSpatial, Canon.SpatialFramedLink.toFramedLink, fun _ => rfl, fun _ => rfl⟩
    SpatialFramedLink.framedLinkEquiv

variable {p w : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- The framed knot of a curve `p` with a vector field `w` is the official framed knot `K` exactly
when `K` has this curve and this field. -/
theorem spaceEquiv_spaceKnot_iff (h : IsSpaceKnot p w)
    {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} :
    spaceEquiv (spaceKnot h) = ⟨1, K⟩ ↔
      ∀ t, K.toFun 0 t = p ((2 * π)⁻¹ * t) ∧ K.framing 0 t = w ((2 * π)⁻¹ * t) := by
  let K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1 := (spaceEquiv (spaceKnot h)).2
  have h' : spaceEquiv (spaceKnot h) = ⟨1, K'⟩ := rfl
  rw [h', Sigma.mk.injEq, heq_eq_eq, and_iff_right rfl]
  refine ⟨fun e t => e ▸ ⟨rfl, rfl⟩, fun e => Knot.FramedLink.ext' (fun i t => ?_) fun i t => ?_⟩
  · rw [Subsingleton.elim i 0]
    exact (e t).1.symm
  · rw [Subsingleton.elim i 0]
    exact (e t).2.symm

/-- A curve `p` with a vector field `w` is a framed knot of the proofs exactly when there is an
official framed knot with this curve and this field. -/
theorem isSpaceKnot_iff : IsSpaceKnot p w ↔ ∃ K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1,
    ∀ t, K.toFun 0 t = p ((2 * π)⁻¹ * t) ∧ K.framing 0 t = w ((2 * π)⁻¹ * t) := by
  refine ⟨fun h => ⟨(spaceEquiv (spaceKnot h)).2, fun _ => ⟨rfl, rfl⟩⟩, fun ⟨K, hK⟩ => ?_⟩
  have h (t : ℝ) : (2 * π)⁻¹ * (2 * π * t) = t := inv_mul_cancel_left₀ (by positivity) t
  let F := K.toPeriodOneFramed
  let j : Fin F.numComponents := (0 : Fin 1)
  obtain rfl : F.curve j = p := funext fun t => ((hK _).1).trans (congrArg p (h t))
  obtain rfl : F.framing j = w := funext fun t => ((hK _).2).trans (congrArg w (h t))
  exact ⟨F.smooth j, (F.isFraming j).smooth, fun t => ⟨F.periodic j t, (F.isFraming j).periodic t⟩,
    fun s t e => (F.eq_imp j j s t e).2, fun t => (LinearIndependent.pair_iff'
      (F.deriv_ne_zero j t)).2 fun a h => (F.isFraming j).ne_smul_deriv t a h.symm⟩

/-- A framed knot has the same self-linking number after its field is multiplied by a nonzero
number. -/
private theorem isSelfLinkingNumber_smul {K K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1}
    (hL : K.toLink = K'.toLink) {a : ℝ} (ha : a ≠ 0)
    (hv : ∀ t, K'.framing 0 t = a • K.framing 0 t) {z : ℤ} (hz : K.IsSelfLinkingNumber z) :
    K'.IsSelfLinkingNumber z := by
  obtain ⟨ε₁, hε₁, h₁⟩ := hz.exists_linkingIntegral_pushoff_eq
  obtain ⟨ε₂, hε₂, h₂⟩ := K.exists_pos_forall_linkingIntegral_pushoff_neg
  have ha' := abs_pos.2 ha
  refine K'.exists_pos_forall_link_pushoff 0 (div_pos (lt_min hε₁ hε₂) ha') fun ε h0 h1 => ?_
  have e₀ : K'.toFun 0 = K.toFun 0 := congrArg (fun P => P 0) hL.symm
  have e : K'.pushoff 0 ε = K.pushoff 0 (ε * a) := funext fun t => by
    simp [Knot.FramedLink.pushoff, e₀, hv, smul_smul]
  have hpos := mul_pos h0 ha'
  have hle := (le_div_iff₀ ha').1 h1
  rw [e, e₀]
  rcases ha.lt_or_gt with h | h
  · rw [abs_of_neg h] at hpos hle
    have := h₂ _ hpos (hle.trans (min_le_right _ _)) 0
    rw [mul_neg, neg_neg, ← mul_neg] at this
    exact this.trans (h₁ _ hpos (hle.trans (min_le_left _ _)))
  · rw [abs_of_pos h] at hpos hle
    exact h₁ _ hpos (hle.trans (min_le_left _ _))

variable {L : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- **The twists against the blackboard framing.**  Let `L` be a framed link of `ℝ³`, and let `c` be
a nonzero number.  The framing of the official framed link of `L` has `t` more positive twists than
the blackboard framing exactly when the projection of `L` to the plane has nowhere vanishing
velocity and `t` is the number `framingShift` of the proofs, which compares `L` with the vertical
field of length `c`. -/
theorem isFramingShift_iff {c : ℝ} (hc : c ≠ 0) {t : ℤ} :
    IsFramingShift (spaceEquiv L).2 t ↔ ∃ h, framingShift (L := L) h hc = t := by
  let F := toSpatial L
  have hF : ∀ i {z : ℤ}, F.linkingMatrix i i = z ↔
      ((spaceEquiv L).2.component i).IsSelfLinkingNumber z := fun i _ =>
    (show F.linkingMatrix i i = F.framingNumber i from dif_pos rfl) ▸
      SpatialFramedLink.framingNumber_eq_iff F i
  -- a blackboard framed link has the self-linking numbers of the vertical version
  have hV : ∀ h (B : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) L.numComponents), B.IsBlackboard →
      B.toLink = (spaceEquiv L).2.toLink → ∀ i {z : ℤ},
        (toSpatial (verticalVersion h hc)).linkingMatrix i i = z ↔
          (B.component i).IsSelfLinkingNumber z := fun h B hB hBK i _ => by
    let V := toSpatial (verticalVersion h hc)
    have hL : ((SpatialFramedLink.framedLinkEquiv V).2.component i).toLink =
        (B.component i).toLink := congrArg (fun P => P.component i) hBK.symm
    have hv : ∀ t, ((SpatialFramedLink.framedLinkEquiv V).2.component i).framing 0 t =
        c • (B.component i).framing 0 t := fun t => congrArg (c • ·) (hB i t).symm
    refine (show V.linkingMatrix i i = V.framingNumber i from dif_pos rfl) ▸
      (SpatialFramedLink.framingNumber_eq_iff V i).trans
        ⟨isSelfLinkingNumber_smul hL (inv_ne_zero hc) fun t => ?_,
          isSelfLinkingNumber_smul hL.symm hc hv⟩
    rw [hv, inv_smul_smul₀ hc]
  constructor
  · rintro ⟨B, k, b, hB, hBK, hk, hb, rfl⟩
    have h : ∀ i t, deriv (F.toLink.shadow i) t ≠ 0 := fun i t h0 => by
      have hd : HasDerivAt (F.curve i) (deriv (F.curve i) t) t :=
        ((F.smooth i).differentiable (by simp) t).hasDerivAt
      have hs : HasDerivAt (F.toLink.shadow i) (deriv (F.curve i) t 0, deriv (F.curve i) t 1) t :=
        ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hd)
      rw [hs.deriv, Prod.mk_eq_zero] at h0
      obtain ⟨z, hz⟩ : ∃ z : ℝ, deriv (F.curve i) t = z • EuclideanSpace.single 2 1 :=
        ⟨deriv (F.curve i) t 2, by ext j; fin_cases j <;> simp [h0]⟩
      have hz0 : z ≠ 0 := by
        rintro rfl
        exact F.deriv_ne_zero i t (by rw [hz, zero_smul])
      have hBF : B.toFun i = fun s => F.curve i ((2 * π)⁻¹ * s) := congrArg (fun P => P i) hBK
      refine hB.not_tangent i (2 * π * t) (z⁻¹ * (2 * π)) ?_
      rw [hBF, Knot.Link.deriv_curve_comp_const_mul, inv_mul_cancel_left₀ (by positivity), hz,
        smul_smul, smul_smul, show z⁻¹ * (2 * π) * (2 * π)⁻¹ * z = 1 by field_simp, one_smul]
    refine ⟨h, (framingShift_eq_sum h hc).trans (Finset.sum_congr rfl fun i _ => ?_)⟩
    rw [(hF i).2 (hk i), (hV h B hB hBK i).2 (hb i)]
  · rintro ⟨h, rfl⟩
    have hK : ∀ i t (a : ℝ), EuclideanSpace.single 2 1 ≠ a • deriv ((spaceEquiv L).2.toFun i) t :=
      fun i t a ha => (SpatialFramedLink.framedLinkEquiv
        (toSpatial (verticalVersion h hc))).2.not_tangent i t (c * a)
          ((congrArg (c • ·) ha).trans (mul_smul ..).symm)
    exact ⟨.blackboard (spaceEquiv L).2.toLink _ hK, _, _,
      Knot.FramedLink.isBlackboard_blackboard _ hK, rfl, fun i => (hF i).1 rfl, fun i => (hV h _
        (Knot.FramedLink.isBlackboard_blackboard _ hK) rfl i).1 rfl, framingShift_eq_sum h hc⟩

end Published2.Links.FramedLink
