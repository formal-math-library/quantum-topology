/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Kontsevich.FramedLimit.PushFamilyBasic
import Canon.Lemmas.Kontsevich.FramedLimit.TipCharts
import Canon.Lemmas.Kontsevich.Invariance.FormBound

/-!
# The velocity of the push-offs

The copies `K_u` of a framed knot `K` move, at the time `0`, with the unit vector of the framing,
which is nowhere tangent to `K`.  So the points of `K_u` at a fixed height of an edge move with
nonzero velocity, and near a critical point the time and the variable of the chart are coordinates
of the plane.

## Main results

* `IsPushFamily.exists_hasStrictFDerivAt_tipChart`: the chart at a critical point has an injective
  derivative.
* `IsPushFamily.exists_hasStrictFDerivAt_pos`: the points of a fixed height move.
-/

open Set Filter
open scoped ContDiff Topology Manifold

noncomputable section

namespace Kontsevich.FramedLimit

open Invariance

variable {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {G : ℝ → Knot3} {c : ℕ}
    {s : Fin (c + 1) → ℝ} {up : Fin c → Bool} {ξ : Fin c → ℝ → ℝ → ℝ} {δ : ℝ}

/-- The complex coordinate of a point of `ℝ³`, as a linear map. -/
def planarMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ) ∘L
    (EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
      (EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)

/-- The complex coordinate of a knot is that of its points. -/
theorem planar_eq_planarMap (K' : Knot3) (x : ℝ) :
    integral.planar K' 0 x = planarMap (K' 0 x) := rfl

/-- A vector without complex coordinate and without height is zero. -/
theorem eq_zero_of_planarMap {v : EuclideanSpace ℝ (Fin 3)} (h : planarMap v = 0) (h2 : v 2 = 0) :
    v = 0 := by
  ext i
  fin_cases i
  · exact congrArg Complex.re h
  · exact congrArg Complex.im h
  · exact h2

/-- The unit vector of the framing. -/
def unitFraming (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) (x : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  (‖K.framing 0 x‖)⁻¹ • K.framing 0 x

/-- The unit vector of the framing and the velocity of the knot are linearly independent. -/
theorem unitFraming_independent (K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1) {x a b : ℝ}
    (h : a • unitFraming K x + b • deriv (K.toFun 0) x = 0) : a = 0 ∧ b = 0 := by
  have hn : K.framing 0 x ≠ 0 := fun h0 => K.not_tangent' 0 x 0 (by rw [h0, zero_smul])
  have hn' : ‖K.framing 0 x‖ ≠ 0 := norm_ne_zero_iff.2 hn
  have ha : a = 0 := by
    by_contra ha
    refine K.not_tangent' 0 x (-(a * ‖K.framing 0 x‖⁻¹)⁻¹ * b) ?_
    rw [unitFraming, smul_smul] at h
    rw [mul_smul, neg_smul, ← smul_neg, ← eq_neg_of_add_eq_zero_left h, smul_smul,
      inv_mul_cancel₀ (mul_ne_zero ha (inv_ne_zero hn')), one_smul]
  refine ⟨ha, ?_⟩
  rw [ha, zero_smul, zero_add] at h
  refine (smul_eq_zero.1 h).resolve_right fun hv => K.mfderiv_ne_zero 0 x ?_
  rw [mfderiv_eq_fderiv]
  exact ContinuousLinearMap.ext_ring hv

namespace IsPushFamily

variable (h : IsPushFamily K G s up ξ δ)

include h

/-- The weight of an edge does not depend on the time. -/
theorem edgeWeight_eq {u : ℝ} (hu : u ∈ Ioo (-δ) δ) (e : Fin c) (t : ℝ) :
    (pushPicture G s up ξ u).edgeWeight e t = (pushPicture G s up ξ 0).edgeWeight e t := by
  unfold Picture.edgeWeight
  rw [h.lo_eq hu, h.hi_eq hu]

/-- The levels of the critical points do not depend on the time. -/
theorem tipLevel_eq {u : ℝ} (hu : u ∈ Ioo (-δ) δ) (e : Fin c) :
    (pushPicture G s up ξ u).tipLevel e = (pushPicture G s up ξ 0).tipLevel e := by
  unfold pushPicture
  rw [IsArcData.tipLevel_eq, IsArcData.tipLevel_eq, h.height_eq_height_zero hu]

/-- The family of push-offs has at the time `0` the unit vector of the framing as its velocity. -/
theorem exists_hasStrictFDerivAt (x : ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3),
      HasStrictFDerivAt (fun p : ℝ × ℝ => G p.1 0 p.2) L (0, x) ∧
        ∀ a b, L (a, b) = a • unitFraming K x + b • deriv (K.toFun 0) x := by
  have hs : HasStrictFDerivAt (fun p : ℝ × ℝ => G p.1 0 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => G p.1 0 p.2) (0, x)) (0, x) :=
    h.isArcData.smooth.contDiffAt.hasStrictFDerivAt (by simp)
  refine ⟨_, hs, fun a b => ?_⟩
  have h1 : fderiv ℝ (fun p : ℝ × ℝ => G p.1 0 p.2) (0, x) (1, 0) = unitFraming K x := by
    have e1 : HasDerivAt (fun u : ℝ => G u 0 x)
        (fderiv ℝ (fun p : ℝ × ℝ => G p.1 0 p.2) (0, x) (1, 0)) 0 :=
      hs.hasFDerivAt.comp_hasDerivAt (f := fun u : ℝ => (u, x)) 0
        ((hasDerivAt_id' 0).prodMk (hasDerivAt_const 0 x))
    have e2 : HasDerivAt (fun u : ℝ => K.toFun 0 x + (u / ‖K.framing 0 x‖) • K.framing 0 x)
        (unitFraming K x) 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).div_const ‖K.framing 0 x‖).smul_const
        (K.framing 0 x)).const_add (K.toFun 0 x)
      rwa [one_div] at this
    refine e1.unique (e2.congr_of_eventuallyEq ?_)
    filter_upwards [Ioo_mem_nhds h.zero_mem.1 h.zero_mem.2] with u hu
    exact h.apply_eq u hu x
  have h2 : fderiv ℝ (fun p : ℝ × ℝ => G p.1 0 p.2) (0, x) (0, 1) = deriv (K.toFun 0) x := by
    have e1 : HasDerivAt (fun y : ℝ => G 0 0 y)
        (fderiv ℝ (fun p : ℝ × ℝ => G p.1 0 p.2) (0, x) (0, 1)) x :=
      hs.hasFDerivAt.comp_hasDerivAt (f := fun y : ℝ => ((0 : ℝ), y)) x
        ((hasDerivAt_const x 0).prodMk (hasDerivAt_id' x))
    rw [← e1.deriv, h.zero]
  rw [← h1, ← h2, ← map_smul, ← map_smul, ← map_add]
  simp [-map_add, -map_smul]

/-- At a critical parameter the time and the variable of the chart are coordinates of the plane:
the derivative of the chart is injective. -/
theorem exists_hasStrictFDerivAt_tipChart (e : Fin c) {w : ℝ → ℝ → ℝ}
    (hw : ContDiff ℝ ∞ (Function.uncurry w)) (hw0 : w 0 0 ≠ 0) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ,
      HasStrictFDerivAt (fun p : ℝ × ℝ => tipChart G (fun _ => s e.succ) w p.1 p.2) L (0, 0) ∧
        Function.Injective L := by
  obtain ⟨L, hL, hLab⟩ := h.exists_hasStrictFDerivAt (s e.succ)
  have hw' : HasStrictFDerivAt (fun p : ℝ × ℝ => w p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => w p.1 p.2) (0, 0)) (0, 0) :=
    hw.contDiffAt.hasStrictFDerivAt (by simp)
  have hin := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), (0 : ℝ)))).prodMk
    ((hasStrictFDerivAt_snd.mul hw').const_add (s e.succ))
  have hout : HasStrictFDerivAt (fun p : ℝ × ℝ => G p.1 0 p.2) L
      (((0 : ℝ), (0 : ℝ)).1, s e.succ + ((0 : ℝ), (0 : ℝ)).2 * w 0 0) := by
    simpa using hL
  have hcomp := planarMap.hasStrictFDerivAt.comp ((0 : ℝ), (0 : ℝ)) (hout.comp (0, 0) hin)
  refine ⟨_, hcomp, (injective_iff_map_eq_zero _).2 ?_⟩
  rintro ⟨a, b⟩ hab
  have hab' : planarMap (L (a, w 0 0 * b)) = 0 := by
    simpa using hab
  rw [hLab] at hab'
  have hk : deriv (K.toFun 0) (s e.succ) 2 = 0 := by
    have h1 := h.isArcData.deriv_height_succ h.zero_mem e
    rw [h.zero] at h1
    exact (K.toLink.deriv_height 0 _).symm.trans h1
  have hn : unitFraming K (s e.succ) 2 = 0 := by
    show _ * K.framing 0 (s e.succ) 2 = 0
    rw [h.framing_eq_zero, mul_zero]
  have hz := eq_zero_of_planarMap hab' (by
    show a * unitFraming K (s e.succ) 2 + w 0 0 * b * deriv (K.toFun 0) (s e.succ) 2 = 0
    rw [hk, hn, mul_zero, mul_zero, add_zero])
  obtain ⟨h1, h2⟩ := unitFraming_independent K hz
  rw [h1, (mul_eq_zero.1 h2).resolve_left hw0]
  rfl

/-- The points of a fixed height of an edge move with nonzero velocity at the time `0`. -/
theorem exists_hasStrictFDerivAt_pos (e : Fin c) {t : ℝ}
    (ht : (pushPicture G s up ξ 0).Alive e t) :
    ∃ L : ℝ × ℝ →L[ℝ] ℂ,
      HasStrictFDerivAt (fun p : ℝ × ℝ => (pushPicture G s up ξ p.1).pos e p.2) L (0, t) ∧
        L (1, 0) ≠ 0 := by
  have hD := h.isArcData
  set U : Set (ℝ × ℝ) := {p | p.1 ∈ Ioo (-δ) δ ∧ (pushPicture G s up ξ p.1).lo e < p.2 ∧
    p.2 < (pushPicture G s up ξ p.1).hi e} with hU
  have hUo : IsOpen U := h.isMorseLikeOn.isOpen_alive isOpen_Ioo e
  have hUt : U ∈ 𝓝 ((0 : ℝ), t) := hUo.mem_nhds ⟨h.zero_mem, ht⟩
  have hbounds : ∀ p ∈ U,
      min ((G p.1).height 0 (s e.castSucc)) ((G p.1).height 0 (s e.succ)) < p.2 ∧
      p.2 < max ((G p.1).height 0 (s e.castSucc)) ((G p.1).height 0 (s e.succ)) := fun p hp => by
    rw [← hD.lo_eq hp.1, ← hD.hi_eq hp.1]
    exact hp.2
  have hξ : HasStrictFDerivAt (fun p : ℝ × ℝ => ξ e p.1 p.2)
      (fderiv ℝ (fun p : ℝ × ℝ => ξ e p.1 p.2) (0, t)) (0, t) :=
    (((hD.contDiffOn_ξ e).mono fun p hp => ⟨hp.1, hbounds p hp⟩).contDiffAt hUt).hasStrictFDerivAt
      (by simp)
  obtain ⟨L, hL, hLab⟩ := h.exists_hasStrictFDerivAt (ξ e 0 t)
  have hin := (hasStrictFDerivAt_fst (𝕜 := ℝ) (p := ((0 : ℝ), t))).prodMk hξ
  have hcomp := HasStrictFDerivAt.comp ((0 : ℝ), t) (g := fun p : ℝ × ℝ => G p.1 0 p.2) hL hin
  refine ⟨_, planarMap.hasStrictFDerivAt.comp ((0 : ℝ), t) hcomp, fun h0 => ?_⟩
  set b : ℝ := fderiv ℝ (fun p : ℝ × ℝ => ξ e p.1 p.2) (0, t) (1, 0) with hb
  have h0' : planarMap (L (1, b)) = 0 := h0
  have h2 : L (1, b) 2 = 0 := by
    have e1 := (EuclideanSpace.proj (2 : Fin 3) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp ((0 : ℝ), t) hcomp.hasFDerivAt
    have e2 : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) ((0 : ℝ), t) :=
      hasFDerivAt_snd
    have e3 := e1.unique (e2.congr_of_eventuallyEq ?_)
    · exact DFunLike.congr_fun e3 (1, 0)
    · filter_upwards [hUt] with p hp
      exact (hD.inv_mem e p.1 hp.1 p.2 (hbounds p hp).1 (hbounds p hp).2).2
  have hz := eq_zero_of_planarMap h0' h2
  rw [hLab] at hz
  exact one_ne_zero (unitFraming_independent K hz).1

end IsPushFamily

end Kontsevich.FramedLimit

end
