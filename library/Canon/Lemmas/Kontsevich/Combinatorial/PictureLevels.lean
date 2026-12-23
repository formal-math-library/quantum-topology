/-
The levels of the diagram of a link in a box, read off a picture of the link.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Kontsevich.Combinatorial.PictureJets
import Canon.Lemmas.Tangle.MorseWordStandard
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# The levels of the diagram of a presented link

Let a link picture `M` present a link `L` and let `T` be the tangle of `L` moved into a box.  The
points of `T` at a height are the points of the edges alive there and the ends of the edges on
that level, so the words of the levels of `T`, its crossings and its turning points are read off
the positions of the edges.

## Main definitions

* `Kontsevich.LinkInvariance.LinkPicture.IsBoxOf`: `T` is the link moved into a box, `M` presents
  the link and the positions of its edges are continuous up to their ends.
* `Kontsevich.LinkInvariance.LinkPicture.boxPoint`: the point in the box of a point of the plane
  at a height.

## Main statements

* `IsBoxOf.jet_cases`: the points and velocities of `T`.
* `IsBoxOf.isStrandWord`, `IsBoxOf.exists_isLevelWord`: the words of levels.
* `IsBoxOf.isCross`, `IsBoxOf.isTurn`: crossings and turning points.
* `IsBoxOf.mem_openBox`, `IsBoxOf.tip_mem_openBox`: the edges lie in the box.
-/

open Set Filter Topology
open scoped ContDiff

noncomputable section

namespace Kontsevich

namespace LinkInvariance

namespace LinkPicture

variable {k : ℕ} {M : LinkPicture k} {L : Link3 k} {T : TangleB 0 k} {A B C : ℝ}

/-- The point in the box of the point `w` of the plane at the height `t`. -/
def boxPoint (A B C : ℝ) (w : ℂ) (t : ℝ) : ℝ × ℝ × ℝ := (w.re + A, C * w.im, t + B)

/-- The tangle `T` is the link `L` moved into a box, the picture `M` presents `L`, and the
positions of its edges are continuous. -/
structure IsBoxOf (M : LinkPicture k) (L : Link3 k) (T : TangleB 0 k) (A B C : ℝ) : Prop where
  /-- The picture presents the link. -/
  presents : M.Presents L
  /-- The link is a Morse link. -/
  morse : L.IsMorse
  /-- The scaling factor is positive. -/
  pos : 0 < C
  /-- The closed components are those of the link, moved. -/
  circle : ∀ i t, T.circle i t =
    (L i (2 * Real.pi * t) 0 + A, C * L i (2 * Real.pi * t) 1, L i (2 * Real.pi * t) 2 + B)
  /-- The positions of the edges are continuous. -/
  continuous : ∀ e, Continuous (M.pos e)

namespace IsBoxOf

variable (h : M.IsBoxOf L T A B C)
include h

/-- The points of a closed component in terms of the height and the complex coordinate. -/
theorem circle_eq (i : Fin k) (t : ℝ) :
    T.circle i t = boxPoint A B C (integral.planar L i (2 * Real.pi * t))
      (L.height i (2 * Real.pi * t)) :=
  h.circle i t

/-- The velocity of a closed component. -/
theorem hasDerivAt_circle (i : Fin k) (t : ℝ) :
    HasDerivAt (T.circle i)
      (2 * Real.pi * (deriv (integral.planar L i) (2 * Real.pi * t)).re,
        C * (2 * Real.pi * (deriv (integral.planar L i) (2 * Real.pi * t)).im),
        2 * Real.pi * deriv (L.height i) (2 * Real.pi * t)) t := by
  set x := 2 * Real.pi * t
  have hx : HasDerivAt (fun t : ℝ => 2 * Real.pi * t) (2 * Real.pi) t := by
    simpa using (hasDerivAt_id t).const_mul (2 * Real.pi)
  have hj : ∀ j : Fin 3, HasDerivAt (fun y => L i y j) (deriv (L i) x j) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
      (((L.contDiff i).differentiable (by simp)) x).hasDerivAt
  have hp : HasDerivAt (integral.planar L i) ⟨deriv (L i) x 0, deriv (L i) x 1⟩ x :=
    (Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      ((hj 0).prodMk (hj 1))
  have hz : HasDerivAt (L.height i) (deriv (L i) x 2) x := hj 2
  rw [show T.circle i = fun t => (L i (2 * Real.pi * t) 0 + A, C * L i (2 * Real.pi * t) 1,
    L i (2 * Real.pi * t) 2 + B) from funext (h.circle i), hp.deriv, hz.deriv]
  have h0 : HasDerivAt (fun t => L i (2 * Real.pi * t) 0) (deriv (L i) x 0 * (2 * Real.pi)) t :=
    (hj 0).comp t hx
  have h1 : HasDerivAt (fun t => L i (2 * Real.pi * t) 1) (deriv (L i) x 1 * (2 * Real.pi)) t :=
    (hj 1).comp t hx
  have h2 : HasDerivAt (fun t => L i (2 * Real.pi * t) 2) (deriv (L i) x 2 * (2 * Real.pi)) t :=
    (hj 2).comp t hx
  exact ((h0.add_const A).congr_deriv (mul_comm _ _)).prodMk
    (((h1.const_mul C).congr_deriv (by ring)).prodMk
      ((h2.add_const B).congr_deriv (mul_comm _ _)))

/-- At the end of an edge the link is at the end position of the edge. -/
theorem planar_of_tip {e : Fin M.c} {i : Fin k} {x : ℝ} (hlev : L.height i x = M.tipLevel e)
    (hev : ∀ᶠ y in 𝓝[<] x,
      M.Alive e (L.height i y) ∧ integral.planar L i y = M.pos e (L.height i y)) :
    integral.planar L i x = M.pos e (M.tipLevel e) := by
  have hcx : Continuous (integral.planar L i) := by
    have hc : Continuous fun t : ℝ => (((L i t 0, L i t 1)) : ℝ × ℝ) :=
      ((EuclideanSpace.proj (0 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        (L.contDiff i).continuous).prodMk
      ((EuclideanSpace.proj (1 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
        (L.contDiff i).continuous)
    exact Complex.equivRealProdCLM.symm.continuous.comp hc
  have hch : Continuous (L.height i) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.comp
      (L.contDiff i).continuous
  have hlim : Tendsto (fun y => M.pos e (L.height i y)) (𝓝[<] x)
      (𝓝 (M.pos e (M.tipLevel e))) :=
    hlev ▸ (((h.continuous e).comp hch).tendsto x).mono_left nhdsWithin_le_nhds
  exact tendsto_nhds_unique ((hcx.tendsto x).mono_left nhdsWithin_le_nhds)
    (hlim.congr' (hev.mono fun y hy => hy.2.symm))

/-- **The points and velocities of the tangle.** A point is either the point of an edge alive at
its height, moving along it, or the end of an edge, moving horizontally. -/
theorem jet_cases {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) :
    (∃ (e : Fin M.c) (t c : ℝ), M.Alive e t ∧ j.1 = boxPoint A B C (M.pos e t) t ∧ c ≠ 0 ∧
        (0 < c ↔ M.up e = true) ∧
        j.2 = (c * (deriv (M.pos e) t).re, C * (c * (deriv (M.pos e) t).im), c)) ∨
      ∃ e : Fin M.c, j.1 = boxPoint A B C (M.pos e (M.tipLevel e)) (M.tipLevel e) ∧
        j.2.2.2 = 0 := by
  rcases hj with ⟨i, -⟩ | ⟨i, t, rfl⟩
  · exact i.elim0
  rcases h.presents.edge_or_tip i (2 * Real.pi * t) with
    ⟨e, -, hal, hp, hne, hup, hd⟩ | ⟨e, -, hlev, hzero, hev⟩
  · refine Or.inl ⟨e, _, 2 * Real.pi * deriv (L.height i) (2 * Real.pi * t), hal, ?_,
      mul_ne_zero Real.two_pi_pos.ne' hne, ?_, ?_⟩
    · show T.circle i t = _
      rw [h.circle_eq, hp]
    · rw [← hup]
      exact mul_pos_iff_of_pos_left Real.two_pi_pos
    · show deriv (T.circle i) t = _
      rw [(h.hasDerivAt_circle i t).deriv, hd]
      simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, add_zero, mul_assoc]
  · refine Or.inr ⟨e, ?_, ?_⟩
    · show T.circle i t = _
      rw [h.circle_eq, h.planar_of_tip hlev hev, hlev]
    · show (deriv (T.circle i) t).2.2 = 0
      rw [(h.hasDerivAt_circle i t).deriv, hzero]
      simp

/-- A point of the plane at a height is recovered from its point in the box. -/
theorem boxPoint_injective {w w' : ℂ} {t t' : ℝ}
    (heq : boxPoint A B C w t = boxPoint A B C w' t') : w = w' ∧ t = t' := by
  simp only [boxPoint, Prod.mk.injEq, add_left_inj] at heq
  exact ⟨Complex.ext heq.1 (mul_left_cancel₀ h.pos.ne' heq.2.1), heq.2.2⟩

/-- At the end of an edge the second derivative of the height is negative if the edge goes
upwards and positive if it goes downwards. -/
theorem iteratedDeriv_height_of_tip {e : Fin M.c} {i : Fin k} {x : ℝ}
    (hlev : L.height i x = M.tipLevel e) (hzero : deriv (L.height i) x = 0)
    (hev : ∀ᶠ y in 𝓝[<] x, M.Alive e (L.height i y)) :
    if M.up e then iteratedDeriv 2 (fun τ => (T.circle i τ).2.2) (x / (2 * Real.pi)) < 0
      else 0 < iteratedDeriv 2 (fun τ => (T.circle i τ).2.2) (x / (2 * Real.pi)) := by
  have hx : 2 * Real.pi * (x / (2 * Real.pi)) = x := by field_simp
  have hcd : ContDiff ℝ ∞ (L.height i) :=
    (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.comp
      (L.contDiff i)
  have h2 : iteratedDeriv 2 (fun τ => (T.circle i τ).2.2) (x / (2 * Real.pi)) =
      (2 * Real.pi) ^ 2 * deriv (deriv (L.height i)) x := by
    have hfun : (fun τ => (T.circle i τ).2.2) = fun τ => L.height i (2 * Real.pi * τ) + B :=
      funext fun τ => congrArg (fun p => p.2.2) (h.circle_eq i τ)
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one]
    have hd1 : deriv (fun τ => L.height i (2 * Real.pi * τ) + B) =
        fun τ => 2 * Real.pi * deriv (L.height i) (2 * Real.pi * τ) := by
      funext τ
      simp [deriv_comp_mul_left]
    rw [hd1, deriv_const_mul_field, deriv_comp_mul_left, hx, smul_eq_mul]
    ring
  have hne : deriv (deriv (L.height i)) x ≠ 0 := h.morse i x hzero
  have hsq : 0 < (2 * Real.pi) ^ 2 := by positivity
  rw [h2]
  cases hb : M.up e
  · refine mul_pos hsq (lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hne.symm)
    have hmax := isLocalMax_of_deriv_deriv_neg hlt hzero hcd.continuous.continuousAt
    obtain ⟨y, hy, hy'⟩ := (hev.and (hmax.filter_mono nhdsWithin_le_nhds)).exists
    have hlo := hy.1
    simp only [LinkPicture.tipLevel, hb] at hlev
    simp only [Bool.false_eq_true, if_false] at hlev
    linarith [hlev]
  · refine mul_neg_of_pos_of_neg hsq (lt_of_le_of_ne (not_lt.1 fun hlt => ?_) hne)
    have hmin := isLocalMin_of_deriv_deriv_pos hlt hzero hcd.continuous.continuousAt
    obtain ⟨y, hy, hy'⟩ := (hev.and (hmin.filter_mono nhdsWithin_le_nhds)).exists
    have hhi := hy.2
    simp only [LinkPicture.tipLevel, hb] at hlev
    simp only [if_true] at hlev
    linarith [hlev]

/-- An edge alive at a height carries a point moving along it, provided that no edge ends and no
other edge is at its place at this height. -/
theorem exists_jet_of_ne {e : Fin M.c} {t : ℝ} (ht : M.Alive e t)
    (htip : ∀ f, M.tipLevel f = t → M.pos f t ≠ M.pos e t)
    (hne : ∀ f, f ≠ e → M.Alive f t → M.pos f t ≠ M.pos e t) :
    ∃ c : ℝ, c ≠ 0 ∧ (0 < c ↔ M.up e = true) ∧
      (boxPoint A B C (M.pos e t) t,
        (c * (deriv (M.pos e) t).re, C * (c * (deriv (M.pos e) t).im), c)) ∈ T.jets := by
  obtain ⟨x, hxt, hxp⟩ := h.presents.exists_param ht
  have hcirc : T.circle (M.comp e) (x / (2 * Real.pi)) = boxPoint A B C (M.pos e t) t := by
    rw [h.circle_eq, show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp, hxt, hxp]
  have hmem : (T.circle (M.comp e) (x / (2 * Real.pi)),
      deriv (T.circle (M.comp e)) (x / (2 * Real.pi))) ∈ T.jets := Or.inr ⟨_, _, rfl⟩
  rcases h.jet_cases hmem with ⟨f, u, c, hf, hpt, hc, hup, hv⟩ | ⟨f, hpt, -⟩
  · obtain ⟨hpos, rfl⟩ := h.boxPoint_injective (hcirc.symm.trans hpt)
    obtain rfl : f = e := by_contra fun hfe => hne f hfe hf hpos.symm
    exact ⟨c, hc, hup, hcirc ▸ hv ▸ hmem⟩
  · obtain ⟨hpos, hlev⟩ := h.boxPoint_injective (hcirc.symm.trans hpt)
    exact absurd (hlev ▸ hpos).symm (hlev ▸ htip f hlev.symm)

/-- The points of `T` over one point of the plane: edges with this real part alive at the height
and ends of edges with this real part on this level. -/
theorem eq_boxPoint_of_proj {j : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} (hj : j ∈ T.jets) {r t : ℝ}
    (hq : TangleB.proj j.1 = (r + A, t + B)) :
    (∃ e, M.Alive e t ∧ (M.pos e t).re = r ∧ j.1 = boxPoint A B C (M.pos e t) t) ∨
      ∃ e, M.tipLevel e = t ∧ (M.pos e t).re = r ∧ j.1 = boxPoint A B C (M.pos e t) t := by
  rcases h.jet_cases hj with ⟨e, u, c, he, hpt, -⟩ | ⟨e, hpt, -⟩
  all_goals
    rw [hpt] at hq
    simp only [TangleB.proj, boxPoint, Prod.mk.injEq, add_left_inj] at hq
    obtain ⟨rfl, rfl⟩ := hq
  · exact Or.inl ⟨e, he, rfl, hpt⟩
  · exact Or.inr ⟨e, rfl, rfl, hpt⟩

/-- **The word of a part of a level.** If the edges alive at the height `t` over the interval
from `x₀` to `x₁` are, from left to right, those of the list `es` and no edge ends there, then
the part of the level reads as their directions. -/
theorem isStrandWord {x₀ x₁ t : ℝ} {es : List (Fin M.c)}
    (hmem : ∀ e, e ∈ es ↔ M.Alive e t ∧ x₀ < (M.pos e t).re + A ∧ (M.pos e t).re + A < x₁)
    (hsort : es.Pairwise fun e f => (M.pos e t).re < (M.pos f t).re)
    (htip : ∀ f, M.tipLevel f = t →
      (M.pos f t).re + A ≤ x₀ ∨ x₁ ≤ (M.pos f t).re + A) :
    T.IsStrandWord x₀ x₁ (t + B) (es.map fun e => !M.up e) := by
  have hinj : ∀ e ∈ es, ∀ f ∈ es, e ≠ f → (M.pos e t).re ≠ (M.pos f t).re :=
    fun e he f hf hef heq => hef (List.inj_on_of_nodup_map
      (f := fun g => (M.pos g t).re) (List.pairwise_map.2 (hsort.imp fun hlt => hlt.ne))
      he hf heq)
  have hjet : ∀ e ∈ es, ∃ j ∈ T.jets, j.1 = boxPoint A B C (M.pos e t) t ∧ j.2.2.2 ≠ 0 ∧
      decide (j.2.2.2 < 0) = !M.up e := by
    intro e he
    obtain ⟨hal, h0, h1⟩ := (hmem e).1 he
    obtain ⟨c, hc, hup, hj⟩ := h.exists_jet_of_ne hal
      (fun f hf heq => by rcases htip f hf with h' | h' <;> rw [heq] at h' <;> linarith)
      (fun f hfe hf heq =>
        hinj f ((hmem f).2 ⟨hf, by rw [heq]; exact h0, by rw [heq]; exact h1⟩) e he hfe
          (by rw [heq]))
    refine ⟨_, hj, rfl, hc, ?_⟩
    cases hb : M.up e
    · simpa using lt_of_le_of_ne (not_lt.1 fun hpos => by simp [hup.1 hpos] at hb) hc
    · simpa using (hup.2 hb).le
  choose! jet hmemj hpt hreg hsign using hjet
  refine ⟨es.map jet, fun j => ⟨fun hj => ?_, fun hj => ?_⟩, ?_, ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
    refine ⟨hmemj e he, ?_, ?_, ?_⟩ <;> rw [hpt e he]
    · rfl
    · exact ((hmem e).1 he).2.1
    · exact ((hmem e).1 he).2.2
  · obtain ⟨hjT, hz, h0, h1⟩ := hj
    have hq : TangleB.proj j.1 = (j.1.1 - A + A, t + B) := Prod.ext (by simp [TangleB.proj]) hz
    rcases h.eq_boxPoint_of_proj hjT hq with ⟨e, he, -, hp⟩ | ⟨e, he, -, hp⟩
    · have hes : e ∈ es := (hmem e).2 ⟨he, by simpa [hp, boxPoint] using h0,
        by simpa [hp, boxPoint] using h1⟩
      exact List.mem_map.2 ⟨e, hes, T.jets_ext (hmemj e hes) hjT ((hpt e hes).trans hp.symm)⟩
    · rw [hp] at h0 h1
      simp only [boxPoint] at h0 h1
      rcases htip e he with h' | h' <;> linarith
  · refine List.pairwise_map.2 (hsort.imp_of_mem fun he hf hlt => ?_)
    rw [hpt _ he, hpt _ hf]
    exact add_lt_add_left hlt A
  · intro j hj
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hj
    exact hreg e he
  · rw [TangleB.jetSigns, List.map_map]
    exact List.map_congr_left fun e he => (hsign e he).symm

/-- A height at which no edge ends and the edges alive have different real parts is a regular
level. -/
theorem exists_isLevelWord {t : ℝ} (htip : ∀ f, M.tipLevel f ≠ t)
    (hinj : ∀ e f, M.Alive e t → M.Alive f t → (M.pos e t).re = (M.pos f t).re → e = f) :
    ∃ l, T.IsLevelWord 0 T.width (t + B) l := by
  refine T.exists_isLevelWord_of_alone fun j hj hz => ?_
  have hq : TangleB.proj j.1 = (j.1.1 - A + A, t + B) := Prod.ext (by simp [TangleB.proj]) hz
  rcases h.jet_cases hj with ⟨e, u, c, he, hpt, hc, -, hv⟩ | ⟨e, hpt, -⟩
  · obtain rfl : u = t := by simpa [hpt, boxPoint] using hz
    refine ⟨by rw [hv]; exact hc, fun j' hj' hp => ?_⟩
    rcases h.eq_boxPoint_of_proj hj' (hp.trans hq) with ⟨f, hf, hre, hpt'⟩ | ⟨f, hf, -⟩
    · obtain rfl := hinj f e hf he (by simp [hre, hpt, boxPoint])
      rw [hpt, hpt']
    · exact absurd hf (htip f)
  · refine absurd ?_ (htip e)
    simpa [hpt, boxPoint] using hz

/-- **A crossing.** Two edges that alone have the real part `r` at the height `t`, at different
points, cross there; the first branch is that of the edge whose real part grows faster. -/
theorem isCross {e e' : Fin M.c} {t r : ℝ} (he : M.Alive e t) (he' : M.Alive e' t)
    (hre : (M.pos e t).re = r) (hre' : (M.pos e' t).re = r)
    (him : (M.pos e t).im ≠ (M.pos e' t).im)
    (hslope : (deriv (M.pos e') t).re < (deriv (M.pos e) t).re)
    (honly : ∀ f, M.Alive f t → (M.pos f t).re = r → f = e ∨ f = e')
    (htip : ∀ f, M.tipLevel f = t → (M.pos f t).re ≠ r) {p : Bool}
    (hp : p = true ↔ (M.pos e t).im < (M.pos e' t).im) :
    T.IsCross (r + A, t + B) p (!M.up e) (!M.up e') := by
  have htip' : ∀ g, (M.pos g t).re = r → ∀ f, M.tipLevel f = t → M.pos f t ≠ M.pos g t :=
    fun g hg f hf heq => htip f hf (heq ▸ hg)
  obtain ⟨c, hc, hup, hj⟩ := h.exists_jet_of_ne he (htip' e hre) fun f hfe hf heq => by
    obtain rfl := (honly f hf (heq ▸ hre)).resolve_left hfe
    exact him (by rw [heq])
  obtain ⟨c', hc', hup', hj'⟩ := h.exists_jet_of_ne he' (htip' e' hre') fun f hfe hf heq => by
    obtain rfl := (honly f hf (heq ▸ hre')).resolve_right hfe
    exact him (by rw [heq])
  refine ⟨_, hj, _, hj', ?_, ?_, ?_, ?_, hc, hc', ?_, ?_, ?_, ?_⟩
  · simp [TangleB.proj, boxPoint, hre]
  · simp [TangleB.proj, boxPoint, hre']
  · simpa [boxPoint, h.pos.ne'] using him
  · intro j hjT hq
    rcases h.eq_boxPoint_of_proj hjT hq with ⟨f, hf, hf', hpt⟩ | ⟨f, hf, hf', -⟩
    · rcases honly f hf hf' with rfl | rfl
      exacts [Or.inl hpt, Or.inr hpt]
    · exact absurd hf' (htip f hf)
  · show c' * (deriv (M.pos e') t).re / c' < c * (deriv (M.pos e) t).re / c
    rwa [mul_div_cancel_left₀ _ hc', mul_div_cancel_left₀ _ hc]
  · simpa [boxPoint, mul_lt_mul_iff_of_pos_left h.pos] using hp
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, ← hup, not_lt]
    exact ⟨fun hle => lt_of_le_of_ne hle hc, le_of_lt⟩
  · rw [Bool.not_eq_true', ← Bool.not_eq_true, ← hup', not_lt]
    exact ⟨fun hle => lt_of_le_of_ne hle hc', le_of_lt⟩

/-- **A turning point.** The end of an edge that is alone over its point of the plane, reached
along a line parallel to the real axis from the left (`s`) or from the right (`!s`), is a
turning point, a maximum exactly if the edge goes upwards. -/
theorem isTurn {e : Fin M.c} {s : Bool}
    (hside : ∃ ρ > 0, ∀ u, M.Alive e u → |u - M.tipLevel e| < ρ →
      (M.pos e u).im = (M.pos e (M.tipLevel e)).im ∧
      if s then (M.pos e u).re < (M.pos e (M.tipLevel e)).re
        else (M.pos e (M.tipLevel e)).re < (M.pos e u).re)
    (honly : ∀ f, M.Alive f (M.tipLevel e) →
      (M.pos f (M.tipLevel e)).re ≠ (M.pos e (M.tipLevel e)).re)
    (htip : ∀ f, M.tipLevel f = M.tipLevel e →
      (M.pos f (M.tipLevel e)).re = (M.pos e (M.tipLevel e)).re → f = e) :
    T.IsTurn ((M.pos e (M.tipLevel e)).re + A, M.tipLevel e + B) (M.up e) s := by
  obtain ⟨x, hlev, hzero, hev⟩ := h.presents.exists_tip_param e
  set i := M.comp e
  have hx : 2 * Real.pi * (x / (2 * Real.pi)) = x := by field_simp
  have hQ : integral.planar L i x = M.pos e (M.tipLevel e) := h.planar_of_tip hlev hev
  have hcirc : T.circle i (x / (2 * Real.pi)) =
      boxPoint A B C (M.pos e (M.tipLevel e)) (M.tipLevel e) := by
    rw [h.circle_eq, hx, hQ, hlev]
  have hd := h.hasDerivAt_circle i (x / (2 * Real.pi))
  rw [hx] at hd
  have hC : ∀ j : Fin 3, HasDerivAt (fun y => L i y j) (deriv (L i) x j) x := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt x
      (((L.contDiff i).differentiable (by simp)) x).hasDerivAt
  have hplanar : deriv (integral.planar L i) x = ⟨deriv (L i) x 0, deriv (L i) x 1⟩ :=
    ((Complex.equivRealProdCLM.symm : ℝ × ℝ →L[ℝ] ℂ).hasFDerivAt.comp_hasDerivAt x
      ((hC 0).prodMk (hC 1))).deriv
  have hheight : deriv (L.height i) x = deriv (L i) x 2 := (hC 2).deriv
  -- the link runs along the edge just before the end
  obtain ⟨ρ, hρ, hside⟩ := hside
  have hnear : ∀ᶠ y in 𝓝[<] x, M.Alive e (L.height i y) ∧ L i y 1 = L i x 1 ∧
      if s then L i y 0 < L i x 0 else L i x 0 < L i y 0 := by
    have hclose : ∀ᶠ y in 𝓝[<] x, |L.height i y - M.tipLevel e| < ρ := by
      have := ((hC 2).continuousAt.tendsto.sub_const (M.tipLevel e)).abs
      rw [show L i x 2 - M.tipLevel e = 0 from sub_eq_zero.2 hlev, abs_zero] at this
      exact (this.eventually (eventually_lt_nhds hρ)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hev, hclose] with y hy hy'
    obtain ⟨him, hre⟩ := hside _ hy.1 hy'
    rw [← hy.2, ← hQ] at him hre
    exact ⟨hy.1, him, hre⟩
  have h1 : deriv (L i) x 1 = 0 := by
    have hc : HasDerivWithinAt (fun y => L i y 1) 0 (Iio x) x :=
      (hasDerivWithinAt_const x (Iio x) (L i x 1)).congr_of_eventuallyEq
        (hnear.mono fun y hy => hy.2.1) rfl
    exact (uniqueDiffWithinAt_Iio x).eq_deriv _ (hC 1).hasDerivWithinAt hc
  have h0 : deriv (L i) x 0 ≠ 0 := fun h0 => L.deriv_ne_zero i x (by
    ext j
    fin_cases j
    · exact h0
    · exact h1
    · exact hheight.symm.trans hzero)
  have hsign : (s = true ↔ 0 < deriv (L i) x 0) := by
    have hslope : Tendsto (slope (fun y => L i y 0) x) (𝓝[<] x) (𝓝 (deriv (L i) x 0)) :=
      (hasDerivAt_iff_tendsto_slope.1 (hC 0)).mono_left
        (nhdsWithin_mono _ fun y hy => ne_of_lt hy)
    cases s
    · refine iff_of_false Bool.false_ne_true (not_lt.2 (le_of_tendsto hslope ?_))
      filter_upwards [hnear, self_mem_nhdsWithin] with y hy (hyx : y < x)
      rw [slope_def_field]
      exact (div_neg_of_pos_of_neg (sub_pos.2 hy.2.2) (sub_neg.2 hyx)).le
    · refine iff_of_true rfl (lt_of_le_of_ne (ge_of_tendsto hslope ?_) h0.symm)
      filter_upwards [hnear, self_mem_nhdsWithin] with y hy (hyx : y < x)
      rw [slope_def_field]
      exact (div_pos_of_neg_of_neg (sub_neg.2 hy.2.2) (sub_neg.2 hyx)).le
  refine ⟨Sum.inr i, x / (2 * Real.pi), mem_univ _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact congrArg TangleB.proj hcirc
  · show (deriv (T.circle i) _).2.2 = 0
    rw [hd.deriv, hzero]
    simp
  · exact h.iteratedDeriv_height_of_tip hlev hzero (hnear.mono fun y hy => hy.1)
  · show (deriv (T.circle i) _).1 ≠ 0
    rw [hd.deriv, hplanar]
    exact mul_ne_zero Real.two_pi_pos.ne' h0
  · show s = true ↔ 0 < (deriv (T.circle i) _).1
    rw [hd.deriv, hplanar, hsign]
    exact (mul_pos_iff_of_pos_left Real.two_pi_pos).symm
  · intro j hjT hq
    rcases h.eq_boxPoint_of_proj hjT hq with ⟨f, hf, hf', -⟩ | ⟨f, hf, hf', hpt⟩
    · exact absurd hf' (honly f hf)
    · obtain rfl := htip f hf hf'
      exact hpt.trans hcirc.symm

/-- An edge alive at a height is in the box there. -/
theorem mem_openBox {e : Fin M.c} {t : ℝ} (ht : M.Alive e t) :
    boxPoint A B C (M.pos e t) t ∈ TangleB.openBox T.width T.height := by
  obtain ⟨x, hxt, hxp⟩ := h.presents.exists_param ht
  have hm := T.circle_mem_openBox (M.comp e) (x / (2 * Real.pi))
  rwa [h.circle_eq, show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp, hxt, hxp] at hm

/-- The end of an edge is in the box. -/
theorem tip_mem_openBox (e : Fin M.c) :
    boxPoint A B C (M.pos e (M.tipLevel e)) (M.tipLevel e) ∈
      TangleB.openBox T.width T.height := by
  obtain ⟨x, hlev, -, hev⟩ := h.presents.exists_tip_param e
  have hm := T.circle_mem_openBox (M.comp e) (x / (2 * Real.pi))
  rwa [h.circle_eq, show 2 * Real.pi * (x / (2 * Real.pi)) = x by field_simp,
    h.planar_of_tip hlev hev, hlev] at hm

end IsBoxOf

end LinkPicture

end LinkInvariance

end Kontsevich

end
