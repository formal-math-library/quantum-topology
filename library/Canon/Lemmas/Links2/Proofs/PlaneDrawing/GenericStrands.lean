/-
Ribbon tangles with strands in general position and official Morse drawings.
-/
import Canon.Lemmas.Links2.PlaneDrawing.Features
import Canon.Lemmas.Links2.Proofs.PlaneDrawing.RibbonTangle
import Canon.Lemmas.Links2.Proofs.RibbonGraph.OpenGraph
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.GenericApproximation

/-!
# Strands in general position

The proofs move the strands of a ribbon tangle to general position,
`Canon.Skein.RibbonTangle.IsGenericStrands`, after they have cleared the surroundings of its
coupons.  For such a tangle this says that the strands are drawn as an official Morse drawing
`Published2.PlaneDrawing.IsMorse`, but that the extrema of the height may be degenerate.  The
middles of the coupons are isolated vertices of the drawing, as the strands end at the sides of the
coupons.

## Main result

* `Published2.Links.PlaneDrawing.Draws.isMorse_iff`
-/

open Set Function
open scoped ContDiff

namespace Published2.Links.PlaneDrawing

open Canon
open Canon.Skein.RibbonTangle hiding IsDoublePoint
open Published2.PlaneDrawing (IsMorse IsDoublePoint times)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {G : Tangle κ Coupon} {c : G.Strand → ℝ → ℝ × ℝ} {δ : ℝ} {ρ τ : Fin G.numCoupons → ℝ}

/-- A parameter that is not interior is an end of an arc. -/
private theorem exists_end {a : G.Strand × ℝ} (ha : a.2 ∈ G.domain a.1)
    (hi : a.2 ∉ interior (G.domain a.1)) : ∃ i, ∃ b : Fin 2, a = (Sum.inr i, ((b : ℕ) : ℝ)) := by
  obtain ⟨i | i, t⟩ := a
  · simp [EmbeddedRibbonGraph.domain] at hi
  · have ht : t ∈ Icc (0 : ℝ) 1 := ha
    have hi' : t ∉ interior (Icc (0 : ℝ) 1) := hi
    rw [interior_Icc, mem_Ioo, not_and_or, not_lt, not_lt] at hi'
    obtain h | h := hi'
    · exact ⟨i, 0, by simp [le_antisymm h ht.1]⟩
    · exact ⟨i, 1, by simp [le_antisymm ht.2 h]⟩

/-- No end of an arc is a critical point of the height. -/
private theorem critical_mem_interior (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    {a : G.Strand × ℝ} (ha : a.2 ∈ G.domain a.1) (h0 : speed G a.1 a.2 1 = 0) :
    a.2 ∈ interior (G.domain a.1) := by
  by_contra hi
  obtain ⟨i, b, rfl⟩ := exists_end ha hi
  by_cases hb : IsFreeEnd G i b
  · exact (hG.collar i _ ha ((hG.free_mem i b hb).2.1 ▸ sub_le_self 1 hG.pos.le)).2.1 h0
  · exact speed_one_ne_zero_of_attached hflat hb h0

/-- No end of an arc is drawn on another point. -/
private theorem double_mem_interior (hG : IsBoxed G δ) (hflat : HasFlatCoupons G)
    (hclear : IsClear G ρ τ) {a b : G.Strand × ℝ} (ha : a.2 ∈ G.domain a.1)
    (hb : b.2 ∈ G.domain b.1) (hab : G.curve a.1 a.2 ≠ G.curve b.1 b.2)
    (he : planePart (G.curve a.1 a.2) = planePart (G.curve b.1 b.2)) :
    a.2 ∈ interior (G.domain a.1) := by
  by_contra hi
  obtain ⟨i, j, rfl⟩ := exists_end ha hi
  refine hab ?_
  simp only [planePart_apply, Prod.mk.injEq] at he
  suffices G.curve (Sum.inr i) ((j : ℕ) : ℝ) 2 = G.curve b.1 b.2 2 by
    ext k
    fin_cases k
    exacts [he.1, he.2, this]
  by_cases hj : IsFreeEnd G i j
  · have h1 : 1 - δ ≤ |G.curve (Sum.inr i) ((j : ℕ) : ℝ) 1| :=
      (hG.free_mem i j hj).2.1 ▸ sub_le_self 1 hG.pos.le
    obtain ⟨k | k, t⟩ := b
    · exact absurd (he.2 ▸ h1) (hG.loop_mem k t).2.not_ge
    · exact (hG.collar i _ ha h1).1.trans (hG.collar k t hb (he.2 ▸ h1)).1.symm
  · obtain ⟨k, -, -, ⟨q, hq, hqe⟩, -⟩ := exists_attached_data hflat hj
    obtain ⟨h0, h1⟩ := hclear.coupon_mem k q hq
    rw [hqe] at h0 h1
    replace h0 := h0.le.trans (half_le_self (hclear.pos k).1.le)
    exact (hclear.over k _ _ ha h0 h1.le).1.trans
      (hclear.over k _ _ hb (he.1 ▸ h0) (he.2 ▸ h1.le)).1.symm

/-- No point of a strand is drawn at the middle of a coupon. -/
private theorem planePart_ne_couponCentre (hclear : IsClear G ρ τ) {a : G.Strand × ℝ}
    (ha : a.2 ∈ paramSet G a.1) (k : Fin G.numCoupons) :
    planePart (G.curve a.1 a.2) ≠ planePart (couponCentre G k) := by
  intro he
  simp only [planePart_apply, Prod.mk.injEq] at he
  have hpos := hclear.pos k
  have h2 := (hclear.over k a.1 a.2 (paramSet_subset G _ ha) (by simpa [he.1] using hpos.1.le)
    (by simpa [he.2] using hpos.2.le)).1
  have hc : G.curve a.1 a.2 = G.coupon k (1 / 2, 1 / 2) := by
    ext i
    fin_cases i
    exacts [he.1, he.2, h2]
  obtain ⟨-, -, p, -, -, -, hp⟩ := RibbonGraph.exists_end_of_curve_eq_coupon G
    (paramSet_subset_unit G _ ha) (by norm_num [RibbonGraphB.unitSquare]) hc
  have h3 : (1 / 2 : ℝ) = RibbonGraphB.level p.isRight :=
    (congrArg Prod.snd hp).trans (RibbonGraph.portPoint_mem_side p).2
  cases hb : p.isRight <;> norm_num [hb, RibbonGraphB.level] at h3

/-- Two vectors of the plane are independent if their determinant is not zero. -/
private theorem linearIndependent_iff_det {v w : ℝ × ℝ} :
    LinearIndependent ℝ ![v, w] ↔ v.1 * w.2 - v.2 * w.1 ≠ 0 := by
  rw [LinearIndependent.pair_iff]
  constructor
  · intro h h0
    have h1 := h w.2 (-v.2) (Prod.ext (by simp; linarith) (by simp; ring))
    have h2 := h w.1 (-v.1) (Prod.ext (by simp; ring) (by simp; linarith))
    have := h 1 1 (Prod.ext (by simp; linarith) (by simp; linarith))
    simp at this
  · intro h s t hst
    have h1 : s * v.1 + t * w.1 = 0 := congrArg Prod.fst hst
    have h2 : s * v.2 + t * w.2 = 0 := congrArg Prod.snd hst
    constructor
    · refine (mul_eq_zero.1 (?_ : s * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h
      linear_combination w.2 * h1 - w.1 * h2
    · refine (mul_eq_zero.1 (?_ : t * (v.1 * w.2 - v.2 * w.1) = 0)).resolve_right h
      linear_combination v.1 * h2 - v.2 * h1

variable (G) in
/-- The parameters of the strands are the times of a drawing in which the loops are closed. -/
theorem times_eq_paramSet : times (range (Sum.inl : _ → G.Strand)) = paramSet G := by
  funext e
  ext t
  rcases e with i | i
  · simp [times, paramSet, lt_iff_le_and_ne, and_assoc]
  · simp [times, paramSet]

namespace Draws

variable (h : Draws G c)

include h in
/-- **Strands in general position are drawn as a Morse drawing.** Let `G` be a ribbon tangle in the
cube with flat coupons in a clear surrounding, and let `c` draw its strands. Then `c` is an official
Morse drawing, with the middles of the coupons as isolated vertices, exactly when the strands are in
general position in the sense of the proofs and the critical points of their heights are
nondegenerate. -/
theorem isMorse_iff (hG : IsBoxed G δ) (hflat : HasFlatCoupons G) (hclear : IsClear G ρ τ) :
    IsMorse (range Sum.inl) (fun _ => ∅) c (fun k => {planePart (couponCentre G k)}) ↔
      IsGenericStrands G ∧
        ∀ a, IsCriticalPoint G a → deriv (fun t => speed G a.1 t 1) a.2 ≠ 0 := by
  have hd {a : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) :
      deriv (c a.1) a.2 = planePart (speed G a.1 a.2) := h.deriv_eq (paramSet_subset G _ ha)
  have hht {a : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) : (c a.1 a.2).2 = G.curve a.1 a.2 1 :=
    congrArg Prod.snd (h.eq_planePart _ _ (paramSet_subset G _ ha))
  have hcr {a : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) :
      (deriv (c a.1) a.2).2 = 0 ↔ IsCriticalPoint G a := by
    rw [hd ha]
    exact ⟨fun h0 => ⟨ha, h0⟩, And.right⟩
  have hint {a : G.Strand × ℝ} (ha : IsCriticalPoint G a) : a.2 ∈ interior (G.domain a.1) :=
    critical_mem_interior hG hflat (paramSet_subset G _ ha.1) ha.2
  have hdd {a : G.Strand × ℝ} (ha : IsCriticalPoint G a) :
      deriv (fun r => (deriv (c a.1) r).2) a.2 = deriv (fun t => speed G a.1 t 1) a.2 := by
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [isOpen_interior.mem_nhds (hint ha)] with t ht
    exact congrArg Prod.snd (h.deriv_eq (interior_subset ht))
  have hm {a : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) : a.2 ∈ times (range Sum.inl) a.1 := by
    rwa [times_eq_paramSet]
  have hdp {a b : G.Strand × ℝ} : Skein.RibbonTangle.IsDoublePoint G a b ↔
      IsDoublePoint (times (range Sum.inl)) c a b := by
    rw [times_eq_paramSet]
    exact h.isDoublePoint_iff
  have hout {a : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) (k : Fin G.numCoupons) :
      c a.1 a.2 ∉ ({planePart (couponCentre G k)} : Set (ℝ × ℝ)) := fun he =>
    planePart_ne_couponCentre hclear ha k
      ((h.eq_planePart _ _ (paramSet_subset G _ ha)).symm.trans he)
  have hdt {a b : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) (hb : b.2 ∈ paramSet G b.1) :
      LinearIndependent ℝ ![deriv (c a.1) a.2, deriv (c b.1) b.2] ↔
        speed G a.1 a.2 0 * speed G b.1 b.2 1 - speed G a.1 a.2 1 * speed G b.1 b.2 0 ≠ 0 := by
    rw [linearIndependent_iff_det, hd ha, hd hb]
    rfl
  constructor
  · intro M₀
    have M := M₀.generic
    have hreg := h.isRegularProjection_iff.2 (times_eq_paramSet G ▸ M.immersed)
    have hnd (a) (ha : IsCriticalPoint G a) : deriv (fun t => speed G a.1 t 1) a.2 ≠ 0 :=
      hdd ha ▸ M.nondegenerate _ _ (hm ha.1) ((hcr ha.1).2 ha)
    have hht' {a b : G.Strand × ℝ} (ha : a.2 ∈ paramSet G a.1) (hb : b.2 ∈ paramSet G b.1)
        (he : G.curve a.1 a.2 1 = G.curve b.1 b.2 1) : (c a.1 a.2).2 = (c b.1 b.2).2 :=
      (hht ha).trans (he.trans (hht hb).symm)
    have hacc {a : G.Strand × ℝ} (hi : a.2 ∈ interior (G.domain a.1)) (h0 : speed G a.1 a.2 1 = 0) :
        (planeAcceleration G.curve a).2 ≠ 0 := by
      rw [← (hasDerivAt_speed_one G hi).deriv]
      obtain ⟨i | i, t⟩ := a
      · obtain ⟨t₀, ht₀, -, -, hs, k, rfl⟩ := exists_paramSet G (Sum.inl i) (interior_subset hi)
        have := hnd (Sum.inl i, t + k) ⟨ht₀, (congrArg (· 1) hs).trans h0⟩
        rwa [← deriv_comp_add_const, funext fun u => congrArg (· 1) (speed_add_int G i u k)] at this
      · exact hnd _ ⟨interior_subset hi, h0⟩
    refine ⟨⟨hreg, finite_critical_of_simple fun e t ht h0 => ?_,
      finite_double_of_transversal hreg fun e e' s t hs ht hst he => ?_,
      fun a ha => exists_sign_change (hint ha) ha.2 (hacc (hint ha) ha.2),
      fun a b hab => (hdt hab.1 hab.2.1).1 (M.transverse a b (hdp.1 hab) (hout hab.1)),
      fun a b ha hb hab he => hab (M.eq_of_critical (hm ha.1) ((hcr ha.1).2 ha) (hm hb.1)
        ((hcr hb.1).2 hb) (hht' ha.1 hb.1 he)),
      fun a b a' b' hab hab' he => pair_eq_pair_iff.1 (M.pair_eq_pair (hdp.1 hab) (hout hab.1)
        (hdp.1 hab') (hout hab'.1) (hht' hab.1 hab'.1 he)),
      fun a b b' ha hb he => M.critical_ne_double (hm ha.1) ((hcr ha.1).2 ha) (hdp.1 hb) (hout hb.1)
        (hht' ha.1 hb.1 he),
      fun a k ha he => M.critical_ne_vertex (hm ha.1) ((hcr ha.1).2 ha) (j := k) rfl
        ((hht ha.1).trans he),
      fun a b k hab he => M.double_ne_vertex (hdp.1 hab) (hout hab.1) (j := k) rfl
        ((hht hab.1).trans he)⟩, hnd⟩
    · have hi := critical_mem_interior (a := (e, t)) hG hflat (unit_subset_domain G e ht) h0
      exact ⟨hi, hacc hi h0⟩
    · replace hs := unit_subset_domain G e hs
      replace ht := unit_subset_domain G e' ht
      obtain ⟨s₀, hs₀, -, hc, hv, -⟩ := exists_paramSet G e hs
      obtain ⟨t₀, ht₀, -, hc', hv', -⟩ := exists_paramSet G e' ht
      replace hst : G.curve e s ≠ G.curve e' t := fun h0 => hst (sameParam_of_curve_eq G hs ht h0)
      have hab : Skein.RibbonTangle.IsDoublePoint G (e, s₀) (e', t₀) := by
        refine ⟨hs₀, ht₀, fun h0 => hst ?_, by simpa [hc, hc'] using he⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj h0
        exact hc.symm.trans hc'
      refine ⟨double_mem_interior (a := (e, s)) (b := (e', t)) hG hflat hclear hs ht hst he,
        double_mem_interior (a := (e', t)) (b := (e, s)) hG hflat hclear ht hs hst.symm he.symm, ?_⟩
      have := (hdt hs₀ ht₀).1 (M.transverse _ _ (hdp.1 hab) (hout hs₀))
      rwa [hv, hv'] at this
  · rintro ⟨g, hnd⟩
    replace hm {a : G.Strand × ℝ} (ha : a.2 ∈ times (range Sum.inl) a.1) :
        a.2 ∈ paramSet G a.1 := by
      rwa [← times_eq_paramSet]
    refine ⟨?_, fun _ _ ha => ha.elim, fun _ => isConnected_singleton,
      fun e t ht k => iff_of_false (hout (a := (e, t)) (hm ht) k) id, .of_heights
      (fun e _ _ => (h.smooth e).contDiffAt)
      (times_eq_paramSet G ▸ h.isRegularProjection_iff.1 g.regular) (fun e t ht h0 => ?_)
      (fun a b hab _ => (hdt (hm hab.1) (hm hab.2.1)).2 (g.transversal a b (hdp.2 hab)))
      (fun a b ha h0 hb h0' he => ?_)
      (fun a b b' ha h0 hb _ he => g.critical_ne_double a b b' ((hcr (hm ha)).1 h0) (hdp.2 hb)
        ((hht (hm ha)).symm.trans (he.trans (hht (hm hb.1)))))
      (fun a a' b b' ha _ hb _ he => pair_eq_pair_iff.2 (g.double_ne a a' b b' (hdp.2 ha) (hdp.2 hb)
          ((hht (hm ha.1)).symm.trans (he.trans (hht (hm hb.1)))))) ?_
      (fun a ha h0 k _ hp hk => g.critical_ne_centre a k ((hcr (hm ha)).1 h0)
        ((hht (hm ha)).symm.trans (hk.trans (congrArg Prod.snd hp))))
      fun a b hab _ k _ hp hk => g.double_ne_centre a b k (hdp.2 hab)
        ((hht (hm hab.1)).symm.trans (hk.trans (congrArg Prod.snd hp)))⟩
    · rintro _ ⟨i, rfl⟩ t
      rw [h.eq_planePart _ _ (mem_univ (t + 1)), h.eq_planePart _ _ (mem_univ t)]
      exact congrArg planePart (by simpa using curve_add_int G i t 1)
    · have ha := (hcr (a := (e, t)) (hm ht)).1 h0
      exact (hdd ha).trans_ne (hnd _ ha)
    · by_contra hne
      exact g.critical_ne a b ((hcr (hm ha)).1 h0) ((hcr (hm hb)).1 h0') hne
        ((hht (hm ha)).symm.trans (he.trans (hht (hm hb))))
    · rintro k k' _ rfl _ rfl he
      by_contra hne
      have h1 := hclear.separated k k' hne
      rw [show couponCentre G k 1 = couponCentre G k' 1 from he, sub_self, abs_zero] at h1
      exact h1.not_gt (add_pos (hclear.pos k).2 (hclear.pos k').2)

end Draws

end Published2.Links.PlaneDrawing
