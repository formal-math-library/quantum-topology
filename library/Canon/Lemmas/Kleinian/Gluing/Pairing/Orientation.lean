/-
A matching of bent surfaces reverses the orientation on every face.
-/
import Canon.Lemmas.Kleinian.Gluing.Pairing.Corners
import Canon.Lemmas.Kleinian.Gluing.Pairing.SideVolume

/-!
# The orientation of matched bent surfaces

If two bent surfaces are matched, the faces are linked by orthogonality and the triangles of
orthogonal planes meeting them have opposite signs, then every side has opposite orientations on
the two surfaces: the orientation at a side gives those at the sides meeting it, on one face these
are all sides, and a side is a side of both its faces.

## Main definitions and results

* `Kleinian.Gluing.Pairing.IsReversedSide`: a side with opposite orientations on two surfaces.
* `Kleinian.Gluing.Pairing.IsMatchedFrames.isReversedSide`: all sides are.
* `Kleinian.Gluing.Pairing.IsMatchedFrames.vol4_flag_mul_neg`: so are all flags.
-/

open Set Relation
open Hyperbolic Hyperbolic.UpperHalfSpace

noncomputable section

namespace Kleinian.Gluing.Pairing

variable {ι : Type*} {P P' : RightAngledWalls ι} {A : Set ι} {C C' : ι → Fin 4 → ℝ}

/-- The vectors of two corners of one side are the vectors of its ends. -/
theorem IsCorner.isSidePair {n m : ι} {s t : Finset ι} (hs : IsCorner P A s)
    (ht : IsCorner P A t) (hst : s ≠ t) (hnm : IsOrth P n m) (hns : n ∈ s) (hms : m ∈ s)
    (hnt : n ∈ t) (hmt : m ∈ t) :
    IsSidePair P n m (cornerVector P s) (cornerVector P t) where
  orth := hnm
  left := ⟨hs.cornerVector_zero_pos, hs.lorentz_cornerVector_self_nonpos,
    hs.lorentz_cornerVector_eq_zero_iff.2 hns, hs.lorentz_cornerVector_eq_zero_iff.2 hms⟩
  right := ⟨ht.cornerVector_zero_pos, ht.lorentz_cornerVector_self_nonpos,
    ht.lorentz_cornerVector_eq_zero_iff.2 hnt, ht.lorentz_cornerVector_eq_zero_iff.2 hmt⟩
  ne c hc := by
    rcases eq_or_ne c 0 with rfl | hc0
    · exact ht.cornerVector_zero_pos.ne' (by simp [hc])
    · exact hst (hs.eq_of_smul ht hc0 hc)

namespace IsFrame

variable (h : IsFrame P A C) {n : ι} (hn : n ∈ A)
include h hn

/-- Two sides that meet share a corner. -/
theorem exists_corner_of_meets {a b : ι} (hab : Meets P n a b) :
    ∃ w, IsCorner P A w ∧ n ∈ w ∧ a ∈ w ∧ b ∈ w := by
  obtain ⟨ha, -, p, ⟨hp0, hpp, hpi, hpn⟩, hpa, hpb⟩ := hab
  obtain ⟨s, t, ⟨-, hs, ht, -, hns, hnt, -⟩, has, hat, -, hspan⟩ :=
    h.exists_two_corners hn ha
  obtain ⟨x, y, hx, hy, rfl⟩ := hspan p hpp hp0.le hpi hpn hpa
  simp only [map_add, map_smul, smul_eq_mul] at hpb
  rcases eq_or_ne x 0 with rfl | hx0
  · refine ⟨t, ht, hnt, hat, ht.lorentz_cornerVector_eq_zero_iff.1 ?_⟩
    have hy0 : y ≠ 0 := fun e => hp0.ne' (by simp [e])
    simpa [hy0] using hpb
  · refine ⟨s, hs, hns, has, hs.lorentz_cornerVector_eq_zero_iff.1 ?_⟩
    nlinarith [mul_nonneg hx (hs.cornerVector_nonneg b), mul_nonneg hy (ht.cornerVector_nonneg b),
      (hx0.symm.lt_of_le hx)]

/-- Any two sides of a face are joined by sides meeting one another. -/
theorem reflTransGen_meets_sides {a b : ι} (ha : IsOrth P n a) (hb : IsOrth P n b) :
    ReflTransGen (Meets P n) a b := by
  obtain ⟨s, t, ⟨-, hs, ht, hst, hns, hnt, -⟩, has, hat, -, -⟩ := h.exists_two_corners hn ha
  obtain ⟨s', t', ⟨-, hs', ht', hst', hns', hnt', -⟩, hbs, hbt, -, -⟩ :=
    h.exists_two_corners hn hb
  have hp := hs.isSidePair ht hst ha hns has hnt hat
  have hp' := hs'.isSidePair ht' hst' hb hns' hbs hnt' hbt
  set v := cornerVector P s + cornerVector P t
  set w : ℝ → Fin 4 → ℝ := fun r => cornerVector P s' + r • cornerVector P t'
  have hv : OnFace P n v ∧ lorentz v v < 0 ∧ lorentz (P.wall a).normalVector v = 0 := by
    have hneg : lorentz v v < 0 := by
      simp only [v, map_add, LinearMap.add_apply, lorentz_comm (cornerVector P t) (cornerVector P s)]
      linarith [hp.left.2.1, hp.right.2.1, hp.lorentz_neg]
    refine ⟨⟨?_, hneg.le, fun i => ?_, ?_⟩, hneg, ?_⟩
    · simpa [v] using add_pos hp.left.1 hp.right.1
    · simpa [v] using add_nonneg (hs.cornerVector_nonneg i) (ht.cornerVector_nonneg i)
    · simp [v, hp.left.2.2.1, hp.right.2.2.1]
    · simp [v, hp.left.2.2.2, hp.right.2.2.2]
  have hw : ∀ r : ℝ, 0 < r → OnFace P n (w r) ∧ lorentz (w r) (w r) < 0 ∧
      lorentz (P.wall b).normalVector (w r) = 0 := fun r hr => by
    have hneg : lorentz (w r) (w r) < 0 := by
      simp only [w, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
        lorentz_comm (cornerVector P t') (cornerVector P s')]
      linarith [mul_neg_of_pos_of_neg hr hp'.lorentz_neg, hp'.left.2.1,
        mul_nonpos_of_nonneg_of_nonpos hr.le
          (mul_nonpos_of_nonneg_of_nonpos hr.le hp'.right.2.1)]
    refine ⟨⟨?_, hneg.le, fun i => ?_, ?_⟩, hneg, ?_⟩
    · simpa [w] using add_pos hp'.left.1 (mul_pos hr hp'.right.1)
    · simpa [w] using
        add_nonneg (hs'.cornerVector_nonneg i) (mul_nonneg hr.le (ht'.cornerVector_nonneg i))
    · simp [w, hp'.left.2.2.1, hp'.right.2.2.1]
    · simp [w, hp'.left.2.2.2, hp'.right.2.2.2]
  suffices ∃ r : ℝ, 0 < r ∧ ∀ x y : ℝ, C n ≠ x • v + y • w r by
    obtain ⟨r, hr, hne⟩ := this
    obtain ⟨hv1, hv2, hv3⟩ := hv
    obtain ⟨hw1, hw2, hw3⟩ := hw r hr
    exact h.reflTransGen_meets hn ha hb hv1 hv2 hv3 hw1 hw2 hw3 hne
  -- the centre is on at most one of two segments
  by_contra! hcon
  obtain ⟨x, y, e₁⟩ := hcon 1 one_pos
  obtain ⟨x', y', e₂⟩ := hcon 2 two_pos
  have hbC := h.centre_pos n hn b hb
  have e : x * lorentz (P.wall b).normalVector v = x' * lorentz (P.wall b).normalVector v := by
    have h₁ := congrArg (lorentz (P.wall b).normalVector) e₁
    have h₂ := congrArg (lorentz (P.wall b).normalVector) e₂
    simp only [map_add, map_smul, smul_eq_mul, (hw 1 one_pos).2.2, (hw 2 two_pos).2.2] at h₁ h₂
    linarith
  have hbv : lorentz (P.wall b).normalVector v ≠ 0 := fun hz => by
    have h₁ := congrArg (lorentz (P.wall b).normalVector) e₁
    simp only [map_add, map_smul, smul_eq_mul, (hw 1 one_pos).2.2, hz] at h₁
    linarith
  obtain rfl : x = x' := mul_right_cancel₀ hbv e
  have hy : y • w 1 = y' • w 2 := add_left_cancel (e₁.symm.trans e₂)
  have hyy : (y - y') • cornerVector P s' = (2 * y' - y) • cornerVector P t' := by
    simp only [w] at hy
    linear_combination (norm := module) hy
  have h₁ : 2 * y' - y = 0 := by
    by_contra hne
    refine hp'.ne ((y - y') / (2 * y' - y)) ?_
    rw [div_eq_inv_mul, mul_smul, hyy, inv_smul_smul₀ hne]
  rw [h₁, zero_smul, smul_eq_zero] at hyy
  have h₂ : y - y' = 0 :=
    hyy.resolve_right fun e => hp'.left.1.ne' (by simp [e])
  have haC := h.centre_pos n hn a ha
  rw [e₁, show y = 0 by linarith, zero_smul, add_zero, map_smul, hv.2.2, smul_zero] at haC
  exact lt_irrefl _ haC

end IsFrame

variable (P P' A)

/-- The side of `n` on `m` has opposite orientations on the two surfaces. -/
def IsReversedSide (n m : ι) : Prop :=
  ∀ s t, IsFlag P A n s t → m ∈ s → m ∈ t → IsOrth P n m →
    vol4 (cornerVector P s) (cornerVector P t) (P.wall n).normalVector (P.wall m).normalVector *
      vol4 (cornerVector P' s) (cornerVector P' t) (P'.wall n).normalVector
        (P'.wall m).normalVector < 0

variable {P P' A}

namespace IsMatchedFrames

variable (h : IsMatchedFrames P P' A C C')
include h

/-- One of the two orders of the corners of a side decides. -/
theorem isReversedSide_of_corners {n m : ι} (hn : n ∈ A) (hnm : IsOrth P n m) {s t : Finset ι}
    (hs : IsCorner P A s) (hns : n ∈ s) (hms : m ∈ s) (ht : IsCorner P A t) (hnt : n ∈ t)
    (hmt : m ∈ t) (hst : s ≠ t)
    (hneg : vol4 (cornerVector P s) (cornerVector P t) (P.wall n).normalVector
        (P.wall m).normalVector *
      vol4 (cornerVector P' s) (cornerVector P' t) (P'.wall n).normalVector
        (P'.wall m).normalVector < 0) :
    IsReversedSide P P' A n m := by
  rintro s' t' ⟨-, hs', ht', hst', hns', hnt', -⟩ hms' hmt' -
  obtain ⟨s₀, t₀, -, -, -, huniq, -⟩ := h.left.exists_two_corners hn hnm
  have e₁ := huniq s hs hns hms
  have e₂ := huniq t ht hnt hmt
  have e₃ := huniq s' hs' hns' hms'
  have e₄ := huniq t' ht' hnt' hmt'
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ : s' = s ∧ t' = t ∨ s' = t ∧ t' = s := by
    rcases e₁ with rfl | rfl <;> rcases e₂ with rfl | rfl <;> rcases e₃ with rfl | rfl <;>
      rcases e₄ with rfl | rfl <;> simp_all
  · exact hneg
  · rwa [vol4_swap₀₁, vol4_swap₀₁ (cornerVector P' t'), neg_mul_neg]

/-- Reversal passes to the next side. -/
theorem isReversedSide_step {n a b : ι} (hn : n ∈ A) {w : Finset ι} (hw : IsCorner P A w)
    (hnw : n ∈ w) (haw : a ∈ w) (hbw : b ∈ w) (ha : IsOrth P n a) (hb : IsOrth P n b)
    (hrev : IsReversedSide P P' A n a) : IsReversedSide P P' A n b := by
  rcases eq_or_ne a b with rfl | hab
  · exact hrev
  -- the far corners of the two sides
  have hfar : ∀ m, IsOrth P n m → m ∈ w →
      ∃ t, IsCorner P A t ∧ n ∈ t ∧ m ∈ t ∧ w ≠ t := by
    intro m hm hmw
    obtain ⟨s, t, ⟨-, hs, ht, hst, hns, hnt, -⟩, hms, hmt, huniq, -⟩ :=
      h.left.exists_two_corners hn hm
    rcases huniq w hw hnw hmw with rfl | rfl
    · exact ⟨t, ht, hnt, hmt, hst⟩
    · exact ⟨s, hs, hns, hms, hst.symm⟩
  obtain ⟨t, ht, hnt, hat, hwt⟩ := hfar a ha haw
  obtain ⟨t', ht', hnt', hbt', hwt'⟩ := hfar b hb hbw
  have hw' := h.isCorner_iff.1 hw
  have hp := hw.isSidePair ht hwt ha hnw haw hnt hat
  have hq := hw.isSidePair ht' hwt' hb hnw hbw hnt' hbt'
  have hp' := hw'.isSidePair (h.isCorner_iff.1 ht) hwt ((h.orth_iff _ _).1 ha) hnw haw hnt hat
  have hq' := hw'.isSidePair (h.isCorner_iff.1 ht') hwt' ((h.orth_iff _ _).1 hb) hnw hbw hnt' hbt'
  have k₁ := hp.lorentz_pos hab hb (hw.lorentz_cornerVector_eq_zero_iff.2 hbw)
    (ht.cornerVector_nonneg b)
  have k₂ := hq.lorentz_pos hab.symm ha (hw.lorentz_cornerVector_eq_zero_iff.2 haw)
    (ht'.cornerVector_nonneg a)
  have k₁' := hp'.lorentz_pos hab ((h.orth_iff _ _).1 hb)
    (hw'.lorentz_cornerVector_eq_zero_iff.2 hbw) ((h.isCorner_iff.1 ht).cornerVector_nonneg b)
  have k₂' := hq'.lorentz_pos hab.symm ((h.orth_iff _ _).1 ha)
    (hw'.lorentz_cornerVector_eq_zero_iff.2 haw) ((h.isCorner_iff.1 ht').cornerVector_nonneg a)
  refine h.isReversedSide_of_corners hn hb hw hnw hbw ht' hnt' hbt' hwt' ?_
  have hneg := hrev w t ⟨hn, hw, ht, hwt, hnw, hnt, a, haw, hat, ha⟩ haw hat ha
  rw [hp.vol4_next hq k₁.ne', hp'.vol4_next hq' k₁'.ne', mul_mul_mul_comm,
    neg_mul_neg]
  exact mul_neg_of_pos_of_neg (mul_pos (div_pos k₂ k₁) (div_pos k₂' k₁')) hneg

/-- A reversed side makes all sides of its face reversed. -/
theorem isReversedSide_face {n a b : ι} (hn : n ∈ A) (ha : IsOrth P n a) (hb : IsOrth P n b)
    (hrev : IsReversedSide P P' A n a) : IsReversedSide P P' A n b := by
  induction h.left.reflTransGen_meets_sides hn ha hb with
  | refl => exact hrev
  | @tail c d hac hcd ih =>
    obtain ⟨w, hw, hnw, hcw, hdw⟩ := h.left.exists_corner_of_meets hn hcd
    exact h.isReversedSide_step hn hw hnw hcw hdw hcd.1 hcd.2.1 (ih hcd.1)

/-- A reversed side is reversed on its other face. -/
theorem isReversedSide_flip {n m : ι} (hn : n ∈ A) (hm : m ∈ A) (hnm : IsOrth P n m)
    (hrev : IsReversedSide P P' A n m) : IsReversedSide P P' A m n := by
  obtain ⟨s, t, hf, hms, hmt, -, -⟩ := h.left.exists_two_corners hn hnm
  have hneg := hrev s t hf hms hmt hnm
  obtain ⟨-, hs, ht, hst, hns, hnt, -⟩ := hf
  refine h.isReversedSide_of_corners hm hnm.symm hs hms hns ht hmt hnt hst ?_
  rwa [vol4_swap₂₃, vol4_swap₂₃ (cornerVector P' s) (cornerVector P' t), neg_mul_neg]

variable (hsign : ∀ u v w, u ∈ A → IsOrth P u v → IsOrth P v w → IsOrth P w u →
    vol4 (P.wall u).normalVector (P.wall v).normalVector (P.wall w).normalVector
        (toHyperboloid basePoint) *
      vol4 (P'.wall u).normalVector (P'.wall v).normalVector (P'.wall w).normalVector
        (toHyperboloid basePoint) < 0)
  (hlink : ∀ u ∈ A, ∀ v ∈ A, ReflTransGen (fun x y => y ∈ A ∧ IsOrth P x y) u v)
  {u₀ v₀ w₀ : ι} (hu₀ : u₀ ∈ A) (huv : IsOrth P u₀ v₀) (hvw : IsOrth P v₀ w₀)
  (hwu : IsOrth P w₀ u₀)
include hsign hlink hu₀ huv hvw hwu

/-- **Every side is reversed.** -/
theorem isReversedSide {n m : ι} (hn : n ∈ A) (hnm : IsOrth P n m) :
    IsReversedSide P P' A n m := by
  classical
  -- the side on the triangle
  have hbase : IsReversedSide P P' A u₀ v₀ := by
    have hw : IsCorner P A {u₀, v₀, w₀} := ⟨u₀, hu₀, v₀, w₀, hvw.ne, huv, hwu.symm, .inl hvw,
      fun i => by simp [show IsOrth P v₀ w₀ from hvw]⟩
    obtain ⟨s, t, ⟨-, hs, ht, hst, hns, hnt, -⟩, hms, hmt, huniq, -⟩ :=
      h.left.exists_two_corners hu₀ huv
    obtain ⟨t', ht', hnt', hvt', hne⟩ : ∃ t', IsCorner P A t' ∧ u₀ ∈ t' ∧ v₀ ∈ t' ∧
        {u₀, v₀, w₀} ≠ t' := by
      rcases huniq _ hw (by simp) (by simp) with e | e
      · exact ⟨t, ht, hnt, hmt, e ▸ hst⟩
      · exact ⟨s, hs, hns, hms, e ▸ hst.symm⟩
    have hp := hw.isSidePair ht' hne huv (by simp) (by simp) hnt' hvt'
    have hp' := (h.isCorner_iff.1 hw).isSidePair (h.isCorner_iff.1 ht') hne
      ((h.orth_iff _ _).1 huv) (by simp) (by simp) hnt' hvt'
    have hz := hw.lorentz_cornerVector_eq_zero_iff.2 (show w₀ ∈ ({u₀, v₀, w₀} : Finset ι) by simp)
    have hz' := (h.isCorner_iff.1 hw).lorentz_cornerVector_eq_zero_iff.2
      (show w₀ ∈ ({u₀, v₀, w₀} : Finset ι) by simp)
    obtain ⟨k, hk, ek⟩ := hp.vol4_triangle hwu.symm hvw hz
      (hp.lorentz_pos hvw.ne hwu.symm hz (ht'.cornerVector_nonneg _)) basePoint
    obtain ⟨k', hk', ek'⟩ := hp'.vol4_triangle ((h.orth_iff _ _).1 hwu.symm)
      ((h.orth_iff _ _).1 hvw) hz'
      (hp'.lorentz_pos hvw.ne ((h.orth_iff _ _).1 hwu.symm) hz'
        ((h.isCorner_iff.1 ht').cornerVector_nonneg _)) basePoint
    refine h.isReversedSide_of_corners hu₀ huv hw (by simp) (by simp) ht' hnt' hvt' hne ?_
    have hs' := hsign _ _ _ hu₀ huv hvw hwu
    rw [ek, ek', mul_mul_mul_comm] at hs'
    exact neg_of_mul_neg_right hs' (mul_pos_of_neg_of_neg hk hk').le
  suffices ∀ x, ReflTransGen (fun x y => y ∈ A ∧ IsOrth P x y) u₀ x →
      x ∈ A ∧ ∀ y, IsOrth P x y → IsReversedSide P P' A x y from
    (this n (hlink u₀ hu₀ n hn)).2 m hnm
  intro x hx
  induction hx with
  | refl => exact ⟨hu₀, fun y hy => h.isReversedSide_face hu₀ huv hy hbase⟩
  | @tail c d _ hcd ih =>
    exact ⟨hcd.1, fun y hy => h.isReversedSide_face hcd.1 hcd.2.symm hy
      (h.isReversedSide_flip ih.1 hcd.1 hcd.2 (ih.2 d hcd.2))⟩

/-- **Every flag is reversed.** -/
theorem vol4_flag_mul_neg {n : ι} {s t : Finset ι} (hf : IsFlag P A n s t) :
    vol4 (C n) (cornerVector P s) (cornerVector P t) (P.wall n).normalVector *
      vol4 (C' n) (cornerVector P' s) (cornerVector P' t) (P'.wall n).normalVector < 0 := by
  obtain ⟨hn, hs, ht, hst, hns, hnt, m, hms, hmt, hnm⟩ := id hf
  have hp := hs.isSidePair ht hst hnm hns hms hnt hmt
  have hp' := (h.isCorner_iff.1 hs).isSidePair (h.isCorner_iff.1 ht) hst ((h.orth_iff _ _).1 hnm)
    hns hms hnt hmt
  rw [hp.vol4_centre, hp'.vol4_centre, mul_mul_mul_comm, neg_mul_neg]
  exact mul_neg_of_pos_of_neg (mul_pos (h.left.centre_pos n hn m hnm)
    (h.right.centre_pos n hn m ((h.orth_iff _ _).1 hnm)))
    (h.isReversedSide hsign hlink hu₀ huv hvw hwu hn hnm s t hf hms hmt hnm)

end IsMatchedFrames

end Kleinian.Gluing.Pairing
