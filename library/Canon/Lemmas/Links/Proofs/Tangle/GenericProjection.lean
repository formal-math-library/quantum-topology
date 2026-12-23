import Canon.Lemmas.Links.Proofs.Tangle.SlabTangle
import Canon.Other.Proofs.Knot.Tangle.Generic

/-!
# Generic projections of tangles in a slab and of tangles in a box

The projection of a tangle to the plane of the first and the third coordinate is generic when it
has no cusp, no tangency and no triple point.  This is `Canon.Tangle.IsGeneric` for a tangle in the
slab `ℝ² × [0, 1]` and `Tangle.IsGeneric` for a tangle in a box.  The two agree for every tangle in
the slab, squeezed into a box, and for every tangle in a box that is a tangle in the slab.

## Main results

* `Published.Links.SqueezedTangle.isGeneric_toBox_iff`: tangles in the slab, squeezed into a box.
* `Published.Links.SqueezedTangle.isGeneric_ofBox_iff`: tangles in a box with the ends of tangles in
  the slab.
-/

noncomputable section

open Set Real
open scoped ContDiff

namespace Published.Links.SqueezedTangle

variable {n m : ℕ} (T : Canon.Tangle n m)

/-- The components of a tangle in the slab are smooth. -/
theorem contDiff_curve (c : T.Component) : ContDiff ℝ ∞ (T.curve c) := by
  rcases c with i | i
  · exact T.contDiff_arc i
  · exact T.contDiff_circle i

/-- The velocity of the projection of a component. -/
theorem deriv_shadow (c : T.Component) (t : ℝ) :
    deriv (T.shadow c) t = (deriv (T.curve c) t 0, deriv (T.curve c) t 2) := by
  have hd : HasDerivAt (T.curve c) (deriv (T.curve c) t) t :=
    ((contDiff_curve T c).differentiable (by simp) t).hasDerivAt
  exact (((PiLp.hasFDerivAt_apply 2 (𝕜 := ℝ) (T.curve c t) 0).comp_hasDerivAt t hd).prodMk
    ((PiLp.hasFDerivAt_apply 2 (𝕜 := ℝ) (T.curve c t) 2).comp_hasDerivAt t hd)).deriv

variable {T} in
/-- A tangle in a box whose projection is that of a tangle in the slab, up to a change of the
horizontal coordinate, a dilation of the vertical one and a change of the parameters, is in generic
position exactly when that one is. -/
theorem isGeneric_iff_of_equiv {X : TangleSkeleton} {S : _root_.Tangle X} (e : X.Point ≃ Param T)
    {k : X.Point → ℝ} (hk : ∀ p, k p ≠ 0) {a : ℝ → ℝ} (ha : ∀ x, a x ≠ 0) {b : ℝ} (hb : b ≠ 0)
    (hproj : ∀ p q, S.projection p = S.projection q ↔ T.Meets (e p).1 (e q).1)
    (h0 : ∀ p, S.velocity p 0 = k p * (a (T.shadow (e p).1.1 (e p).1.2).1 *
      (deriv (T.shadow (e p).1.1) (e p).1.2).1))
    (h2 : ∀ p, S.velocity p 2 = k p * (b * (deriv (T.shadow (e p).1.1) (e p).1.2).2)) :
    S.IsGeneric ↔ T.IsGeneric := by
  have hzero : ∀ p, (S.velocity p 0, S.velocity p 2) ≠ 0 ↔
      deriv (T.shadow (e p).1.1) (e p).1.2 ≠ 0 := fun p => by
    rw [h0, h2, Ne, Ne, Prod.mk_eq_zero, Prod.ext_iff]
    simp only [mul_eq_zero, hk, ha, hb, false_or]
    rfl
  have hdet : ∀ p q, T.Meets (e p).1 (e q).1 →
      (S.velocity p 0 * S.velocity q 2 - S.velocity p 2 * S.velocity q 0 ≠ 0 ↔
      (deriv (T.shadow (e p).1.1) (e p).1.2).1 * (deriv (T.shadow (e q).1.1) (e q).1.2).2 -
        (deriv (T.shadow (e p).1.1) (e p).1.2).2 * (deriv (T.shadow (e q).1.1) (e q).1.2).1 ≠
          0) := fun p q h => by
    rw [h0, h2, h0, h2, show T.shadow (e p).1.1 (e p).1.2 = T.shadow (e q).1.1 (e q).1.2 from h]
    have : ∀ j k a b u v x y : ℝ, j * (a * u) * (k * (b * v)) - j * (b * x) * (k * (a * y)) =
        j * k * (a * b) * (u * v - x * y) := fun j k a b u v x y => by ring
    rw [this]
    exact mul_ne_zero_iff_left
      (mul_ne_zero (mul_ne_zero (hk p) (hk q)) (mul_ne_zero (ha _) hb))
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hs : ∀ p : T.Component × ℝ, p.2 ∈ T.domain p.1 → ∃ x, (e x).1 = p := fun p hp =>
      (e.surjective ⟨p, hp⟩).imp fun _ h => congrArg Subtype.val h
    refine ⟨fun c t ht => ?_, fun p q r hp hq hr hpq hpr => ?_, fun p q hp hq hpq h => ?_⟩
    · obtain ⟨x, hx⟩ := hs (c, t) ht
      simpa only [hx] using (hzero x).1 (h1 x)
    · obtain ⟨x, rfl⟩ := hs p hp
      obtain ⟨y, rfl⟩ := hs q hq
      obtain ⟨z, rfl⟩ := hs r hr
      simpa only [← Subtype.ext_iff, e.injective.eq_iff] using
        h2 x y z ((hproj x y).2 hpq) ((hproj x z).2 hpr)
    · obtain ⟨x, rfl⟩ := hs p hp
      obtain ⟨y, rfl⟩ := hs q hq
      exact (hdet x y h).1 (h3 x y (fun hh => hpq (hh ▸ rfl)) ((hproj x y).2 h))
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun p => (hzero p).2 (h1 _ _ (e p).2), fun p q r hpq hpr => ?_, fun p q hpq h => ?_⟩
    · simpa only [← Subtype.ext_iff, e.injective.eq_iff] using
        h2 (e p).1 (e q).1 (e r).1 (e p).2 (e q).2 (e r).2 ((hproj p q).1 hpq) ((hproj p r).1 hpr)
    · have hm := (hproj p q).1 h
      exact (hdet p q hm).2 (h3 _ _ (e p).2 (e q).2
        (fun hh => hpq (e.injective (Subtype.ext hh))) hm)

/-- **The two notions of a generic projection agree.**  A tangle in the slab is in generic position
in the sense of `Canon.Tangle.IsGeneric` exactly when the same tangle, squeezed into a box, is in
the sense of `Tangle.IsGeneric`. -/
theorem isGeneric_toBox_iff : (toBox T).IsGeneric ↔ T.IsGeneric := by
  have hd := fun c t => (hasDerivAt_squeeze (((contDiff_curve T c).differentiable (by simp))
    t).hasDerivAt).deriv
  refine isGeneric_iff_of_equiv (pointEquiv T) (speed_ne_zero T) (a := fun x => 1 / (1 + x ^ 2))
    (fun x => by positivity) one_ne_zero (fun p q => ?_) (fun p => ?_) fun p => ?_
  · simp only [_root_.Tangle.projection, toFun_toBox, squeeze_zero, squeeze_two, Canon.Tangle.Meets,
      Canon.Tangle.shadow, Prod.ext_iff, add_left_inj, arctan_injective.eq_iff]
  · rw [velocity_toBox, hd, deriv_shadow]
    rfl
  · rw [velocity_toBox, hd, deriv_shadow, one_mul]
    rfl

/-- A tangle in a box of height one, with the ends of tangles in the slab and vertical near them, is
in generic position in the sense of `Tangle.IsGeneric` exactly when it is in the sense of
`Canon.Tangle.IsGeneric`. -/
theorem isGeneric_ofBox_iff {X : TangleSkeleton} {S : _root_.Tangle X} (h : IsStandard S) :
    (ofBox h).IsGeneric ↔ S.IsGeneric := by
  refine (isGeneric_iff_of_equiv (T := ofBox h) (S := S) (pointEquiv (ofBox h))
    (speed_ne_zero (ofBox h)) (a := fun _ => 1) (fun _ => one_ne_zero) one_ne_zero
    (fun p q => ?_) (fun p => ?_) fun p => ?_).symm
  · simp only [_root_.Tangle.projection, toFun_eq_curve_ofBox h]
    rfl
  · rw [velocity_eq_deriv_ofBox h, deriv_shadow, one_mul]
    rfl
  · rw [velocity_eq_deriv_ofBox h, deriv_shadow, one_mul]
    rfl

end Published.Links.SqueezedTangle
