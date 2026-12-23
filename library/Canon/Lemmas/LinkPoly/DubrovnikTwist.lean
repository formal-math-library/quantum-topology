/-
The twist that turns the Dubrovnik form of the Kauffman polynomial into the Kauffman polynomial.
-/
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.MoveForms
import Canon.LinkPoly.Kauffman
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.Diagram.CircleParity
import Canon.Lemmas.Diagram.MoveSigns
import Canon.Lemmas.Diagram.TriangleWrithe
import Canon.Lemmas.Diagram.Resolve
import Canon.Lemmas.Diagram.ResolveStateSum
import Canon.Lemmas.LinkPoly.StateSumBridge

/-!
# From the Dubrovnik form to the Kauffman polynomial

Let `i` be a unit of a commutative ring with `i * i = -1`.  For a diagram `D` with `n` crossings
whose all-`A` smoothing has `c` circles put `θ(D) = (-1) ^ (n + 1 + c) * i ^ n`, a fourth root of
unity.  On a diagram in the plane with `μ` components, `p` positive and `m` negative crossings
for some orientation, `θ(D) = (-1) ^ (μ + 1) * i ^ p * i⁻¹ ^ m`, so that `θ` is unchanged by the
second and third Reidemeister moves, is multiplied by `i` or `i⁻¹` by a curl, changes sign with a
crossing, and is multiplied by `i` and by `i⁻¹` by the two smoothings of a crossing.  Hence
multiplication by `θ` turns a function with the properties of the Dubrovnik form of Kauffman's
invariant of regular isotopy, with parameters `a` and `z`, into one with the properties of
Kauffman's invariant with parameters `i a` and `-i z`; and on a knot diagram with writhe `w` the
factor is `i ^ w`, which the normalisation by the writhe cancels.

## Main results

* `LinkPoly.twistUnit`: the unit `θ(D)`.
* `LinkPoly.twistUnit_eq`: its value in terms of components and signs of crossings.
* `LinkPoly.IsDubrovnik.isKauffmanLambda_twist`: the twisted function has the properties of
  Kauffman's invariant of regular isotopy.
* `LinkPoly.IsDubrovnikF.exists_isKauffmanF_twist`: a Dubrovnik polynomial with parameters `a`,
  `z` gives a Kauffman polynomial with parameters `i a`, `-i z` that agrees with it on knot
  diagrams.
-/

namespace LinkPoly

open Diagram

variable {R : Type*} [CommRing R]

/-- The fourth root of unity by which the Dubrovnik form of a diagram is multiplied to give the
Kauffman form: `(-1) ^ (n + 1 + c) * i ^ n` for a diagram with `n` crossings whose smoothing of
all crossings by the `A`-smoothing has `c` circles. -/
def twistUnit (i : Rˣ) (D : PD) : Rˣ :=
  (-1) ^ (D.numCrossings + 1 + D.numCircles fun _ => false) * i ^ D.numCrossings

/-- A unit whose square is `-1` has inverse its negative. -/
theorem inv_eq_neg_of_val_mul_self {i : Rˣ} (hi : (i : R) * i = -1) : i⁻¹ = -i := by
  refine inv_eq_of_mul_eq_one_right (Units.ext ?_)
  simp only [Units.val_mul, Units.val_neg, Units.val_one]
  linear_combination -hi

/-- The arithmetic behind the value of the twisting unit: if `p + m = n` and `c + p` has the
parity of `μ`, then `(-1) ^ (n + 1 + c) * i ^ n = (-1) ^ (μ + 1) * i ^ p * (-i) ^ m`. -/
theorem neg_one_pow_mul_pow_eq (i : Rˣ) {n p m c μ : ℕ} (hn : p + m = n)
    (hpar : (c + p) % 2 = μ % 2) :
    (-1 : Rˣ) ^ (n + 1 + c) * i ^ n = (-1) ^ (μ + 1) * i ^ p * (-i) ^ m := by
  subst hn
  have hmod : (p + m + 1 + c) % 2 = (μ + 1 + m) % 2 := by omega
  refine Units.ext ?_
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  rw [neg_one_pow_eq_pow_mod_two (n := p + m + 1 + c), hmod, ← neg_one_pow_eq_pow_mod_two]
  ring

/-- On a diagram in the plane with `μ` components which, for some orientation, has `p` positive
and `m` negative crossings, the twisting unit is `(-1) ^ (μ + 1) * i ^ p * i⁻¹ ^ m`. -/
theorem twistUnit_eq {i : Rˣ} (hi : (i : R) * i = -1) {D : PD} (hD : D.IsPlanar)
    (o : D.Orientation) :
    twistUnit i D = (-1) ^ (D.numComponentsB + 1) *
      i ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
      i⁻¹ ^ (Finset.univ.filter fun c => D.sign o c = -1).card := by
  have hpar := hD.numCircles_parity o fun _ => false
  have h0 : (Finset.univ.filter fun _ : D.Crossing => false = true).card = 0 := by simp
  rw [h0, Nat.add_zero] at hpar
  rw [inv_eq_neg_of_val_mul_self hi]
  exact neg_one_pow_mul_pow_eq i (card_sign_add_card_sign D o) hpar

/-- Two diagrams with the same number of crossings whose all-`A` smoothings have the same number
of circles have the same twisting unit. -/
theorem twistUnit_congr (i : Rˣ) {D D' : PD} (hn : D.numCrossings = D'.numCrossings)
    (hc : D.numCircles (fun _ => false) = D'.numCircles fun _ => false) :
    twistUnit i D = twistUnit i D' := by
  unfold twistUnit
  rw [hn, hc]

/-- A relabelling does not change the twisting unit. -/
theorem twistUnit_eq_of_iso (i : Rˣ) {D D' : PD} (h : D.Iso D') :
    twistUnit i D = twistUnit i D' := by
  obtain ⟨e, r, hvia⟩ := (PD.iso_iff D D').1 h
  exact twistUnit_congr i hvia.numCrossings_eq (hvia.numCircles_eq fun _ => false)

/-- Pushing one strand over another in the plane does not change the twisting unit: the two new
crossings have opposite signs. -/
theorem twistUnit_eq_of_addsBigon {i : Rˣ} (hi : (i : R) * i = -1) {D D' : PD}
    (h : PD.AddsBigon D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    twistUnit i D' = twistUnit i D := by
  obtain ⟨o'⟩ := D'.nonempty_orientation
  obtain ⟨o, hp, hm⟩ := h.exists_orientation o'
  rw [twistUnit_eq hi hD' o', twistUnit_eq hi hD o, hp, hm, h.numComponents_eq, pow_succ i,
    pow_succ i⁻¹]
  calc _ = (-1) ^ (D'.numComponentsB + 1) *
        i ^ (Finset.univ.filter fun c => D.sign o c = 1).card *
        i⁻¹ ^ (Finset.univ.filter fun c => D.sign o c = -1).card * (i * i⁻¹) := by ac_rfl
    _ = _ := by rw [mul_inv_cancel, mul_one]

/-- Moving a strand across a crossing in the plane does not change the twisting unit. -/
theorem twistUnit_eq_of_flipsTriangle {i : Rˣ} (hi : (i : R) * i = -1) {D D' : PD}
    (h : PD.FlipsTriangle D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    twistUnit i D = twistUnit i D' := by
  obtain ⟨a, b, c, hab, hbc, hac, h₁, h₂, h₃, -, hiso⟩ := PD.flipsTriangle_iff.1 h
  rw [← twistUnit_eq_of_iso i hiso]
  have hE : (D.flipTriangle a b c).IsPlanar := hiso.isPlanar_iff.2 hD'
  obtain ⟨o⟩ := D.nonempty_orientation
  have hρ := o.out_trianglePerm h₁ h₂ h₃
  have hμ := D.numComponents_flipTriangle hab hbc hac
  rw [PD.flipTriangle_eq_conjEdge] at hE hμ ⊢
  rw [twistUnit_eq hi hD o, twistUnit_eq hi hE (o.conjEdge _ hρ), hμ]
  rfl

/-- A curl added to a diagram in the plane multiplies the twisting unit by `i` when its crossing
is positive and by `i⁻¹` when it is negative. -/
theorem twistUnit_of_addsCurl {i : Rˣ} (hi : (i : R) * i = -1) {D D' : PD} {positive : Bool}
    (h : PD.AddsCurl positive D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) :
    twistUnit i D' = (if positive then i else i⁻¹) * twistUnit i D := by
  obtain ⟨o'⟩ := D'.nonempty_orientation
  obtain ⟨o, hp, hm⟩ := h.exists_orientation o'
  rw [twistUnit_eq hi hD' o', twistUnit_eq hi hD o, hp, hm, h.numComponents_eq]
  cases positive
  · simp only [Bool.false_eq_true, if_false, add_zero, pow_succ i⁻¹]
    ac_rfl
  · simp only [if_true, add_zero, pow_succ i]
    ac_rfl

/-- Changing a crossing of a diagram in the plane changes the sign of the twisting unit: the
all-`A` smoothing of the new diagram differs from that of the old one at one crossing, which
changes the number of circles by one. -/
theorem twistUnit_crossingChange (i : Rˣ) {D : PD} (hD : D.IsPlanar) (c : D.Crossing) :
    twistUnit i (D.crossingChange c) = -twistUnit i D := by
  have h1 : (D.crossingChange c).numCircles (fun _ => false) =
      D.numCircles (Function.update (fun _ => false) c true) :=
    D.numCircles_crossingChange c fun _ => false
  have h2 := hD.numCircles_update (fun _ => false) c
  simp only [Bool.not_false] at h2
  unfold twistUnit
  rw [h1]
  change (-1) ^ (D.numCrossings + 1 + _) * i ^ D.numCrossings = _
  refine Units.ext ?_
  rcases h2 with h2 | h2
  · rw [h2]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    ring
  · rw [← h2]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    ring

/-- The `A`-smoothing of a crossing multiplies the twisting unit by `i`: the all-`A` smoothings
of the two diagrams have the same circles, and a crossing is lost. -/
theorem twistUnit_resolve_false {i : Rˣ} (hi : (i : R) * i = -1) (D : PD) (c : D.Crossing) :
    twistUnit i (D.resolve c false) = i * twistUnit i D := by
  have hn := D.numCrossings_resolve_add_one c false
  have hc : (D.resolve c false).numCircles (fun _ => false) = D.numCircles fun _ => false :=
    D.numCircles_resolve_of_eq c false (fun _ => false) rfl
  unfold twistUnit
  rw [hc, ← hn]
  refine Units.ext ?_
  simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  linear_combination (-(-1) ^ ((D.resolve c false).numCrossings + D.numCircles fun _ => false) *
    (i : R) ^ (D.resolve c false).numCrossings) * hi

/-- The twisting unit of a diagram in the plane is `i` times that of the `B`-smoothing of any of
its crossings: the all-`A` smoothing of the smoothed diagram is a smoothing of the diagram which
differs from its all-`A` smoothing at one crossing, and a crossing is lost. -/
theorem twistUnit_resolve_true (i : Rˣ) {D : PD} (hD : D.IsPlanar) (c : D.Crossing) :
    twistUnit i D = i * twistUnit i (D.resolve c true) := by
  have hn := D.numCrossings_resolve_add_one c true
  have hs : (fun x : (D.resolve c true).Crossing =>
      Function.update (fun _ => false : D.State) c true (PD.skip c x)) = fun _ => false :=
    funext fun x => Function.update_of_ne (PD.skip_ne c x) _ _
  have hc : (D.resolve c true).numCircles (fun _ => false) =
      D.numCircles (Function.update (fun _ => false) c true) :=
    (congrArg (D.resolve c true).numCircles hs.symm).trans
      (D.numCircles_resolve_of_eq c true (Function.update (fun _ => false) c true)
        (Function.update_self ..))
  have h2 := hD.numCircles_update (fun _ => false) c
  simp only [Bool.not_false] at h2
  have e : twistUnit i D = (-1) ^ ((D.resolve c true).numCrossings + 1 + 1 +
      D.numCircles fun _ => false) * i ^ ((D.resolve c true).numCrossings + 1) := by
    unfold twistUnit
    rw [hn]
  rw [e]
  unfold twistUnit
  rw [hc]
  refine Units.ext ?_
  rcases h2 with h2 | h2
  · rw [h2]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    ring
  · rw [← h2]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    ring

/-- On a knot diagram in the plane the twisting unit is `i` to the power the writhe. -/
theorem twistUnit_eq_zpow_writhe {i : Rˣ} (hi : (i : R) * i = -1) {D : PD} (hD : D.IsPlanar)
    (h1 : D.numComponentsB = 1) (o : D.Orientation) : twistUnit i D = i ^ D.writhe o := by
  rw [twistUnit_eq hi hD o, h1, writhe_eq_sub, zpow_sub, zpow_natCast, zpow_natCast, inv_pow]
  simp

/-- Multiplication by the twisting unit turns a function with the properties of the Dubrovnik
form of Kauffman's invariant of regular isotopy, with parameters `a` and `z`, into a function
with the properties of Kauffman's invariant of regular isotopy with parameters `i a` and
`-i z`, for every unit `i` with `i * i = -1`. -/
theorem IsDubrovnik.isKauffmanLambda_twist {a : Rˣ} {z : R} {Λ : PD → R}
    (h : IsDubrovnik a z Λ) {i : Rˣ} (hi : (i : R) * i = -1) :
    IsKauffmanLambda (i * a) (-((i : R) * z)) fun D => (twistUnit i D : R) * Λ D := by
  obtain ⟨hmove, hcircle, -, hpos, hneg, hquad⟩ := h.planarForm
  refine IsKauffmanLambda.of_planarForm ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro D D' hD hD' hDD'
    have hθ : twistUnit i D = twistUnit i D' := by
      rcases hDD' with hiso | h2 | ht | ht
      · exact twistUnit_eq_of_iso i hiso
      · rcases h2.addsBigon with hb | hb
        · exact (twistUnit_eq_of_addsBigon hi hb hD hD').symm
        · exact twistUnit_eq_of_addsBigon hi hb hD' hD
      · exact twistUnit_eq_of_flipsTriangle hi ht hD hD'
      · exact (twistUnit_eq_of_flipsTriangle hi ht hD' hD).symm
    change (twistUnit i D : R) * Λ D = (twistUnit i D' : R) * Λ D'
    rw [hθ, hmove D D' hD hD' hDD']
  · intro D h0 h1
    rw [hcircle D h0 h1, mul_one]
    unfold twistUnit
    rw [PD.numCircles_eq_loops_of_crossingless D h0, h0, h1]
    simp
  · intro D D' hD hD' hcurl
    rw [twistUnit_of_addsCurl hi hcurl hD hD', hpos D D' hD hD' hcurl]
    simp only [if_true, Units.val_mul]
    ring
  · intro D D' hD hD' hcurl
    rw [twistUnit_of_addsCurl hi hcurl hD hD', hneg D D' hD hD' hcurl, mul_inv]
    simp only [Bool.false_eq_true, if_false, Units.val_mul]
    ring
  · rintro Dp Dm D0 Di hp hm h0 hinf ⟨c, rfl, rfl, rfl⟩
    have hq := hquad _ _ _ _ hp hm h0 hinf ⟨c, rfl, rfl, rfl⟩
    have e1 := congrArg Units.val (twistUnit_crossingChange i hp c)
    have e2 := congrArg Units.val (twistUnit_resolve_false hi Dp c)
    have e3 := congrArg Units.val (twistUnit_resolve_true i hp c)
    simp only [Units.val_neg, Units.val_mul] at e1 e2 e3
    change (twistUnit i Dp : R) * Λ Dp +
        (twistUnit i (Dp.crossingChange c) : R) * Λ (Dp.crossingChange c) =
      -((i : R) * z) * ((twistUnit i (Dp.resolve c false) : R) * Λ (Dp.resolve c false) +
        (twistUnit i (Dp.resolve c true) : R) * Λ (Dp.resolve c true))
    linear_combination (twistUnit i Dp : R) * hq + Λ (Dp.crossingChange c) * e1 +
      ((i : R) * z * Λ (Dp.resolve c false)) * e2 - (z * Λ (Dp.resolve c true)) * e3 +
      (z * (twistUnit i Dp : R) * Λ (Dp.resolve c false)) * hi

/-- **The twist from the Dubrovnik form to the Kauffman polynomial.**  A Dubrovnik polynomial
with parameters `a`, `z` and a unit `i` with `i * i = -1` give a Kauffman polynomial with
parameters `i a`, `-i z`: the regular isotopy invariant is multiplied by the twisting unit.  On a
knot diagram the two normalised polynomials take the same value. -/
theorem IsDubrovnikF.exists_isKauffmanF_twist {a : Rˣ} {z : R}
    {F : (Σ D : PD, D.Orientation) → R} (h : IsDubrovnikF a z F) (i : Rˣ)
    (hi : (i : R) * i = -1) :
    ∃ G : (Σ D : PD, D.Orientation) → R, IsKauffmanF (i * a) (-((i : R) * z)) G ∧
      ∀ (D : PD) (o : D.Orientation), D.IsPlanar → D.numComponentsB = 1 → G ⟨D, o⟩ = F ⟨D, o⟩ := by
  obtain ⟨Λ, hΛ, hF⟩ := h
  refine ⟨fun X => (((i * a) ^ (-X.1.writhe X.2) : Rˣ) : R) * ((twistUnit i X.1 : R) * Λ X.1),
    ⟨fun D => (twistUnit i D : R) * Λ D, hΛ.isKauffmanLambda_twist hi, fun D o _ => rfl⟩, ?_⟩
  intro D o hD h1
  rw [hF D o D.planar.out]
  change (((i * a) ^ (-D.writhe o) : Rˣ) : R) * ((twistUnit i D : R) * Λ D) = _
  rw [twistUnit_eq_zpow_writhe hi hD h1 o, ← mul_assoc, ← Units.val_mul, mul_zpow, zpow_neg,
    zpow_neg, mul_right_comm, inv_mul_cancel, one_mul]

end LinkPoly
