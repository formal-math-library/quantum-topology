/-
The value of an oriented link diagram computed by switching its crossings towards a descending
diagram: the skein relation at every crossing.
-/
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.PlanarResolve
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.SkeinTriples
import Canon.Lemmas.FurtherProofs.RationalSurgery.Diagram.SmoothedCommute

/-!
# The skein relation of the value computed by switching crossings

The value `LinkPoly.Descent.descentValue` of an oriented diagram is computed by switching the bad
crossings of the diagram in their order as crossings.  This file proves that the order does not
matter: if the values of the diagrams with fewer crossings are invariant under relabellings and
satisfy the skein relation, then the value computed with a marking satisfies the skein relation
at every crossing of the diagram, bad or not (`LinkPoly.Descent.descentValue_skein`).

The properties that the induction on the number of crossings carries from one level to the next
are collected in `LinkPoly.Descent.InvariantUpTo`.

## Main definitions

* `LinkPoly.Descent.coeffSwitch`, `LinkPoly.Descent.coeffSmooth`: the coefficients `a ^ (-2 ε)`
  and `ε a ^ (-ε) z` of the skein relation solved for the diagram with a crossing of sign `ε`.
* `LinkPoly.Descent.InvariantUpTo`: the value `LinkPoly.Descent.homflyValue` does not depend on
  the marking, satisfies the skein relation and is invariant under relabellings, erasing of curls
  and of faces with two sides and moves across triangles, for planar codes with at most `n`
  crossings.

## Main statements

* `LinkPoly.Descent.descentValue_skein`: the skein relation at every crossing.
-/

namespace FurtherProofs.RationalSurgery.LinkPoly

open FurtherProofs.RationalSurgery

namespace Descent

open _root_.Diagram PD FurtherProofs.RationalSurgery.Diagram.PD

variable {R : Type*} [CommRing R]

/-! ### The coefficients of the skein relation -/

/-- The coefficient `a ^ (-2 ε)` of the diagram with a crossing of sign `ε` changed. -/
def coeffSwitch (a : Rˣ) (ε : ℤ) : R := ((a ^ (-2 * ε) : Rˣ) : R)

/-- The coefficient `ε a ^ (-ε) z` of the diagram with a crossing of sign `ε` smoothed. -/
def coeffSmooth (a : Rˣ) (z : R) (ε : ℤ) : R := (ε : R) * ((a ^ (-ε) : Rˣ) : R) * z

/-- The coefficients of the switched diagram for the two signs are inverse to each other. -/
theorem coeffSwitch_neg_mul (a : Rˣ) (ε : ℤ) : coeffSwitch a (-ε) * coeffSwitch a ε = 1 := by
  unfold coeffSwitch
  rw [← Units.val_mul, ← zpow_add]
  have : -2 * -ε + -2 * ε = 0 := by ring
  rw [this, zpow_zero, Units.val_one]

/-- Solving the skein relation at a crossing of sign `ε` for the switched diagram gives the
relation at a crossing of sign `-ε`: the coefficient of the smoothed diagram. -/
theorem coeffSwitch_mul_coeffSmooth_neg (a : Rˣ) (z : R) (ε : ℤ) :
    coeffSwitch a ε * coeffSmooth a z (-ε) = -coeffSmooth a z ε := by
  unfold coeffSwitch coeffSmooth
  have h : ((a ^ (-2 * ε) : Rˣ) : R) * ((a ^ (- -ε) : Rˣ) : R) = ((a ^ (-ε) : Rˣ) : R) := by
    rw [← Units.val_mul, ← zpow_add]
    congr 2
    ring
  calc ((a ^ (-2 * ε) : Rˣ) : R) * (((-ε : ℤ) : R) * ((a ^ (- -ε) : Rˣ) : R) * z)
      = ((-ε : ℤ) : R) * (((a ^ (-2 * ε) : Rˣ) : R) * ((a ^ (- -ε) : Rˣ) : R)) * z := by ring
    _ = -((ε : R) * ((a ^ (-ε) : Rˣ) : R) * z) := by rw [h]; push_cast; ring

/-- With `z δ = a - a⁻¹`, the two coefficients of the skein relation at a crossing of sign `ε`,
the second one multiplied by `δ`, add up to `1`. -/
theorem coeffSwitch_add_coeffSmooth_mul {a : Rˣ} {z δ : R} (h : z * δ = a - ((a⁻¹ : Rˣ) : R))
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : coeffSwitch a ε + coeffSmooth a z ε * δ = 1 := by
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  unfold coeffSwitch coeffSmooth
  rcases hε with rfl | rfl
  · have e1 : ((a ^ (-2 * (1 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) := by
      rw [← Units.val_mul]
      congr 1
      rw [show (-2 * (1 : ℤ)) = -2 from rfl, zpow_neg, zpow_two, mul_inv]
    have e2 : ((a ^ (-(1 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) := by
      rw [zpow_neg, zpow_one]
    rw [e1, e2]
    calc ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) + (((1 : ℤ) : R)) * ((a⁻¹ : Rˣ) : R) * z * δ
        = ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) + ((a⁻¹ : Rˣ) : R) * (z * δ) := by push_cast; ring
      _ = (a : R) * ((a⁻¹ : Rˣ) : R) := by rw [h]; ring
      _ = 1 := ha
  · have e1 : ((a ^ (-2 * (-1 : ℤ)) : Rˣ) : R) = (a : R) * (a : R) := by
      rw [← Units.val_mul]
      congr 1
      rw [show (-2 * (-1 : ℤ)) = 2 from rfl, zpow_two]
    have e2 : ((a ^ (-(-1 : ℤ)) : Rˣ) : R) = (a : R) := by
      rw [neg_neg, zpow_one]
    rw [e1, e2]
    calc (a : R) * (a : R) + (((-1 : ℤ) : R)) * (a : R) * z * δ
        = (a : R) * (a : R) - (a : R) * (z * δ) := by push_cast; ring
      _ = (a : R) * ((a⁻¹ : Rˣ) : R) := by rw [h]; ring
      _ = 1 := ha

/-! ### Switched diagrams -/

/-- A crossing change reverses the local writhe of the crossing. -/
theorem sign_switched_self (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (switched X c).1.sign (switched X c).2 c = -X.1.sign X.2 c :=
  X.1.sign_crossingChange_self X.2 c

/-- A crossing change keeps the local writhe of the other crossings. -/
theorem sign_switched_of_ne (X : Σ D : PD, D.Orientation) {c c' : X.1.Crossing} (h : c' ≠ c) :
    (switched X c).1.sign (switched X c).2 c' = X.1.sign X.2 c' :=
  X.1.sign_crossingChange_of_ne X.2 h

/-- A planar code with a crossing changed is planar. -/
theorem isPlanar_switched {X : Σ D : PD, D.Orientation} (h : X.1.IsPlanar) (c : X.1.Crossing) :
    (switched X c).1.IsPlanar :=
  (X.1.crossingChange_isPlanar_iff c).mpr h

/-- The smoothed code of a planar code is planar. -/
theorem IsPlanar.smoothed {X : Σ D : PD, D.Orientation} (h : X.1.IsPlanar) (c : X.1.Crossing) :
    (smoothed X c).1.IsPlanar :=
  h.resolve c _

/-- A marking of an oriented diagram is a marking of the diagram with a crossing changed. -/
theorem isMarking_switched {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} (h : IsMarking X t)
    (c : X.1.Crossing) : IsMarking (switched X c) t :=
  ⟨h.injective, h.step, h.separated⟩

/-- The value computed with given times depends on the labels of the darts only as a
function. -/
theorem descentValue_eq_of_isOver (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R) {n : ℕ}
    {e : Fin n × ZMod 4 → Fin n × ZMod 4} {ee : ∀ d, e (e d) = d}
    {en : ∀ d, e d ≠ d} {io io' : Fin n × ZMod 4 → Bool}
    {h : ∀ c i, io (c, i + 1) = !io (c, i)} {h' : ∀ c i, io' (c, i + 1) = !io' (c, i)} {l : ℕ}
    {_ : Fact (IsPlanarPairing e)} (hio : io = io') {out : Fin n × ZMod 4 → Bool}
        {oe : ∀ d, out (e d) = !out d}
    {oo : ∀ d : Fin n × ZMod 4, out (d.1, d.2 + 2) = !out d} {ld : Fin l → Bool}
    (t : Fin n × ZMod 4 → ℕ) :
    descentValue a z δ Q ⟨PD.mk n e ee en io h l, ⟨out, oe, oo, ld⟩⟩ t =
      descentValue a z δ Q ⟨PD.mk n e ee en io' h' l, ⟨out, oe, oo, ld⟩⟩ t := by
  subst hio
  rfl

/-- The value computed with given times on a diagram with a crossing changed twice is the value
on the diagram. -/
theorem descentValue_switched_switched_self (a : Rˣ) (z δ : R)
    (Q : (Σ D : PD, D.Orientation) → R) (X : Σ D : PD, D.Orientation) (c : X.1.Crossing)
    (t : X.1.Dart → ℕ) :
    descentValue a z δ Q (switched (switched X c) c) t = descentValue a z δ Q X t := by
  obtain ⟨⟨n, e, ee, en, io, ior, l⟩, ⟨out, oe, oo, ld⟩⟩ := X
  refine descentValue_eq_of_isOver a z δ Q (funext fun d => ?_) t
  by_cases hd : d.1 = c
  · simp [hd]
  · simp [hd]

/-- The value computed with given times does not depend on the order in which two crossings
are changed. -/
theorem descentValue_switched_comm (a : Rˣ) (z δ : R)
    (Q : (Σ D : PD, D.Orientation) → R) (X : Σ D : PD, D.Orientation) (c f : X.1.Crossing)
    (t : X.1.Dart → ℕ) :
    descentValue a z δ Q (switched (switched X f) c) t =
      descentValue a z δ Q (switched (switched X c) f) t := by
  obtain ⟨⟨n, e, ee, en, io, ior, l⟩, ⟨out, oe, oo, ld⟩⟩ := X
  refine descentValue_eq_of_isOver a z δ Q (funext fun d => ?_) t
  show (if d.1 = c then !(if d.1 = f then !io d else io d) else (if d.1 = f then !io d else io d)) =
    (if d.1 = f then !(if d.1 = c then !io d else io d) else (if d.1 = c then !io d else io d))
  split_ifs <;> rfl

/-- At every crossing a strand arrives on the over strand and a strand arrives on the under
strand. -/
theorem exists_arriving {D : PD} (o : D.Orientation) (c : D.Crossing) :
    ∃ i j : ZMod 4, o.out (c, i) = false ∧ o.out (c, j) = false ∧ D.isOver (c, i) = true ∧
      D.isOver (c, j) = false := by
  have h02 : o.out (c, 2) = !o.out (c, 0) := o.out_opp (c, 0)
  have h13 : o.out (c, 3) = !o.out (c, 1) := o.out_opp (c, 1)
  have hi : ∃ i : ZMod 4, (i = 0 ∨ i = 2) ∧ o.out (c, i) = false := by
    cases h : o.out (c, 0)
    · exact ⟨0, Or.inl rfl, h⟩
    · exact ⟨2, Or.inr rfl, by rw [h] at h02; simpa using h02⟩
  have hj : ∃ j : ZMod 4, (j = 1 ∨ j = 3) ∧ o.out (c, j) = false := by
    cases h : o.out (c, 1)
    · exact ⟨1, Or.inl rfl, h⟩
    · exact ⟨3, Or.inr rfl, by rw [h] at h13; simpa using h13⟩
  obtain ⟨i, hi, hio⟩ := hi
  obtain ⟨j, hj, hjo⟩ := hj
  have e1 : D.isOver (c, i) = !D.oddOver c := by
    rw [D.isOver_eq]
    rcases hi with rfl | rfl <;> cases D.oddOver c <;> decide
  have e2 : D.isOver (c, j) = D.oddOver c := by
    rw [D.isOver_eq]
    rcases hj with rfl | rfl <;> cases D.oddOver c <;> decide
  cases h : D.oddOver c
  · exact ⟨i, j, hio, hjo, by rw [e1, h]; rfl, by rw [e2, h]⟩
  · exact ⟨j, i, hjo, hio, by rw [e2, h], by rw [e1, h]; rfl⟩

/-- Whether a crossing is bad, read at its two arriving darts. -/
theorem isBad_iff {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} {c : X.1.Crossing}
    {i j : ZMod 4} (hi : X.2.out (c, i) = false) (hj : X.2.out (c, j) = false)
    (hio : X.1.isOver (c, i) = true) (hju : X.1.isOver (c, j) = false) :
    IsBad X t c ↔ t (c, j) < t (c, i) := by
  constructor
  · rintro ⟨i', j', hi', hj', hio', hju', hlt⟩
    obtain rfl : i' = i := eq_of_out_of_isOver X.2 c hi' hi (hio'.trans hio.symm)
    obtain rfl : j' = j := eq_of_out_of_isOver X.2 c hj' hj (hju'.trans hju.symm)
    exact hlt
  · exact fun h => ⟨i, j, hi, hj, hio, hju, h⟩

/-- For a marking, changing a crossing exchanges bad and not bad at that crossing. -/
theorem isBad_switched_self_iff {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ}
    (ht : IsMarking X t) (c : X.1.Crossing) : IsBad (switched X c) t c ↔ ¬ IsBad X t c := by
  obtain ⟨i, j, hi, hj, hio, hju⟩ := exists_arriving X.2 c
  have e1 : (switched X c).1.isOver (c, i) = !X.1.isOver (c, i) := if_pos rfl
  have e2 : (switched X c).1.isOver (c, j) = !X.1.isOver (c, j) := if_pos rfl
  have h1 : IsBad (switched X c) t c ↔ t (c, i) < t (c, j) :=
    isBad_iff (X := switched X c) hj hi (by rw [e2, hju]; rfl) (by rw [e1, hio]; rfl)
  rw [h1, isBad_iff hi hj hio hju, not_lt]
  have hne : t (c, i) ≠ t (c, j) := by
    intro h
    have h2 := ht.injective _ _ hi hj h
    have h3 : i = j := congrArg Prod.snd h2
    rw [h3, hju] at hio
    exact absurd hio (by simp)
  exact ⟨fun h => h.le, fun h => lt_of_le_of_ne h hne⟩

/-! ### The value does not depend on the values of `Q` at other levels -/

theorem numCrossings_smoothed_add_one (X : Σ D : PD, D.Orientation) (c : X.1.Crossing) :
    (smoothed X c).1.numCrossings + 1 = X.1.numCrossings :=
  X.1.numCrossings_resolve_add_one c _

/-- The value computed with given times uses the values of `Q` only on the diagrams with one
crossing less. -/
theorem descentValue_congr (a : Rˣ) (z δ : R) {Q Q' : (Σ D : PD, D.Orientation) → R} :
    ∀ (k : ℕ) (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ), (badSet X t).card = k →
      (∀ Y : Σ D : PD, D.Orientation, Y.1.numCrossings + 1 = X.1.numCrossings → Q Y = Q' Y) →
      descentValue a z δ Q X t = descentValue a z δ Q' X t := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X t hk hQ
    by_cases h : (badSet X t).Nonempty
    · rw [descentValue_of_nonempty a z δ Q X t h, descentValue_of_nonempty a z δ Q' X t h]
      have hc := mem_badSet.mp (Finset.min'_mem _ h)
      rw [ih _ (hk ▸ card_badSet_switched hc) (switched X _) t rfl hQ,
        hQ _ (numCrossings_smoothed_add_one X _)]
    · rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [descentValue_of_empty a z δ Q X t h, descentValue_of_empty a z δ Q' X t h]

/-- The value of an oriented diagram is computed with its chosen marking, the smoothed diagrams
being evaluated by the value itself. -/
theorem homflyValue_eq (a : Rˣ) (z δ : R) (X : Σ D : PD, D.Orientation) :
    homflyValue a z δ X = descentValue a z δ (homflyValue a z δ) X (chosenMarking X) := by
  unfold homflyValue
  cases hn : X.1.numCrossings with
  | zero =>
    have : IsEmpty X.1.Crossing := by rw [PD.Crossing, hn]; infer_instance
    have h0 : badSet X (chosenMarking X) = ∅ := Finset.eq_empty_of_isEmpty _
    rw [descentValue_of_empty a z δ _ X _ h0]
    rfl
  | succ n =>
    show descentValue a z δ (homflyLevel a z δ n) X (chosenMarking X) = _
    refine descentValue_congr a z δ _ X _ rfl fun Y hY => ?_
    have : Y.1.numCrossings = n := by omega
    rw [this]

/-- The value of a diagram without crossings. -/
theorem homflyValue_of_numCrossings_eq_zero (a : Rˣ) (z δ : R) (X : Σ D : PD, D.Orientation)
    (h : X.1.numCrossings = 0) : homflyValue a z δ X = δ ^ (X.1.numComponentsB - 1) := by
  unfold homflyValue
  rw [h]
  rfl

/-- A code with at most zero crossings has no crossing. -/
theorem crossing_elim {D : PD} (h : D.numCrossings ≤ 0) (c : D.Crossing) : False :=
  absurd (lt_of_lt_of_le c.isLt h) (Nat.not_lt_zero _)

/-- The skein relation at a positive crossing, in the form `a P₊ - a⁻¹ P₋ = z P₀`. -/
theorem coeff_skein_one (a : Rˣ) (z S Z : R) :
    (a : R) * (coeffSwitch a 1 * S + coeffSmooth a z 1 * Z) - ((a⁻¹ : Rˣ) : R) * S = z * Z := by
  have ha : (a : R) * ((a⁻¹ : Rˣ) : R) = 1 := Units.mul_inv a
  have e1 : ((a ^ (-2 * (1 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) * ((a⁻¹ : Rˣ) : R) := by
    rw [← Units.val_mul]
    congr 1
    rw [show (-2 * (1 : ℤ)) = -2 from rfl, zpow_neg, zpow_two, mul_inv]
  have e2 : ((a ^ (-(1 : ℤ)) : Rˣ) : R) = ((a⁻¹ : Rˣ) : R) := by
    rw [zpow_neg, zpow_one]
  unfold coeffSwitch coeffSmooth
  rw [e1, e2]
  push_cast
  linear_combination (((a⁻¹ : Rˣ) : R) * S + z * Z) * ha

/-- The properties of the value `homflyValue a z δ` that hold for the planar codes with at most
`n` crossings at the stage `n` of the induction on the number of crossings: the value computed
with any marking is the value; the skein relation holds at every crossing; and the value is
invariant under relabellings, under erasing a curl or a face with two sides whose strands lie in
two layers, and under moving a strand across a triangle whose strands lie in three layers. -/
structure InvariantUpTo (a : Rˣ) (z δ : R) (n : ℕ) : Prop where
  /-- Every marking gives the value. -/
  marking : ∀ X : Σ D : PD, D.Orientation, X.1.IsPlanar → X.1.numCrossings ≤ n →
    ∀ t, IsMarking X t → descentValue a z δ (homflyValue a z δ) X t = homflyValue a z δ X
  /-- The skein relation at every crossing. -/
  skein : ∀ X : Σ D : PD, D.Orientation, X.1.IsPlanar → X.1.numCrossings ≤ n →
    ∀ c : X.1.Crossing, homflyValue a z δ X =
      coeffSwitch a (X.1.sign X.2 c) * homflyValue a z δ (switched X c) +
        coeffSmooth a z (X.1.sign X.2 c) * homflyValue a z δ (smoothed X c)
  /-- Relabellings. -/
  iso : ∀ X Y : Σ D : PD, D.Orientation, X.1.IsPlanar → X.1.numCrossings ≤ n →
    IsoCarrying X.1 Y.1 X.2.out Y.2.out → homflyValue a z δ X = homflyValue a z δ Y
  /-- Erasing a curl. -/
  curl : ∀ X Y : Σ D : PD, D.Orientation, X.1.IsPlanar → Y.1.IsPlanar → Y.1.numCrossings ≤ n →
    ∀ d : Y.1.Dart, Y.1.edge d = Y.1.rot d → Y.1.ErasesCarrying [d.1] X.1 Y.2.out X.2.out →
      homflyValue a z δ X = homflyValue a z δ Y
  /-- Erasing a face with two sides. -/
  bigon : ∀ X Y : Σ D : PD, D.Orientation, X.1.IsPlanar → Y.1.IsPlanar → Y.1.numCrossings ≤ n →
    ∀ u v : Y.1.Dart, u.1 ≠ v.1 → Y.1.edge (Y.1.rot u) = v → Y.1.edge (Y.1.rot v) = u →
      Y.1.isOver u ≠ Y.1.isOver v → Y.1.ErasesCarrying [u.1, v.1] X.1 Y.2.out X.2.out →
      homflyValue a z δ X = homflyValue a z δ Y
  /-- Moving a strand across a triangle. -/
  flip : ∀ X : Σ D : PD, D.Orientation, X.1.IsPlanar → X.1.numCrossings ≤ n →
    ∀ (u v w : X.1.Dart) (h₁ : X.1.edge (X.1.rot u) = v) (h₂ : X.1.edge (X.1.rot v) = w)
      (h₃ : X.1.edge (X.1.rot w) = u), u.1 ≠ v.1 → v.1 ≠ w.1 → u.1 ≠ w.1 →
      ¬ (X.1.isOver u = X.1.isOver v ∧ X.1.isOver v = X.1.isOver w) →
      homflyValue a z δ X = homflyValue a z δ (flipped X h₁ h₂ h₃)

section Skein

variable {a : Rˣ} {z δ : R} {n : ℕ}

/-- The smoothed diagram of a diagram with `n + 1` crossings has `n` crossings. -/
theorem numCrossings_smoothed {X : Σ D : PD, D.Orientation} (hn : X.1.numCrossings = n + 1)
    (c : X.1.Crossing) : (smoothed X c).1.numCrossings = n := by
  have := numCrossings_smoothed_add_one X c
  omega

/-- The crossings of the smoothed diagram keep their local writhe. -/
theorem sign_smoothed (X : Σ D : PD, D.Orientation) (c : X.1.Crossing)
    (y : (smoothed X c).1.Crossing) :
    (smoothed X c).1.sign (smoothed X c).2 y = X.1.sign X.2 (skip c y) :=
  X.1.sign_resolve X.2 c _ _ (isInduced_smoothed X c) y

/-- The skein relation of the level below, between the smoothing of `c` and the smoothing of `c`
after `f` is changed. -/
theorem smoothed_skein_aux (L : InvariantUpTo a z δ n) {X : Σ D : PD, D.Orientation}
    (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1) {c f : X.1.Crossing} (h : f ≠ c) :
    homflyValue a z δ (smoothed X c) =
      coeffSwitch a (X.1.sign X.2 f) * homflyValue a z δ (smoothed (switched X f) c) +
        coeffSmooth a z (X.1.sign X.2 f) *
          homflyValue a z δ (smoothed (smoothed X c) (unskip c f h)) := by
  have hp : (smoothed X c).1.IsPlanar := IsPlanar.smoothed hX c
  have hc : (smoothed X c).1.numCrossings ≤ n := (numCrossings_smoothed hn c).le
  have h1 := L.skein (smoothed X c) hp hc (unskip c f h)
  have hs : (smoothed X c).1.sign (smoothed X c).2 (unskip c f h) = X.1.sign X.2 f :=
    (sign_smoothed X c (unskip c f h)).trans (congrArg _ (skip_unskip c f h))
  rw [hs] at h1
  have h2 : homflyValue a z δ (smoothed (switched X f) c) =
      homflyValue a z δ (switched (smoothed X c) (unskip c f h)) :=
    L.iso _ _ (IsPlanar.smoothed (isPlanar_switched hX f) c)
      (numCrossings_smoothed (X := switched X f) hn c).le (isoCarrying_smoothed_switched h)
  rw [h1, h2]

/-- The skein relation of the value computed with given times, at every bad crossing: switching
a bad crossing first, whichever it is, gives the same value as switching the first one. -/
theorem descentValue_skein_of_isBad (L : InvariantUpTo a z δ n) :
    ∀ (k : ℕ) (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ), (badSet X t).card = k →
      X.1.IsPlanar → X.1.numCrossings = n + 1 → ∀ c : X.1.Crossing, IsBad X t c →
      descentValue a z δ (homflyValue a z δ) X t =
        coeffSwitch a (X.1.sign X.2 c) * descentValue a z δ (homflyValue a z δ) (switched X c) t +
          coeffSmooth a z (X.1.sign X.2 c) * homflyValue a z δ (smoothed X c) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro X t hk hX hn c hc
    have hne : (badSet X t).Nonempty := ⟨c, mem_badSet.mpr hc⟩
    have hdef := descentValue_of_nonempty a z δ (homflyValue a z δ) X t hne
    set f := (badSet X t).min' hne with hf
    have hfb : IsBad X t f := mem_badSet.mp (Finset.min'_mem _ hne)
    by_cases hcf : c = f
    · rw [hcf]
      exact hdef
    · have hfc : f ≠ c := fun h => hcf h.symm
      -- the two switched diagrams
      have hcb' : IsBad (switched X f) t c := (isBad_switched_of_ne hcf).mpr hc
      have hfb' : IsBad (switched X c) t f := (isBad_switched_of_ne hfc).mpr hfb
      have e1 := ih _ (hk ▸ card_badSet_switched hfb) (switched X f) t rfl
        (isPlanar_switched hX f) hn c hcb'
      have e2 := ih _ (hk ▸ card_badSet_switched hc) (switched X c) t rfl
        (isPlanar_switched hX c) hn f hfb'
      rw [sign_switched_of_ne X hcf] at e1
      rw [sign_switched_of_ne X hfc] at e2
      rw [descentValue_switched_comm a z δ _ X c f t] at e1
      -- the smoothings
      have s1 := smoothed_skein_aux L hX hn hfc
      have s2 := smoothed_skein_aux L hX hn hcf
      have s3 : homflyValue a z δ (smoothed (smoothed X c) (unskip c f hfc)) =
          homflyValue a z δ (smoothed (smoothed X f) (unskip f c hcf)) :=
        L.iso _ _ (IsPlanar.smoothed (IsPlanar.smoothed hX c) _)
          ((numCrossings_smoothed (n := n - 1) (X := smoothed X c)
            (by have := numCrossings_smoothed hn c; have := Fin.pos (unskip c f hfc); omega)
            _).le.trans (Nat.sub_le _ _))
          (isoCarrying_smoothed_smoothed hfc)
      have hdef' : descentValue a z δ (homflyValue a z δ) X t =
          coeffSwitch a (X.1.sign X.2 f) *
            descentValue a z δ (homflyValue a z δ) (switched X f) t +
          coeffSmooth a z (X.1.sign X.2 f) * homflyValue a z δ (smoothed X f) := hdef
      rw [hdef', e1, e2, s1, s2, s3]
      ring

/-- The value computed with a marking satisfies the skein relation at every crossing, bad or
not. -/
theorem descentValue_skein (L : InvariantUpTo a z δ n) {X : Σ D : PD, D.Orientation}
    (hX : X.1.IsPlanar) (hn : X.1.numCrossings = n + 1) {t : X.1.Dart → ℕ} (ht : IsMarking X t)
    (c : X.1.Crossing) :
    descentValue a z δ (homflyValue a z δ) X t =
      coeffSwitch a (X.1.sign X.2 c) * descentValue a z δ (homflyValue a z δ) (switched X c) t +
        coeffSmooth a z (X.1.sign X.2 c) * homflyValue a z δ (smoothed X c) := by
  by_cases hc : IsBad X t c
  · exact descentValue_skein_of_isBad L _ X t rfl hX hn c hc
  · have hc' : IsBad (switched X c) t c := (isBad_switched_self_iff ht c).mpr hc
    have e := descentValue_skein_of_isBad L _ (switched X c) t rfl (isPlanar_switched hX c) hn c hc'
    rw [sign_switched_self, descentValue_switched_switched_self] at e
    have s : homflyValue a z δ (smoothed (switched X c) c) = homflyValue a z δ (smoothed X c) :=
      L.iso _ _ (IsPlanar.smoothed (isPlanar_switched hX c) c)
        (numCrossings_smoothed (X := switched X c) hn c).le
        (isoCarrying_smoothed_switched_self X c)
    rw [s] at e
    have k1 := coeffSwitch_neg_mul a (-X.1.sign X.2 c)
    rw [neg_neg] at k1
    have k2 := coeffSwitch_mul_coeffSmooth_neg a z (X.1.sign X.2 c)
    rw [e]
    linear_combination (-(descentValue a z δ (homflyValue a z δ) X t)) * k1 -
      homflyValue a z δ (smoothed X c) * k2

end Skein

/-- A diagram with a crossing has a component. -/
theorem numComponents_pos_of_crossing (D : PD) (c : D.Crossing) : 0 < D.numComponentsB := by
  rw [← D.card_component]
  exact Fintype.card_pos_iff.mpr ⟨D.componentOf (c, 0)⟩

/-- The second dart of a crossing at which a strand arrives. -/
theorem exists_other_arriving {D : PD} (o : D.Orientation) {p : D.Dart} (hp : o.out p = false) :
    ∃ q : D.Dart, q ≠ p ∧ q.1 = p.1 ∧ o.out q = false ∧ D.isOver q = !D.isOver p := by
  obtain ⟨i, j, hi, hj, hio, hju⟩ := exists_arriving o p.1
  cases h : D.isOver p
  · have e : p.2 = j := eq_of_out_of_isOver o p.1 hp hj (h.trans hju.symm)
    refine ⟨(p.1, i), fun hq => ?_, rfl, hi, hio⟩
    rw [← hq] at h
    exact absurd (hio.symm.trans h) (by simp)
  · have e : p.2 = i := eq_of_out_of_isOver o p.1 hp hi (h.trans hio.symm)
    refine ⟨(p.1, j), fun hq => ?_, rfl, hj, hju⟩
    rw [← hq] at h
    exact absurd (hju.symm.trans h) (by simp)

/-- Whether a crossing is bad, read at two different arriving darts of the crossing. -/
theorem isBad_iff_of_arriving {X : Σ D : PD, D.Orientation} {t : X.1.Dart → ℕ} {p q : X.1.Dart}
    (hp : X.2.out p = false) (hq : X.2.out q = false) (hqp : q.1 = p.1)
    (hov : X.1.isOver q = !X.1.isOver p) :
    IsBad X t p.1 ↔ if X.1.isOver p then t q < t p else t p < t q := by
  cases h : X.1.isOver p
  · rw [h] at hov
    simp only [Bool.false_eq_true, if_false]
    obtain ⟨c, i⟩ := p
    obtain ⟨c', j⟩ := q
    obtain rfl : c' = c := hqp
    exact isBad_iff hq hp hov h
  · rw [h] at hov
    simp only [if_true]
    obtain ⟨c, i⟩ := p
    obtain ⟨c', j⟩ := q
    obtain rfl : c' = c := hqp
    exact isBad_iff hp hq h hov

section Aux

variable (a : Rˣ) (z δ : R) (Q : (Σ D : PD, D.Orientation) → R)

/-- The value of a diagram none of whose crossings is bad. -/
theorem descentValue_of_forall_not_isBad (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ)
    (h : ∀ c, ¬ IsBad X t c) : descentValue a z δ Q X t = δ ^ (X.1.numComponentsB - 1) :=
  descentValue_of_empty a z δ Q X t
    (Finset.eq_empty_of_forall_notMem fun c hc => h c (mem_badSet.mp hc))

/-- The value of a diagram with exactly one bad crossing. -/
theorem descentValue_of_unique_isBad (X : Σ D : PD, D.Orientation) (t : X.1.Dart → ℕ)
    (x : X.1.Crossing) (hx : IsBad X t x) (h : ∀ c, c ≠ x → ¬ IsBad X t c) :
    descentValue a z δ Q X t = coeffSwitch a (X.1.sign X.2 x) * δ ^ (X.1.numComponentsB - 1) +
      coeffSmooth a z (X.1.sign X.2 x) * Q (smoothed X x) := by
  have hne : (badSet X t).Nonempty := ⟨x, mem_badSet.mpr hx⟩
  have hmin : (badSet X t).min' hne = x := by
    by_contra hcon
    exact h _ hcon (mem_badSet.mp (Finset.min'_mem _ hne))
  have hsw : descentValue a z δ Q (switched X x) t = δ ^ (X.1.numComponentsB - 1) := by
    refine descentValue_of_forall_not_isBad a z δ Q (switched X x) t fun c hc => ?_
    have := mem_badSet.mpr hc
    rw [badSet_switched hx, Finset.mem_erase, mem_badSet] at this
    exact h c this.1 this.2
  have hdef := descentValue_of_nonempty a z δ Q X t hne
  rw [hmin] at hdef
  rw [hdef, hsw]
  rfl

end Aux

/-- The value `δ ^ (c - 1)` reappears after one switch and one smoothing that splits off a
component. -/
theorem coeff_identity {a : Rˣ} {z δ : R} (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (D : PD)
    (o : D.Orientation) (c : D.Crossing) :
    coeffSwitch a (D.sign o c) * δ ^ (D.numComponentsB - 1) +
      coeffSmooth a z (D.sign o c) * δ ^ D.numComponentsB = δ ^ (D.numComponentsB - 1) := by
  have hpos := numComponents_pos_of_crossing D c
  have e : δ ^ D.numComponentsB = δ ^ (D.numComponentsB - 1) * δ := by
    rw [← pow_succ]
    congr 1
    omega
  have k := coeffSwitch_add_coeffSmooth_mul hδ (D.sign_eq_one_or o c)
  rw [e]
  linear_combination δ ^ (D.numComponentsB - 1) * k

end Descent

end FurtherProofs.RationalSurgery.LinkPoly
