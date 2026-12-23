/-
Kauffman's invariant of regular isotopy and its Dubrovnik form exist on the planar codes.
-/
import Canon.Lemmas.Diagram.ErasePlanar
import Canon.Lemmas.Diagram.FlipTriangle
import Canon.Lemmas.Diagram.KinkedUnlink
import Canon.Lemmas.Diagram.MoveForms
import Canon.Lemmas.Diagram.ShadowInduction
import Canon.Lemmas.LinkPoly.KauffmanIso
import Canon.Lemmas.LinkPoly.KauffmanMoves
import Canon.Lemmas.LinkPoly.KauffmanPlanarForm
import Canon.Lemmas.LinkPoly.KauffmanStacking
import Canon.Lemmas.LinkPoly.KauffmanTriangle
import Canon.Lemmas.LinkPoly.SelfWritheLoop

/-!
# Existence of Kauffman's invariant of regular isotopy

For a unit `a` and elements `z`, `d` of a commutative ring and a sign `κ` with `κ * κ = 1` and
`z (d - κ) = a - κ a⁻¹`, the values `LinkPoly.KauffmanDescent.value κ a z d` of the planar codes
do not depend on the stackings used to compute them, are invariant under relabellings and under
the second and third Reidemeister moves, are multiplied by `a` or `a⁻¹` when a curl is added and
by `d` when a circle is added, and satisfy `Λ(D₊) - κ Λ(D₋) = z (Λ(D₀) - κ Λ(D∞))`.  The proof is
an induction on the number of crossings (`LinkPoly.KauffmanDescent.good`): the independence of the
stacking is proved along the reduction of a planar shadow by curls, faces with two sides and
triangles (`Diagram.PD.IsPlanar.shadow_induction`), from the behaviour of the computed value under
a curl, a face with two sides and a triangle move.

## Main statements

* `LinkPoly.exists_isKauffmanLambda`: Kauffman's invariant of regular isotopy exists (`κ = -1`).
* `LinkPoly.exists_isDubrovnik`: its Dubrovnik form exists (`κ = 1`).
* `LinkPoly.exists_isKauffmanF`: the Kauffman polynomial of oriented diagrams exists.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram

variable {R : Type*} [CommRing R]

/-- The value of a diagram without crossings. -/
theorem value_of_numCrossings_eq_zero (κ : R) (a : Rˣ) (z d : R) {D : PD}
    (h : D.numCrossings = 0) :
    value κ a z d D = d ^ (D.numComponentsB - 1) := by
  have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.pos; omega⟩
  have h0 : selfWrithe D = 0 := Finset.sum_of_isEmpty _
  unfold value
  rw [h]
  show ((a ^ selfWrithe D : Rˣ) : R) * d ^ (D.numComponentsB - 1) = _
  rw [h0, zpow_zero, Units.val_one, one_mul]

/-- **A circle added.**  If `Q` is multiplied by `d` when a circle without crossings is added to
a planar diagram with one crossing less, the value computed towards any target is multiplied by
`d` when a circle is added to a diagram that is not empty. -/
theorem descent_addLoop (κ : R) (a : Rˣ) (z d : R) (Q : PD → R) (n : ℕ)
    (hQ : ∀ E : PD, E.IsPlanar → E.numCrossings + 1 = n → 0 < E.numComponentsB →
      Q E.addLoop = d * Q E) (m : ℕ) :
    ∀ (D : PD), D.IsPlanar → D.numCrossings = n → 0 < D.numComponentsB →
      ∀ g : D.Crossing → Bool, (badSet D g).card = m →
      descent κ a z d Q D.addLoop g = d * descent κ a z d Q D g := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D hD hn hpos g hm
    by_cases hne : (badSet D g).Nonempty
    · have hne' : (badSet D.addLoop g).Nonempty := hne
      have hc : D.numCrossings - 1 + 1 = n := by
        have := ((badSet D g).min' hne).pos
        omega
      rw [descent_of_nonempty κ a z d Q D g hne, descent_of_nonempty κ a z d Q D.addLoop g hne']
      have e1 : descent κ a z d Q (switch D.addLoop ((badSet D.addLoop g).min' hne')) g =
          d * descent κ a z d Q (switch D ((badSet D g).min' hne)) g :=
        ih _ (hm ▸ card_badSet_switch (Finset.min'_mem _ hne)) (switch D _)
          (switch_isPlanar hD _) hn hpos g rfl
      have e2 : ∀ b, Q (D.addLoop.resolve ((badSet D.addLoop g).min' hne') b) =
          d * Q (D.resolve ((badSet D g).min' hne) b) := by
        intro b
        have e3 : D.addLoop.resolve ((badSet D.addLoop g).min' hne') b =
            (D.resolve ((badSet D g).min' hne) b).addLoop := PD.resolve_addLoop D _ b
        rw [e3]
        exact hQ _ (hD.resolve _ b) hc (PD.numComponents_resolve_pos D _ b)
      rw [e1, e2 false, e2 true]
      ring
    · have he : badSet D g = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have he' : badSet D.addLoop g = ∅ := he
      rw [descent_of_empty κ a z d Q D g he, descent_of_empty κ a z d Q D.addLoop g he',
        selfWrithe_addLoop]
      have e : D.addLoop.numComponentsB - 1 = D.numComponentsB - 1 + 1 := by
        have : D.addLoop.numComponentsB = D.numComponentsB + 1 := (Nat.add_assoc _ _ _).symm
        omega
      rw [e, pow_succ]
      ring

/-- The properties hold for the diagrams without crossings. -/
theorem good_zero (κ : R) (a : Rˣ) (z d : R) : Good κ a z d 0 := by
  refine ⟨fun D _ hn h _ => ?_, fun D D' _ hn hiso => ?_, fun ε D D' _ _ hn hc => ?_,
    fun D D' _ _ hn hb => ?_, fun D D' _ hn ht => ?_, fun D _ hn hpos => ?_⟩
  · have hE : IsEmpty D.Crossing := ⟨fun c => by have := c.pos; omega⟩
    rw [value_eq_descent, descent_of_empty κ a z d _ D _ (Finset.eq_empty_of_isEmpty _),
      descent_of_empty κ a z d _ D _ (Finset.eq_empty_of_isEmpty _)]
  · rw [value_of_numCrossings_eq_zero κ a z d (Nat.le_zero.mp hn),
      value_of_numCrossings_eq_zero κ a z d (hiso.numCrossings_eq ▸ Nat.le_zero.mp hn),
      hiso.numComponents_eq]
  · obtain ⟨x, -⟩ := hc
    have := x.1.pos
    omega
  · obtain ⟨x, -⟩ := hb
    have := x.1.pos
    omega
  · obtain ⟨x, -⟩ := ht
    have := x.1.pos
    omega
  · have h0 : D.numCrossings = 0 := Nat.le_zero.mp hn
    rw [value_of_numCrossings_eq_zero κ a z d h0,
      value_of_numCrossings_eq_zero κ a z d (D := D.addLoop) h0]
    have e : D.addLoop.numComponentsB - 1 = D.numComponentsB - 1 + 1 := by
      have : D.addLoop.numComponentsB = D.numComponentsB + 1 := (Nat.add_assoc _ _ _).symm
      omega
    rw [e, pow_succ, mul_comm]

/-- **Independence of the stacking**, one level up. -/
theorem descent_eq_of_isStacking {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {D : PD} (hD : D.IsPlanar) (hn : D.numCrossings = n + 1) {h h' : D.Dart → ℕ}
    (hh : IsStacking D h) (hh' : IsStacking D h') :
    descent κ a z d (value κ a z d) D (target D h) =
      descent κ a z d (value κ a z d) D (target D h') := by
  have key : ∀ D : PD, D.IsPlanar → D.numCrossings = n + 1 →
      ∀ h h' : D.Dart → ℕ, IsStacking D h → IsStacking D h' →
        descent κ a z d (value κ a z d) D (target D h) =
          descent κ a z d (value κ a z d) D (target D h') := by
    intro D hD hn
    refine PD.IsPlanar.shadow_induction (n := n + 1)
      (E := fun D : PD => ∀ h h' : D.Dart → ℕ, IsStacking D h → IsStacking D h' →
        descent κ a z d (value κ a z d) D (target D h) =
          descent κ a z d (value κ a z d) D (target D h')) ?_ ?_ ?_ ?_ D hD hn (Nat.succ_pos n)
    · intro D c hD hn hE h h' hh hh'
      have e := fun g => descent_skein κ hκ a z d (value κ a z d) (n + 1)
        (fun E hE hEn c' => hG.skein hκ exists_isStacking _ E hE rfl (by omega) c') D hD hn g c
      rw [e (target D h), e (target D h')]
      exact congrArg (fun x => κ * x + _) (hE h h' (hh.switch c) (hh'.switch c))
    · intro D x hD hn hx h h' hh hh'
      obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_curl hx
      have hc : PD.AddsCurl (!D.isOver x) D₀ D := ⟨x, hx, (Bool.not_not _).symm, he⟩
      rw [descent_of_addsCurl hκ hz hG hD₀ hD hn hc hh,
        descent_of_addsCurl hκ hz hG hD₀ hD hn hc hh']
    · intro D p q hD hn hpq h1 h2 ho h h' hh hh'
      obtain ⟨D₀, he, hD₀⟩ := hD.exists_erases_bigon hpq h1 h2
      have hb : PD.AddsBigon D₀ D := ⟨p, q, hpq, h1, h2, ho, he⟩
      rw [descent_of_addsBigon hκ hz hG hD₀ hD hn hb hh,
        descent_of_addsBigon hκ hz hG hD₀ hD hn hb hh']
    · intro D p q r hD hn hpq hqr hpr h1 h2 h3 ho hE h h' hh hh'
      obtain ⟨k, hk, e⟩ := descent_of_flipTriangle hκ hz hG hD hn hpq hqr hpr h1 h2 h3 ho hh
      obtain ⟨k', hk', e'⟩ := descent_of_flipTriangle hκ hz hG hD hn hpq hqr hpr h1 h2 h3 ho hh'
      rw [e, e']
      exact hE k k' hk hk'
  exact key D hD hn h h' hh hh'

/-- **The induction step.** -/
theorem good_succ {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n) :
    Good κ a z d (n + 1) := by
  have indep : ∀ D : PD, D.IsPlanar → D.numCrossings ≤ n + 1 → ∀ h, IsStacking D h →
      descent κ a z d (value κ a z d) D (target D h) = value κ a z d D := by
    intro D hD hn h hh
    rcases Nat.lt_or_ge D.numCrossings (n + 1) with hlt | hge
    · exact hG.indep D hD (by omega) h hh
    · rw [value_eq_descent]
      exact descent_eq_of_isStacking hκ hz hG hD (by omega) hh
        (isStacking_chosenStacking (exists_isStacking D))
  have iso : ∀ D D' : PD, D.IsPlanar → D.numCrossings ≤ n + 1 → D.Iso D' →
      value κ a z d D = value κ a z d D' := by
    intro D D' hD hn hiso
    rcases Nat.lt_or_ge D.numCrossings (n + 1) with hlt | hge
    · exact hG.iso D D' hD (by omega) hiso
    · obtain ⟨h, hh⟩ := exists_isStacking D
      obtain ⟨h', hh', e⟩ := descent_of_iso hκ hG hD (by omega) hiso hh
      rw [← indep D hD hn h hh, e,
        indep D' (hiso.isPlanar_iff.1 hD) (hiso.numCrossings_eq ▸ hn) h' hh']
  refine ⟨indep, iso, fun ε D D' hD hD' hn hc => ?_, fun D D' hD hD' hn hb => ?_,
    fun D D' hD hn ht => ?_, fun D hD hn hpos => ?_⟩
  · rcases Nat.lt_or_ge D'.numCrossings (n + 1) with hlt | hge
    · exact hG.curl ε D D' hD hD' (by omega) hc
    · obtain ⟨h, hh⟩ := exists_isStacking D'
      rw [← indep D' hD' hn h hh]
      exact descent_of_addsCurl hκ hz hG hD hD' (by omega) hc hh
  · rcases Nat.lt_or_ge D'.numCrossings (n + 1) with hlt | hge
    · exact hG.bigon D D' hD hD' (by omega) hb
    · obtain ⟨h, hh⟩ := exists_isStacking D'
      rw [← indep D' hD' hn h hh]
      exact descent_of_addsBigon hκ hz hG hD hD' (by omega) hb hh
  · rcases Nat.lt_or_ge D.numCrossings (n + 1) with hlt | hge
    · exact hG.triangle D D' hD (by omega) ht
    · obtain ⟨p, q, r, hpq, hqr, hpr, h1, h2, h3, ho, hiso⟩ := PD.flipsTriangle_iff.1 ht
      obtain ⟨h, hh⟩ := exists_isStacking D
      obtain ⟨k, hk, e⟩ := descent_of_flipTriangle hκ hz hG hD (by omega) hpq hqr hpr h1 h2 h3
        ho hh
      have hP : (D.flipTriangle p q r).IsPlanar :=
        (PD.isPlanar_flipTriangle_iff hpq hqr hpr h1 h2 h3).2 hD
      rw [← indep D hD hn h hh, e, indep _ hP hn k hk]
      exact iso _ D' hP hn hiso
  · rcases Nat.lt_or_ge D.numCrossings (n + 1) with hlt | hge
    · exact hG.loop D hD (by omega) hpos
    · have hs : IsStacking D.addLoop (chosenStacking D.addLoop) :=
        isStacking_chosenStacking (exists_isStacking D.addLoop)
      have hs' : IsStacking D (chosenStacking D.addLoop) := isStacking_addLoop_iff.1 hs
      rw [value_eq_descent, ← indep D hD hn _ hs']
      exact descent_addLoop κ a z d (value κ a z d) (n + 1)
        (fun E hE hEn hEpos => hG.loop E hE (by omega) hEpos) _ D hD (by omega) hpos _ rfl

/-- The properties hold for the planar diagrams with any number of crossings. -/
theorem good {κ : R} (hκ : κ * κ = 1) {a : Rˣ} {z d : R}
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) (n : ℕ) : Good κ a z d n := by
  induction n with
  | zero => exact good_zero κ a z d
  | succ n ih => exact good_succ hκ hz ih

end KauffmanDescent

open Diagram KauffmanDescent in
/-- The values computed by descent, with `κ = -1`, are Kauffman's invariant of regular isotopy, for
a unit `a` with `a + a⁻¹ = z (δ + 1)`, a circle counting `δ`. -/
theorem isKauffmanLambda_value {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)
    (h : z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R)) :
    IsKauffmanLambda a z (value (-1) a z δ) := by
  have hκ : (-1 : R) * (-1) = 1 := by ring
  have hz : z * (δ - (-1)) = (a : R) - (-1) * ((a⁻¹ : Rˣ) : R) := by
    linear_combination h
  have hG := fun n => good hκ hz (a := a) n
  refine IsKauffmanLambda.of_planarForm ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro D D' hD hD' (hiso | h2 | ht | ht)
    · exact (hG _).iso D D' hD le_rfl hiso
    · rcases h2.addsBigon with hb | hb
      · exact ((hG _).bigon D D' hD hD' le_rfl hb).symm
      · exact (hG _).bigon D' D hD' hD le_rfl hb
    · exact (hG _).triangle D D' hD le_rfl ht
    · exact ((hG _).triangle D' D hD' le_rfl ht).symm
  · intro D h0 h1
    rw [value_of_numCrossings_eq_zero _ a z δ h0,
      PD.numComponents_of_numCrossings_eq_zero D h0, h1, pow_zero]
  · intro D D' hD hD' hc
    exact (hG _).curl true D D' hD hD' le_rfl hc
  · intro D D' hD hD' hc
    exact (hG _).curl false D D' hD hD' le_rfl hc
  · rintro Dp Dm D0 Di hp - - - ⟨c, rfl, rfl, rfl⟩
    have e : value (-1) a z δ Dp = -1 * value (-1) a z δ (Dp.crossingChange c) +
        z * (value (-1) a z δ (Dp.resolve c false) - -1 * value (-1) a z δ (Dp.resolve c true)) :=
      (hG _).skein hκ exists_isStacking _ Dp hp rfl le_rfl c
    rw [e]
    ring

open Diagram in
/-- **Kauffman's invariant of regular isotopy exists** for every unit `a` and every `z` of a
commutative ring in which `a + a⁻¹` is a multiple `z (δ + 1)` of `z`. -/
theorem exists_isKauffmanLambda {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)
    (h : z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R)) :
    ∃ Λ : PD → R, IsKauffmanLambda a z Λ :=
  ⟨_, isKauffmanLambda_value a z δ h⟩

open Diagram KauffmanDescent in
/-- The values computed by descent are the Dubrovnik form of Kauffman's invariant of regular
isotopy, for a unit `a` with `a - a⁻¹ = z δ`, a circle counting `δ + 1`. -/
theorem isDubrovnik_value {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)
    (h : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R)) : IsDubrovnik a z (value 1 a z (δ + 1)) := by
  have hκ : (1 : R) * 1 = 1 := by ring
  have hz : z * (δ + 1 - 1) = (a : R) - 1 * ((a⁻¹ : Rˣ) : R) := by
    linear_combination h
  have hG := fun n => good hκ hz (a := a) n
  refine IsDubrovnik.of_planarForm ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro D D' hD hD' (hiso | h2 | ht | ht)
    · exact (hG _).iso D D' hD le_rfl hiso
    · rcases h2.addsBigon with hb | hb
      · exact ((hG _).bigon D D' hD hD' le_rfl hb).symm
      · exact (hG _).bigon D' D hD' hD le_rfl hb
    · exact (hG _).triangle D D' hD le_rfl ht
    · exact ((hG _).triangle D' D hD' le_rfl ht).symm
  · intro D h0 h1
    rw [value_of_numCrossings_eq_zero _ a z (δ + 1) h0,
      PD.numComponents_of_numCrossings_eq_zero D h0, h1, pow_zero]
  · intro D hD hne
    have hpos : 0 < D.numComponentsB := by
      rcases Nat.eq_zero_or_pos D.numComponentsB with h0 | h0
      · exact absurd ((PD.numComponents_eq_zero_iff D).1 h0) (fun hh => hne (by omega))
      · exact h0
    rw [(hG _).loop D hD le_rfl hpos]
    linear_combination (value 1 a z (δ + 1) D) * h
  · intro D D' hD hD' hc
    exact (hG _).curl true D D' hD hD' le_rfl hc
  · intro D D' hD hD' hc
    exact (hG _).curl false D D' hD hD' le_rfl hc
  · rintro Dp Dm D0 Di hp - - - ⟨c, rfl, rfl, rfl⟩
    have e : value 1 a z (δ + 1) Dp = 1 * value 1 a z (δ + 1) (Dp.crossingChange c) +
        z * (value 1 a z (δ + 1) (Dp.resolve c false) -
          1 * value 1 a z (δ + 1) (Dp.resolve c true)) :=
      (hG _).skein hκ exists_isStacking _ Dp hp rfl le_rfl c
    rw [e]
    ring

open Diagram KauffmanDescent in
/-- **The Dubrovnik form of Kauffman's invariant of regular isotopy exists** for every unit `a`
and every `z` of a commutative ring in which `a - a⁻¹` is a multiple `z δ` of `z`. -/
theorem exists_isDubrovnik {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)
    (h : z * δ = (a : R) - ((a⁻¹ : Rˣ) : R)) : ∃ Λ : PD → R, IsDubrovnik a z Λ :=
  ⟨value 1 a z (δ + 1), isDubrovnik_value a z δ h⟩

open Diagram in
/-- **The Kauffman polynomial exists** for every unit `a` and every `z` of a commutative ring in
which `a + a⁻¹` is a multiple `z (δ + 1)` of `z`. -/
theorem exists_isKauffmanF {R : Type*} [CommRing R] (a : Rˣ) (z δ : R)
    (h : z * (δ + 1) = (a : R) + ((a⁻¹ : Rˣ) : R)) :
    ∃ F : (Σ D : PD, D.Orientation) → R, IsKauffmanF a z F := by
  obtain ⟨Λ, hΛ⟩ := exists_isKauffmanLambda a z δ h
  exact ⟨fun X => ((a ^ (-X.1.writhe X.2) : Rˣ) : R) * Λ X.1, Λ, hΛ, fun D o _ => rfl⟩

end LinkPoly
