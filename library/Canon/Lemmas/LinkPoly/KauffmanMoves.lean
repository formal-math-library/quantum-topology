/-
The first and the second Reidemeister move in the construction of Kauffman's invariant of
regular isotopy.
-/
import Canon.Lemmas.LinkPoly.KauffmanBigon
import Canon.Lemmas.LinkPoly.KauffmanStacking
import Canon.Lemmas.LinkPoly.KauffmanLevels
import Canon.Lemmas.LinkPoly.KauffmanExchange
import Canon.Lemmas.LinkPoly.KauffmanCounts
import Canon.Lemmas.Diagram.MoveComponents
import Canon.Lemmas.Diagram.PlanarResolve
import Canon.Lemmas.Diagram.ResolveCurl
import Canon.Lemmas.Diagram.ResolveMoves
import Canon.Lemmas.Diagram.CircleCard

/-!
# Curls and faces with two sides in the construction of Kauffman's invariant

The construction of Kauffman's invariant of regular isotopy and of its Dubrovnik form in
`Canon.Lemmas.LinkPoly.KauffmanDescent` computes a diagram with `n + 1` crossings towards the
target of a stacking, the diagrams with fewer crossings being evaluated by the values already
constructed, which have the properties `LinkPoly.KauffmanDescent.Good` of the invariant.  This
file shows that the result behaves as the invariant should under the first and the second
Reidemeister move, for every stacking of the diagram.

* A diagram with a curl has `a` or `a⁻¹` times the value of the diagram without the curl.  The
  proof is an induction on the number of crossings at which the diagram differs from the target.
  A crossing away from the curl is changed, and the curl survives in the changed diagram and in
  the two smoothings.  When only the crossing of the curl is left it is changed as well; its
  two smoothings are the diagram without the curl, with and without one more circle.  A diagram
  that agrees with the target has the value `a ^ w * d ^ (c - 1)`, and so has the diagram without
  the curl, for the stacking it inherits.
* A diagram with a face with two sides, one strand lying over the other, has the value of the
  diagram with the two crossings of the face erased.  The stacking is first changed, by exchanges
  of passages of neighbouring heights, to one for which the two ends of each side of the face have
  neighbouring heights; then the two crossings of the face differ from the target together or
  not at all.  In the first case both are changed, and the four smoothings that appear cancel in
  pairs; the rest is as for the curl.

## Main statements

* `LinkPoly.KauffmanDescent.descent_of_addsCurl`: the first Reidemeister move.
* `LinkPoly.KauffmanDescent.Good.descent_bigon`: the second Reidemeister move, for a stacking for
  which the two crossings of the face differ from the target together or not at all.
* `LinkPoly.KauffmanDescent.exists_isStacking_bigon`: every stacking is joined to such a stacking
  by exchanges of passages of neighbouring heights.
* `LinkPoly.KauffmanDescent.descent_of_addsBigon`: the second Reidemeister move.
-/

namespace LinkPoly

namespace KauffmanDescent

open Diagram PD

variable {R : Type*} [CommRing R] {κ : R} {a : Rˣ} {z d : R}

/-! ### Bad crossings and heights -/

/-- A crossing is not bad for the target of a stacking exactly when, of the two strands through
it, the one on top has the smaller height; this is read off at any dart of the crossing. -/
theorem notMem_badSet_target_iff {D : PD} {h : D.Dart → ℕ} (hh : IsStacking D h) (x : D.Dart) :
    x.1 ∉ badSet D (target D h) ↔ (D.isOver x = true ↔ h x < h (D.rot x)) := by
  obtain ⟨c, i⟩ := x
  have hne : h (c, 0) ≠ h (c, 1) := hh.apply_ne_apply_rot (c, 0)
  have h02 : h (c, 2) = h (c, 0) := hh.opp (c, 0)
  have h13 : h (c, 3) = h (c, 1) := hh.opp (c, 1)
  rw [mem_badSet, not_not]
  show D.isOver (c, 1) = decide (h (c, 1) < h (c, 0)) ↔ _
  have hi : ∀ j : ZMod 4, j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by decide
  replace hi := hi i
  have e0 : D.isOver (c, 0) = !D.isOver (c, 1) := by
    have := D.isOver_rot c 0
    rw [show ((0 : ZMod 4) + 1) = 1 from rfl] at this
    rw [this, Bool.not_not]
  have e2 : D.isOver (c, 2) = !D.isOver (c, 1) := D.isOver_rot c 1
  have e3 : D.isOver (c, 3) = D.isOver (c, 1) := by
    have := D.isOver_rot c 2
    rw [show ((2 : ZMod 4) + 1) = 3 from rfl] at this
    rw [this, e2, Bool.not_not]
  rcases hi with rfl | rfl | rfl | rfl
  · show _ ↔ (D.isOver (c, 0) = true ↔ h (c, 0) < h (c, 1))
    rw [e0]
    cases D.isOver (c, 1) <;> simp <;> omega
  · show _ ↔ (D.isOver (c, 1) = true ↔ h (c, 1) < h (c, 2))
    rw [h02]
    cases D.isOver (c, 1) <;> simp
  · show _ ↔ (D.isOver (c, 2) = true ↔ h (c, 2) < h (c, 3))
    rw [e2, h02, h13]
    cases D.isOver (c, 1) <;> simp <;> omega
  · show _ ↔ (D.isOver (c, 3) = true ↔ h (c, 3) < h (c, 0))
    rw [e3, h13]
    cases D.isOver (c, 1) <;> simp

/-- A diagram with some crossings erased, with the heights taken from the diagram itself,
agrees with the target as soon as the diagram does. -/
theorem badSet_target_relabelDart_eq_empty {D₀ D : PD} {cs : List D.Crossing}
    {f : D₀.Crossing → D.Crossing} {r : D₀.Crossing → ZMod 4}
    (he : D.ErasesVia cs D₀ f r) {h : D.Dart → ℕ} (hh : IsStacking D h)
    (hb : badSet D (target D h) = ∅) : badSet D₀ (target D₀ (h ∘ relabelDart f r)) = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun c₀ hc₀ => ?_
  have h1 := (mem_badSet_of_erasesVia he hh c₀).1 hc₀
  rw [hb] at h1
  exact absurd h1 (Finset.notMem_empty _)

/-- Changing a crossing that is erased does not change what remains after the erasure. -/
theorem erasesVia_switch_of_mem {D₀ D : PD} {cs : List D.Crossing} {f : D₀.Crossing → D.Crossing}
    {r : D₀.Crossing → ZMod 4} (he : D.ErasesVia cs D₀ f r) {x : D.Crossing} (hx : x ∈ cs) :
    (switch D x).ErasesVia cs D₀ f r := by
  obtain ⟨hl, hf, hcs, hedge, hover⟩ := he
  refine ⟨?_, hf, hcs, fun y i => ?_, fun y i => ?_⟩
  · exact hl.trans (congrArg (D.loops + ·) (D.closedStrands_crossingChange x cs).symm)
  · exact (congrFun (D.straightened_crossingChange x cs) _).trans (hedge y i)
  · show (if f y = x then !D.isOver (f y, i + r y) else D.isOver (f y, i + r y)) = D₀.isOver (y, i)
    rw [if_neg ((hcs x).1 hx y), hover]

/-- The value of a planar diagram with at most `n` crossings that agrees with the target of a
stacking: `a ^ w * d ^ (c - 1)`, where `w` is the sum of the signs of the crossings of a
component with itself and `c` is the number of components. -/
theorem Good.value_of_badSet_eq_empty {n : ℕ} (hG : Good κ a z d n) {D : PD} (hD : D.IsPlanar)
    (hn : D.numCrossings ≤ n) {h : D.Dart → ℕ} (hh : IsStacking D h)
    (hb : badSet D (target D h) = ∅) :
    value κ a z d D = ((a ^ selfWrithe D : Rˣ) : R) * d ^ (D.numComponentsB - 1) := by
  rw [← hG.indep D hD hn h hh, descent_of_empty _ _ _ _ _ _ _ hb]

/-! ### The first Reidemeister move -/

/-- A diagram with `n + 1` crossings and a curl which agrees with the target of a stacking has
`a` or `a⁻¹` times the value of the diagram without the curl. -/
theorem Good.descent_curl_of_badSet_eq_empty {n : ℕ} (hG : Good κ a z d n) {D₀ D : PD}
    (hD₀ : D₀.IsPlanar) (hn : D.numCrossings = n + 1) {x : D.Dart} (hx : D.edge x = D.rot x)
    {f : D₀.Crossing → D.Crossing} {r : D₀.Crossing → ZMod 4} (he : D.ErasesVia [x.1] D₀ f r)
    {h : D.Dart → ℕ} (hh : IsStacking D h) (hb : badSet D (target D h) = ∅) :
    descent κ a z d (value κ a z d) D (target D h) =
      (if D.isOver x then ((a⁻¹ : Rˣ) : R) else (a : R)) * value κ a z d D₀ := by
  have hnd : [x.1].Nodup := List.nodup_singleton _
  have hn₀ : D₀.numCrossings ≤ n := by
    have := numCrossings_eq_add_length hnd he.2.1 he.2.2.1
    simp only [List.length_singleton] at this
    omega
  rw [descent_of_empty _ _ _ _ _ _ _ hb,
    hG.value_of_badSet_eq_empty hD₀ hn₀ (hh.of_erasesVia hnd he)
      (badSet_target_relabelDart_eq_empty he hh hb),
    selfWrithe_of_erases_curl hx ⟨f, r, he⟩, ← ErasesVia.numComponents_eq hnd he]
  cases D.isOver x
  · simp only [Bool.false_eq_true, if_false, zpow_add, zpow_one, Units.val_mul]
    ring
  · simp only [if_true, zpow_add, zpow_neg, zpow_one, Units.val_mul]
    ring

/-- The first Reidemeister move, by induction on the number of crossings away from the curl at
which the diagram differs from the target. -/
theorem Good.descent_curl (hκ : κ * κ = 1) (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R))
    {n : ℕ} (hG : Good κ a z d n) (m : ℕ) :
    ∀ (D₀ D : PD) (x : D.Dart) (f : D₀.Crossing → D.Crossing) (r : D₀.Crossing → ZMod 4)
      (h : D.Dart → ℕ), D₀.IsPlanar → D.IsPlanar → D.numCrossings = n + 1 →
      D.edge x = D.rot x → D.ErasesVia [x.1] D₀ f r → IsStacking D h →
      ((badSet D (target D h)).erase x.1).card = m →
      descent κ a z d (value κ a z d) D (target D h) =
        (if D.isOver x then ((a⁻¹ : Rˣ) : R) else (a : R)) * value κ a z d D₀ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D₀ D x f r h hD₀ hD hn hx he hh hm
    have hn₀ : D₀.numCrossings = n := by
      have := numCrossings_eq_add_length (List.nodup_singleton _) he.2.1 he.2.2.1
      simp only [List.length_singleton] at this
      omega
    have hskein := fun E hE (hEn : E.numCrossings + 1 = n + 1) c =>
      hG.skein hκ exists_isStacking E.numCrossings E hE rfl (by omega) c
    by_cases hne : ((badSet D (target D h)).erase x.1).Nonempty
    · -- a bad crossing away from the curl
      obtain ⟨y, hy⟩ := hne
      obtain ⟨hyx, hyb⟩ := Finset.mem_erase.mp hy
      obtain ⟨y₀, rfl⟩ := he.exists_eq_of_notMem (y := y) fun h' => hyx (List.mem_singleton.mp h')
      have e1 := descent_skein κ hκ a z d (value κ a z d) (n + 1) hskein D hD hn (target D h)
        (f y₀)
      have hcard : ((badSet (switch D (f y₀)) (target D h)).erase x.1).card < m := by
        rw [badSet_switch hyb, ← hm, Finset.erase_right_comm]
        exact Finset.card_erase_lt_of_mem hy
      have hov : (switch D (f y₀)).isOver x = D.isOver x := if_neg fun h' => hyx h'.symm
      have e2 : descent κ a z d (value κ a z d) (switch D (f y₀)) (target D h) =
          (if D.isOver x then ((a⁻¹ : Rˣ) : R) else (a : R)) * value κ a z d (switch D₀ y₀) := by
        rw [← hov]
        exact ih _ hcard (switch D₀ y₀) (switch D (f y₀)) x f r h (switch_isPlanar hD₀ y₀)
          (switch_isPlanar hD _) hn hx (he.crossingChange y₀) (hh.switch _) rfl
      have e3 := fun b => hG.curl (!D.isOver x) (D₀.resolve y₀ b) (D.resolve (f y₀) b)
        (hD₀.resolve y₀ b) (hD.resolve (f y₀) b)
        (by show D.numCrossings - 1 ≤ n; omega) (addsCurl_resolve_of_erasesVia hx he y₀ b)
      have e4 := hG.skein hκ exists_isStacking n D₀ hD₀ hn₀ le_rfl y₀
      rw [e1, e2, e3 false, e3 true, e4]
      cases D.isOver x <;> simp <;> ring
    · have hsub : badSet D (target D h) ⊆ {x.1} := by
        intro c hc
        by_contra hcx
        exact hne ⟨c, Finset.mem_erase.mpr ⟨fun h' => hcx (Finset.mem_singleton.mpr h'), hc⟩⟩
      by_cases hxb : x.1 ∈ badSet D (target D h)
      · -- the crossing of the curl is bad
        have e1 := descent_skein κ hκ a z d (value κ a z d) (n + 1) hskein D hD hn (target D h)
          x.1
        have hb' : badSet (switch D x.1) (target D h) = ∅ := by
          rw [badSet_switch hxb]
          refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
          obtain ⟨hc1, hc2⟩ := Finset.mem_erase.mp hc
          exact hc1 (Finset.mem_singleton.mp (hsub hc2))
        have hov : (switch D x.1).isOver x = !D.isOver x := if_pos rfl
        have e2 : descent κ a z d (value κ a z d) (switch D x.1) (target D h) =
            (if (!D.isOver x) then ((a⁻¹ : Rˣ) : R) else (a : R)) * value κ a z d D₀ := by
          rw [← hov]
          exact hG.descent_curl_of_badSet_eq_empty hD₀ (D := switch D x.1) hn (x := x) hx
            (erasesVia_switch_of_mem he (List.mem_singleton_self _)) (hh.switch _) hb'
        have hle : D.numCrossings - 1 ≤ n := by omega
        have e3 := hG.iso _ _ (hD.resolve x.1 (!D.isOver x)) hle
          (D.iso_resolve_of_curl hx ⟨f, r, he⟩)
        have e4 := hG.iso _ _ (hD.resolve x.1 (D.isOver x)) hle
          (D.iso_resolve_addLoop_of_curl hx ⟨f, r, he⟩)
        have hpos : 0 < D₀.numComponentsB := by
          rw [ErasesVia.numComponents_eq (List.nodup_singleton _) he]
          refine Nat.pos_of_ne_zero fun h0 => ?_
          have := ((numComponents_eq_zero_iff D).1 h0).1
          omega
        rw [hG.loop D₀ hD₀ hn₀.le hpos] at e4
        rw [e1, e2]
        cases hov' : D.isOver x
        · rw [hov'] at e3 e4
          simp only [Bool.not_false] at e3
          rw [e3, e4]
          simp only [Bool.not_false, if_true, Bool.false_eq_true, if_false]
          linear_combination (value κ a z d D₀) * hz
        · rw [hov'] at e3 e4
          simp only [Bool.not_true] at e3
          rw [e3, e4]
          simp only [Bool.not_true, if_true, Bool.false_eq_true, if_false]
          linear_combination (-κ * value κ a z d D₀) * hz +
            (value κ a z d D₀ * (((a⁻¹ : Rˣ) : R) - z)) * hκ
      · -- the diagram agrees with the target
        have hb : badSet D (target D h) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
          exact hxb (Finset.mem_singleton.mp (hsub hc) ▸ hc)
        exact hG.descent_curl_of_badSet_eq_empty hD₀ hn hx he hh hb

/-- **The first Reidemeister move.**  A planar diagram with `n + 1` crossings and a curl,
computed towards the target of any stacking, has `a` or `a⁻¹` times the value of the diagram
without the curl. -/
theorem descent_of_addsCurl (hκ : κ * κ = 1)
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {ε : Bool} {D₀ D : PD} (hD₀ : D₀.IsPlanar) (hD : D.IsPlanar) (hn : D.numCrossings = n + 1)
    (hc : PD.AddsCurl ε D₀ D) {h : D.Dart → ℕ} (hh : IsStacking D h) :
    descent κ a z d (value κ a z d) D (target D h) =
      (if ε then (a : R) else ((a⁻¹ : Rˣ) : R)) * value κ a z d D₀ := by
  obtain ⟨x, hx, hov, f, r, he⟩ := hc
  rw [hG.descent_curl hκ hz _ D₀ D x f r h hD₀ hD hn hx he hh rfl, hov]
  cases ε <;> rfl

/-! ### The second Reidemeister move -/

/-- A diagram with `n + 1` crossings and a face with two sides which agrees with the target of a
stacking has the value of the diagram with the two crossings of the face erased. -/
theorem Good.descent_bigon_of_badSet_eq_empty {n : ℕ} (hG : Good κ a z d n) {D₀ D : PD}
    (hD₀ : D₀.IsPlanar) (hn : D.numCrossings = n + 1) {p q : D.Dart} (hpq : p.1 ≠ q.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = p) (hov : D.isOver p ≠ D.isOver q)
    {f : D₀.Crossing → D.Crossing} {r : D₀.Crossing → ZMod 4}
    (he : D.ErasesVia [p.1, q.1] D₀ f r) {h : D.Dart → ℕ} (hh : IsStacking D h)
    (hb : badSet D (target D h) = ∅) :
    descent κ a z d (value κ a z d) D (target D h) = value κ a z d D₀ := by
  have hnd : [p.1, q.1].Nodup := List.nodup_cons.mpr ⟨by simpa using hpq, List.nodup_singleton _⟩
  have hn₀ : D₀.numCrossings ≤ n := by
    have := numCrossings_eq_add_length hnd he.2.1 he.2.2.1
    simp only [List.length_cons, List.length_nil] at this
    omega
  rw [descent_of_empty _ _ _ _ _ _ _ hb,
    hG.value_of_badSet_eq_empty hD₀ hn₀ (hh.of_erasesVia hnd he)
      (badSet_target_relabelDart_eq_empty he hh hb),
    selfWrithe_of_erases_bigon hpq h₁ h₂ hov ⟨f, r, he⟩, ← ErasesVia.numComponents_eq hnd he]

/-- The second Reidemeister move, for a stacking for which the two crossings of the face are both
bad or both not bad, by induction on the number of crossings away from the face at which the
diagram differs from the target. -/
theorem Good.descent_bigon (hκ : κ * κ = 1) {n : ℕ} (hG : Good κ a z d n) (m : ℕ) :
    ∀ (D₀ D : PD) (p q : D.Dart) (f : D₀.Crossing → D.Crossing) (r : D₀.Crossing → ZMod 4)
      (h : D.Dart → ℕ), D₀.IsPlanar → D.IsPlanar → D.numCrossings = n + 1 → p.1 ≠ q.1 →
      D.edge (D.rot p) = q → D.edge (D.rot q) = p → D.isOver p ≠ D.isOver q →
      D.ErasesVia [p.1, q.1] D₀ f r → IsStacking D h →
      (p.1 ∈ badSet D (target D h) ↔ q.1 ∈ badSet D (target D h)) →
      (((badSet D (target D h)).erase p.1).erase q.1).card = m →
      descent κ a z d (value κ a z d) D (target D h) = value κ a z d D₀ := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro D₀ D p q f r h hD₀ hD hn hpq h₁ h₂ hov he hh had hm
    have hn₀ : D₀.numCrossings + 1 = n := by
      have := numCrossings_eq_add_length
        (List.nodup_cons.mpr ⟨by simpa using hpq, List.nodup_singleton _⟩) he.2.1 he.2.2.1
      simp only [List.length_cons, List.length_nil] at this
      omega
    have hskein := fun E hE (hEn : E.numCrossings + 1 = n + 1) c =>
      hG.skein hκ exists_isStacking E.numCrossings E hE rfl (by omega) c
    by_cases hne : (((badSet D (target D h)).erase p.1).erase q.1).Nonempty
    · -- a bad crossing away from the face
      obtain ⟨y, hy⟩ := hne
      obtain ⟨hyq, hy'⟩ := Finset.mem_erase.mp hy
      obtain ⟨hyp, hyb⟩ := Finset.mem_erase.mp hy'
      obtain ⟨y₀, rfl⟩ := he.exists_eq_of_notMem (y := y) fun h' => by
        rcases List.mem_cons.mp h' with h'' | h''
        · exact hyp h''
        · exact hyq (List.mem_singleton.mp h'')
      have e1 := descent_skein κ hκ a z d (value κ a z d) (n + 1) hskein D hD hn (target D h)
        (f y₀)
      have hbs := badSet_switch hyb
      have hcard : (((badSet (switch D (f y₀)) (target D h)).erase p.1).erase q.1).card < m := by
        rw [hbs, ← hm, Finset.erase_right_comm (a := f y₀), Finset.erase_right_comm (a := f y₀)]
        exact Finset.card_erase_lt_of_mem hy
      have hovp : (switch D (f y₀)).isOver p = D.isOver p := if_neg fun h' => hyp h'.symm
      have hovq : (switch D (f y₀)).isOver q = D.isOver q := if_neg fun h' => hyq h'.symm
      have had' : p.1 ∈ badSet (switch D (f y₀)) (target D h) ↔
          q.1 ∈ badSet (switch D (f y₀)) (target D h) := by
        rw [hbs, Finset.mem_erase, Finset.mem_erase, had]
        exact ⟨fun h' => ⟨fun h'' => hyq h''.symm, h'.2⟩, fun h' => ⟨fun h'' => hyp h''.symm, h'.2⟩⟩
      have e2 : descent κ a z d (value κ a z d) (switch D (f y₀)) (target D h) =
          value κ a z d (switch D₀ y₀) :=
        ih _ hcard (switch D₀ y₀) (switch D (f y₀)) p q f r h (switch_isPlanar hD₀ y₀)
          (switch_isPlanar hD _) hn hpq h₁ h₂ (by rw [hovp, hovq]; exact hov)
          (he.crossingChange y₀) (hh.switch _) had' rfl
      have e3 := fun b => hG.bigon (D₀.resolve y₀ b) (D.resolve (f y₀) b)
        (hD₀.resolve y₀ b) (hD.resolve (f y₀) b) (by show D.numCrossings - 1 ≤ n; omega)
        (addsBigon_resolve_of_erasesVia hpq h₁ h₂ hov he y₀ b)
      have e4 := hG.skein hκ exists_isStacking D₀.numCrossings D₀ hD₀ rfl (by omega) y₀
      rw [e1, e2, e3 false, e3 true, e4]
    · have hsub : ∀ c ∈ badSet D (target D h), c = p.1 ∨ c = q.1 := by
        intro c hc
        by_contra hcx
        rw [not_or] at hcx
        exact hne ⟨c, Finset.mem_erase.mpr ⟨hcx.2, Finset.mem_erase.mpr ⟨hcx.1, hc⟩⟩⟩
      by_cases hxb : p.1 ∈ badSet D (target D h)
      · -- both crossings of the face are bad
        have hq := had.1 hxb
        have e1 := descent_skein κ hκ a z d (value κ a z d) (n + 1) hskein D hD hn (target D h)
          p.1
        have e2 := descent_skein κ hκ a z d (value κ a z d) (n + 1) hskein (switch D p.1)
          (switch_isPlanar hD _) hn (target D h) q.1
        have hbs := badSet_switch hxb
        have hq' : q.1 ∈ badSet (switch D p.1) (target D h) := by
          rw [hbs]
          exact Finset.mem_erase.mpr ⟨fun h' => hpq h'.symm, hq⟩
        have hb'' : badSet (switch (switch D p.1) q.1) (target D h) = ∅ := by
          rw [badSet_switch hq', hbs]
          refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
          obtain ⟨hc1, hc'⟩ := Finset.mem_erase.mp hc
          obtain ⟨hc2, hc3⟩ := Finset.mem_erase.mp hc'
          rcases hsub c hc3 with h' | h'
          · exact hc2 h'
          · exact hc1 h'
        have hovp : (switch (switch D p.1) q.1).isOver p = !D.isOver p := by
          show (if p.1 = q.1 then _ else if p.1 = p.1 then !D.isOver p else D.isOver p) = _
          rw [if_neg hpq, if_pos rfl]
        have hovq : (switch (switch D p.1) q.1).isOver q = !D.isOver q := by
          show (if q.1 = q.1 then !(if q.1 = p.1 then !D.isOver q else D.isOver q) else _) = _
          rw [if_pos rfl, if_neg fun h' => hpq h'.symm]
        have e3 : descent κ a z d (value κ a z d) (switch (switch D p.1) q.1) (target D h) =
            value κ a z d D₀ :=
          hG.descent_bigon_of_badSet_eq_empty hD₀ (D := switch (switch D p.1) q.1) hn hpq h₁ h₂
            (by rw [hovp, hovq]; exact fun h' => hov (Bool.not_inj h'))
            (erasesVia_switch_of_mem (D := switch D p.1)
              (erasesVia_switch_of_mem he (List.mem_cons_self ..))
              (List.mem_cons_of_mem _ (List.mem_singleton_self _)))
            ((hh.switch _).switch _) hb''
        obtain ⟨β, hiso, Z, ε, hZ, hc1, hc2⟩ :=
          D.exists_iso_resolve_and_addsCurl_of_bigon hD hpq h₁ h₂ hov
        have hle : D.numCrossings - 1 ≤ n := by omega
        have e4 : value κ a z d (D.resolve p.1 β) =
            value κ a z d ((switch D p.1).resolve q.1 (!β)) :=
          hG.iso _ _ (hD.resolve p.1 β) hle hiso
        have e5 := hG.curl ε Z _ hZ (hD.resolve p.1 (!β)) hle hc1
        have e6 : value κ a z d ((switch D p.1).resolve q.1 β) =
            (if ε = true then (a : R) else ((a⁻¹ : Rˣ) : R)) * value κ a z d Z :=
          hG.curl ε Z _ hZ ((switch_isPlanar hD p.1).resolve q.1 β) hle hc2
        rw [e1, e2, e3]
        cases β
        · simp only [Bool.not_false] at e4 e5
          rw [e4, e5, e6]
          linear_combination (value κ a z d D₀ - z * value κ a z d
            ((switch D p.1).resolve q.1 true)) * hκ
        · simp only [Bool.not_true] at e4 e5
          rw [e4, e5, e6]
          linear_combination (value κ a z d D₀ - z * (if ε = true then (a : R) else
            ((a⁻¹ : Rˣ) : R)) * value κ a z d Z) * hκ
      · -- the diagram agrees with the target
        have hb : badSet D (target D h) = ∅ := by
          refine Finset.eq_empty_of_forall_notMem fun c hc => ?_
          rcases hsub c hc with h' | h'
          · exact hxb (h' ▸ hc)
          · exact hxb (had.2 (h' ▸ hc))
        exact hG.descent_bigon_of_badSet_eq_empty hD₀ hn hpq h₁ h₂ hov he hh hb

/-- A stacking can be changed, by exchanges of passages of neighbouring heights, to one for which
the two ends of each side of a face with two sides have neighbouring heights; for it the strand
through the first corner is the lower one at both crossings of the face or at neither. -/
theorem exists_isStacking_bigon {D : PD} (hD : D.IsPlanar) {p q : D.Dart} (hpq : p.1 ≠ q.1)
    (h₁ : D.edge (D.rot p) = q) (h₂ : D.edge (D.rot q) = p) {h : D.Dart → ℕ}
    (hh : IsStacking D h) :
    ∃ h' : D.Dart → ℕ, Relation.ReflTransGen (Exchange D) h h' ∧
      (h' p < h' (D.rot p) ↔ h' (D.rot q) < h' q) := by
  obtain ⟨k, hch₁, hflat₁, -⟩ := hh.exists_flat hD (D.rot p)
  have hk := isStacking_of_reflTransGen_exchange hh hch₁
  obtain ⟨h', hch₂, hflat₂, hord⟩ := hk.exists_flat hD (D.rot q)
  have hh' := isStacking_of_reflTransGen_exchange hk hch₂
  refine ⟨h', hch₁.trans hch₂, ?_⟩
  rw [h₁] at hflat₁
  rw [h₂] at hflat₂ hord
  -- the heights of the three passages that are not moved keep their order
  have n1 : k (D.rot p) ≠ k p := (hk.apply_ne_apply_rot p).symm
  have n2 : k q ≠ k p := hk.apply_ne_of_fst_ne fun h'' => hpq h''.symm
  have n3 : k (D.rot q) ≠ k p := hk.apply_ne_of_fst_ne (x := D.rot q) fun h'' => hpq h''.symm
  have o1 := hord (D.rot p) (D.rot q) n1 n3
  have o2 := hord (D.rot q) q n3 n2
  have o3 := hord q (D.rot q) n2 n3
  have o4 := hord (D.rot q) (D.rot p) n3 n1
  have f1 := hflat₁ (D.rot q)
  have f2 := hflat₂ (D.rot p)
  have f3 := hflat₂ q
  have d1 := hh'.apply_ne_apply_rot p
  have d2 := hh'.apply_ne_apply_rot q
  have d3 : h' (D.rot p) ≠ h' (D.rot q) := hh'.apply_ne_of_fst_ne (x := D.rot p) (y := D.rot q) hpq
  have d4 : h' p ≠ h' q := hh'.apply_ne_of_fst_ne hpq
  constructor <;> intro hlt <;> by_contra hcon <;> omega

/-- **The second Reidemeister move.**  A planar diagram with `n + 1` crossings and a face with
two sides, one strand lying over the other, computed towards the target of any stacking, has the
value of the diagram with the two crossings of the face erased. -/
theorem descent_of_addsBigon (hκ : κ * κ = 1)
    (hz : z * (d - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {n : ℕ} (hG : Good κ a z d n)
    {D₀ D : PD} (hD₀ : D₀.IsPlanar) (hD : D.IsPlanar) (hn : D.numCrossings = n + 1)
    (hb : PD.AddsBigon D₀ D) {h : D.Dart → ℕ} (hh : IsStacking D h) :
    descent κ a z d (value κ a z d) D (target D h) = value κ a z d D₀ := by
  obtain ⟨p, q, hpq, h₁, h₂, hov, f, r, he⟩ := hb
  obtain ⟨h', hch, had⟩ := exists_isStacking_bigon hD hpq h₁ h₂ hh
  have hh' := isStacking_of_reflTransGen_exchange hh hch
  rw [descent_eq_of_exchange_chain hκ hz hG hD hn hch]
  refine hG.descent_bigon hκ _ D₀ D p q f r h' hD₀ hD hn hpq h₁ h₂ hov he hh' ?_ rfl
  rw [← not_iff_not, notMem_badSet_target_iff hh' p, notMem_badSet_target_iff hh' q]
  have hq := hh'.apply_ne_apply_rot q
  have hpq' : D.isOver q = !D.isOver p := by
    cases hp : D.isOver p <;> cases hq' : D.isOver q <;> simp_all
  rw [hpq']
  cases D.isOver p <;> simp <;> omega

end KauffmanDescent

end LinkPoly
