/-
Exchanging two neighbouring numbers of normal forms in which the lower arc falls.
-/
import Canon.Lemmas.LinkPoly.Mutation.Parallel.NormalAgreement
import Canon.Lemmas.LinkPoly.Mutation.Parallel.Lift

/-!
# Exchanges of neighbours

When the lower of two neighbouring arcs falls, it can be lifted over the upper one by switches
whose smoothings are shaped with one pairing and one order, so their values agree.  Hence the
values of the normal forms with the two orders determine each other in the same way for all
insides with one pairing, and are equal if the chords of the two arcs are not interlaced.

## Main statements

* `LinkPoly.Mutation.MarkedCode.NormalAgree.agreeAt_falling_swap`: agreement passes the exchange.
* `LinkPoly.Mutation.MarkedCode.value_falling_swap`: the exchange of arcs with meeting number zero.
-/

namespace LinkPoly

namespace Mutation

open Diagram Descent
open KauffmanDescent (IsStacking)

namespace MarkedCode

variable {R : Type*} [CommRing R] [IsDomain R] {a : Rˣ} {z δ : R} {N : ℕ} [NeZero N]
  {T T' U : MarkedCode N} {n : ℕ} {dir : ZMod N → Bool} {σ : ZMod N → ZMod N} {κ : ZMod N → ℕ}

/-- Shaped insides with fewer crossings and one pairing agree. -/
theorem IsShaped.agreeAt_of_smallAgree (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hn : SmallAgree N a z δ n) {X Y : MarkedCode N} {s s' : ZMod N → ZMod 4}
    {g f : X.code.Dart → ℕ} {g' f' : Y.code.Dart → ℕ} (hX : X.IsShaped κ s g f)
    (hY : Y.IsShaped κ s' g' f') (hXp : X.HasPairing dir σ) (hYp : Y.HasPairing dir σ)
    (hXn : X.code.numCrossings < n) (hYn : Y.code.numCrossings < n) (U : MarkedCode N) :
    AgreeAt a z δ U X Y := by
  have hκ : ∀ q q', dir q = false → dir q' = false → κ q = κ q' → q = q' := fun q q' hq hq' =>
    hX.injOn_rank q q' ((hXp.dir_eq q).trans hq) ((hXp.dir_eq q').trans hq')
  have key : ∀ (Z : MarkedCode N) (s : ZMod N → ZMod 4) (g f : Z.code.Dart → ℕ),
      Z.IsShaped κ s g f → Z.HasPairing dir σ → Z.code.numCrossings < n →
      AgreeAt a z δ U Z (Z.normalCode κ (fun _ => false) f) := by
    intro Z s g f S hp hlt
    have e : Z.setOver true Z.code.oddOver = Z := Z.setOver_self fun _ _ => rfl
    have S' : (Z.setOver true Z.code.oddOver).IsShaped κ s g f :=
      ⟨S.injOn_rank, ⟨S.stacking.opp, S.stacking.injective, S.stacking.unimodal,
        S.stacking.separated⟩, S.place_opp, S.place_inj, S.ne_three, S.nonempty,
        fun d hd ha => by
          rw [innerKey_setOver, innerKey_setOver, innerKey_setOver, exitPoint_setOver]
          exact S.shape d hd ha,
        fun c hc => by
          rw [oddOver_setOver Z hc, S.over c hc]
          unfold keyOver
          rw [innerKey_setOver, innerKey_setOver]⟩
    refine (congrArg (fun W => AgreeAt a z δ U W _) e).mp
      (IsShaped.agreeAt_normalCode hδ hδ0 S' hn hlt.le fun V hV hVp fV hfV => ?_)
    exact hn dir σ κ V Z fV f (by omega) hlt
      ⟨fun p => (hVp.dir_eq p).trans (hp.dir_eq p), fun p => (hVp.exit_eq p).trans (hp.exit_eq p)⟩
      hp hκ hfV S.stacking U
  exact ((key X s g f hX hXp hXn).trans hδ0
    (hn dir σ κ X Y f f' hXn hYn hXp hYp hκ hX.stacking hY.stacking U)).trans hδ0
      (key Y s' g' f' hY hYp hYn).symm

/-- The smoothings met while the arc to `w` is lifted over the arc to `u` keep the closed strands,
exchange the two exits and are shaped. -/
theorem Meets.exists_isShaped_smoothAt
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q') {u w : ZMod N}
    (hu : T.dir u = false) (hw : T.dir w = false) (huw : κ u < κ w)
    (hnb : ∀ x, T.dir x = false → ¬ (κ u < κ x ∧ κ x < κ w)) {f : T.code.Dart → ℕ}
    (hf : IsStacking T.code f) {c : T.code.Crossing} (hc : T.Meets u w c) :
    let S := (T.setOver true (T.liftOver κ (fun x => decide (x = w)) f u w
      (T.passageTo w c))).smoothAt c hc.1.1
    S.freeCount = T.freeCount ∧
      S.HasPairing T.dir (fun p => if T.dir p = true then
        Equiv.swap u w (T.exitPoint (T.mark p, 0)) else p) ∧
      ∃ s g fS, S.IsShaped (κ ∘ Equiv.swap u w) s g fS := by
  intro S
  have hne : u ≠ w := fun e => by rw [e] at huw; exact lt_irrefl _ huw
  have hnb' : ∀ Q, T.dir Q = false → Q ≠ u → Q ≠ w → κ Q < κ u ∨ κ w < κ Q :=
    fun Q hQ h1 h2 => by
      have := hnb Q hQ
      have : κ Q ≠ κ u := fun e => h1 (hκ Q u hQ hu e)
      have : κ Q ≠ κ w := fun e => h2 (hκ Q w hQ hw e)
      omega
  obtain ⟨s, g, fS, hS, -⟩ := isShaped_smoothAt_liftOver (φ := fun x => decide (x = w)) hκ hf hu
    hw huw hnb' (by simp [hne]) (by simp) hc
  let o := T.liftOver κ (fun x => decide (x = w)) f u w (T.passageTo w c)
  have hW : (T.setOver true o).Meets u w c := hc
  refine ⟨(hW.freeCount_smoothAt hne).trans (T.freeCount_setOver true o),
    ⟨fun p => (T.setOver true o).dir_smoothAt c hc.1.1 p, fun p => ?_⟩, s, g, fS, hS⟩
  cases hp : T.dir p
  · rw [if_neg (by simp)]
    exact (toExit_mark (((T.setOver true o).dir_smoothAt c hc.1.1 p).trans hp)).2
  · rw [if_pos rfl]
    refine (hW.exitPoint_smoothAt_mark hne (show (T.setOver true o).dir p = true from hp)).trans ?_
    rw [exitPoint_setOver]

/-- Two smoothings met while lifting in insides with one pairing agree. -/
theorem agreeAt_smoothAt_lift (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hn : SmallAgree N a z δ n) {X : MarkedCode N}
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q') {u w : ZMod N}
    (hu : T.dir u = false) (hw : T.dir w = false) (huw : κ u < κ w)
    (hnb : ∀ x, T.dir x = false → ¬ (κ u < κ x ∧ κ x < κ w))
    (hX : X.HasPairing T.dir fun p => T.exitPoint (T.mark p, 0))
    (hTn : T.code.numCrossings ≤ n) (hXn : X.code.numCrossings ≤ n)
    {f : T.code.Dart → ℕ} (hf : IsStacking T.code f) {c : T.code.Crossing} (hc : T.Meets u w c)
    {fX : X.code.Dart → ℕ} (hfX : IsStacking X.code fX) {d : X.code.Crossing}
    (hd : X.Meets u w d) (U : MarkedCode N) :
    δ ^ X.freeCount * value a z δ ((T.setOver true (T.liftOver κ (fun x => decide (x = w)) f u w
        (T.passageTo w c))).smoothAt c hc.1.1) U =
      δ ^ T.freeCount * value a z δ ((X.setOver true (X.liftOver κ (fun x => decide (x = w)) fX u w
        (X.passageTo w d))).smoothAt d hd.1.1) U := by
  have hdir := hX.dir_eq
  obtain ⟨hfree, hpair, s, g, fS, S⟩ := hc.exists_isShaped_smoothAt hκ hu hw huw hnb hf
  obtain ⟨hfree', hpair', s', g', fS', S'⟩ := hd.exists_isShaped_smoothAt
    (fun q q' hq hq' => hκ q q' ((hdir q).symm.trans hq) ((hdir q').symm.trans hq'))
    ((hdir u).trans hu) ((hdir w).trans hw) huw
    (fun x hx => hnb x ((hdir x).symm.trans hx)) hfX
  have hp' : ((X.setOver true (X.liftOver κ (fun x => decide (x = w)) fX u w
      (X.passageTo w d))).smoothAt d hd.1.1).HasPairing T.dir fun p => if T.dir p = true then
        Equiv.swap u w (T.exitPoint (T.mark p, 0)) else p :=
    ⟨fun p => (hpair'.dir_eq p).trans (hdir p), fun p => by
      rw [hpair'.exit_eq p, hdir p, hX.exit_eq p]⟩
  have h1 := numCrossings_smoothed_add_one
    (T.setOver true (T.liftOver κ (fun x => decide (x = w)) f u w (T.passageTo w c))).diagram c
  change ((T.setOver true (T.liftOver κ (fun x => decide (x = w)) f u w
    (T.passageTo w c))).smoothAt c hc.1.1).code.numCrossings + 1 = T.code.numCrossings at h1
  have h2 := numCrossings_smoothed_add_one
    (X.setOver true (X.liftOver κ (fun x => decide (x = w)) fX u w (X.passageTo w d))).diagram d
  change ((X.setOver true (X.liftOver κ (fun x => decide (x = w)) fX u w
    (X.passageTo w d))).smoothAt d hd.1.1).code.numCrossings + 1 = X.code.numCrossings at h2
  have e := S.agreeAt_of_smallAgree hδ hδ0 hn S' hpair hp' (by omega) (by omega) U
  unfold AgreeAt at e
  rwa [hfree, hfree'] at e

open Classical in
/-- **The values of the two orders.**  There is a number `y`, the value of a lifting smoothing if
there is one, along whose steps the values of the two orders differ. -/
theorem exists_value_lift (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) (hδ0 : δ ≠ 0)
    (hn : SmallAgree N a z δ n) (hTn : T.code.numCrossings ≤ n)
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q') {p p' u w : ZMod N}
    (hp : T.dir p = true) (hp' : T.dir p' = true) (hpu : T.exitPoint (T.mark p, 0) = u)
    (hpw : T.exitPoint (T.mark p', 0) = w) (huw : κ u < κ w)
    (hnb : ∀ x, T.dir x = false → ¬ (κ u < κ x ∧ κ x < κ w))
    {f : T.code.Dart → ℕ} (hf : IsStacking T.code f) (U : MarkedCode N) :
    ∃ y : R,
      value a z δ (T.normalCode κ (fun x => decide (x = w)) f) U =
        (liftStep a z y ^ chordSign p u p' w) (value a z δ
          (T.normalCode (κ ∘ Equiv.swap u w) (fun x => decide (x = w)) f) U) ∧
      (chordSign p u p' w ≠ 0 → ∃ c, ∃ hc : T.Meets u w c,
        y = value a z δ ((T.setOver true (T.liftOver κ (fun x => decide (x = w)) f u w
          (T.passageTo w c))).smoothAt c hc.1.1) U) := by
  have hu : T.dir u = false := hpu ▸ (exitPoint_spec (region_mark_zero p) (onArc_mark p)).1
  have hw : T.dir w = false := hpw ▸ (exitPoint_spec (region_mark_zero p') (onArc_mark p')).1
  have hne : u ≠ w := fun e => by rw [e] at huw; exact lt_irrefl _ huw
  have hpp : p ≠ p' := fun e => hne (hpu.symm.trans (e ▸ hpw))
  have hnb' : ∀ Q, T.dir Q = false → Q ≠ u → Q ≠ w → κ Q < κ u ∨ κ w < κ Q :=
    fun Q hQ h1 h2 => by
      have := hnb Q hQ
      have : κ Q ≠ κ u := fun e => h1 (hκ Q u hQ hu e)
      have : κ Q ≠ κ w := fun e => h2 (hκ Q w hQ hw e)
      omega
  have hmeet : T.meetNumber u w = chordSign p u p' w :=
    meetNumber_eq_chordSign hp hp' hpp hpu hpw
  let y : R := if h : ∃ c, T.Meets u w c then
    value a z δ ((T.setOver true (T.liftOver κ (fun x => decide (x = w)) f u w
      (T.passageTo w h.choose))).smoothAt h.choose h.choose_spec.1.1) U else 0
  refine ⟨y, ?_, fun hs => ?_⟩
  · rw [← hmeet]
    refine value_normalCode_lift hκ hu hw huw hnb' hδ U y fun c hc => ?_
    have hex : ∃ c, T.Meets u w c := ⟨c, hc⟩
    simp only [y, dif_pos hex]
    refine mul_left_cancel₀ (pow_ne_zero T.freeCount hδ0) ?_
    exact agreeAt_smoothAt_lift hδ hδ0 hn hκ hu hw huw hnb ⟨fun _ => rfl, fun _ => rfl⟩ hTn hTn
      hf hc hf hex.choose_spec U
  · have hex : ∃ c, T.Meets u w c := exists_meets_of_meetNumber_ne_zero (by rwa [hmeet])
    exact ⟨hex.choose, hex.choose_spec, dif_pos hex⟩

/-- **Agreement passes the exchange of neighbours.**  If rising normal forms agree for the
exchanged numbers, the forms with the lower arc falling agree for the given ones. -/
theorem NormalAgree.agreeAt_falling_swap (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hδ0 : δ ≠ 0) (hn : SmallAgree N a z δ n)
    (hκ : ∀ q q', dir q = false → dir q' = false → κ q = κ q' → q = q') {u w : ZMod N}
    (hu : dir u = false) (hw : dir w = false) (huw : κ u < κ w)
    (hnb : ∀ x, dir x = false → ¬ (κ u < κ x ∧ κ x < κ w))
    (h : NormalAgree a z δ n dir σ (κ ∘ Equiv.swap u w) U)
    {f : T.code.Dart → ℕ} {f' : T'.code.Dart → ℕ}
    (hT : T.code.numCrossings ≤ n) (hT' : T'.code.numCrossings ≤ n) (hp : T.HasPairing dir σ)
    (hp' : T'.HasPairing dir σ) (hf : IsStacking T.code f) (hf' : IsStacking T'.code f') :
    AgreeAt a z δ U (T.normalCode κ (fun x => decide (x = w)) f)
      (T'.normalCode κ (fun x => decide (x = w)) f') := by
  have hd := hp.dir_eq
  have hd' : ∀ q, T'.dir q = T.dir q := fun q => (hp'.dir_eq q).trans (hd q).symm
  have hexit : ∀ q, T'.exitPoint (T'.mark q, 0) = T.exitPoint (T.mark q, 0) := fun q =>
    (hp'.exit_eq q).trans (hp.exit_eq q).symm
  have hκT : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q' :=
    fun q q' hq hq' => hκ q q' ((hd q).symm.trans hq) ((hd q').symm.trans hq')
  have hnbT : ∀ x, T.dir x = false → ¬ (κ u < κ x ∧ κ x < κ w) :=
    fun x hx => hnb x ((hd x).symm.trans hx)
  obtain ⟨q, hq, hqu⟩ := (exitPoint_bijOn (T := T)).surjOn ((hd u).trans hu)
  obtain ⟨q', hq', hqw⟩ := (exitPoint_bijOn (T := T)).surjOn ((hd w).trans hw)
  obtain ⟨y, hy, hy'⟩ := exists_value_lift hδ hδ0 hn hT hκT hq hq' hqu hqw huw hnbT hf U
  obtain ⟨x, hx, hx'⟩ := exists_value_lift (T := T') hδ hδ0 hn hT'
    (fun a b ha hb => hκT a b ((hd' a).symm.trans ha) ((hd' b).symm.trans hb))
    ((hd' q).trans hq) ((hd' q').trans hq') ((hexit q).trans hqu) ((hexit q').trans hqw) huw
    (fun a ha => hnbT a ((hd' a).symm.trans ha)) hf' U
  -- the forms for the exchanged numbers agree
  let κ' := κ ∘ Equiv.swap u w
  have hκ' : ∀ a b, dir a = false → dir b = false → κ' a = κ' b → a = b := fun a b ha hb e => by
    have hm : ∀ q, dir q = false → dir (Equiv.swap u w q) = false := fun q hq => by
      rw [Equiv.swap_apply_def]
      split_ifs
      exacts [hw, hu, hq]
    exact (Equiv.swap u w).injective (hκ _ _ (hm a ha) (hm b hb) e)
  have e := ((h.agreeAt_falling hδ hδ0 hn hκ' hT hp hf (φ := fun x => decide (x = w))).trans hδ0
    (h T T' f f' hT hT' hp hp' hf hf')).trans hδ0
    (h.agreeAt_falling hδ hδ0 hn hκ' hT' hp' hf' (φ := fun x => decide (x = w))).symm
  unfold AgreeAt at e ⊢
  rw [freeCount_setOver, freeCount_setOver] at e ⊢
  by_cases hs : chordSign q u q' w = 0
  · rw [hs, zpow_zero, Equiv.Perm.one_apply] at hy hx
    rw [hy, hx]
    exact e
  · obtain ⟨c, hc, ey⟩ := hy' hs
    obtain ⟨d, hd₀, ex⟩ := hx' hs
    have hyx : δ ^ T'.freeCount * y = δ ^ T.freeCount * x := by
      rw [ey, ex]
      exact agreeAt_smoothAt_lift hδ hδ0 hn hκT ((hd u).trans hu) ((hd w).trans hw) huw hnbT
        ⟨hd', hexit⟩ hT hT' hf hc hf' hd₀ U
    rw [hy, hx, ← liftStep_zpow_mul, ← liftStep_zpow_mul, hyx, e]

/-- **Arcs with meeting number zero are exchanged freely.** -/
theorem value_falling_swap (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R))
    (hδ0 : δ ≠ 0) (hn : SmallAgree N a z δ n) (hT : T.code.numCrossings ≤ n)
    (hκ : ∀ q q', T.dir q = false → T.dir q' = false → κ q = κ q' → q = q') {p p' u w : ZMod N}
    (hp : T.dir p = true) (hp' : T.dir p' = true) (hu : T.exitPoint (T.mark p, 0) = u)
    (hw : T.exitPoint (T.mark p', 0) = w) (huw : κ u < κ w)
    (hnb : ∀ x, T.dir x = false → ¬ (κ u < κ x ∧ κ x < κ w))
    (hs : chordSign p u p' w = 0)
    {f : T.code.Dart → ℕ} (hf : IsStacking T.code f) (U : MarkedCode N) :
    value a z δ (T.normalCode κ (fun x => decide (x = w)) f) U =
      value a z δ (T.normalCode (κ ∘ Equiv.swap u w) (fun x => decide (x = w)) f) U := by
  obtain ⟨y, hy, -⟩ := exists_value_lift hδ hδ0 hn hT hκ hp hp' hu hw huw hnb hf U
  rwa [hs, zpow_zero, Equiv.Perm.one_apply] at hy

end MarkedCode

end Mutation

end LinkPoly
