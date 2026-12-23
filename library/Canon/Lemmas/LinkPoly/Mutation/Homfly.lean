/-
The HOMFLY-PT value under a turn of a disc with curls at its ends.
-/
import Canon.Lemmas.LinkPoly.Mutation.Turn
import Canon.Lemmas.LinkPoly.Mutation.Straight

/-!
# The HOMFLY-PT value of codes that differ by a turn of a disc

By the skein relation at the crossings away from the eight ends the difference of the values of
the two codes is carried to diagrams with fewer crossings, and a change of a curl at an end keeps
both values.  So the code may be taken stacked, by layouts of the strands on the two sides that
fit.  Then the turned code is stacked too, after the order of two arcs that join neighbouring
points has been changed, and it has as many components.

## Main statements

* `LinkPoly.Descent.homflyValue_eq_of_discMutation`: the two values are equal.
-/

namespace Diagram

namespace PD

variable {D D' : PD}

/-- A crossing change keeps a layout. -/
theorem CutDisc.IsLayout.crossingChange {Δ : CutDisc D} {m : ZMod 4 → ZMod 4} {k₁ k₂ : ZMod 4}
    {h : D.Dart → ℕ} {zone : D.Dart → Fin 4} (hL : Δ.IsLayout m k₁ k₂ h zone) (c : D.Crossing) :
    (Δ.crossingChange c).IsLayout m k₁ k₂ h zone :=
  ⟨hL.opp, hL.injective, hL.lt_of_zone_lt, hL.zone_edge, hL.zone_innerEnd, hL.between₁,
    hL.between₂, hL.arc_cut, hL.circle_cut⟩

namespace DiscMutation

variable (M : DiscMutation D D')

/-- The turned disc is curled if the disc is. -/
theorem isCurled_symm (h : M.cutDisc.IsCurled) : M.symm.cutDisc.IsCurled := by
  intro c hc
  obtain ⟨c, rfl⟩ := M.crossing.surjective c
  exact M.isCurlAt_crossing (h c ((M.isEnd_symm_iff c).1 hc))

/-- The outside keeps its layouts under a turn. -/
theorem isLayout_turn_compl {m : ZMod 4 → ZMod 4} {l₁ l₂ : ZMod 4} {h : D.Dart → ℕ}
    {zone : D.Dart → Fin 4} (hL : M.cutDisc.compl.IsLayout m l₁ l₂ h zone) :
    M.symm.cutDisc.compl.IsLayout m l₁ l₂ (h ∘ M.dart.symm) (zone ∘ M.dart.symm) := by
  classical
  have hin : ∀ x : D.Dart, M.symm.cutDisc.compl.inside (M.dart x).1 =
      M.cutDisc.compl.inside x.1 := fun x => congrArg Bool.not (M.symm_inside_dart x)
  have hedge : ∀ x : D.Dart, M.symm.cutDisc.compl.inside (M.dart x).1 = true →
      M.symm.cutDisc.compl.inside (D'.edge (M.dart x)).1 = true →
      M.cutDisc.compl.inside x.1 = true ∧ M.cutDisc.compl.inside (D.edge x).1 = true ∧
        D'.edge (M.dart x) = M.dart (D.edge x) := by
    intro x hx hxe
    rw [hin] at hx
    by_cases hc : M.inside (D.edge x).1 = M.inside x.1
    · exact ⟨hx, (congrArg Bool.not hc).trans hx, M.edge_dart x hc⟩
    · exfalso
      obtain ⟨k, rfl | rfl⟩ := M.edge_crossing x hc
      · simp [M.inside_innerEnd] at hx
      · have e := M.edge_dart_innerEnd (M.perm k)
        rw [M.perm_perm] at e
        rw [← e, D'.edge_edge, hin] at hxe
        simp [M.inside_innerEnd] at hxe
  have hcut : ∀ z t, (Finset.univ.filter fun y : D'.Dart =>
      M.symm.cutDisc.compl.inside y.1 = true ∧
        M.symm.cutDisc.compl.inside (D'.edge y).1 = true ∧ (zone ∘ M.dart.symm) y = z ∧
        (h ∘ M.dart.symm) (D'.edge y) < t ∧ t ≤ (h ∘ M.dart.symm) y).card ≤
      (Finset.univ.filter fun x : D.Dart => M.cutDisc.compl.inside x.1 = true ∧
        M.cutDisc.compl.inside (D.edge x).1 = true ∧ zone x = z ∧
        h (D.edge x) < t ∧ t ≤ h x).card := by
    intro z t
    refine Finset.card_le_card_of_injOn M.dart.symm ?_ M.dart.symm.injective.injOn
    intro y hy
    obtain ⟨x, rfl⟩ := M.dart.surjective y
    simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_univ, true_and,
      Function.comp_apply, M.dart.symm_apply_apply] at hy ⊢
    obtain ⟨h1, h2, h3, h4, h5⟩ := hy
    obtain ⟨a1, a2, a3⟩ := hedge x h1 h2
    rw [a3, M.dart.symm_apply_apply] at h4
    exact ⟨a1, a2, h3, h4, h5⟩
  have hback : ∀ k, M.dart.symm (M.symm.cutDisc.compl.innerEnd k) =
      M.cutDisc.compl.innerEnd k := fun k => M.dart.symm_apply_apply _
  refine ⟨fun y => ?_, fun y y' hy hy' e => ?_, fun y y' hy hy' hlt => ?_, fun y hy hye => ?_,
    fun k => ?_, fun y hy e => ?_, fun y hy e => ?_,
    fun z hz t => (hcut z t).trans (hL.arc_cut z hz t),
    fun z hz t => (hcut z t).trans (hL.circle_cut z hz t)⟩
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    simp only [Function.comp_apply, ← M.dart_opp, M.dart.symm_apply_apply]
    exact hL.opp x
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    obtain ⟨x', rfl⟩ := M.dart.surjective y'
    simp only [Function.comp_apply, M.dart.symm_apply_apply] at e
    rw [← M.dart_opp]
    rw [hin] at hy hy'
    exact (hL.injective x x' hy hy' e).imp (congrArg _) (congrArg _)
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    obtain ⟨x', rfl⟩ := M.dart.surjective y'
    simp only [Function.comp_apply, M.dart.symm_apply_apply] at hlt ⊢
    rw [hin] at hy hy'
    exact hL.lt_of_zone_lt x x' hy hy' hlt
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    obtain ⟨a1, a2, a3⟩ := hedge x hy hye
    simp only [Function.comp_apply, a3, M.dart.symm_apply_apply]
    exact hL.zone_edge x a1 a2
  · simp only [Function.comp_apply, hback]
    exact hL.zone_innerEnd k
  all_goals
    obtain ⟨x, rfl⟩ := M.dart.surjective y
    simp only [Function.comp_apply, hback, M.dart.symm_apply_apply] at e ⊢
    rw [hin] at hy
  · exact hL.between₁ x hy e
  · exact hL.between₂ x hy e

/-- Outside, the turned code agrees with the target where the code does. -/
theorem oddOver_eq_target_turn_compl {h : D.Dart → ℕ} (hopp : ∀ d, h (D.opp d) = h d)
    {c : D.Crossing} (hc : M.inside c = false) (hne : ∀ i : ZMod 4, h (c, i) ≠ h (c, i + 1))
    (ho : D.oddOver c = LinkPoly.KauffmanDescent.target D h c) :
    D'.oddOver (M.crossing c) =
      LinkPoly.KauffmanDescent.target D' (h ∘ M.dart.symm) (M.crossing c) := by
  have hall := (oddOver_eq_target_iff hopp (hne 0)).1 ho
  have hsucc : ∀ i : ZMod 4, M.dart.symm (M.crossing c, i + 1) =
      D.rot (M.dart.symm (M.crossing c, i)) := fun i => by
    have e := M.symm.dart_rot ((M.crossing c, i) : D'.Dart)
    rw [show M.symm.inside (M.crossing c) = false from (M.symm_inside_crossing c).trans hc,
      Bool.false_and, if_neg (by decide)] at e
    exact e
  have hfst : ∀ i : ZMod 4, (M.dart.symm (M.crossing c, i)).1 = c := fun i =>
    M.crossing.injective ((M.dart_fst _).symm.trans (by rw [M.dart.apply_symm_apply]))
  refine (oddOver_eq_target_iff (fun y => ?_) ?_).2 fun i hi => ?_
  · obtain ⟨x, rfl⟩ := M.dart.surjective y
    simp only [Function.comp_apply, ← M.dart_opp, M.dart.symm_apply_apply, hopp]
  · have e := hsucc 0
    rw [zero_add] at e
    simp only [Function.comp_apply, e]
    obtain ⟨⟨c', j⟩, hj⟩ : ∃ x, M.dart.symm (M.crossing c, 0) = x := ⟨_, rfl⟩
    have hc' := hfst 0
    rw [hj] at hc' ⊢
    subst hc'
    exact hne j
  · simp only [Function.comp_apply, hsucc i]
    have e := M.isOver_dart (M.dart.symm (M.crossing c, i))
    rw [M.dart.apply_symm_apply, hfst, hc, Bool.false_and, Bool.bne_false] at e
    rw [e] at hi
    obtain ⟨⟨c', j⟩, hj⟩ : ∃ x, M.dart.symm (M.crossing c, i) = x := ⟨_, rfl⟩
    have hc' := hfst i
    rw [hj] at hi hc' ⊢
    subst hc'
    exact hall j hi

variable {m m' : ZMod 4 → ZMod 4} {k₁ k₂ k₁' k₂' l₁ l₂ : ZMod 4} {h h' : D.Dart → ℕ}
  {zone zone' : D.Dart → Fin 4}

/-- The pairing in the turned code, with an orientation. -/
theorem mate_symm (hm : ∀ k, m (m k) = k ∧ m k ≠ k)
    (hj : ∀ k j, M.cutDisc.joinedSetoid (M.innerEnd k) (M.innerEnd j) ↔ j = k ∨ j = m k)
    (o' : D'.Orientation) (k : ZMod 4) :
    o'.out (M.symm.cutDisc.innerEnd (m k)) = !o'.out (M.symm.cutDisc.innerEnd k) := by
  obtain ⟨n, hn, hjn⟩ := M.symm.cutDisc.exists_mate o'
  have h : M.symm.cutDisc.joinedSetoid (M.symm.cutDisc.innerEnd k)
      (M.symm.cutDisc.innerEnd (m k)) :=
    (M.joined_symm_iff hm hj o' k (m k)).2 (Or.inr rfl)
  rw [((hjn k (m k)).1 h).resolve_left (hm k).2]
  exact hn k

end DiscMutation

end PD

end Diagram

namespace LinkPoly

namespace Descent

open Diagram Diagram.PD
open KauffmanDescent (IsStacking target)

variable {R : Type*} [CommRing R] {a : Rˣ} {z δ : R}

/-- **Stacked base.**  When the code is stacked by layouts that fit, and an order of the turned
arcs fits the same order outside, the turned code has the same value. -/
theorem homflyValue_eq_of_stacked (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {D D' : PD}
    (M : DiscMutation D D') (o : D.Orientation) (o' : D'.Orientation) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hcurl : M.cutDisc.IsCurled) {m m' : ZMod 4 → ZMod 4}
    (hm : ∀ k, m (m k) = k ∧ m k ≠ k)
    (hj : ∀ k j, M.cutDisc.joinedSetoid (M.innerEnd k) (M.innerEnd j) ↔ j = k ∨ j = m k)
    (hm' : ∀ k, m' (m' k) = k ∧ m' k ≠ k)
    {k₁ k₂ l₁ l₂ : ZMod 4} (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁) (hl21 : l₂ ≠ l₁)
    (hl2m : l₂ ≠ m' l₁) {h h' : D.Dart → ℕ} {zone zone' : D.Dart → Fin 4}
    (hL : M.cutDisc.IsLayout m k₁ k₂ h zone)
    (hL' : M.cutDisc.compl.IsLayout m' l₁ l₂ h' zone')
    {p : Bool} (hfit : CutDisc.ArcsFit m k₁ k₂ m' l₁ l₂ p)
    {k₁' k₂' : ZMod 4} (h21' : k₂' ≠ k₁') (h2m' : k₂' ≠ m k₁')
    (hturn : (∀ k, m k = k + 1 ∨ m k + 1 = k) ∨
      k₁' = M.perm (if M.reverses then m k₂ else k₁) ∧
        k₂' = M.perm (if M.reverses then m k₁ else k₂))
    {p' : Bool} (hfit' : CutDisc.ArcsFit m k₁' k₂' m' l₁ l₂ p')
    (hstd : ∀ c, D.oddOver c = if M.inside c = true then target D h c else target D h' c) :
    homflyValue a z δ ⟨D, o⟩ = homflyValue a z δ ⟨D', o'⟩ := by
  classical
  obtain ⟨H, hH, htH⟩ := hL.exists_isStacking hL' hD hm h21 h2m hm' hl21 hl2m hfit
  rw [homflyValue_of_isStacking hδ ⟨D, o⟩ hD hH fun c => (hstd c).trans (htH c).symm]
  -- the turned code agrees with the turned layout inside and the same order outside
  have hT := M.isLayout_turn hL hm h21 h2m
  have hin : ∀ c', M.symm.cutDisc.inside c' = true →
      D'.oddOver c' = target D' (M.turnHeight h) c' := by
    intro c' hc'
    obtain ⟨c, rfl⟩ := M.crossing.surjective c'
    rw [M.symm_inside_crossing] at hc'
    exact M.oddOver_eq_target_turn hL hc' ((hstd c).trans (if_pos hc'))
  have hout : ∀ c', M.symm.cutDisc.inside c' = false →
      D'.oddOver c' = target D' (h' ∘ M.dart.symm) c' := by
    intro c' hc'
    obtain ⟨c, rfl⟩ := M.crossing.surjective c'
    rw [M.symm_inside_crossing] at hc'
    refine M.oddOver_eq_target_turn_compl (fun d => (hL'.opp d).1) hc' (fun i e => ?_)
      ((hstd c).trans (if_neg (by simp [hc'])))
    have k1 : ∀ i : ZMod 4, i + 1 ≠ i ∧ i + 1 ≠ i + 2 := by decide
    have hcc : M.cutDisc.compl.inside c = true := congrArg Bool.not hc'
    rcases hL'.injective (c, i) (c, i + 1) hcc hcc e with g | g
    · exact (k1 i).1 (congrArg Prod.snd g)
    · exact (k1 i).2 (congrArg Prod.snd g)
  -- an order of the turned arcs that fits, reached without a change of the value
  obtain ⟨S, hS, g, zone'', hL'', hV, hstd''⟩ : ∃ S : Finset D'.Crossing,
      (∀ c', c' ∈ S → M.symm.cutDisc.inside c' = true) ∧ ∃ g zone'',
      M.symm.cutDisc.IsLayout m k₁' k₂' g zone'' ∧
      homflyValue a z δ ⟨D'.crossingChanges S, o'.crossingChanges S⟩ =
          homflyValue a z δ ⟨D', o'⟩ ∧
      ∀ c', M.symm.cutDisc.inside c' = true →
        (D'.crossingChanges S).oddOver c' = target D' g c' := by
    by_cases hadj : ∀ k, m k = k + 1 ∨ m k + 1 = k
    · have hj' := M.joined_symm_iff hm hj o'
      obtain ⟨g, zone'', hL''⟩ := M.symm.cutDisc.exists_layout (fun k => (hm k).2) hj' h21' h2m'
      let S := Finset.univ.filter fun c' =>
        M.symm.cutDisc.inside c' = true ∧ D'.oddOver c' ≠ target D' g c'
      have hS : ∀ c', c' ∈ S ↔
          M.symm.cutDisc.inside c' = true ∧ D'.oddOver c' ≠ target D' g c' := fun c' => by simp [S]
      have n1 : M.perm (if M.reverses then m k₁ else k₂) ≠
          M.perm (if M.reverses then m k₂ else k₁) := fun e => by
        have e' := congrArg M.perm e
        rw [M.perm_perm, M.perm_perm] at e'
        cases hr : M.reverses <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at e'
        · exact h21 e'
        · exact h21 (by rw [← (hm k₂).1, ← e', (hm k₁).1])
      have n2 : M.perm (if M.reverses then m k₁ else k₂) ≠
          m (M.perm (if M.reverses then m k₂ else k₁)) := fun e => by
        rw [← M.perm_comm hm] at e
        have e' := congrArg M.perm e
        rw [M.perm_perm, M.perm_perm] at e'
        cases hr : M.reverses <;> simp only [hr, Bool.false_eq_true, if_false, if_true] at e'
        · exact h2m e'
        · rw [(hm k₂).1] at e'
          exact h2m e'.symm
      refine ⟨S, fun c' hc' => ((hS c').1 hc').1, g, zone'', hL'',
        homflyValue_crossingChanges_of_layouts hδ (Y := ⟨D', o'⟩) hD' M.symm.cutDisc
          (M.isCurled_symm hcurl) M.symm.sameFace (M.mate_symm hm hj o') hj' hadj hT n1 n2 hL''
          h21' h2m' hin hS, fun c' hc' => ?_⟩
      rw [oddOver_crossingChanges]
      by_cases hb : D'.oddOver c' = target D' g c'
      · rw [if_neg fun hm' => ((hS c').1 hm').2 hb, hb]
      · rw [if_pos ((hS c').2 ⟨hc', hb⟩)]
        cases hq : D'.oddOver c' <;> cases hq' : target D' g c' <;> simp_all
    · obtain ⟨e₁, e₂⟩ := hturn.resolve_left hadj
      refine ⟨∅, fun c' hc' => absurd hc' (Finset.notMem_empty _), M.turnHeight h,
        M.turnZone zone, e₁.symm ▸ e₂.symm ▸ hT, ?_, fun c' hc' => ?_⟩
      · refine congrArg (homflyValue a z δ) (sigma_ext rfl (fun _ => rfl) (fun d => ?_) rfl
          (fun _ => rfl) fun _ _ _ => rfl)
        exact (if_neg (c := d.1 ∈ (∅ : Finset D'.Crossing)) (t := !D'.isOver d)
          (Finset.notMem_empty _)).symm
      rw [oddOver_crossingChanges, if_neg (Finset.notMem_empty _)]
      exact hin c' hc'
  obtain ⟨H', hH', htH'⟩ := hL''.exists_isStacking (M.isLayout_turn_compl hL') hD' hm h21' h2m'
    hm' hl21 hl2m hfit'
  rw [← hV, homflyValue_of_isStacking hδ ⟨D'.crossingChanges S, o'.crossingChanges S⟩
    ((D'.crossingChanges_isPlanar_iff S).2 hD') (h := H')
    ⟨hH'.opp, hH'.injective, hH'.unimodal, hH'.separated⟩ fun c' => ?_]
  · show δ ^ (D.numComponentsB - 1) = δ ^ (D'.numComponentsB - 1)
    rw [M.numComponentsB_eq]
  · refine Eq.trans ?_ (htH' c').symm
    cases hc' : M.symm.cutDisc.inside c'
    · rw [if_neg (by simp), oddOver_crossingChanges,
        if_neg fun hm'' => Bool.false_ne_true (hc'.symm.trans (hS c' hm''))]
      exact hout c' hc'
    · rw [if_pos rfl]
      exact hstd'' c' hc'

/-- **A turn of a disc with curls at its ends keeps the HOMFLY-PT value.** -/
theorem homflyValue_eq_of_discMutation (hδ : z * δ = a - ((a⁻¹ : Rˣ) : R)) {D D' : PD}
    (M : DiscMutation D D') (o : D.Orientation) (o' : D'.Orientation) (hD : D.IsPlanar)
    (hD' : D'.IsPlanar) (hcurl : M.cutDisc.IsCurled) (hcar : M.Carries o o') :
    homflyValue a z δ ⟨D, o⟩ = homflyValue a z δ ⟨D', o'⟩ := by
  classical
  induction hn : D.numCrossings using Nat.strong_induction_on generalizing D D' with
  | _ n ih =>
  obtain ⟨m, hmate, hj⟩ := M.cutDisc.exists_mate o
  obtain ⟨m', hmate', hj'⟩ := M.cutDisc.compl.exists_mate o
  have hm := CutDisc.mate_spec hmate hj
  have hm' := CutDisc.mate_spec hmate' hj'
  obtain ⟨i, hi⟩ := CutDisc.exists_pairing m hm
  obtain ⟨j, hjp⟩ := CutDisc.exists_pairing m' hm'
  obtain ⟨ax, hax, hrev⟩ := M.exists_axis
  obtain ⟨k₁, k₂, h21, h2m, l₁, l₂, hl21, hl2m, ⟨p, hfit⟩, k₁', k₂', h21', h2m', hzero, p', hfit'⟩ :=
    CutDisc.exists_turn_order i j ax
  rw [show CutDisc.pairing i = m from funext fun k => (hi k).symm] at h2m h2m' hfit hfit' hzero
  rw [show CutDisc.pairing j = m' from funext fun k => (hjp k).symm] at hl2m hfit hfit'
  have hturn : (∀ k, m k = k + 1 ∨ m k + 1 = k) ∨
      k₁' = M.perm (if M.reverses then m k₂ else k₁) ∧
        k₂' = M.perm (if M.reverses then m k₁ else k₂) := by
    by_cases h0 : i = 0
    · refine Or.inr ⟨(hzero h0).1.trans ?_, (hzero h0).2.trans ?_⟩ <;> rw [hax, hrev] <;>
        by_cases ha : ax = 0 <;> simp [ha]
    · refine Or.inl fun k => ?_
      have key : ∀ i : Fin 3, i ≠ 0 → ∀ k : ZMod 4,
          CutDisc.pairing i k = k + 1 ∨ CutDisc.pairing i k + 1 = k := by decide
      rw [hi]
      exact key i h0 k
  obtain ⟨h, zone, hL⟩ := M.cutDisc.exists_layout (fun k => (hm k).2) hj h21 h2m
  obtain ⟨h', zone', hL'⟩ := M.cutDisc.compl.exists_layout (fun k => (hm' k).2) hj' hl21 hl2m
  clear hmate hmate' hj' hzero hrev hax hi hjp
  induction hk : {c : D.Crossing | D.oddOver c ≠
      if M.inside c = true then target D h c else target D h' c}.ncard using Nat.strong_induction_on
    generalizing D D' with
  | _ k ih' =>
  by_cases hb : ∃ c, D.oddOver c ≠ if M.inside c = true then target D h c else target D h' c
  swap
  · exact homflyValue_eq_of_stacked hδ M o o' hD hD' hcurl hm hj hm' h21 h2m hl21 hl2m hL hL'
      hfit h21' h2m' hturn hfit' fun c => by
        by_contra hne
        exact hb ⟨c, hne⟩
  obtain ⟨c, hc⟩ := hb
  have hsign := M.sign_crossing hcar c
  have hlt : {c' : D.Crossing | (D.crossingChange c).oddOver c' ≠
      if M.inside c' = true then target D h c' else target D h' c'}.ncard < k := by
    refine hk ▸ Set.ncard_lt_ncard ((Set.ssubset_iff_of_subset fun c' hc' => ?_).2
      ⟨c, hc, fun hc' => ?_⟩) (Set.toFinite _)
    · by_cases e : c' = c
      · exact e ▸ hc
      · exact fun hh => hc' ((if_neg e).trans hh)
    · refine hc' ?_
      show (if c = c then !D.isOver (c, 1) else D.isOver (c, 1)) = _
      rw [if_pos rfl]
      change D.isOver (c, 1) ≠ _ at hc
      revert hc
      generalize (if M.inside c = true then target D h c else target D h' c) = b
      cases D.isOver (c, 1) <;> cases b <;> simp
  have eSw : homflyValue a z δ (switched ⟨D, o⟩ c) =
      homflyValue a z δ (switched ⟨D', o'⟩ (M.crossing c)) := by
    refine ih' _ hlt (D := D.crossingChange c) (D' := D'.crossingChange (M.crossing c))
      (M.crossingChange c) (o.crossingChange c) (o'.crossingChange (M.crossing c))
      (isPlanar_switched (X := ⟨D, o⟩) hD c) (isPlanar_switched (X := ⟨D', o'⟩) hD' _)
      (fun x hx => hcurl x hx) hcar hn hj hturn h zone (hL.crossingChange c) h' zone'
      (hL'.crossingChange c) rfl
  by_cases hce : M.cutDisc.IsEnd c
  · rw [← homflyValue_switched_of_isCurlAt hδ ⟨D, o⟩ hD (hcurl c hce), eSw,
      homflyValue_switched_of_isCurlAt hδ ⟨D', o'⟩ hD' (M.isCurlAt_crossing (hcurl c hce))]
  have eSm : homflyValue a z δ (smoothed ⟨D, o⟩ c) =
      homflyValue a z δ (smoothed ⟨D', o'⟩ (M.crossing c)) := by
    have key : ∀ (b : Bool) (oD : (D.resolve c b).Orientation), o.IsInduced c b oD →
        ∀ (oD' : (D'.resolve (M.crossing c) b).Orientation),
        o'.IsInduced (M.crossing c) b oD' → (D.resolve c b).IsPlanar →
        (D'.resolve (M.crossing c) b).IsPlanar →
        homflyValue a z δ ⟨D.resolve c b, oD⟩ =
          homflyValue a z δ ⟨D'.resolve (M.crossing c) b, oD'⟩ := by
      intro b oD hoD oD' hoD' hp hp'
      obtain ⟨flip, hflip⟩ := hcar
      refine ih _ ?_ (M.resolve hce b) oD oD' hp hp' (hcurl.resolve hce b) ⟨flip, fun x => ?_⟩ rfl
      · have := Fin.pos c
        show D.numCrossings - 1 < n
        omega
      · rw [hoD'.1, hoD.1]
        show o'.out (D'.resolveDart (M.crossing c) b (M.resolveDartEquiv c b x)) = _
        rw [M.resolveDart_resolveDartEquiv]
        exact hflip _
    have est : D'.orientedState o' (M.crossing c) = D.orientedState o c :=
      orientedState_eq_of_sign_eq o o' hsign
    have key' : ∀ (b b' : Bool) (oD : (D.resolve c b).Orientation)
        (oD' : (D'.resolve (M.crossing c) b').Orientation), b' = b → o.IsInduced c b oD →
        o'.IsInduced (M.crossing c) b' oD' → (D.resolve c b).IsPlanar →
        (D'.resolve (M.crossing c) b').IsPlanar →
        homflyValue a z δ ⟨D.resolve c b, oD⟩ =
          homflyValue a z δ ⟨D'.resolve (M.crossing c) b', oD'⟩ := by
      intro b b' oD oD' e h1 h2 h3 h4
      subst e
      exact key b' oD h1 oD' h2 h3 h4
    exact key' _ _ _ _ est (isInduced_smoothed ⟨D, o⟩ c)
      (isInduced_smoothed ⟨D', o'⟩ (M.crossing c)) (IsPlanar.smoothed (X := ⟨D, o⟩) hD c)
      (IsPlanar.smoothed (X := ⟨D', o'⟩) hD' (M.crossing c))
  have L := invariantUpTo (a := a) hδ (max D.numCrossings D'.numCrossings)
  rw [L.skein ⟨D, o⟩ hD (le_max_left _ _) c,
    L.skein ⟨D', o'⟩ hD' (le_max_right _ _) (M.crossing c), eSw, eSm, hsign]

end Descent

end LinkPoly
