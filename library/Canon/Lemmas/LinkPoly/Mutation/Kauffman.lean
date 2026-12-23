/-
The unoriented Kauffman value under a turn of a disc with curls at its ends.
-/
import Canon.Lemmas.LinkPoly.Mutation.Homfly
import Canon.Lemmas.LinkPoly.Mutation.EraseKauffman

/-!
# The Kauffman value of codes that differ by a turn of a disc

The relation at the crossings away from the eight ends carries the difference of the two values to
diagrams with fewer crossings, and a change of a curl at an end multiplies both values by the
same factor.  So the code may be taken stacked, and its value is `a` to the writhe times a power
of the value of a circle.  The same holds for the turned code: where the order of two arcs that
join neighbouring points has to be changed for this, the change multiplies the value by `a` to
the difference of the sums of the signs inside.

## Main statements

* `Diagram.PD.DiscMutation.exists_carries`: every orientation is carried to the turned code.
* `LinkPoly.KauffmanDescent.value_eq_of_discMutation`: the two values are equal.
-/

namespace Diagram

namespace PD

namespace DiscMutation

variable {D D' : PD} (M : DiscMutation D D')

/-- **Every orientation is carried to the turned code**, reversed inside or not. -/
theorem exists_carries (o : D.Orientation) : ∃ o' : D'.Orientation, M.Carries o o' := by
  classical
  obtain ⟨m, hmate, hj⟩ := M.cutDisc.exists_mate o
  obtain ⟨i, hi⟩ := CutDisc.exists_pairing m (CutDisc.mate_spec hmate hj)
  obtain ⟨m', hmate', hj'⟩ := M.cutDisc.compl.exists_mate o
  obtain ⟨a, ha, -⟩ := M.exists_axis
  have key : ∀ (i a : Fin 3) (v : ZMod 4 → Bool), (∀ k, v (CutDisc.pairing i k) = !v k) →
      ∀ k, (v (CutDisc.pairing a k) != v k) = (v (CutDisc.pairing a 0) != v 0) := by decide
  let v : ZMod 4 → Bool := fun k => o.out (M.innerEnd k)
  have hv := key i a v fun k => by rw [← hi]; exact hmate k
  let flip : Bool := v (M.perm 0) != v 0
  have hflip : ∀ k, (v (M.perm k) != v k) = flip := fun k => by
    simp only [flip, ha]
    exact hv k
  let out : D'.Dart → Bool := fun y =>
    o.out (M.dart.symm y) != (M.inside (M.dart.symm y).1 && flip)
  have hout : ∀ d, out (M.dart d) = (o.out d != (M.inside d.1 && flip)) := fun d => by
    simp only [out, M.dart.symm_apply_apply]
  refine ⟨{ out := out, out_opp := fun y => ?_, out_edge := fun y => ?_, loopDir := fun _ => false },
    flip, hout⟩
  · have hcut : ∀ k, out (D'.edge (M.dart (M.innerEnd k))) = !out (M.dart (M.innerEnd k)) := by
      intro k
      rw [M.edge_dart_innerEnd, hout, hout, M.inside_innerEnd, M.inside_outerEnd,
        ← M.edge_innerEnd, o.out_edge, ← hflip k]
      simp only [v]
      cases o.out (M.innerEnd k) <;> cases o.out (M.innerEnd (M.perm k)) <;> rfl
    obtain ⟨d, rfl⟩ := M.dart.surjective y
    by_cases h : M.inside (D.edge d).1 = M.inside d.1
    · rw [M.edge_dart d h, hout, hout, h, o.out_edge]
      cases o.out d <;> cases M.inside d.1 && flip <;> rfl
    · obtain ⟨k, rfl | rfl⟩ := M.edge_crossing d h
      · exact hcut k
      · have e := M.edge_dart_innerEnd (M.perm k)
        rw [M.perm_perm] at e
        rw [← e, D'.edge_edge, hcut, Bool.not_not]
  · obtain ⟨d, rfl⟩ := M.dart.surjective y
    rw [← M.dart_opp, hout, hout, o.out_opp, show (D.opp d).1 = d.1 from rfl]
    cases o.out d <;> cases M.inside d.1 && flip <;> rfl

/-- **The writhe is kept.** -/
theorem writhe_eq {o : D.Orientation} {o' : D'.Orientation} (h : M.Carries o o') :
    D'.writhe o' = D.writhe o :=
  (Fintype.sum_equiv M.crossing (D.sign o) (D'.sign o') fun c => (M.sign_crossing h c).symm).symm

end DiscMutation

end PD

end Diagram

namespace LinkPoly

namespace KauffmanDescent

open Diagram Diagram.PD

variable {R : Type*} [CommRing R] {κ : R} {a : Rˣ} {z δ : R}

/-- The value of a stacked diagram, with the writhe of any orientation. -/
theorem value_of_isStacking (hκ : κ * κ = 1)
    (hz : z * (δ - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {D : PD} (hD : D.IsPlanar)
    {H : D.Dart → ℕ} (hH : IsStacking D H) (hstd : ∀ c, D.oddOver c = target D H c)
    (o : D.Orientation) :
    value κ a z δ D = ((a ^ D.writhe o : Rˣ) : R) * δ ^ (D.numComponentsB - 1) := by
  rw [writhe_eq_selfWrithe_of_standard hD hH hstd o]
  refine (good hκ hz D.numCrossings).value_of_badSet_eq_empty hD le_rfl hH ?_
  exact Finset.eq_empty_of_forall_notMem fun c hc => mem_badSet.1 hc (hstd c)

/-- **The order of stacked arcs that join neighbouring points** costs the change of the writhe
inside: if the diagram with this order changed is stacked, the value of the diagram is `a` to its
writhe times a power of the value of a circle. -/
theorem value_eq_of_reordered (hκ : κ * κ = 1)
    (hz : z * (δ - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {Y : PD} (hY : Y.IsPlanar)
    (Δ : CutDisc Y) (hΔ : Δ.IsCurled) (hseg : Δ.HasSegments) (o : Y.Orientation)
    {m : ZMod 4 → ZMod 4} (hmate : ∀ k, o.out (Δ.innerEnd (m k)) = !o.out (Δ.innerEnd k))
    (hj : ∀ k j, Δ.joinedSetoid (Δ.innerEnd k) (Δ.innerEnd j) ↔ j = k ∨ j = m k)
    (hadj : ∀ k, m k = k + 1 ∨ m k + 1 = k)
    {k₁ k₂ : ZMod 4} {h : Y.Dart → ℕ} {zone : Y.Dart → Fin 4}
    (hL : Δ.IsLayout m k₁ k₂ h zone) (h21 : k₂ ≠ k₁) (h2m : k₂ ≠ m k₁)
    (hstd : ∀ c, Δ.inside c = true → Y.oddOver c = target Y h c)
    {l₁ l₂ : ZMod 4} {g : Y.Dart → ℕ} {zone' : Y.Dart → Fin 4}
    (hL' : Δ.IsLayout m l₁ l₂ g zone') (hl21 : l₂ ≠ l₁) (hl2m : l₂ ≠ m l₁)
    {S : Finset Y.Crossing} (hS : ∀ c ∈ S, Δ.inside c = true)
    (hin : ∀ c, Δ.inside c = true → (Y.crossingChanges S).oddOver c = target Y g c)
    {H : Y.Dart → ℕ} (hH : IsStacking Y H)
    (hHt : ∀ c, (Y.crossingChanges S).oddOver c = target Y H c) :
    value κ a z δ Y = ((a ^ Y.writhe o : Rˣ) : R) * δ ^ (Y.numComponentsB - 1) := by
  classical
  have hm := CutDisc.mate_spec hmate hj
  let cs := (Finset.univ.filter fun c => Δ.inside c = true).toList
  have hmem : ∀ c, c ∈ cs ↔ Δ.inside c = true := fun c => by simp [cs]
  obtain ⟨X, hX⟩ := CutDisc.exists_erases_inside hY hseg hmate hj hadj (Finset.nodup_toList _) hmem
  obtain ⟨f, r, hvia⟩ := hX
  let Δ' : CutDisc (Y.crossingChanges S) := ⟨Δ.inside, Δ.innerEnd, Δ.outerEnd,
    Δ.innerEnd_injective, Δ.inside_innerEnd, Δ.inside_outerEnd, Δ.edge_innerEnd, Δ.edge_crossing⟩
  have hY' : (Y.crossingChanges S).IsPlanar := (Y.crossingChanges_isPlanar_iff S).2 hY
  have hL'' : Δ'.IsLayout m l₁ l₂ g zone' :=
    ⟨hL'.opp, hL'.injective, hL'.lt_of_zone_lt, hL'.zone_edge, hL'.zone_innerEnd, hL'.between₁,
      hL'.between₂, hL'.arc_cut, hL'.circle_cut⟩
  have e := value_eq_of_erases_inside hκ hz X.isPlanar hY Δ hΔ hL hm h21 h2m hstd
    (w := Δ.insideWrithe o.out)
    (fun χ h1 h2 => CutDisc.insideWrithe_eq hY hseg o hmate hj hadj hL h21 h2m hstd h1 h2)
    (Finset.nodup_toList _) hmem ⟨f, r, hvia⟩
  have e' := value_eq_of_erases_inside hκ hz X.isPlanar hY' Δ' (fun c hc => hΔ c hc) hL'' hm
    hl21 hl2m hin (w := Δ'.insideWrithe (o.crossingChanges S).out)
    (fun χ h1 h2 => CutDisc.insideWrithe_eq (Δ := Δ') hY' hseg (o.crossingChanges S) hmate hj
      hadj hL'' hl21 hl2m hin h1 h2)
    (Finset.nodup_toList _) hmem ⟨f, r, hvia.crossingChanges_of_mem fun c hc => (hmem c).2 (hS c hc)⟩
  rw [value_of_isStacking hκ hz hY' (H := H) ⟨hH.opp, hH.injective, hH.unimodal, hH.separated⟩ hHt
    (o.crossingChanges S)] at e'
  have hwr : Y.writhe o = Δ.insideWrithe o.out + ((Y.crossingChanges S).writhe
      (o.crossingChanges S) - Δ'.insideWrithe (o.crossingChanges S).out) := by
    rw [← sub_eq_iff_eq_add']
    unfold PD.writhe CutDisc.insideWrithe
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    show Y.sign o c - _ = (Y.crossingChanges S).sign (o.crossingChanges S) c - _
    rw [signOf_out]
    cases hc : Δ.inside c
    · rw [if_neg (by simp), if_neg (by simp), sub_zero, sub_zero]
      erw [Y.sign_crossingChanges]
      rw [if_neg fun hm' => Bool.false_ne_true (hc.symm.trans (hS c hm'))]
    · simp only [if_true]
      erw [signOf_out]
      rw [sub_self, sub_self]
  have hX' : value κ a z δ X =
      ((a ^ (-Δ'.insideWrithe (o.crossingChanges S).out) : Rˣ) : R) *
        (((a ^ (Y.crossingChanges S).writhe (o.crossingChanges S) : Rˣ) : R) *
          δ ^ ((Y.crossingChanges S).numComponentsB - 1)) := by
    rw [e', ← mul_assoc, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
      one_mul]
  rw [e, hX', hwr, show (Y.crossingChanges S).numComponentsB = Y.numComponentsB from rfl,
    ← mul_assoc, ← mul_assoc, ← Units.val_mul, ← Units.val_mul, ← zpow_add, ← zpow_add]
  congr 3
  ring

/-- **Stacked base.** -/
theorem value_eq_of_stacked (hκ : κ * κ = 1)
    (hz : z * (δ - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {D D' : PD}
    (M : DiscMutation D D') (hD : D.IsPlanar) (hD' : D'.IsPlanar) (hcurl : M.cutDisc.IsCurled)
    {m m' : ZMod 4 → ZMod 4} (hm : ∀ k, m (m k) = k ∧ m k ≠ k)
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
    value κ a z δ D = value κ a z δ D' := by
  classical
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨o', ho'⟩ := M.exists_carries o
  obtain ⟨H, hH, htH⟩ := hL.exists_isStacking hL' hD hm h21 h2m hm' hl21 hl2m hfit
  rw [value_of_isStacking hκ hz hD hH (fun c => (hstd c).trans (htH c).symm) o,
    ← M.writhe_eq ho', ← M.numComponentsB_eq]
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
  have hcompl := M.isLayout_turn_compl hL'
  by_cases hadj : ∀ k, m k = k + 1 ∨ m k + 1 = k
  · have hj' := M.joined_symm_iff hm hj o'
    obtain ⟨g, zone'', hL''⟩ := M.symm.cutDisc.exists_layout (fun k => (hm k).2) hj' h21' h2m'
    obtain ⟨H', hH', htH'⟩ :=
      hL''.exists_isStacking hcompl hD' hm h21' h2m' hm' hl21 hl2m hfit'
    let S := Finset.univ.filter fun c' =>
      M.symm.cutDisc.inside c' = true ∧ D'.oddOver c' ≠ target D' g c'
    have hS : ∀ c', c' ∈ S ↔
        M.symm.cutDisc.inside c' = true ∧ D'.oddOver c' ≠ target D' g c' := fun c' => by simp [S]
    have hg : ∀ c', M.symm.cutDisc.inside c' = true →
        (D'.crossingChanges S).oddOver c' = target D' g c' := fun c' hc' => by
      rw [oddOver_crossingChanges]
      by_cases hb : D'.oddOver c' = target D' g c'
      · rw [if_neg fun hm'' => ((hS c').1 hm'').2 hb, hb]
      · rw [if_pos ((hS c').2 ⟨hc', hb⟩)]
        cases hq : D'.oddOver c' <;> cases hq' : target D' g c' <;> simp_all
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
    refine (value_eq_of_reordered hκ hz hD' M.symm.cutDisc (M.isCurled_symm hcurl) M.symm.sameFace
      o' (M.mate_symm hm hj o') hj' hadj hT n1 n2 hin hL'' h21' h2m'
      (fun c' hc' => ((hS c').1 hc').1) hg hH' fun c' => ?_).symm
    refine Eq.trans ?_ (htH' c').symm
    cases hc' : M.symm.cutDisc.inside c'
    · rw [if_neg (by simp), oddOver_crossingChanges,
        if_neg fun hm'' => Bool.false_ne_true (hc'.symm.trans ((hS c').1 hm'').1)]
      exact hout c' hc'
    · rw [if_pos rfl]
      exact hg c' hc'
  · obtain ⟨e₁, e₂⟩ := hturn.resolve_left hadj
    subst e₁ e₂
    obtain ⟨H', hH', htH'⟩ := hT.exists_isStacking hcompl hD' hm h21' h2m' hm' hl21 hl2m hfit'
    refine (value_of_isStacking hκ hz hD' hH' (fun c' => ?_) o').symm
    refine Eq.trans ?_ (htH' c').symm
    cases hc' : M.symm.cutDisc.inside c'
    · rw [if_neg (by simp)]
      exact hout c' hc'
    · rw [if_pos rfl]
      exact hin c' hc'

/-- **A turn of a disc with curls at its ends keeps the Kauffman value.** -/
theorem value_eq_of_discMutation (hκ : κ * κ = 1)
    (hz : z * (δ - κ) = (a : R) - κ * ((a⁻¹ : Rˣ) : R)) {D D' : PD} (M : DiscMutation D D')
    (hD : D.IsPlanar) (hD' : D'.IsPlanar) (hcurl : M.cutDisc.IsCurled) :
    value κ a z δ D = value κ a z δ D' := by
  classical
  induction hn : D.numCrossings using Nat.strong_induction_on generalizing D D' with
  | _ n ih =>
  obtain ⟨o⟩ := D.nonempty_orientation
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
  clear hmate hmate' hj' hzero hrev hax hi hjp o
  induction hk : {c : D.Crossing | D.oddOver c ≠
      if M.inside c = true then target D h c else target D h' c}.ncard using Nat.strong_induction_on
    generalizing D D' with
  | _ k ih' =>
  by_cases hb : ∃ c, D.oddOver c ≠ if M.inside c = true then target D h c else target D h' c
  swap
  · exact value_eq_of_stacked hκ hz M hD hD' hcurl hm hj hm' h21 h2m hl21 hl2m hL hL' hfit h21'
      h2m' hturn hfit' fun c => by
        by_contra hne
        exact hb ⟨c, hne⟩
  obtain ⟨c, hc⟩ := hb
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
  have eSw : value κ a z δ (switch D c) = value κ a z δ (switch D' (M.crossing c)) :=
    ih' _ hlt (D := D.crossingChange c) (D' := D'.crossingChange (M.crossing c))
      (M.crossingChange c) (switch_isPlanar hD c) (switch_isPlanar hD' _)
      (fun x hx => hcurl x hx) hn hj hturn h zone (hL.crossingChange c) h' zone'
      (hL'.crossingChange c) rfl
  by_cases hce : M.cutDisc.IsEnd c
  · obtain ⟨o⟩ := D.nonempty_orientation
    obtain ⟨o', ho'⟩ := M.exists_carries o
    rw [value_switch_of_isCurlAt hκ hz hD (hcurl c hce) o,
      value_switch_of_isCurlAt hκ hz hD' (M.isCurlAt_crossing (hcurl c hce)) o',
      M.sign_crossing ho'] at eSw
    exact (Units.mul_right_inj _).1 eSw
  have eRes : ∀ b, value κ a z δ (D.resolve c b) =
      value κ a z δ (D'.resolve (M.crossing c) b) := fun b =>
    ih _ (by have := Fin.pos c; show D.numCrossings - 1 < n; omega) (M.resolve hce b)
      (hD.resolve c b) (hD'.resolve (M.crossing c) b) (hcurl.resolve hce b) rfl
  rw [(good hκ hz D.numCrossings).skein hκ exists_isStacking _ D hD rfl le_rfl c,
    (good hκ hz D'.numCrossings).skein hκ exists_isStacking _ D' hD' rfl le_rfl (M.crossing c),
    eSw, eRes false, eRes true]

end KauffmanDescent

end LinkPoly
