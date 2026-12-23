/-
Fingers one inside the other bring a pocket to a marked face.
-/
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Cover
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Fingers
import Canon.Lemmas.FurtherProofs.BorderedSlides.Proofs.AlphaSites.Poke

/-!
# Fingers one inside the other

An edge of the face before a pocket is pushed into the pocket and on into its bigon.  Inside the
finger there is a new pocket, and the face before it is the one behind the edge.  So the pocket
comes nearer to the marked faces, until it is a gate.

## Main definitions

* `FurtherProofs.BorderedSlides.IsPocketClass`: what is needed of the maps.

## Main results

* `FurtherProofs.BorderedSlides.IsPocket.double`: the new pocket.
* `FurtherProofs.BorderedSlides.IsPocketClass.exists_isGate`: the gate.
-/

noncomputable section

open Function Canon.Floer.Heegaard Canon.Floer.Heegaard.SquareMap Sutured.Nice

namespace FurtherProofs.BorderedSlides

attribute [local implicit_reducible] SquareMap.push LineMap.poke

/-- A class of maps: an edge off a pocket may be pushed into it and on into its bigon, with the new
pocket inside the finger. -/
structure IsPocketClass (P : ∀ L : LineMap, L.toMap.Dart → Prop) : Prop where
  /-- Every face is reached from the marked ones. -/
  isCoveredAcross : ∀ {L t}, P L t → L.IsCoveredAcross
  /-- The alpha lines are fixed. -/
  fixedA : ∀ {L t}, P L t → ∀ x, L.fixedA x
  /-- The two sides of a beta line are fixed together. -/
  fixedB_fB : ∀ {L t}, P L t → ∀ x, L.fixedB (L.toMap.fB x) ↔ L.fixedB x
  /-- Two fingers make a new pocket. -/
  double : ∀ {L t}, P L t → IsPocket L t → ∀ {s a : L.toMap.Dart}
    (h₁ : L.toMap.CanPush s fun _ : Fin 1 => a) {e : Bool}
    (h₂ : (poked h₁).CanPush (tipDart h₁ e false) fun _ : Fin 1 => .inl (L.toMap.sB t)),
      L.toMap.SameFace s a → (a = L.toMap.fA t ∨ a = L.toMap.sA (L.toMap.fA t)) →
      (poked h₁).SameFace (tipDart h₁ e false) (.inl (L.toMap.sB t)) → ¬ L.fixedB s →
      s ∉ gate L.toMap t → L.toMap.fB s ∉ gate L.toMap t →
        P ((L.poke h₁).poke h₂) (.inl (tipDart h₁ e true))

namespace IsPocket

variable {L : LineMap} {t : L.toMap.Dart} (hg : IsPocket L t)
include hg

/-- The face before a pocket is another one. -/
theorem fA_notMem_gate : L.toMap.fA t ∉ gate L.toMap t := by
  obtain ⟨c, hc, hu, ht⟩ := hg.exists_line
  have ht' : L.toMap.fA t ∉ c := mt hc.fA_mem.1 ht
  rintro (h | h | h | h | h | h)
  · exact fA_ne t h
  · exact L.toMap.sA_ne_fA t h.symm
  · exact ht' (h ▸ hu)
  · exact ht' (h ▸ hc.sA_mem.2 hu)
  · exact ht' (h ▸ hc.fA_mem.2 hu)
  · exact ht' (Set.mem_singleton_iff.1 h ▸ hc.sA_mem.2 (hc.fA_mem.2 hu))

variable {s a : L.toMap.Dart} (h₁ : L.toMap.CanPush s fun _ : Fin 1 => a)
  (ha : a = L.toMap.fA t ∨ a = L.toMap.sA (L.toMap.fA t))

omit hg in
include ha in
/-- The edge between a pocket and the face before it is not on the second line. -/
theorem notMem_line {c : Set L.toMap.Dart} (hc : IsFreeLine L c) (ht : t ∉ c) : a ∉ c := by
  rcases ha with rfl | rfl <;> simpa [hc.sA_mem, hc.fA_mem] using ht

include ha in
/-- The ends of the edge between a pocket and the face before it. -/
theorem alphaEnd_mem_gate_iff (i : Fin 1) (e f : Bool) :
    alphaEnd (fun _ : Fin 1 => a) (i, e, f) ∈ gate L.toMap t ↔ f = true := by
  have h1 := hg.fA_notMem_gate
  have h2 : L.toMap.sA (L.toMap.fA t) ∉ gate L.toMap t := mt sA_mem_gate.1 h1
  have h3 : t ∈ gate L.toMap t := .inl rfl
  have h4 : L.toMap.sA t ∈ gate L.toMap t := .inr (.inl rfl)
  rcases ha with rfl | rfl <;> cases e <;> cases f <;>
    simp [alphaEnd, h1, h2, h3, h4, ← L.toMap.sA_fA]

variable (hs : s ∉ gate L.toMap t) (hs' : L.toMap.fB s ∉ gate L.toMap t)

include ha hs hs' in
/-- In the pocket the tip of the finger meets the darts of the pocket only. -/
theorem mem_gate_of_sameFace {e : Bool} {x : L.toMap.Dart}
    (hx : (poked h₁).SameFace (tipDart h₁ e false) (.inl x)) : x ∈ gate L.toMap t := by
  suffices key : ∀ z, (poked h₁).SameFace (tipDart h₁ e false) z →
      Sum.elim (· ∈ gate L.toMap t) (fun q => q.2.2 = (true, false)) z from key _ hx
  intro z hz
  induction hz with
  | refl => rfl
  | @tail z w _ hzw ih =>
    rcases z with x | ⟨i, e, f, k⟩
    · rcases hzw with rfl | rfl
      · by_cases hr : ∃ q, alphaEnd (fun _ : Fin 1 => a) q = x
        · obtain ⟨⟨i, e, f⟩, rfl⟩ := hr
          obtain rfl := (hg.alphaEnd_mem_gate_iff ha i e f).1 ih
          rw [push_sA_alphaEnd h₁]
          rfl
        · rw [push_sA_inl h₁ hr]
          exact sA_mem_gate.2 ih
      · rw [push_sB_inl h₁ (hg.not_betaEnd_of_notMem hs hs' ih)]
        exact hg.sB_mem_gate.2 ih
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (show (f, k) = (true, false) from ih)
      obtain rfl := Fin.fin_one_eq_zero i
      rcases hzw with rfl | rfl
      · exact (hg.alphaEnd_mem_gate_iff ha 0 e true).2 rfl
      · rw [sB_tipDart h₁ e false]
        rfl

include ha hs hs' in
/-- In the pocket the tip of the finger meets the second line. -/
theorem sameFace_tipDart (e : Bool) :
    (poked h₁).SameFace (tipDart h₁ e false) (.inl (L.toMap.sB t)) := by
  have h2 : ¬ ∃ q, alphaEnd (fun _ : Fin 1 => a) q = L.toMap.sB t := by
    obtain ⟨c, hc, hu, ht⟩ := hg.exists_line
    rintro ⟨q, hq⟩
    exact notMem_line ha hc ht ((hc.alphaEnd_mem q).1 (hq ▸ hu))
  have hB : ∀ x ∈ gate L.toMap t, (poked h₁).sB (.inl x) = .inl (L.toMap.sB x) := fun x hx =>
    push_sB_inl h₁ (hg.not_betaEnd_of_notMem hs hs' hx)
  have h3 : (poked h₁).SameFace (.inl t) (.inl (L.toMap.sB t)) :=
    hB t (.inl rfl) ▸ sameFace_sB _
  have h4 : (poked h₁).SameFace (.inl (L.toMap.sA t)) (.inl (L.toMap.sB t)) := by
    refine (hB (L.toMap.sA t) (.inr (.inl rfl)) ▸ sameFace_sB _).trans ?_
    rw [hg.square, ← push_sA_inl h₁ h2]
    exact (sameFace_sA _).symm
  have h5 : alphaEnd (fun _ : Fin 1 => a) (0, e, true) = t ∨
      alphaEnd (fun _ : Fin 1 => a) (0, e, true) = L.toMap.sA t := by
    rcases ha with rfl | rfl <;> cases e <;> simp [alphaEnd, ← L.toMap.sA_fA]
  refine (sameFace_sA (M := poked h₁) (tipDart h₁ e false)).trans ?_
  rw [sA_tipDart_outer]
  rcases h5 with h5 | h5 <;> rw [h5]
  exacts [h3, h4]

include ha in
/-- **Two fingers make a new pocket** inside them. -/
theorem double {e : Bool}
    (h₂ : (poked h₁).CanPush (tipDart h₁ e false) fun _ : Fin 1 => .inl (L.toMap.sB t)) :
    IsPocket ((L.poke h₁).poke h₂) (.inl (tipDart h₁ e true)) where
  toHasTip := hasTip_of_fingers h₁ h₂
  not_marked := id
  not_marked_tip := by
    rw [show ((L.poke h₁).poke h₂).toMap.sB _ = _ from sB_of_fingers h₁ h₂]
    exact id
  exists_line := by
    obtain ⟨c, hc, hu, ht⟩ := hg.exists_line
    refine ⟨_, (hc.poke h₁).poke h₂, ?_, notMem_line ha hc ht⟩
    rw [show ((L.poke h₁).poke h₂).toMap.sB _ = _ from sB_of_fingers h₁ h₂]
    exact hu

include hs hs' in
/-- Nearer to the marked faces than the pushed edge the two fingers change nothing. -/
theorem reachAcross_double (hA : ∀ x, L.fixedA x) (hsa : L.toMap.SameFace s a) {e : Bool}
    (h₂ : (poked h₁).CanPush (tipDart h₁ e false) fun _ : Fin 1 => .inl (L.toMap.sB t))
    (hd : (poked h₁).SameFace (tipDart h₁ e false) (.inl (L.toMap.sB t)))
    {k : ℕ} {x : hg.lines.toMap.Dart} (hx : hg.lines.ReachAcross k x)
    (hk : k < hg.lines.distAcross s) (hxg : x ∉ gate L.toMap t) :
    (hg.double h₁ ha h₂).lines.ReachAcross k (.inl (.inl x)) := by
  induction hx with
  | marked hm => exact .marked (.inl (hm.resolve_right hxg))
  | @face k x y hx hxy ih =>
    have hxg' := mt (hg.mem_gate_iff hxy).1 hxg
    refine (ih hk hxg').face (sameFace_inl_of_not_sameFace h₂ hd (fun hf => ?_)
      (sameFace_inl_of_not_sameFace h₁ hsa (fun hf => ?_) hxy))
    · exact hxg' (hg.mem_gate_of_sameFace h₁ ha hs hs' hf)
    · exact ((LineMap.ReachAcross.distAcross_le (L := hg.lines) hx).trans_lt hk).ne
        (LineMap.distAcross_congr (L := hg.lines) hf).symm
  | crossA _ hf => exact absurd (hA _) hf
  | @crossB k x _ hf ih =>
    obtain ⟨hf, hf'⟩ := not_or.1 hf
    exact (ih (by omega) (not_or.1 hf').1).crossB (not_or.2 ⟨hf, not_or.2
      ⟨inl_inl_notMem_gate h₁ h₂ x, inl_inl_notMem_gate h₁ h₂ (L.toMap.fB x)⟩⟩)

end IsPocket

/-- **The pocket becomes a gate.** -/
theorem IsPocketClass.exists_isGate {P : ∀ L : LineMap, L.toMap.Dart → Prop}
    (hP : IsPocketClass P) {L : LineMap} {t : L.toMap.Dart} (hL : P L t) (hg : IsPocket L t) :
    ∃ L' t', P L' t' ∧ IsGate L' t' := by
  suffices key : ∀ d, ∀ {L : LineMap} {t : L.toMap.Dart}, P L t → ∀ hg : IsPocket L t,
      hg.lines.distAcross (L.toMap.fA t) < d → ∃ L' t', P L' t' ∧ IsGate L' t' from
    key _ hL hg (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => exact fun _ _ hd => absurd hd (Nat.not_lt_zero _)
  | succ d ih =>
    intro L t hL hg hd
    have hA := hP.fixedA hL
    by_cases hm : L.toMap.marked (L.toMap.fA t)
    · exact ⟨L, t, hL, ⟨hg, hm⟩⟩
    obtain ⟨s, hs', hc⟩ := LineMap.exists_cross
      (hg.isCoveredAcross (hP.isCoveredAcross hL) hA (hP.fixedB_fB hL))
      (fun z => iff_of_true (hA _) (hA z)) (hg.fixedB_fB (hP.fixedB_fB hL))
      (x := L.toMap.fA t) (not_or.2 ⟨hm, hg.fA_notMem_gate⟩)
    have hs : L.toMap.SameFace (L.toMap.fA t) s := hs'
    obtain ⟨hfree, hsd⟩ := hc.resolve_left fun h => h.1 (hA s)
    obtain ⟨hf, hf'⟩ := not_or.1 hfree
    obtain ⟨hsg, hsg'⟩ := not_or.1 hf'
    obtain ⟨a, ha, hsa, hp⟩ : ∃ a, (a = L.toMap.fA t ∨ a = L.toMap.sA (L.toMap.fA t)) ∧
        L.toMap.SameFace s a ∧ L.toMap.parity a = !L.toMap.parity s := by
      by_cases hp : L.toMap.parity (L.toMap.fA t) = !L.toMap.parity s
      · exact ⟨_, .inl rfl, hs.symm, hp⟩
      · refine ⟨_, .inr rfl, sameFace_sA_right.2 hs.symm, ?_⟩
        rw [L.toMap.parity_sA]
        exact congrArg (!·) (Bool.not_eq_not.1 hp)
    have h₁ : L.toMap.CanPush s fun _ : Fin 1 => a :=
      { parity_eq := fun _ => hp
        separated := fun i j hij => absurd (Fin.ext (by omega)) hij
        not_marked := fun h => hm (hs.marked_iff.2 h)
        not_marked_near := fun _ h => hm ((hs.trans hsa).marked_iff.2 h)
        not_marked_far := fun i => i.elim0 }
    obtain ⟨e, he⟩ : ∃ e, (poked h₁).parity (.inl (L.toMap.sB t)) =
        !(poked h₁).parity (tipDart h₁ e false) := by
      refine ⟨xor (L.toMap.parity s) (L.toMap.parity (L.toMap.sB t)), ?_⟩
      show L.toMap.parity (L.toMap.sB t) = !xor (xor (xor (L.toMap.parity s) _) true) false
      cases L.toMap.parity s <;> cases L.toMap.parity (L.toMap.sB t) <;> rfl
    have hd' := hg.sameFace_tipDart h₁ ha hsg hsg' e
    have h₂ : (poked h₁).CanPush (tipDart h₁ e false) fun _ : Fin 1 => .inl (L.toMap.sB t) :=
      { parity_eq := fun _ => he
        separated := fun i j hij => absurd (Fin.ext (by omega)) hij
        not_marked := fun h => hg.not_marked_of_mem (.inr (.inr (.inl rfl))) (hd'.marked_iff.1 h)
        not_marked_near := fun _ h => hg.not_marked_of_mem (.inr (.inr (.inl rfl))) h
        not_marked_far := fun i => i.elim0 }
    refine ih (hP.double hL hg h₁ h₂ hsa ha hd' hf hsg hsg') (hg.double h₁ ha h₂) ?_
    have hz : hg.lines.toMap.SameFace (L.toMap.fB s) (betaEnd s (e, true)) :=
      sameFace_betaEnd (M := L.toMap) e true
    have hds : hg.lines.distAcross (L.toMap.fB s) + 1 = hg.lines.distAcross s :=
      hsd.trans (LineMap.distAcross_congr (L := hg.lines) hs')
    have hr := hg.reachAcross_double h₁ ha hsg hsg' hA hsa h₂ hd'
      (((hg.isCoveredAcross (hP.isCoveredAcross hL) hA (hP.fixedB_fB hL)).reach _).face hz)
      (by omega) (mt (hg.mem_gate_iff hz).2 hsg')
    have hf : (poked h₂).SameFace (.inl (.inl (betaEnd s (e, true))))
        ((poked h₂).fA (.inl (tipDart h₁ e true))) :=
      sB_fA_of_fingers h₁ h₂ ▸ (sameFace_sB _).symm
    exact (LineMap.ReachAcross.distAcross_le (hr.face hf)).trans_lt
      (Nat.lt_of_succ_lt_succ (hsd.trans_lt hd))

end FurtherProofs.BorderedSlides
