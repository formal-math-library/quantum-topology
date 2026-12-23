/-
Every virtual link has a diagram each of whose components meets a classical crossing.
-/
import Canon.Lemmas.Diagram.ConnectSum
import Canon.Lemmas.Diagram.PlaneExamples
import Canon.Lemmas.FurtherTheory.Sawollek
import Canon.Lemmas.FurtherTheory.SawollekSplit

/-!
# Diagrams in which every component meets a classical crossing

A component without classical crossings gets a classical curl: a loop through a split sum, a
component of virtual crossings on one of its arcs.  So every virtual link has a diagram on which
`(-1) ^ w det (M - P)` is Sawollek's polynomial, and the extension by zero is the only invariant
one.

## Main results

* `FurtherTheory.Sawollek.exists_equivalent_numCrossingFreeComponents_eq_zero`: the diagram.
* `FurtherTheory.Sawollek.eq_sawollekPolynomial_of_invariant`: uniqueness of the extension.
-/

open Diagram Reidemeister Virtual Virtual.Witnesses Virtual.Alexander

namespace FurtherTheory.Sawollek

/-! ### Invariant sets of permutations with points skipped -/

section Skip

variable {α : Type*} [DecidableEq α] {σ : Equiv.Perm α}

/-- A set that a skipping preserves comes from a preserved set that may contain skipped points. -/
theorem exists_mapsTo_of_skipList {l : List α} :
    l.Nodup → ∀ T : Finset α, T.Nonempty → (∀ p ∈ T, p ∉ l) →
      (∀ p ∈ T, skipList σ l p ∈ T) →
      ∃ U : Finset α, T ⊆ U ∧ (∀ p ∈ U, p ∈ T ∨ p ∈ l) ∧ ∀ p ∈ U, σ p ∈ U := by
  induction l with
  | nil => exact fun _ T _ _ h => ⟨T, subset_rfl, fun p hp => .inl hp, h⟩
  | cons q l ih =>
    intro hnd T hne hdis hT
    obtain ⟨hq, hl⟩ := List.nodup_cons.1 hnd
    set τ := skipList σ l with hτ
    have hTq : ∀ p ∈ T, p ≠ q := fun p hp e => hdis p hp (e ▸ List.mem_cons_self)
    by_cases hex : ∃ p ∈ T, τ p = q
    · obtain ⟨p₀, hp₀, hp₀q⟩ := hex
      have hτq : τ q ∈ T := by
        have := hT p₀ hp₀
        rwa [skipList, skipPoint_apply_of_eq _ hp₀q] at this
      obtain ⟨U, hU₁, hU₂, hU₃⟩ := ih hl (insert q T) (Finset.insert_nonempty q T)
        (fun p hp => by
          rcases Finset.mem_insert.1 hp with rfl | hp
          · exact hq
          · exact fun h => hdis p hp (List.mem_cons_of_mem q h))
        (fun p hp => by
          rcases Finset.mem_insert.1 hp with rfl | hp
          · exact Finset.mem_insert_of_mem hτq
          · by_cases hpq : τ p = q
            · exact Finset.mem_insert.2 (.inl hpq)
            · have := hT p hp
              rw [skipList, skipPoint_apply_of_ne _ hpq (hTq p hp)] at this
              exact Finset.mem_insert_of_mem this)
      refine ⟨U, (Finset.subset_insert q T).trans hU₁, fun p hp => ?_, hU₃⟩
      rcases hU₂ p hp with h | h
      · rcases Finset.mem_insert.1 h with rfl | h
        · exact .inr List.mem_cons_self
        · exact .inl h
      · exact .inr (List.mem_cons_of_mem q h)
    · obtain ⟨U, hU₁, hU₂, hU₃⟩ := ih hl T hne
        (fun p hp h => hdis p hp (List.mem_cons_of_mem q h))
        (fun p hp => by
          have := hT p hp
          rwa [skipList, skipPoint_apply_of_ne _ (fun e => hex ⟨p, hp, e⟩) (hTq p hp)] at this)
      exact ⟨U, hU₁, fun p hp => (hU₂ p hp).imp_right (List.mem_cons_of_mem q), hU₃⟩

/-- A component that closes up while skipping consists of skipped points. -/
theorem exists_mapsTo_of_skipCount {l : List α} (hnd : l.Nodup) (h : 0 < skipCount σ l) :
    ∃ S : Finset α, S.Nonempty ∧ (∀ p ∈ S, p ∈ l) ∧ ∀ p ∈ S, σ p ∈ S := by
  induction l with
  | nil => simp [skipCount] at h
  | cons q l ih =>
    obtain ⟨hq, hl⟩ := List.nodup_cons.1 hnd
    by_cases hfix : skipList σ l q = q
    · obtain ⟨U, hU₁, hU₂, hU₃⟩ := exists_mapsTo_of_skipList (σ := σ) hl {q}
        (Finset.singleton_nonempty q) (fun p hp => by rwa [Finset.mem_singleton.1 hp])
        (fun p hp => by rw [Finset.mem_singleton.1 hp, hfix]; exact Finset.mem_singleton_self q)
      refine ⟨U, ⟨q, hU₁ (Finset.mem_singleton_self q)⟩, fun p hp => ?_, hU₃⟩
      rcases hU₂ p hp with h' | h'
      · exact (Finset.mem_singleton.1 h') ▸ List.mem_cons_self
      · exact List.mem_cons_of_mem q h'
    · obtain ⟨S, hS, hS', hS''⟩ := ih hl (by rwa [skipCount, if_neg hfix, add_zero] at h)
      exact ⟨S, hS, fun p hp => List.mem_cons_of_mem q (hS' p hp), hS''⟩

omit [DecidableEq α] in
/-- A finite set that a permutation preserves is preserved by its inverse. -/
theorem symm_mem_of_mapsTo {S : Finset α} (h : ∀ p ∈ S, σ p ∈ S) {p : α} (hp : p ∈ S) :
    σ.symm p ∈ S := by
  obtain ⟨r, hr, hrp⟩ := Finset.surj_on_of_inj_on_of_card_le (fun r _ => σ r) h
    (fun _ _ _ _ e => σ.injective e) le_rfl p hp
  rwa [hrp, Equiv.symm_apply_apply]

/-- Skipping keeps a preserved set. -/
theorem skipList_mem_of_mapsTo {T : Finset α} (hT : ∀ p ∈ T, σ p ∈ T) (l : List α) :
    ∀ p ∈ T, skipList σ l p ∈ T := by
  induction l with
  | nil => exact hT
  | cons q l ih =>
    intro p hp
    rw [skipList]
    by_cases hpq : p = q
    · rw [hpq, skipPoint_self]; exact hpq ▸ hp
    by_cases hτ : skipList σ l p = q
    · rw [skipPoint_apply_of_eq _ hτ]
      exact ih q (hτ ▸ ih p hp)
    · rw [skipPoint_apply_of_ne _ hτ hpq]
      exact ih p hp

end Skip

/-! ### A curl on an arc -/

section Curl

variable (X : OrientedDiagram) (a : X.code.Dart) (ha : X.orientation.out a = true)

/-- The code of a circle with one curl. -/
abbrev curlCode : PD := Example.kinkCode false

/-- The dart at which the curl is cut. -/
abbrev curlDart : curlCode.Dart := (⟨0, Nat.one_pos⟩, 1)

/-- The diagram with a classical curl on the arc that leaves at the dart `a`. -/
def addCurl : OrientedDiagram where
  code := X.code.connectSum a curlCode curlDart
  isVirtual := Fin.addCases X.isVirtual fun _ => false
  oddOver_of_isVirtual c := by
    revert c
    refine Fin.addCases (fun c h => ?_) fun c h => ?_
    · rw [Fin.addCases_left] at h
      exact (PD.connectSum_isOver_sumInl (a := a) (b := curlDart) (c, 1)).trans
        (X.oddOver_of_isVirtual c h)
    · rw [Fin.addCases_right] at h
      exact absurd h Bool.false_ne_true
  orientation := X.orientation.connectSum (Example.kinkCodeOrientation false) ha

/-- An old crossing in the diagram with the curl. -/
def oldCrossing (c : X.code.Crossing) : (addCurl X a ha).code.Crossing := Fin.castAdd 1 c

/-- The crossing of the curl. -/
def curlCrossing : (addCurl X a ha).code.Crossing := Fin.natAdd X.code.numCrossings ⟨0, Nat.one_pos⟩

/-- The kinds of the old crossings. -/
theorem isVirtual_oldCrossing (c : X.code.Crossing) :
    (addCurl X a ha).isVirtual (oldCrossing X a ha c) = X.isVirtual c := by
  show Fin.addCases (n := curlCode.numCrossings) (motive := fun _ => Bool) X.isVirtual
    (fun _ => false) (Fin.castAdd curlCode.numCrossings c) = _
  exact Fin.addCases_left c

/-- The curl is classical. -/
theorem isVirtual_curlCrossing : (addCurl X a ha).isVirtual (curlCrossing X a ha) = false := by
  show Fin.addCases (n := curlCode.numCrossings) (motive := fun _ => Bool) X.isVirtual
    (fun _ => false) (Fin.natAdd _ _) = _
  exact Fin.addCases_right _

/-- Old crossings are not the curl. -/
theorem oldCrossing_ne (c : X.code.Crossing) : oldCrossing X a ha c ≠ curlCrossing X a ha :=
  fun h => by
    have := congrArg Fin.val h
    simp [oldCrossing, curlCrossing] at this
    omega

/-- A crossing is old or the curl. -/
theorem eq_oldCrossing_or_curl (u : (addCurl X a ha).code.Crossing) :
    (∃ c, u = oldCrossing X a ha c) ∨ u = curlCrossing X a ha := by
  revert u
  exact Fin.addCases (fun c => .inl ⟨c, rfl⟩) fun z =>
    .inr (congrArg (Fin.natAdd X.code.numCrossings) (Subsingleton.elim (α := Fin 1) z _))

/-- An old dart in the diagram with the curl. -/
def oldDart (d : X.code.Dart) : (addCurl X a ha).code.Dart := (oldCrossing X a ha d.1, d.2)

/-- A dart at the curl. -/
def newDart (i : ZMod 4) : (addCurl X a ha).code.Dart := (curlCrossing X a ha, i)

/-- Different old darts stay different. -/
theorem oldDart_injective : Function.Injective (oldDart X a ha) :=
  PD.sumInl_injective (a := a) (b := curlDart)

/-- Old darts are not at the curl. -/
theorem oldDart_ne (d : X.code.Dart) (i : ZMod 4) : oldDart X a ha d ≠ newDart X a ha i :=
  PD.sumInl_ne_sumInr (a := a) (b := curlDart) d (⟨0, Nat.one_pos⟩, i)

/-- The five kinds of arcs of the diagram with the curl. -/
theorem edge_addCurl :
    (addCurl X a ha).code.edge (oldDart X a ha a) = newDart X a ha 0 ∧
      (addCurl X a ha).code.edge (newDart X a ha 0) = oldDart X a ha a ∧
      (addCurl X a ha).code.edge (oldDart X a ha (X.code.edge a)) = newDart X a ha 1 ∧
      (addCurl X a ha).code.edge (newDart X a ha 1) = oldDart X a ha (X.code.edge a) ∧
      (addCurl X a ha).code.edge (newDart X a ha 2) = newDart X a ha 3 ∧
      ∀ d, d ≠ a → d ≠ X.code.edge a →
        (addCurl X a ha).code.edge (oldDart X a ha d) = oldDart X a ha (X.code.edge d) :=
  ⟨PD.connectSum_edge_sumInl_self (a := a) (b := curlDart),
    PD.connectSum_edge_sumInr_edge (a := a) (b := curlDart),
    PD.connectSum_edge_sumInl_edge (a := a) (b := curlDart),
    PD.connectSum_edge_sumInr_self (a := a) (b := curlDart),
    PD.connectSum_edge_sumInr_of_ne (a := a) (b := curlDart) (d := (⟨0, Nat.one_pos⟩, 2))
      (by decide) (by decide),
    fun _ h₁ h₂ => PD.connectSum_edge_sumInl_of_ne h₁ h₂⟩

/-- Directions and levels at old darts. -/
theorem out_isOver_oldDart (d : X.code.Dart) :
    (addCurl X a ha).orientation.out (oldDart X a ha d) = X.orientation.out d ∧
      (addCurl X a ha).code.isOver (oldDart X a ha d) = X.code.isOver d :=
  ⟨PD.Orientation.connectSum_out_sumInl (h := ha) d, PD.connectSum_isOver_sumInl d⟩

/-- Erasing the curl gives the arcs back and closes nothing up. -/
theorem straightened_addCurl :
    (∀ d, (addCurl X a ha).code.straightened [curlCrossing X a ha] (oldDart X a ha d) =
        oldDart X a ha (X.code.edge d)) ∧
      (addCurl X a ha).code.closedStrands [curlCrossing X a ha] = 0 := by
  obtain ⟨hia, h0, hie, h1, h2, hold⟩ := edge_addCurl X a ha
  have h3 : (addCurl X a ha).code.edge (newDart X a ha 3) = newDart X a ha 2 := by
    rw [← h2, PD.edge_edge]
  set E := (addCurl X a ha).code.edge with hE
  set ι := oldDart X a ha with hι
  set n := newDart X a ha with hn
  have hne := oldDart_ne X a ha
  have hnn : ∀ i j : ZMod 4, i ≠ j → n i ≠ n j := fun i j h e => h (congrArg Prod.snd e)
  have t₁ : ∀ d, detach E (n 0) (n 2) (ι d) =
      if d = a then n 3 else if d = X.code.edge a then n 1 else ι (X.code.edge d) := fun d => by
    rw [detach, h2, Equiv.swap_apply_of_ne_of_ne (hne d 0) (hne d 3)]
    split_ifs with e₁ e₂
    · rw [e₁, hia, Equiv.swap_apply_left]
    · rw [e₂, hie, Equiv.swap_apply_of_ne_of_ne (hnn 1 0 (by decide)) (hnn 1 3 (by decide))]
    · rw [hold d e₁ e₂, Equiv.swap_apply_of_ne_of_ne (hne _ 0) (hne _ 3)]
  have t₂ : detach E (n 0) (n 2) (n 1) = ι (X.code.edge a) := by
    rw [detach, h2, Equiv.swap_apply_of_ne_of_ne (hnn 1 0 (by decide)) (hnn 1 3 (by decide)), h1,
      Equiv.swap_apply_of_ne_of_ne (hne _ 0) (hne _ 3)]
  have t₃ : detach E (n 0) (n 2) (n 3) = ι a := by
    rw [detach, h2, Equiv.swap_apply_right, h0,
      Equiv.swap_apply_of_ne_of_ne (hne _ 0) (hne _ 3)]
  refine ⟨fun d => ?_, ?_⟩
  · show detach (detach E (n 0) (n 2)) (n 1) (n 3) (ι d) = _
    have hinj : Function.Injective ι := oldDart_injective X a ha
    rw [detach, t₃]
    by_cases e₁ : d = a
    · rw [e₁, Equiv.swap_apply_right, t₂, Equiv.swap_apply_of_ne_of_ne (hne _ 1)
        (hinj.ne (X.code.edge_ne a))]
    rw [Equiv.swap_apply_of_ne_of_ne (hne d 1) (hinj.ne e₁), t₁, if_neg e₁]
    split_ifs with e₂
    · rw [Equiv.swap_apply_left, e₂, PD.edge_edge]
    · refine Equiv.swap_apply_of_ne_of_ne (hne _ 1) (hinj.ne fun h => e₂ ?_)
      rw [← h, PD.edge_edge]
  · show 0 + (if E (n 0) = n 2 then 1 else 0) +
      (if detach E (n 0) (n 2) (n 1) = n 3 then 1 else 0) = 0
    rw [h0, t₂, if_neg (hne _ 2), if_neg (hne _ 3)]

/-- The diagram with the curl differs by a first move. -/
theorem addsCurl_addCurl : OrientedDiagram.AddsCurl false X (addCurl X a ha) := by
  obtain ⟨hs, hc⟩ := straightened_addCurl X a ha
  obtain ⟨-, -, -, -, h2, -⟩ := edge_addCurl X a ha
  refine ⟨newDart X a ha 2, h2, isVirtual_curlCrossing X a ha, ?_, oldCrossing X a ha, fun _ => 0,
    fun _ _ h => Fin.castAdd_injective _ _ h, fun u => ?_, fun c i => ?_,
    isVirtual_oldCrossing X a ha, fun c i _ => ?_, fun c i => ?_⟩
  · show X.code.loops = X.code.loops + 0 +
      (addCurl X a ha).code.closedStrands [curlCrossing X a ha]
    rw [hc]
    rfl
  · rw [List.mem_singleton]
    refine ⟨fun h z e => oldCrossing_ne X a ha z (e.trans h), fun h => ?_⟩
    rcases eq_oldCrossing_or_curl X a ha u with ⟨c, rfl⟩ | hu
    · exact absurd rfl (h c)
    · exact hu
  · simp only [add_zero]
    exact hs (c, i)
  · simp only [add_zero]
    exact (out_isOver_oldDart X a ha (c, i)).2
  · simp only [add_zero]
    exact (out_isOver_oldDart X a ha (c, i)).1

/-- A curl on a component of virtual crossings alone leaves fewer components without classical
crossings. -/
theorem numCrossingFreeComponents_addCurl_lt {S : Finset (X.code.Crossing × Bool)}
    (hS : ∀ p ∈ S, (gaussOfPD X.code X.orientation).nxt p ∈ S)
    (hSv : ∀ p ∈ S, X.isVirtual p.1 = true) {p₀ : X.code.Crossing × Bool} (hp₀ : p₀ ∈ S)
    (hap : pdOutDart X.code X.orientation p₀ = a) :
    (addCurl X a ha).numCrossingFreeComponents < X.numCrossingFreeComponents := by
  classical
  obtain ⟨hs, hc⟩ := straightened_addCurl X a ha
  set G := gaussOfPD X.code X.orientation with hG
  set Q := addCurl X a ha with hQ
  set G' := gaussOfPD Q.code Q.orientation with hG'
  set x := curlCrossing X a ha with hx
  set f := oldCrossing X a ha with hf
  set ι : X.code.Crossing × Bool → Q.code.Crossing × Bool := fun p => (f p.1, p.2) with hι
  have hover : ∀ c i, Q.code.isOver (f c, i + 0) = X.code.isOver (c, i) := fun c i => by
    rw [add_zero]; exact (out_isOver_oldDart X a ha (c, i)).2
  have hdir : ∀ c i, Q.orientation.out (f c, i + 0) = X.orientation.out (c, i) := fun c i => by
    rw [add_zero]; exact (out_isOver_oldDart X a ha (c, i)).1
  have hedge : ∀ c i, Q.code.straightened [x] (f c, i + 0) =
      (f (X.code.edge (c, i)).1, (X.code.edge (c, i)).2 + 0) := fun c i => by
    rw [add_zero, add_zero]; exact hs (c, i)
  have hskip : ∀ p, (G'.kill x).nxt (ι p) = ι (G.nxt p) := fun p => by
    have h := killList_nxt_relabelPassage (f := f) (r := fun _ => 0) hedge hdir p
    have hr : ∀ q, relabelPassage (Q := Q.code) X.orientation f (fun _ => 0) q = ι q :=
      fun q => relabelPassage_of_isOver (hover q.1) q.2
    rw [hr, hr] at h
    exact h
  set T : Finset (Q.code.Crossing × Bool) := S.image ι ∪ {(x, false), (x, true)} with hT
  have hxT : ∀ q : Q.code.Crossing × Bool, q.1 = x → q ∈ T := by
    rintro ⟨c, _ | _⟩ rfl <;> simp [hT]
  have hιT : ∀ p ∈ S, ι p ∈ T := fun p hp =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem ι hp)
  have hιinj : Function.Injective ι := fun p q h => by
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
    exact Prod.ext (Fin.castAdd_injective _ _ h₁) h₂
  have hιx : ∀ p, (ι p).1 ≠ x := fun p => oldCrossing_ne X a ha p.1
  have hxx : ((x, false) : Q.code.Crossing × Bool) ≠ (x, true) := by simp
  have hkill : ∀ p, (G'.nxt (ι p)).1 ≠ x → G'.nxt (ι p) = ι (G.nxt p) := fun p h => by
    rw [← hskip p]
    show _ = skipTwo G'.nxt (x, false) (x, true) (ι p)
    rw [skipTwo_apply _ hxx (fun e => hιx p (congrArg Prod.fst e))
      (fun e => hιx p (congrArg Prod.fst e)),
      if_pos ⟨fun e => h (congrArg Prod.fst e), fun e => h (congrArg Prod.fst e)⟩]
  have hinto : ∀ p, (G'.nxt (ι p)).1 = x → p = p₀ := fun p h => by
    have hd := out_pdOutDart X.code X.orientation p
    have hpd : pdPassage Q.code (oldDart X a ha (pdOutDart X.code X.orientation p)) = ι p := by
      refine Prod.ext (congrArg f (congrArg Prod.fst
        (pdPassage_pdOutDart X.code X.orientation p))) ?_
      exact ((out_isOver_oldDart X a ha _).2).trans
        (congrArg Prod.snd (pdPassage_pdOutDart X.code X.orientation p))
    rw [← hpd, gaussOfPD_nxt_pdPassage _ _ _ ((out_isOver_oldDart X a ha _).1.trans hd)] at h
    have hda : pdOutDart X.code X.orientation p = a := by
      by_contra hne
      have hne' : pdOutDart X.code X.orientation p ≠ X.code.edge a := fun e => by
        have h' := X.orientation.out_edge a
        rw [← e, hd, ha] at h'
        exact Bool.false_ne_true h'.symm
      obtain ⟨-, -, -, -, -, hold⟩ := edge_addCurl X a ha
      rw [hold _ hne hne'] at h
      exact oldCrossing_ne X a ha _ h
    rw [← pdPassage_pdOutDart X.code X.orientation p, hda, ← hap, pdPassage_pdOutDart]
  have hback : ∀ q ∈ T, G'.nxt.symm q ∈ T := fun q hq => by
    obtain ⟨c, hc'⟩ | hc' := eq_oldCrossing_or_curl X a ha (G'.nxt.symm q).1
    swap
    · exact hxT _ hc'
    have hw : G'.nxt.symm q = ι (c, (G'.nxt.symm q).2) := Prod.ext hc' rfl
    set p := (c, (G'.nxt.symm q).2)
    rw [hw]
    have hσ : G'.nxt (ι p) = q := by rw [← hw, Equiv.apply_symm_apply]
    by_cases hqx : q.1 = x
    · rw [hinto p (hσ ▸ hqx)]
      exact hιT _ hp₀
    · rw [hT, Finset.mem_union] at hq
      rcases hq with hq | hq
      · obtain ⟨r, hr, hrq⟩ := Finset.mem_image.1 hq
        have hp : G.nxt p = r := hιinj (by
          rw [← hkill p (by rw [hσ]; exact hqx), hσ, hrq])
        have := symm_mem_of_mapsTo hS hr
        rw [← hp, Equiv.symm_apply_apply] at this
        exact hιT p this
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> exact absurd rfl hqx
  have hfwd : ∀ q ∈ T, G'.nxt q ∈ T := fun q hq => by
    simpa using symm_mem_of_mapsTo (σ := G'.nxt.symm) hback hq
  set z : Q.ClassicalCrossing := ⟨x, isVirtual_curlCrossing X a ha⟩ with hz
  set H := G'.classicalCode Q.isVirtual with hH
  have hclosed : ∀ b, (H.nxt (z, b)).1 = z := fun b => by
    have h1 := (GaussCode.classicalCode_embeds G' Q.isVirtual).2.1 (z, b)
    rw [GaussCode.killList_nxt] at h1
    have h2 := skipList_mem_of_mapsTo hfwd
      (GaussCode.passagesOf (GaussCode.virtualList Q.isVirtual)) _ (hxT (x, b) rfl)
    rw [show ((x, b) : Q.code.Crossing × Bool) = (z.1, b) from rfl, h1, hT, Finset.mem_union] at h2
    rcases h2 with h2 | h2
    · obtain ⟨r, hr, hr'⟩ := Finset.mem_image.1 h2
      have hv : Q.isVirtual (f r.1) = true := (isVirtual_oldCrossing X a ha r.1).trans (hSv r hr)
      rw [show f r.1 = (H.nxt (z, b)).1.1 from congrArg Prod.fst hr', (H.nxt (z, b)).1.2] at hv
      exact absurd hv Bool.false_ne_true
    · simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h2 | h2 <;> exact Subtype.ext (congrArg Prod.fst h2 :)
  have hemb : (Arrow.diagramCode X).Embeds ((Arrow.diagramCode Q).killList [z])
      fun c => ⟨f c.1, (isVirtual_oldCrossing X a ha c.1).trans c.2⟩ :=
    embeds_classicalCode_of_erase (cs := [x]) (cs' := [z]) (r := fun _ => 0)
      (List.nodup_singleton _) (fun _ _ h => Fin.castAdd_injective _ _ h)
      (fun u => by
        rw [List.mem_singleton]
        refine ⟨fun h c e => oldCrossing_ne X a ha c (e.trans h), fun h => ?_⟩
        rcases eq_oldCrossing_or_curl X a ha u with ⟨c, rfl⟩ | hu
        · exact absurd rfl (h c)
        · exact hu)
      (show X.code.loops = X.code.loops + 0 + Q.code.closedStrands [x] by rw [hc]; rfl)
      hedge (isVirtual_oldCrossing X a ha) (fun c i _ => hover c i) hdir
      (List.nodup_singleton _) fun u => by simp [hz, Subtype.ext_iff]
  rw [numCrossingFreeComponents_eq, numCrossingFreeComponents_eq, hemb.2.2.2]
  show H.loops < (H.kill z).loops
  rw [GaussCode.kill_loops]
  by_cases hf' : H.nxt (z, false) = (z, false)
  · rw [if_pos hf']; omega
  have e₁ : H.nxt (z, false) = (z, true) := by
    rcases h : H.nxt (z, false) with ⟨u, _ | _⟩ <;> have hu := hclosed false <;> rw [h] at hu <;>
      subst hu
    · exact absurd h hf'
    · rfl
  have e₂ : H.nxt (z, true) = (z, false) := by
    rcases h : H.nxt (z, true) with ⟨u, _ | _⟩ <;> have hu := hclosed true <;> rw [h] at hu <;>
      subst hu
    · rfl
    · exact absurd (H.nxt.injective (h.trans e₁.symm)) (by simp)
  rw [if_neg hf', if_pos (.inr ⟨e₂, e₁⟩)]
  omega

end Curl

/-! ### The domain of the formula -/

/-- Diagrams that differ by an isotopy have equally many components without classical
crossings. -/
theorem numCrossingFreeComponents_of_isPlanarIsotopic {X Y : OrientedDiagram}
    (h : X.IsPlanarIsotopic Y) :
    X.numCrossingFreeComponents = Y.numCrossingFreeComponents := by
  obtain ⟨hl, e, r, hedge, hV, hover, hdir⟩ := h
  obtain ⟨e', he'⟩ := classicalCode_eq_map_of_erase (f := e) (cs := []) List.nodup_nil
    (fun b hb => absurd hb List.not_mem_nil) e.injective
    (fun b => iff_of_false List.not_mem_nil fun hb => hb (e.symm b) (e.apply_symm_apply b))
    hl hedge hV hover hdir
  rw [numCrossingFreeComponents_eq, numCrossingFreeComponents_eq]
  exact (congrArg GaussCode.loops he').symm

/-- A diagram with a component without classical crossings is equivalent to one with fewer. -/
theorem exists_equivalent_lt (X : OrientedDiagram) (hm : 0 < X.numCrossingFreeComponents) :
    ∃ Y, X.Equivalent Y ∧ Y.numCrossingFreeComponents < X.numCrossingFreeComponents := by
  classical
  rcases Nat.eq_zero_or_pos X.code.loops with hl | hl
  · rw [numCrossingFreeComponents_eq] at hm
    have hm' : 0 < ((gaussOfPD X.code X.orientation).killList
        (GaussCode.virtualList X.isVirtual)).loops := hm
    rw [GaussCode.killList_loops, gaussOfPD_loops, hl, zero_add] at hm'
    obtain ⟨S, ⟨p₀, hp₀⟩, hSl, hS⟩ := exists_mapsTo_of_skipCount
      (GaussCode.nodup_passagesOf (Finset.nodup_toList _)) hm'
    have ha := out_pdOutDart X.code X.orientation p₀
    refine ⟨addCurl X _ ha, .rel _ _ (Or.inr (Or.inl (Or.inl (addsCurl_addCurl X _ ha)))),
      numCrossingFreeComponents_addCurl_lt X _ ha hS (fun p hp => ?_) hp₀ rfl⟩
    exact GaussCode.mem_virtualList.1 (GaussCode.mem_passagesOf.1 (hSl p hp))
  · let X' : OrientedDiagram :=
      { code := { X.code with loops := X.code.loops - 1 }
        isVirtual := X.isVirtual
        oddOver_of_isVirtual := X.oddOver_of_isVirtual
        orientation := ⟨X.orientation.out, X.orientation.out_edge, X.orientation.out_opp,
          fun _ => true⟩ }
    have hiso : X.IsPlanarIsotopic (splitUnion X' (circles 1)) := by
      refine ⟨(show X.code.loops = X.code.loops - 1 + 1 by omega), Equiv.refl _, fun _ => 0,
        fun c i => ?_, fun c => isVirtual_inlCrossing X' (circles 1) c, fun c i _ => ?_,
        fun c i => ?_⟩
      · simp only [add_zero]
        exact edge_inlDart (D₁ := X'.code) (D₂ := (circles 1).code) (c, i)
      · simp only [add_zero]
        exact isOver_inlDart (D₁ := X'.code) (D₂ := (circles 1).code) (c, i)
      · simp only [add_zero]
        exact out_inlDart X' (circles 1) (c, i)
    refine ⟨splitUnion X' kinkPositive, .trans _ _ _ (.rel _ _ (Or.inl hiso))
      (.rel _ _ (Or.inr (Or.inl (Or.inl (addsCurl_splitUnion X'))))), ?_⟩
    rw [numCrossingFreeComponents_of_isPlanarIsotopic hiso,
      numCrossingFreeComponents_splitUnion, numCrossingFreeComponents_splitUnion,
      show (circles 1).numCrossingFreeComponents = 1 from rfl,
      show kinkPositive.numCrossingFreeComponents = 0 by decide +kernel]
    omega

/-- Every virtual link with a component has a diagram each of whose components meets a classical
crossing. -/
theorem exists_equivalent_numCrossingFreeComponents_eq_zero (X : OrientedDiagram)
    (hX : 0 < X.code.numComponentsB) :
    ∃ Y, X.Equivalent Y ∧ Y.numCrossingFreeComponents = 0 ∧ 0 < Y.numClassical := by
  induction h : X.numCrossingFreeComponents using Nat.strong_induction_on generalizing X with
  | _ m ih =>
    subst h
    rcases Nat.eq_zero_or_pos X.numCrossingFreeComponents with hm | hm
    · exact ⟨X, .refl _, hm, numClassical_pos X hX hm⟩
    · obtain ⟨Y, hY, hlt⟩ := exists_equivalent_lt X hm
      obtain ⟨W, hW, hW'⟩ := ih _ hlt Y ((Arrow.invariant_of_equivalent hY).1.1 hX) rfl
      exact ⟨W, .trans _ _ _ hY hW, hW'⟩

/-- A function of diagrams that is an invariant up to powers of `x` and is `(-1) ^ w det (M - P)`
where every component meets a classical crossing is Sawollek's polynomial up to powers of `x`. -/
theorem eq_sawollekPolynomial_of_invariant {R : Type*} [CommRing R] (x y : Rˣ)
    (F : OrientedDiagram → R)
    (hinv : ∀ X Y : OrientedDiagram, X.Equivalent Y → ∃ k : ℤ, F Y = ((x ^ k : Rˣ) : R) * F X)
    (hformula : ∀ X : OrientedDiagram, X.numCrossingFreeComponents = 0 → 0 < X.numClassical →
      F X = (((-1 : Rˣ) ^ X.writhe : Rˣ) : R) * (X.blockMatrix x y - X.joinMatrix).det)
    (X : OrientedDiagram) (hX : 0 < X.code.numComponentsB) :
    ∃ k : ℤ, F X = ((x ^ k : Rˣ) : R) * X.sawollekPolynomial x y := by
  obtain ⟨Y, hY, hm, hn⟩ := exists_equivalent_numCrossingFreeComponents_eq_zero X hX
  obtain ⟨k, hk⟩ := hinv Y X (.symm _ _ hY)
  obtain ⟨l, hl⟩ := exists_zpow_mul_of_equivalent x y hY
  refine ⟨k + l, ?_⟩
  have hz : F Y = Y.sawollekPolynomial x y :=
    (hformula Y hm hn).trans (if_pos ⟨hm, hn⟩).symm
  rw [hk, hz, hl, ← mul_assoc, ← Units.val_mul, ← zpow_add]

end FurtherTheory.Sawollek
