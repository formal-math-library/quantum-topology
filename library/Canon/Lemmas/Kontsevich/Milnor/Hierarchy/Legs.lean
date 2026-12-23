/-
Chord diagrams given by the lists of their feet, and the move of a foot of a chord to the extra
strand along a strand.
-/
import Canon.Lemmas.Jacobi.Forest.StarDefs
import Canon.Lemmas.Jacobi.CodeDiagram.FourTerm

/-!
# Moving the foot of a chord to the extra strand

A chord diagram with chords numbered by `ι` has the feet `(i, false)` and `(i, true)` of each
chord `i`; it is given by the lists of the feet along the sites
(`Kontsevich.Milnor.legsClass`).  This file proves the relations between the classes of such
diagrams that are used to carry a chord to the extra strand `*` through a string link:

* exchanging two neighbouring feet changes the class by a diagram with a trivalent vertex
  (`legsClass_sub_swap`);
* the four-term relation: exchanging a foot `q` of a chord whose other foot lies on another site
  `ρ` with its neighbour `b` has the same effect as moving `b` to `ρ`, just before or just after
  the other foot of `q` (`legsClass_fourTerm`);
* if the other feet of two neighbours both lie on `*`, the exchange changes the class by a
  diagram with a component that has two legs on `*` (`legsClass_sub_swap_mem_starPart`);
* hence, for a functional that vanishes on such diagrams, the effect of moving `q` past a block
  of feet is the sum of the four-term differences of the feet of the block whose chord does not
  end on `*` (`apply_legsClass_move`).
-/

noncomputable section

namespace Kontsevich

namespace Milnor

open Jacobi TangleDiagram

variable {ι S : Type} [Fintype ι] [DecidableEq ι] [DecidableEq S]

/-- The other foot of a chord: the feet of the chord `i` are `(i, false)` and `(i, true)`. -/
def otherFoot (x : ι × Bool) : ι × Bool := (x.1, !x.2)

omit [Fintype ι] [DecidableEq ι] in
/-- The other foot of the other foot of a chord is the foot itself. -/
@[simp]
theorem otherFoot_otherFoot (x : ι × Bool) : otherFoot (otherFoot x) = x := by
  simp [otherFoot]

omit [Fintype ι] [DecidableEq ι] in
/-- Passing to the other foot of a chord is an involution. -/
theorem otherFoot_involutive : Function.Involutive (otherFoot (ι := ι)) :=
  otherFoot_otherFoot

omit [Fintype ι] [DecidableEq ι] in
/-- The two feet of a chord are different. -/
theorem otherFoot_ne (x : ι × Bool) : otherFoot x ≠ x := by
  intro h
  have := congrArg Prod.snd h
  simp [otherFoot] at this

omit [Fintype ι] [DecidableEq ι] in
/-- Different feet have different other feet. -/
theorem otherFoot_injective : Function.Injective (otherFoot (ι := ι)) :=
  otherFoot_involutive.injective

/-- The lists `ls` place the feet of the chords along the sites as `site` says: the list of a
site has no repetition and consists of the feet of that site. -/
structure IsLegsOf (site : ι × Bool → S) (ls : S → List (ι × Bool)) : Prop where
  /-- No foot is listed twice. -/
  nodup : ∀ s, (ls s).Nodup
  /-- The list of a site consists of the feet of the site. -/
  mem : ∀ s x, x ∈ ls s ↔ site x = s

namespace IsLegsOf

variable {site : ι × Bool → S} {ls : S → List (ι × Bool)}

omit [Fintype ι] [DecidableEq ι] [DecidableEq S] in
/-- The lists of the feet of two different sites have no common foot. -/
theorem disjoint (h : IsLegsOf site ls) (s t : S) (hst : s ≠ t) : (ls s).Disjoint (ls t) :=
  fun x hx hx' => hst (((h.mem s x).mp hx).symm.trans ((h.mem t x).mp hx'))

omit [Fintype ι] [DecidableEq ι] [DecidableEq S] in
/-- Every foot is listed on some site. -/
theorem cover (h : IsLegsOf site ls) (x : ι × Bool) : ∃ s, x ∈ ls s :=
  ⟨site x, (h.mem _ x).mpr rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The list of one site may be reordered. -/
theorem update_perm (h : IsLegsOf site ls) (σ : S) {l : List (ι × Bool)} (hl : l.Perm (ls σ)) :
    IsLegsOf site (Function.update ls σ l) where
  nodup s := by
    by_cases hs : s = σ
    · subst hs
      rw [Function.update_self]
      exact hl.nodup_iff.mpr (h.nodup s)
    · rw [Function.update_of_ne hs]
      exact h.nodup s
  mem s x := by
    by_cases hs : s = σ
    · subst hs
      rw [Function.update_self, hl.mem_iff]
      exact h.mem s x
    · rw [Function.update_of_ne hs]
      exact h.mem s x

omit [Fintype ι] in
/-- A foot may be moved from its site to another site. -/
theorem move (h : IsLegsOf site ls) {σ ρ : S} (hσρ : σ ≠ ρ) {b : ι × Bool} (hb : site b = σ)
    {l r : List (ι × Bool)} (hl : l.Perm ((ls σ).erase b)) (hr : r.Perm (b :: ls ρ)) :
    IsLegsOf (Function.update site b ρ)
      (Function.update (Function.update ls σ l) ρ r) where
  nodup s := by
    by_cases hs : s = ρ
    · subst hs
      rw [Function.update_self, hr.nodup_iff, List.nodup_cons]
      exact ⟨fun hmem => hσρ (hb.symm.trans ((h.mem s b).mp hmem)), h.nodup s⟩
    · rw [Function.update_of_ne hs]
      by_cases hs' : s = σ
      · subst hs'
        rw [Function.update_self, hl.nodup_iff]
        exact (h.nodup s).erase b
      · rw [Function.update_of_ne hs']
        exact h.nodup s
  mem s x := by
    by_cases hs : s = ρ
    · subst hs
      rw [Function.update_self, hr.mem_iff, List.mem_cons, h.mem]
      by_cases hx : x = b
      · subst hx
        simp
      · simp [hx]
    · rw [Function.update_of_ne hs]
      by_cases hs' : s = σ
      · subst hs'
        rw [Function.update_self, hl.mem_iff, (h.nodup s).mem_erase_iff, h.mem]
        by_cases hx : x = b
        · subst hx
          simp [Ne.symm hs]
        · simp [hx]
      · rw [Function.update_of_ne hs', h.mem]
        by_cases hx : x = b
        · subst hx
          simp only [Function.update_self]
          constructor
          · intro e
            exact absurd (hb.symm.trans e).symm hs'
          · intro e
            exact absurd e.symm hs
        · rw [Function.update_of_ne hx]

end IsLegsOf

/-- The chord diagram whose feet are listed along the sites by `ls`. -/
def legsDiagram {site : ι × Bool → S} {ls : S → List (ι × Bool)} (h : IsLegsOf site ls) :
    TangleDiagram S :=
  pairingFamily otherFoot otherFoot_involutive otherFoot_ne ls h.nodup h.disjoint h.cover

open Classical in
/-- The class of the chord diagram whose feet are listed along the sites by `ls`; zero if `ls`
does not list every foot exactly once. -/
def legsClass (k : Type*) [CommRing k] (κ : S → SiteKind) (ls : S → List (ι × Bool)) :
    TangleSpace k κ :=
  if h : ∃ site : ι × Bool → S, IsLegsOf site ls then
    TangleSpace.of k κ (legsDiagram h.choose_spec)
  else 0

variable {k : Type*} [CommRing k]

omit [DecidableEq S] in
/-- The class of the diagram given by lists of feet is the class of the diagram of any
proof that the lists list every foot exactly once. -/
theorem legsClass_eq (κ : S → SiteKind) {site : ι × Bool → S} {ls : S → List (ι × Bool)}
    (h : IsLegsOf site ls) : legsClass k κ ls = TangleSpace.of k κ (legsDiagram h) := by
  have h' : ∃ site : ι × Bool → S, IsLegsOf site ls := ⟨site, h⟩
  rw [legsClass, dif_pos h']
  rfl

/-! ### Lists -/

section lists

variable {α : Type*} [DecidableEq α]

/-- Exchanging two elements that are not in a list does not change the list. -/
theorem map_swap_eq_self {p q : α} {l : List α} (hp : p ∉ l) (hq : q ∉ l) :
    l.map (Equiv.swap p q) = l := by
  conv_rhs => rw [← List.map_id l]
  refine List.map_congr_left fun x hx => ?_
  exact Equiv.swap_apply_of_ne_of_ne (fun e => hp (e ▸ hx)) (fun e => hq (e ▸ hx))

/-- Removing an element that is not in a list does not change the list. -/
theorem filter_ne_eq_self {x : α} {l : List α} (hx : x ∉ l) :
    l.filter (fun y => decide (y ≠ x)) = l := by
  rw [List.filter_eq_self]
  intro y hy
  simpa using fun e : y = x => hx (e ▸ hy)

omit [DecidableEq α] in
/-- A map that fixes the elements of a list fixes the list. -/
theorem map_eq_self_of_forall {π : α → α} {l : List α} (h : ∀ y ∈ l, π y = y) : l.map π = l := by
  conv_rhs => rw [← List.map_id l]
  exact List.map_congr_left fun x hx => h x hx

end lists

/-! ### Exchanging two neighbours -/

variable {site : ι × Bool → S} {ls : S → List (ι × Bool)}

/-- STU for two neighbouring feet `p`, `q`: the class of the diagram, minus the class of the
diagram with `p` and `q` exchanged, is the class of the diagram with `p` and `q` merged. -/
theorem legsClass_sub_swap (κ : S → SiteKind) (h : IsLegsOf site ls) {σ : S}
    (hκ : κ σ = SiteKind.interval ∨ κ σ = SiteKind.circle) {l₁ l₂ : List (ι × Bool)}
    {p q : ι × Bool} (hσ : ls σ = l₁ ++ p :: q :: l₂) (hpq : p ≠ q) :
    legsClass k κ ls - legsClass k κ (Function.update ls σ (l₁ ++ q :: p :: l₂)) =
      TangleSpace.of k κ ((legsDiagram h).fuse p q hpq) := by
  have hnd := h.nodup σ
  rw [hσ] at hnd
  have hperm : (l₁ ++ q :: p :: l₂).Perm (ls σ) := by
    rw [hσ]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  have h' := h.update_perm σ hperm
  rw [legsClass_eq κ h, legsClass_eq κ h']
  refine of_pairingFamily_sub otherFoot_involutive otherFoot_ne k κ hκ l₁ l₂ hpq hσ ?_ _ _ _ _ _ _
  intro s
  have hp1 : p ∉ l₁ := fun hm => (List.nodup_append.mp hnd).2.2 p hm p (by simp) rfl
  have hq1 : q ∉ l₁ := fun hm => (List.nodup_append.mp hnd).2.2 q hm q (by simp) rfl
  have hnd2 := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_cons, List.nodup_cons] at hnd2
  have hp2 : p ∉ l₂ := fun hm => hnd2.1 (List.mem_cons_of_mem _ hm)
  have hq2 : q ∉ l₂ := hnd2.2.1
  by_cases hs : s = σ
  · subst hs
    rw [Function.update_self, hσ, List.map_append, List.map_cons, List.map_cons,
      Equiv.swap_apply_left, Equiv.swap_apply_right, map_swap_eq_self hp1 hq1,
      map_swap_eq_self hp2 hq2]
  · rw [Function.update_of_ne hs]
    have hps : p ∉ ls s := fun hm => hs (((h.mem s p).mp hm).symm.trans
      ((h.mem σ p).mp (by rw [hσ]; simp)))
    have hqs : q ∉ ls s := fun hm => hs (((h.mem s q).mp hm).symm.trans
      ((h.mem σ q).mp (by rw [hσ]; simp)))
    exact (map_swap_eq_self hps hqs).symm

/-- The four-term relation.  Let `q` and `b` be neighbouring feet on the site `σ`, and let the
other foot of `q` lie on another site `ρ`.  Then the class of the diagram minus the class of the
diagram with `q` and `b` exchanged equals the difference of the classes of the two diagrams in
which `b` has left `σ` and stands on `ρ` just before, respectively just after, the other foot of
`q`. -/
theorem legsClass_fourTerm (κ : S → SiteKind) (h : IsLegsOf site ls) {σ ρ : S} (hσρ : σ ≠ ρ)
    (hκσ : κ σ = SiteKind.interval ∨ κ σ = SiteKind.circle)
    (hκρ : κ ρ = SiteKind.interval ∨ κ ρ = SiteKind.circle)
    {l₁ l₂ r₁ r₂ : List (ι × Bool)} {q b : ι × Bool} (hσ : ls σ = l₁ ++ q :: b :: l₂)
    (hρ : ls ρ = r₁ ++ otherFoot q :: r₂) :
    legsClass k κ ls - legsClass k κ (Function.update ls σ (l₁ ++ b :: q :: l₂)) =
      legsClass k κ (Function.update (Function.update ls σ (l₁ ++ q :: l₂)) ρ
          (r₁ ++ b :: otherFoot q :: r₂)) -
        legsClass k κ (Function.update (Function.update ls σ (l₁ ++ q :: l₂)) ρ
          (r₁ ++ otherFoot q :: b :: r₂)) := by
  have hndσ := h.nodup σ
  rw [hσ] at hndσ
  have hndρ := h.nodup ρ
  rw [hρ] at hndρ
  have hqσ : site q = σ := (h.mem σ q).mp (by rw [hσ]; simp)
  have hbσ : site b = σ := (h.mem σ b).mp (by rw [hσ]; simp)
  have hq'ρ : site (otherFoot q) = ρ := (h.mem ρ _).mp (by rw [hρ]; simp)
  have hq1 : q ∉ l₁ := fun hm => (List.nodup_append.mp hndσ).2.2 q hm q (by simp) rfl
  have hb1 : b ∉ l₁ := fun hm => (List.nodup_append.mp hndσ).2.2 b hm b (by simp) rfl
  have hnd2 := (List.nodup_append.mp hndσ).2.1
  rw [List.nodup_cons, List.nodup_cons] at hnd2
  have hqb : q ≠ b := fun e => hnd2.1 (by rw [e]; simp)
  have hq2 : q ∉ l₂ := fun hm => hnd2.1 (List.mem_cons_of_mem _ hm)
  have hb2 : b ∉ l₂ := hnd2.2.1
  have hbq' : b ≠ otherFoot q := fun e => hσρ (hbσ.symm.trans (e ▸ hq'ρ))
  have hqq' : q ≠ otherFoot q := (otherFoot_ne q).symm
  have hq'1 : otherFoot q ∉ r₁ := fun hm =>
    (List.nodup_append.mp hndρ).2.2 _ hm _ (by simp) rfl
  have hq'2 : otherFoot q ∉ r₂ := (List.nodup_cons.mp (List.nodup_append.mp hndρ).2.1).1
  -- the feet of `σ` are not on `ρ` and conversely
  have hnotρ : ∀ x, site x = σ → x ∉ ls ρ := fun x hx hm =>
    hσρ (hx.symm.trans ((h.mem ρ x).mp hm))
  have hnotσ : ∀ x, site x = ρ → x ∉ ls σ := fun x hx hm =>
    hσρ (((h.mem σ x).mp hm).symm.trans hx)
  have hqρ : q ∉ ls ρ := hnotρ q hqσ
  have hbρ : b ∉ ls ρ := hnotρ b hbσ
  have hq'σ : otherFoot q ∉ ls σ := hnotσ _ hq'ρ
  rw [hρ] at hqρ hbρ
  rw [hσ] at hq'σ
  -- the diagram with `b` before `q`
  have hperm₁ : (l₁ ++ b :: q :: l₂).Perm (ls σ) := by
    rw [hσ]
    exact List.Perm.append_left _ (List.Perm.swap _ _ _)
  have h₁ := h.update_perm σ hperm₁
  have hσ₁ : Function.update ls σ (l₁ ++ b :: q :: l₂) σ = l₁ ++ b :: q :: l₂ :=
    Function.update_self ..
  have e₁ := legsClass_sub_swap (k := k) κ h₁ hκσ hσ₁ (Ne.symm hqb)
  rw [Function.update_idem, ← hσ, Function.update_eq_self] at e₁
  -- the diagrams with `b` on `ρ`
  have herase : (l₁ ++ q :: l₂).Perm ((ls σ).erase b) := by
    rw [hσ, List.erase_append_right _ hb1, List.erase_cons_tail (by simpa using hqb),
      List.erase_cons_head]
  have hperm₃ : (r₁ ++ b :: otherFoot q :: r₂).Perm (b :: ls ρ) := by
    rw [hρ]
    exact List.perm_middle
  have h₃ := h.move hσρ hbσ herase hperm₃
  have hρ₃ : Function.update (Function.update ls σ (l₁ ++ q :: l₂)) ρ
      (r₁ ++ b :: otherFoot q :: r₂) ρ = r₁ ++ b :: otherFoot q :: r₂ :=
    Function.update_self ..
  have e₃ := legsClass_sub_swap (k := k) κ h₃ hκρ hρ₃ hbq'
  rw [Function.update_idem] at e₃
  -- the two diagrams with a trivalent vertex
  have hiso := pairingFamily_fuse_iso otherFoot_involutive otherFoot_ne κ
    (Function.update ls σ (l₁ ++ b :: q :: l₂))
    (Function.update (Function.update ls σ (l₁ ++ q :: l₂)) ρ (r₁ ++ b :: otherFoot q :: r₂))
    b q (otherFoot q) rfl (Ne.symm hqb) hbq' h₁.nodup h₁.disjoint h₁.cover h₃.nodup h₃.disjoint
    h₃.cover ?_
  · have e := TangleSpace.of_iso (k := k) hiso
    have e2 := TangleSpace.of_swapSlots (k := k) (κ := κ)
      ((legsDiagram h₁).fuse b q (Ne.symm hqb)) none (i := 0) (j := 1) (by decide)
    have e' : -TangleSpace.of k κ ((legsDiagram h₁).fuse b q (Ne.symm hqb)) =
        TangleSpace.of k κ ((legsDiagram h₃).fuse b (otherFoot q) hbq') := e2.symm.trans e
    rw [← e₁, ← e₃] at e'
    rw [← e', neg_sub]
  · -- the lists of the two diagrams correspond
    have hπq : (Equiv.swap q b * Equiv.swap b (otherFoot q) : Equiv.Perm (ι × Bool)) q = b := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hqb hqq', Equiv.swap_apply_left]
    have hπb : (Equiv.swap q b * Equiv.swap b (otherFoot q) : Equiv.Perm (ι × Bool)) b =
        otherFoot q := by
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne (Ne.symm hqq') (Ne.symm hbq')]
    have hπo : ∀ x, x ≠ q → x ≠ b → x ≠ otherFoot q →
        (Equiv.swap q b * Equiv.swap b (otherFoot q) : Equiv.Perm (ι × Bool)) x = x := by
      intro x h1 h2 h3
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne h2 h3,
        Equiv.swap_apply_of_ne_of_ne h1 h2]
    have hfix : ∀ l : List (ι × Bool), q ∉ l → b ∉ l → otherFoot q ∉ l →
        l.map (Equiv.swap q b * Equiv.swap b (otherFoot q) : Equiv.Perm (ι × Bool)) = l := by
      intro l h1 h2 h3
      exact map_eq_self_of_forall fun y hy =>
        hπo y (fun e => h1 (e ▸ hy)) (fun e => h2 (e ▸ hy)) (fun e => h3 (e ▸ hy))
    intro s
    by_cases hs : s = σ
    · subst hs
      rw [Function.update_self, Function.update_of_ne hσρ, Function.update_self]
      have hq'3 : otherFoot q ∉ l₁ ++ q :: l₂ := by
        intro hm
        apply hq'σ
        rcases List.mem_append.mp hm with hm | hm
        · exact List.mem_append_left _ hm
        · rcases List.mem_cons.mp hm with hm | hm
          · exact absurd hm.symm hqq'
          · exact List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm))
      have hd1 : decide (b ≠ q) = true := by simpa using Ne.symm hqb
      rw [filter_ne_eq_self hq'3, List.filter_append,
        List.filter_cons_of_pos (p := fun x => decide (x ≠ q)) hd1,
        List.filter_cons_of_neg (p := fun x => decide (x ≠ q)) (by simp), filter_ne_eq_self hq1,
        filter_ne_eq_self hq2, List.map_append, List.map_cons, hπq]
      have hq'l1 : otherFoot q ∉ l₁ := fun hm => hq'3 (List.mem_append_left _ hm)
      have hq'l2 : otherFoot q ∉ l₂ := fun hm =>
        hq'3 (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
      rw [hfix l₁ hq1 hb1 hq'l1, hfix l₂ hq2 hb2 hq'l2]
    · rw [Function.update_of_ne hs]
      by_cases hs' : s = ρ
      · subst hs'
        rw [Function.update_self, hρ]
        have hq3 : q ∉ r₁ ++ otherFoot q :: r₂ := hqρ
        have hb3 : b ∉ r₁ ++ otherFoot q :: r₂ := hbρ
        have hqr1 : q ∉ r₁ := fun hm => hq3 (List.mem_append_left _ hm)
        have hqr2 : q ∉ r₂ := fun hm =>
          hq3 (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
        have hbr1 : b ∉ r₁ := fun hm => hb3 (List.mem_append_left _ hm)
        have hbr2 : b ∉ r₂ := fun hm =>
          hb3 (List.mem_append_right _ (List.mem_cons_of_mem _ hm))
        have hd2 : decide (b ≠ otherFoot q) = true := by simpa using hbq'
        rw [filter_ne_eq_self hq3, List.filter_append,
          List.filter_cons_of_pos (p := fun x => decide (x ≠ otherFoot q)) hd2,
          List.filter_cons_of_neg (p := fun x => decide (x ≠ otherFoot q)) (by simp),
          filter_ne_eq_self hq'1,
          filter_ne_eq_self hq'2, List.map_append, List.map_cons, hπb, hfix r₁ hqr1 hbr1 hq'1,
          hfix r₂ hqr2 hbr2 hq'2]
      · rw [Function.update_of_ne hs', Function.update_of_ne hs]
        have hqs : q ∉ ls s := fun hm => hs (((h.mem s q).mp hm).symm.trans hqσ)
        have hbs : b ∉ ls s := fun hm => hs (((h.mem s b).mp hm).symm.trans hbσ)
        have hq's : otherFoot q ∉ ls s := fun hm =>
          hs' (((h.mem s _).mp hm).symm.trans hq'ρ)
        rw [filter_ne_eq_self hqs, filter_ne_eq_self hq's, hfix _ hqs hbs hq's]

/-! ### Feet of chords that end on the extra strand -/

section star

variable {S' : Type} [DecidableEq S'] {site : ι × Bool → S' ⊕ Unit}
  {ls : S' ⊕ Unit → List (ι × Bool)}

/-- If the other feet of two neighbouring feet both lie on the extra strand `*`, then exchanging
the two neighbours changes the class by a diagram with a component that has two legs on `*`. -/
theorem legsClass_sub_swap_mem_starPart (κ : S' ⊕ Unit → SiteKind) (h : IsLegsOf site ls)
    {σ : S' ⊕ Unit} (hσ' : σ ≠ Sum.inr ())
    (hκ : κ σ = SiteKind.interval ∨ κ σ = SiteKind.circle) {l₁ l₂ : List (ι × Bool)}
    {p q : ι × Bool} (hσ : ls σ = l₁ ++ p :: q :: l₂)
    (hp : site (otherFoot p) = Sum.inr ()) (hq : site (otherFoot q) = Sum.inr ()) :
    legsClass k κ ls - legsClass k κ (Function.update ls σ (l₁ ++ q :: p :: l₂)) ∈
      Forest.starPart k κ := by
  have hnd := h.nodup σ
  rw [hσ] at hnd
  have hnd2 := (List.nodup_append.mp hnd).2.1
  rw [List.nodup_cons] at hnd2
  have hpq : p ≠ q := fun e => hnd2.1 (by rw [e]; simp)
  have hpσ : site p = σ := (h.mem σ p).mp (by rw [hσ]; simp)
  have hqσ : site q = σ := (h.mem σ q).mp (by rw [hσ]; simp)
  have hopq : otherFoot p ≠ q := fun e => hσ' (hqσ.symm.trans (e ▸ hp))
  have hopp : otherFoot p ≠ p := otherFoot_ne p
  have hoqq : otherFoot q ≠ q := otherFoot_ne q
  have hoqp : otherFoot q ≠ p := fun e => hσ' (hpσ.symm.trans (e ▸ hq))
  rw [legsClass_sub_swap κ h hκ hσ hpq]
  refine Forest.of_mem_starPart κ (Or.inr ?_)
  refine ⟨⟨otherFoot p, hopq⟩, ⟨otherFoot q, hoqq⟩, ?_, ?_, ?_, ?_⟩
  · intro e
    exact hpq (otherFoot_injective (congrArg Subtype.val e))
  · exact List.mem_filterMap.mpr ⟨otherFoot p, (h.mem _ _).mpr hp, dif_pos hopq⟩
  · exact List.mem_filterMap.mpr ⟨otherFoot q, (h.mem _ _).mpr hq, dif_pos hoqq⟩
  · -- both legs are joined to the new vertex
    have aq : Diagram.fuseEquiv (V := Fin 0) p q hpq (Sum.inl (Sum.inr (otherFoot q))) =
        Sum.inr ⟨otherFoot q, hoqq⟩ := Diagram.fuseEquiv_inl_inr_of_ne p q hpq hoqq hoqp
    have ap : Diagram.fuseEquiv (V := Fin 0) p q hpq (Sum.inl (Sum.inr (otherFoot p))) =
        Sum.inr ⟨otherFoot p, hopq⟩ := Diagram.fuseEquiv_inl_inr_of_ne p q hpq hopq hopp
    have bq : Diagram.fuseEquiv (V := Fin 0) p q hpq (Sum.inl (Sum.inr q)) = Sum.inl (none, 1) :=
      Diagram.fuseEquiv_inl_inr_right p q hpq
    have bp : Diagram.fuseEquiv (V := Fin 0) p q hpq (Sum.inl (Sum.inr p)) = Sum.inl (none, 2) :=
      Diagram.fuseEquiv_inl_inr_left p q hpq
    have cq : (legsDiagram h).graph.pair (Sum.inr (otherFoot q)) = Sum.inr q :=
      congrArg Sum.inr (otherFoot_otherFoot q)
    have cp : (legsDiagram h).graph.pair (Sum.inr (otherFoot p)) = Sum.inr p :=
      congrArg Sum.inr (otherFoot_otherFoot p)
    have hpairq : ((legsDiagram h).fuse p q hpq).graph.pair (Sum.inr ⟨otherFoot q, hoqq⟩) =
        Sum.inl (none, 1) :=
      ((congrArg ((legsDiagram h).fuse p q hpq).graph.pair aq.symm).trans
        (fuse_pair_emb (legsDiagram h) hpq (Sum.inr (otherFoot q)))).trans
        ((congrArg (fun z => Diagram.fuseEquiv (V := Fin 0) p q hpq (Sum.inl z)) cq).trans bq)
    have hpairp : ((legsDiagram h).fuse p q hpq).graph.pair (Sum.inr ⟨otherFoot p, hopq⟩) =
        Sum.inl (none, 2) :=
      ((congrArg ((legsDiagram h).fuse p q hpq).graph.pair ap.symm).trans
        (fuse_pair_emb (legsDiagram h) hpq (Sum.inr (otherFoot p)))).trans
        ((congrArg (fun z => Diagram.fuseEquiv (V := Fin 0) p q hpq (Sum.inl z)) cp).trans bp)
    have h1 := ((legsDiagram h).fuse p q hpq).graph.linked_pair (Sum.inr ⟨otherFoot p, hopq⟩)
    have h2 := ((legsDiagram h).fuse p q hpq).graph.linked_pair (Sum.inr ⟨otherFoot q, hoqq⟩)
    rw [hpairp] at h1
    rw [hpairq] at h2
    exact h1.trans h2.symm

variable {M : Type*} [AddCommGroup M] [Module k M]

/-- Moving a foot `q` of a chord that ends on the extra strand `*` past a block `B` of feet.
For a linear map `ℓ` that vanishes on the diagrams with a component that has two legs on `*`,
the value of `ℓ` on the diagram with `q` before the block, minus its value on the diagram with
`q` after the block, is the sum, over the feet `b` of the block whose chord does not end on `*`,
of the four-term differences: the values on the two diagrams in which `q` has taken the place of
`b` and `b` stands on `*` just before, respectively just after, the other foot of `q`. -/
theorem apply_legsClass_move (κ : S' ⊕ Unit → SiteKind) (ℓ : TangleSpace k κ →ₗ[k] M)
    (hℓ : ∀ x ∈ Forest.starPart k κ, ℓ x = 0) {σ : S' ⊕ Unit} (hσ' : σ ≠ Sum.inr ())
    (hκσ : κ σ = SiteKind.interval ∨ κ σ = SiteKind.circle)
    (hκρ : κ (Sum.inr ()) = SiteKind.interval ∨ κ (Sum.inr ()) = SiteKind.circle)
    {q : ι × Bool} {r₁ r₂ : List (ι × Bool)} (B : List (ι × Bool)) :
    ∀ (ls : S' ⊕ Unit → List (ι × Bool)) (l₁ l₂ : List (ι × Bool)), IsLegsOf site ls →
      ls (Sum.inr ()) = r₁ ++ otherFoot q :: r₂ → ls σ = l₁ ++ q :: (B ++ l₂) →
      ℓ (legsClass k κ ls) - ℓ (legsClass k κ (Function.update ls σ (l₁ ++ (B ++ q :: l₂)))) =
        (B.map fun b => if site (otherFoot b) = Sum.inr () then 0 else
          ℓ (legsClass k κ (Function.update (Function.update ls σ
              ((l₁ ++ (B ++ l₂)).map fun x => if x = b then q else x)) (Sum.inr ())
              (r₁ ++ b :: otherFoot q :: r₂))) -
            ℓ (legsClass k κ (Function.update (Function.update ls σ
              ((l₁ ++ (B ++ l₂)).map fun x => if x = b then q else x)) (Sum.inr ())
              (r₁ ++ otherFoot q :: b :: r₂)))).sum := by
  induction B with
  | nil =>
    intro ls l₁ l₂ _ _ hσ
    rw [List.nil_append] at hσ
    rw [List.nil_append, ← hσ, Function.update_eq_self, sub_self, List.map_nil, List.sum_nil]
  | cons b B ih =>
    intro ls l₁ l₂ h hρ hσ
    rw [List.cons_append] at hσ
    have hq : site (otherFoot q) = Sum.inr () := (h.mem _ _).mp (by rw [hρ]; simp)
    have hnd := h.nodup σ
    rw [hσ] at hnd
    have hb1 : b ∉ l₁ := fun hm => (List.nodup_append.mp hnd).2.2 b hm b (by simp) rfl
    have hnd2 := (List.nodup_append.mp hnd).2.1
    rw [List.nodup_cons, List.nodup_cons] at hnd2
    have hb2 : b ∉ B ++ l₂ := hnd2.2.1
    -- the first step: `q` passes `b`
    have hperm : (l₁ ++ b :: q :: (B ++ l₂)).Perm (ls σ) := by
      rw [hσ]
      exact List.Perm.append_left _ (List.Perm.swap _ _ _)
    have h₁ := h.update_perm σ hperm
    have hρ₁ : Function.update ls σ (l₁ ++ b :: q :: (B ++ l₂)) (Sum.inr ()) =
        r₁ ++ otherFoot q :: r₂ := by
      rw [Function.update_of_ne (Ne.symm hσ'), hρ]
    have hσ₁ : Function.update ls σ (l₁ ++ b :: q :: (B ++ l₂)) σ =
        (l₁ ++ [b]) ++ q :: (B ++ l₂) := by
      rw [Function.update_self, List.append_assoc, List.singleton_append]
    have IH := ih _ (l₁ ++ [b]) l₂ h₁ hρ₁ hσ₁
    have hlist : ∀ X : List (ι × Bool), (l₁ ++ [b]) ++ X = l₁ ++ b :: X := fun X => by
      rw [List.append_assoc, List.singleton_append]
    simp only [Function.update_idem, hlist] at IH
    have hrename : (l₁ ++ b :: (B ++ l₂)).map (fun x => if x = b then q else x) =
        l₁ ++ q :: (B ++ l₂) := by
      rw [List.map_append, List.map_cons, if_pos rfl,
        map_eq_self_of_forall (l := l₁) fun y hy => if_neg fun e : y = b => hb1 (e ▸ hy),
        map_eq_self_of_forall (l := B ++ l₂) fun y hy => if_neg fun e : y = b => hb2 (e ▸ hy)]
    have step : ℓ (legsClass k κ ls) -
        ℓ (legsClass k κ (Function.update ls σ (l₁ ++ b :: q :: (B ++ l₂)))) =
        if site (otherFoot b) = Sum.inr () then 0 else
          ℓ (legsClass k κ (Function.update (Function.update ls σ
              ((l₁ ++ b :: (B ++ l₂)).map fun x => if x = b then q else x)) (Sum.inr ())
              (r₁ ++ b :: otherFoot q :: r₂))) -
            ℓ (legsClass k κ (Function.update (Function.update ls σ
              ((l₁ ++ b :: (B ++ l₂)).map fun x => if x = b then q else x)) (Sum.inr ())
              (r₁ ++ otherFoot q :: b :: r₂))) := by
      split_ifs with hb
      · rw [← map_sub]
        exact hℓ _ (legsClass_sub_swap_mem_starPart κ h hσ' hκσ hσ hq hb)
      · rw [hrename, ← map_sub, ← map_sub,
          legsClass_fourTerm κ h hσ' hκσ hκρ hσ hρ]
    rw [List.cons_append, List.cons_append, List.map_cons, List.sum_cons, ← step, ← IH]
    abel

end star

end Milnor

end Kontsevich

end
