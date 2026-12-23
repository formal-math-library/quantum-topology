/-
Crossings erased from a code, read on drawn diagrams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatch
import Canon.Lemmas.Diagram.Erase
import Mathlib.Data.Set.Card

/-!
# Crossings erased from a code, read on drawn diagrams

When a code of `D` is a code of `D'` with some crossings erased, the crossings of `D` are the other
crossings of `D'`, each arc of `D` is a row of arcs of `D'` through erased crossings, and the
components of `D` without crossings are those of `D'` and the cycles of arcs that meet erased
crossings only.

* `GlFoam.IsReturn`: the first return of a permutation to the complement of a set, and
  `GlFoam.IsReturn.skip`: one more point left out.
* `GlFoam.DrawnDiagram.ErasureMatch`: the correspondence.
* `GlFoam.DrawnDiagram.IsCodedBy.exists_erasureMatch`: it is read from erased codes.
-/

namespace GlFoam

section Return

variable {β : Type*}

/-- The permutation `q` fixes the points of `S` and takes the others to the first later point of
their orbit under `p` outside `S`. -/
def IsReturn (p q : Equiv.Perm β) (S : Set β) : Prop :=
  (∀ x ∈ S, q x = x) ∧
    ∀ x ∉ S, q x ∉ S ∧ ∃ n, p^[n + 1] x = q x ∧ ∀ j < n, p^[j + 1] x ∈ S

/-- Nothing left out. -/
theorem isReturn_empty (p : Equiv.Perm β) : IsReturn p p ∅ :=
  ⟨fun _ hx => hx.elim, fun x _ => ⟨id, 0, rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩⟩

variable {p q : Equiv.Perm β} {S : Set β}

/-- One more point left out. -/
theorem IsReturn.skip [DecidableEq β] (h : IsReturn p q S) {y : β} (hy : y ∉ S) :
    IsReturn p (Equiv.swap y (q y) * q) (insert y S) := by
  obtain ⟨hyS, m, hm, hm'⟩ := h.2 y hy
  refine ⟨fun x hx => ?_, fun x hx => ?_⟩
  · simp only [Equiv.Perm.mul_apply]
    rcases hx with rfl | hx
    · exact Equiv.swap_apply_right _ _
    · rw [h.1 x hx]
      exact Equiv.swap_apply_of_ne_of_ne (fun hxy => hy (hxy ▸ hx)) fun hxy => hyS (hxy ▸ hx)
  · simp only [Set.mem_insert_iff, not_or] at hx
    obtain ⟨hxS, n, hn, hn'⟩ := h.2 x hx.2
    simp only [Equiv.Perm.mul_apply]
    by_cases hxy : q x = y
    · have hne : q y ≠ y := fun hyy => hx.1 (q.injective (hxy.trans hyy.symm))
      rw [hxy, Equiv.swap_apply_left]
      refine ⟨by simp [hne, hyS], m + 1 + n, ?_, fun j hj => ?_⟩
      · rw [show m + 1 + n + 1 = m + 1 + (n + 1) by omega, Function.iterate_add_apply, hn, hxy, hm]
      · rcases Nat.lt_trichotomy j n with hjn | rfl | hjn
        · exact Set.mem_insert_of_mem _ (hn' j hjn)
        · rw [hn, hxy]
          exact Set.mem_insert _ _
        · rw [show j + 1 = j - n - 1 + 1 + (n + 1) by omega, Function.iterate_add_apply, hn, hxy]
          exact Set.mem_insert_of_mem _ (hm' _ (by omega))
    · rw [Equiv.swap_apply_of_ne_of_ne hxy fun h' => hx.1 (q.injective h')]
      exact ⟨by simp [hxy, hxS], n, hn, fun j hj => Set.mem_insert_of_mem _ (hn' j hj)⟩

/-- The cycles of a permutation that lie in a set. -/
def cyclesWithin (p : Equiv.Perm β) (S : Set β) : Set (Set β) :=
  {O | ∃ y, O = {z | p.SameCycle y z} ∧ O ⊆ S}

/-- Leaving out one more point adds the cycle through it when it has become fixed. -/
theorem IsReturn.cyclesWithin_insert [Finite β] (h : IsReturn p q S) {y : β} (hy : y ∉ S) :
    (cyclesWithin p (insert y S)).ncard = (cyclesWithin p S).ncard +
      ({z : β | z = y ∧ q y = y}).ncard := by
  classical
  obtain ⟨hyS, m, hm, hm'⟩ := h.2 y hy
  have hcycle : q y = y ↔ {z | p.SameCycle y z} ⊆ insert y S := by
    constructor
    · intro hyy z hz
      obtain ⟨i, rfl⟩ := hz.exists_nat_pow_eq
      rw [Equiv.Perm.coe_pow]
      have hper : Function.IsPeriodicPt p (m + 1) y := hm.trans hyy
      rw [← hper.iterate_mod_apply]
      rcases Nat.eq_zero_or_pos (i % (m + 1)) with h0 | h0
      · rw [h0]
        exact Set.mem_insert _ _
      · rw [← Nat.sub_add_cancel h0]
        exact Set.mem_insert_of_mem _ (hm' _ (by
          have := Nat.mod_lt i (show 0 < m + 1 by omega)
          omega))
    · intro hsub
      have : q y ∈ insert y S := hsub ⟨((m + 1 : ℕ) : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow, hm]⟩
      exact (Set.mem_insert_iff.1 this).resolve_right hyS
  have hsplit : cyclesWithin p (insert y S) = cyclesWithin p S ∪
      (fun z => {w | p.SameCycle z w}) '' {z : β | z = y ∧ q y = y} := by
    ext O
    constructor
    · rintro ⟨z, rfl, hz⟩
      by_cases hyz : p.SameCycle z y
      · have hO : {w | p.SameCycle z w} = {w | p.SameCycle y w} :=
          Set.ext fun w => ⟨hyz.symm.trans, hyz.trans⟩
        exact Or.inr ⟨y, ⟨rfl, hcycle.2 (hO ▸ hz)⟩, hO.symm⟩
      · refine Or.inl ⟨z, rfl, fun w hw => (Set.mem_insert_iff.1 (hz hw)).resolve_left ?_⟩
        rintro rfl
        exact hyz hw
    · rintro (⟨z, rfl, hz⟩ | ⟨z, ⟨rfl, hyy⟩, rfl⟩)
      · exact ⟨z, rfl, hz.trans (Set.subset_insert _ _)⟩
      · exact ⟨z, rfl, hcycle.1 hyy⟩
  rw [hsplit, Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _), Set.InjOn.ncard_image]
  · rintro a ⟨rfl, -⟩ b ⟨rfl, -⟩ -
    rfl
  · rw [Set.disjoint_left]
    rintro O ⟨z, rfl, hz⟩ ⟨w, ⟨rfl, -⟩, hw⟩
    exact hy (hz ((Set.ext_iff.1 hw w).1 (Equiv.Perm.SameCycle.refl _ _)))

end Return

section Detach

variable {α β : Type*} [DecidableEq α] [DecidableEq β] {e : α → α} {ein eout : β → α}
  {p : Equiv.Perm β}

/-- A pairing of outgoing with incoming ends, with one passage cut out. -/
theorem detach_passage (he : ∀ a, e (e a) = a) (hp : ∀ x, e (eout x) = ein (p x))
    (hin : Function.Injective ein) (hout : Function.Injective eout) (hne : ∀ x y, ein x ≠ eout y)
    (y : β) {a b : α} (hab : a = ein y ∧ b = eout y ∨ a = eout y ∧ b = ein y) (x : β) :
    Diagram.detach e a b (eout x) = ein ((Equiv.swap y (p y) * p) x) := by
  simp only [Diagram.detach, Equiv.Perm.mul_apply]
  rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rw [hp y, Equiv.swap_apply_of_ne_of_ne (hne _ _).symm (hne _ _).symm, hp x,
      ← hin.map_swap y (p y) (p x)]
  · have hb : e (ein y) = eout (p.symm y) := by
      conv_lhs => rw [← p.apply_symm_apply y, ← hp, he]
    rw [hb, ← hout.map_swap, hp, Equiv.swap_apply_of_ne_of_ne (hne _ _) (hne _ _)]
    congr 1
    simp only [Equiv.swap_apply_def, Equiv.eq_symm_apply]
    split_ifs <;> simp_all

end Detach

namespace DrawnDiagram

open Diagram

/-- A correspondence of `D` with `D'` without the crossings of `S`. -/
structure ErasureMatch (D D' : DrawnDiagram) (S : Set (Fin D'.numCrossings)) where
  /-- The corresponding crossing. -/
  crossing : Fin D.numCrossings ≃ {c // c ∉ S}
  /-- Corresponding crossings have the same sign. -/
  positive_iff : ∀ c, D'.IsPositive (crossing c).1 ↔ D.IsPositive c
  /-- An arc corresponds to a row of arcs through erased crossings. -/
  arcEnd_map : ∀ x : Fin D.numCrossings × Bool, ∃ n,
    D'.arcEnd^[n + 1] ((crossing x.1).1, x.2) =
        ((crossing (D.arcEnd x).1).1, (D.arcEnd x).2) ∧
      ∀ j < n, (D'.arcEnd^[j + 1] ((crossing x.1).1, x.2)).1 ∈ S
  /-- The components without crossings are those before and the cycles that are erased. -/
  loop : D.PlainLoop ≃ D'.PlainLoop ⊕ cyclesWithin D'.arcPerm {x | x.1 ∈ S}

section Codes

variable {D' : DrawnDiagram} {P' : PD} (σ' : P'.Crossing ≃ Fin D'.numCrossings)
  (k' : P'.Crossing → ZMod 4)

/-- The end by which a passage comes in, in a code. -/
def inEnd (x : Fin D'.numCrossings × Bool) : P'.Dart :=
  (σ'.symm x.1, k' (σ'.symm x.1) + bif x.2 then 0 else 1)

/-- The end by which a passage goes out, in a code. -/
def outEnd (x : Fin D'.numCrossings × Bool) : P'.Dart :=
  (σ'.symm x.1, k' (σ'.symm x.1) + bif x.2 then 2 else 3)

/-- Different passages come in by different ends. -/
theorem inEnd_injective : Function.Injective (inEnd σ' k') := by
  rintro ⟨c, l⟩ ⟨c', l'⟩ h
  simp only [inEnd, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [add_right_inj] at h
  revert h
  cases l <;> cases l' <;> simp <;> decide

/-- Different passages go out by different ends. -/
theorem outEnd_injective : Function.Injective (outEnd σ' k') := by
  rintro ⟨c, l⟩ ⟨c', l'⟩ h
  simp only [outEnd, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [add_right_inj] at h
  revert h
  cases l <;> cases l' <;> simp <;> decide

/-- No passage goes out by an end by which one comes in. -/
theorem inEnd_ne_outEnd (x y : Fin D'.numCrossings × Bool) : inEnd σ' k' x ≠ outEnd σ' k' y := by
  obtain ⟨c, l⟩ := x
  obtain ⟨c', l'⟩ := y
  intro h
  simp only [inEnd, outEnd, Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
  obtain ⟨rfl, h⟩ := h
  rw [add_right_inj] at h
  revert h
  cases l <;> cases l' <;> simp <;> decide

/-- At a crossing the strand through the labels `i` and `i + 2` is a passage. -/
theorem exists_passage (c : P'.Crossing) (i : ZMod 4) : ∃ l : Bool,
    ((c, i) = inEnd σ' k' (σ' c, l) ∧ (c, i + 2) = outEnd σ' k' (σ' c, l)) ∨
      ((c, i) = outEnd σ' k' (σ' c, l) ∧ (c, i + 2) = inEnd σ' k' (σ' c, l)) := by
  simp only [inEnd, outEnd, Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
  generalize k' c = k
  revert i k
  decide

/-- **Straightened arcs as first returns.** -/
theorem exists_isReturn
    (harc : ∀ c c' (l l' : Bool),
      D'.ArcTo (bif l then D'.leftStrand (σ' c) else D'.rightStrand (σ' c))
          (bif l' then D'.leftStrand (σ' c') else D'.rightStrand (σ' c')) →
        P'.edge (c, k' c + bif l then 2 else 3) = (c', k' c' + bif l' then 0 else 1)) :
    ∀ cs : List P'.Crossing, cs.Nodup →
      ∃ q, IsReturn D'.arcPerm q {x | σ'.symm x.1 ∈ cs} ∧
        (∀ x, P'.straightened cs (outEnd σ' k' x) = inEnd σ' k' (q x)) ∧
        P'.closedStrands cs = (cyclesWithin D'.arcPerm {x | σ'.symm x.1 ∈ cs}).ncard := by
  intro cs
  induction cs with
  | nil =>
    intro _
    refine ⟨D'.arcPerm, by simpa using isReturn_empty D'.arcPerm, fun x => ?_, ?_⟩
    · obtain ⟨c, l⟩ := x
      obtain ⟨c, rfl⟩ := σ'.surjective c
      simpa [PD.straightened, outEnd, inEnd, arcPerm] using edge_arcEnd harc c l
    · rw [show cyclesWithin D'.arcPerm {x | σ'.symm x.1 ∈ ([] : List P'.Crossing)} = ∅ from
        Set.eq_empty_of_forall_notMem fun O ⟨y, hO, hy⟩ => by
          subst hO
          simpa using hy (show y ∈ {z | D'.arcPerm.SameCycle y z} from .refl _ _)]
      simp [PD.closedStrands]
  | cons c cs ih =>
    intro hnd
    obtain ⟨hc, hnd⟩ := List.nodup_cons.1 hnd
    obtain ⟨q, hq, hs, hn⟩ := ih hnd
    set S : Set (Fin D'.numCrossings × Bool) := {x | σ'.symm x.1 ∈ cs} with hS
    obtain ⟨l₀, h₀⟩ := exists_passage σ' k' c 0
    obtain ⟨l₁, h₁⟩ := exists_passage σ' k' c 1
    rw [zero_add] at h₀
    rw [show (1 + 2 : ZMod 4) = 3 by decide] at h₁
    have hl : l₁ = !l₀ := by
      simp only [inEnd, outEnd, Equiv.symm_apply_apply, Prod.mk.injEq, true_and] at h₀ h₁
      revert h₀ h₁
      generalize k' c = k
      revert k l₀ l₁
      decide
    have hy₀ : (σ' c, l₀) ∉ S := by simpa [hS] using hc
    have hne : (σ' c, l₁) ≠ (σ' c, l₀) := by simp [hl]
    have hy₁ : (σ' c, l₁) ∉ insert (σ' c, l₀) S := by simp [hS, hc, hne]
    have hq₀ := hq.skip hy₀
    have hq₁ := hq₀.skip hy₁
    have hset : {x : Fin D'.numCrossings × Bool | σ'.symm x.1 ∈ c :: cs} =
        insert (σ' c, l₁) (insert (σ' c, l₀) S) := by
      ext ⟨x, l⟩
      have hb : l = l₁ ∨ l = l₀ := by cases l <;> cases l₀ <;> simp [hl]
      simp only [Set.mem_ofPred_eq, List.mem_cons, Set.mem_insert_iff, Prod.mk.injEq, hS,
        Equiv.symm_apply_eq]
      tauto
    set q₀ := Equiv.swap (σ' c, l₀) (q (σ' c, l₀)) * q
    have he := P'.straightened_straightened cs
    have hs₀ := detach_passage he hs (inEnd_injective σ' k') (outEnd_injective σ' k')
      (inEnd_ne_outEnd σ' k') (σ' c, l₀) h₀
    have he₀ : ∀ d, detach (P'.straightened cs) (c, 0) (c, 2)
        (detach (P'.straightened cs) (c, 0) (c, 2) d) = d := fun d => by
      simp [detach, he]
    have hs₁ := detach_passage he₀ hs₀ (inEnd_injective σ' k') (outEnd_injective σ' k')
      (inEnd_ne_outEnd σ' k') (σ' c, l₁) h₁
    refine ⟨_, hset ▸ hq₁, hs₁, ?_⟩
    have hif : ∀ {a b : P'.Dart} (y : Fin D'.numCrossings × Bool)
        (g : P'.Dart → P'.Dart) (p : Equiv.Perm (Fin D'.numCrossings × Bool)),
        (∀ d, g (g d) = d) → (∀ x, g (outEnd σ' k' x) = inEnd σ' k' (p x)) →
        (a = inEnd σ' k' y ∧ b = outEnd σ' k' y ∨ a = outEnd σ' k' y ∧ b = inEnd σ' k' y) →
        (if g a = b then 1 else 0) = ({z | z = y ∧ p y = y} : Set _).ncard := by
      intro a b y g p hg hp hab
      have hiff : g a = b ↔ p y = y := by
        rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← (inEnd_injective σ' k').eq_iff, ← hp]
          exact ⟨fun h => h ▸ hg _, fun h => h ▸ hg _⟩
        · rw [hp, (inEnd_injective σ' k').eq_iff]
      by_cases hy : p y = y
      · rw [if_pos (hiff.2 hy)]
        simp [hy]
      · rw [if_neg (mt hiff.1 hy)]
        simp [hy]
    rw [hset, hq₀.cyclesWithin_insert hy₁, hq.cyclesWithin_insert hy₀, ← hn, PD.closedStrands,
      hif _ _ _ he hs h₀, hif _ _ _ he₀ hs₀ h₁]

end Codes

variable {D D' : DrawnDiagram} {P P' : PD} {o : P.Orientation} {o' : P'.Orientation}

/-- **An erased code.**  If a code of `D` is a code of `D'` with crossings erased, `D` corresponds
to `D'` without these crossings. -/
theorem IsCodedBy.exists_erasureMatch (h : D.IsCodedBy P o)
    {σ' : P'.Crossing ≃ Fin D'.numCrossings} {k' : P'.Crossing → ZMod 4}
    (hin' : ∀ c, o'.out (c, k' c) = false ∧ o'.out (c, k' c + 1) = false)
    (hpos' : ∀ c, P'.isOver (c, k' c) = true ↔ D'.IsPositive (σ' c))
    (harc' : ∀ c c' (l l' : Bool),
      D'.ArcTo (bif l then D'.leftStrand (σ' c) else D'.rightStrand (σ' c))
          (bif l' then D'.leftStrand (σ' c') else D'.rightStrand (σ' c')) →
        P'.edge (c, k' c + bif l then 2 else 3) = (c', k' c' + bif l' then 0 else 1))
    (hloops' : P'.loops = D'.plainComponents.ncard)
    {cs : List P'.Crossing} (hcs : cs.Nodup) (he : P'.ErasesCarrying cs P o'.out o.out) :
    Nonempty (ErasureMatch D D' {c | σ'.symm c ∈ cs}) := by
  obtain ⟨σ, k, hin, hpos, harc, hloops⟩ := h
  obtain ⟨f, r, ⟨hl, hf, himg, hedge, hover⟩, hout⟩ := he
  obtain ⟨q, hq, hs, hn⟩ := exists_isReturn σ' k' harc' cs hcs
  have hk : ∀ c, k' (f c) = k c + r c := fun c => by
    refine eq_of_out_false o' (f c) (hin' _).1 (hin' _).2 ?_ ?_
    · rw [hout, (hin c).1]
    · rw [add_right_comm, hout, (hin c).2]
  have hmem : ∀ c, f c ∉ cs := fun c hc => (himg _).1 hc c rfl
  let F : P.Crossing ≃ {c // c ∉ {c : Fin D'.numCrossings | σ'.symm c ∈ cs}} :=
    Equiv.ofBijective (fun c => ⟨σ' (f c), by simpa using hmem c⟩)
      ⟨fun a b hab => hf (σ'.injective (congrArg Subtype.val hab)), fun ⟨c, hc⟩ => by
        obtain ⟨x, hx⟩ : ∃ x, f x = σ'.symm c := by
          by_contra hcon
          exact hc ((himg _).2 fun x hx => hcon ⟨x, hx⟩)
        exact ⟨x, Subtype.ext (by simp [hx])⟩⟩
  have hcard : Nat.card D.PlainLoop =
      Nat.card (D'.PlainLoop ⊕ cyclesWithin D'.arcPerm {x | σ'.symm x.1 ∈ cs}) := by
    rw [Nat.card_sum, Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← hloops,
      ← hloops', ← hn, hl]
  refine ⟨⟨σ.symm.trans F, fun c => ?_, fun x => ?_, (Finite.card_eq.1 hcard).some⟩⟩
  · obtain ⟨c, rfl⟩ := σ.surjective c
    show D'.IsPositive (σ' (f (σ.symm (σ c)))) ↔ _
    rw [σ.symm_apply_apply, ← hpos', ← hpos, hk, hover]
  · obtain ⟨c, l⟩ := x
    obtain ⟨c, rfl⟩ := σ.surjective c
    have h₁ := edge_arcEnd harc c l
    have h₂ := hs (σ' (f c), l)
    have h₃ := hedge c (k c + bif l then 2 else 3)
    simp only [outEnd, Equiv.symm_apply_apply] at h₂
    rw [add_right_comm, ← hk, h₂, h₁, add_right_comm, ← hk] at h₃
    obtain ⟨-, n, hn₁, hn₂⟩ := hq.2 (σ' (f c), l) (by simpa using hmem c)
    have hq' : q (σ' (f c), l) =
        (σ' (f (σ.symm (D.arcEnd (σ c, l)).1)), (D.arcEnd (σ c, l)).2) :=
      inEnd_injective σ' k' (h₃.trans (by simp [inEnd]))
    refine ⟨n, ?_, fun j hj => ?_⟩
    · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hn₁.trans hq'
    · simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
      exact hn₂ j hj

end DrawnDiagram

end GlFoam
