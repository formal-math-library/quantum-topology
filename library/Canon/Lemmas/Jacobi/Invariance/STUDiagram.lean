/-
Two neighbouring legs merged at a new vertex, among named diagrams on the circle.
-/
import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.Invariance.IHXCancel
import Mathlib.Data.List.FinRange
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# STU among named diagrams on the circle

Let `q` be a leg of a diagram with `m + 2` legs and `p` the leg before it.  Merging the two at a
new vertex `v`, whose slot `i` goes to the leg called `l`, gives all the diagrams with an edge
from this slot to this leg, and STU gives their classes.

## Main definitions

* `Jacobi.Invariance.legShift`: the names of the legs after the merging.
* `Jacobi.Invariance.stuDiagram`: the merged diagram.

## Main results

* `Jacobi.Invariance.closedClass_stuDiagram`: STU.
* `Jacobi.Invariance.isLoopFree_stuDiagram_iff`, `Jacobi.Invariance.exists_stuDiagram_eq`.

This file contains lemmas and auxiliary definitions only.
-/

open Set

noncomputable section

namespace Jacobi.Invariance

open Diagram TangleDiagram

variable {t m : ℕ}

theorem sub_one_ne (q : Fin (m + 2)) : q - 1 ≠ q := by
  intro h
  exact one_ne_zero (sub_eq_self.1 h)

/-- The legs other than `q`, read from `q + 1` on, named from `l + 1` on. -/
def legShift (q : Fin (m + 2)) (l : Fin (m + 1)) : {a : Fin (m + 2) // a ≠ q} ≃ Fin (m + 1) where
  toFun a := ⟨(a.1 - q - 1).val, by
    refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (a.1 - q - 1).isLt) fun h => a.2 ?_
    have h' : a.1 - q - 1 = Fin.last (m + 1) := Fin.ext h
    rwa [sub_eq_iff_eq_add, Fin.last_add_one, sub_eq_zero] at h'⟩ + (l + 1)
  invFun k := ⟨q + 1 + (k - (l + 1)).castSucc, fun h => by
    have h' : (k - (l + 1)).castSucc + 1 = 0 := by
      rwa [add_assoc, add_eq_left, add_comm (1 : Fin (m + 2))] at h
    rw [← Fin.last_add_one (m + 1), add_left_inj] at h'
    exact absurd h' (Fin.castSucc_lt_last _).ne⟩
  left_inv a := Subtype.ext <| by
    simp only [add_sub_cancel_right]
    rw [Fin.castSucc_mk, Fin.eta]
    abel
  right_inv k := by
    have h : ∀ x : Fin (m + 1), q + 1 + x.castSucc - q - 1 = x.castSucc := fun x => by abel
    simp [h]

theorem legShift_prev (q : Fin (m + 2)) (l : Fin (m + 1)) :
    legShift q l ⟨q - 1, sub_one_ne q⟩ = l := by
  rw [← Equiv.eq_symm_apply]
  refine Subtype.ext ?_
  show q - 1 = q + 1 + (l - (l + 1)).castSucc
  have h : (l - (l + 1)) = Fin.last m := by
    rw [sub_add_cancel_left, neg_eq_iff_add_eq_zero, add_comm (1 : Fin (m + 1)), Fin.last_add_one]
  have h2 : (Fin.last m).castSucc + 1 + 1 = (0 : Fin (m + 2)) := by
    rw [Fin.coeSucc_eq_succ, Fin.succ_last, Fin.last_add_one]
  rw [h, eq_comm, eq_sub_iff_add_eq, ← sub_eq_zero, ← h2]
  abel

/-- The list of all names, read from one of them on. -/
theorem finRange_isRotated_map_add {n : ℕ} (r : Fin (n + 1)) :
    (List.finRange (n + 1)).IsRotated ((List.finRange (n + 1)).map (r + ·)) := by
  refine ⟨r.val, List.ext_getElem (by simp) fun i h1 h2 => Fin.ext ?_⟩
  simp [List.getElem_rotate, Fin.val_add, Nat.add_comm]

/-- The new vertex `v` gets the two merged legs. -/
def stuEquiv (v : Fin (t + 1)) (i : Fin 3) (q : Fin (m + 2)) (l : Fin (m + 1)) :
    HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2 ≃ HalfEdge (Fin (t + 1)) (Fin (m + 1)) :=
  (fuseEquiv (q - 1) q (sub_one_ne q)).trans
    ((halfEdgeEquiv (finSuccEquiv' v).symm (legShift q l)).trans (slotShift v i))

section

variable (v : Fin (t + 1)) (i : Fin 3) (q : Fin (m + 2)) (l : Fin (m + 1))

theorem stuEquiv_inl_inl (x : Fin t) (j : Fin 3) :
    stuEquiv v i q l (Sum.inl (Sum.inl (x, j))) = Sum.inl (v.succAbove x, j) := by
  simp [stuEquiv, fuseEquiv, halfEdgeEquiv, slotShift, finSuccEquiv'_symm_some,
    Fin.succAbove_ne]

theorem stuEquiv_right :
    stuEquiv v i q l (Sum.inl (Sum.inr q)) = Sum.inl (v, 1 + i) := by
  simp [stuEquiv, fuseEquiv, halfEdgeEquiv, slotShift]

theorem stuEquiv_left :
    stuEquiv v i q l (Sum.inl (Sum.inr (q - 1))) = Sum.inl (v, 2 + i) := by
  simp [stuEquiv, fuseEquiv, halfEdgeEquiv, slotShift, sub_one_ne q]

theorem stuEquiv_of_ne {a : Fin (m + 2)} (hq : a ≠ q) (hp : a ≠ q - 1) :
    stuEquiv v i q l (Sum.inl (Sum.inr a)) = Sum.inr (legShift q l ⟨a, hq⟩) := by
  simp [stuEquiv, fuseEquiv, halfEdgeEquiv, slotShift, hq, hp]

theorem stuEquiv_zero : stuEquiv (m := m) v i q l (Sum.inr 0) = Sum.inl (v, i) := by
  simp [stuEquiv, fuseEquiv, halfEdgeEquiv, slotShift]

theorem stuEquiv_one : stuEquiv (t := t) v i q l (Sum.inr 1) = Sum.inr l := by
  simp [stuEquiv, fuseEquiv, halfEdgeEquiv, slotShift, legShift_prev]

/-- The diagram in which the leg `q` and the one before it are merged at the vertex `v`, whose
slot `i` goes to the leg `l`. -/
def stuDiagram (R : Diagram (Fin t) (Fin (m + 2))) : Diagram (Fin (t + 1)) (Fin (m + 1)) :=
  ofPerm (stuEquiv v i q l) (Equiv.sumCongr R.pair (Equiv.swap 0 1))
    (fun a => by rcases a with a | a <;> simp)
    (fun a => by
      rcases a with a | a
      · simp [R.pair_ne]
      · fin_cases a <;> simp)

theorem stuDiagram_pair (R : Diagram (Fin t) (Fin (m + 2))) (h : HalfEdge (Fin t) (Fin (m + 2))) :
    (stuDiagram v i q l R).pair (stuEquiv v i q l (Sum.inl h)) =
      stuEquiv v i q l (Sum.inl (R.pair h)) := by
  simp [stuDiagram, ofPerm]

theorem stuDiagram_pair_leg (R : Diagram (Fin t) (Fin (m + 2))) :
    (stuDiagram v i q l R).pair (Sum.inr l) = Sum.inl (v, i) := by
  rw [← stuEquiv_one v i q l, ← stuEquiv_zero v i q l]
  simp [stuDiagram, ofPerm]

theorem stuDiagram_injective : Function.Injective (stuDiagram (t := t) v i q l) := by
  intro R R' h
  refine Diagram.ext fun x => Sum.inl_injective ((stuEquiv v i q l).injective ?_)
  rw [← stuDiagram_pair, ← stuDiagram_pair, h]

/-- The vertex of a half-edge after the merging. -/
def stuVertex : Fin t ⊕ Fin (m + 2) → Fin (t + 1) ⊕ Fin (m + 1) :=
  Sum.elim (fun x => Sum.inl (v.succAbove x)) fun a =>
    if h : a = q ∨ a = q - 1 then Sum.inl v
    else Sum.inr (legShift q l ⟨a, fun e => h (Or.inl e)⟩)

theorem vertexOf_stuEquiv (h : HalfEdge (Fin t) (Fin (m + 2))) :
    vertexOf (stuEquiv v i q l (Sum.inl h)) = stuVertex v q l (vertexOf h) := by
  rcases h with ⟨x, j⟩ | a
  · rw [stuEquiv_inl_inl]; rfl
  · rcases eq_or_ne a q with rfl | hq
    · rw [stuEquiv_right]; simp [stuVertex, vertexOf]
    rcases eq_or_ne a (q - 1) with rfl | hp
    · rw [stuEquiv_left]; simp [stuVertex, vertexOf]
    · rw [stuEquiv_of_ne v i q l hq hp]; simp [stuVertex, vertexOf, hq, hp]

theorem stuVertex_eq_iff {a b : Fin t ⊕ Fin (m + 2)} :
    stuVertex v q l a = stuVertex v q l b ↔
      a = b ∨ (a = Sum.inr q ∨ a = Sum.inr (q - 1)) ∧ (b = Sum.inr q ∨ b = Sum.inr (q - 1)) := by
  rcases a with x | a <;> rcases b with y | b
  · simp [stuVertex]
  · by_cases h : b = q ∨ b = q - 1 <;> simp [stuVertex, h, Fin.succAbove_ne]
  · by_cases h : a = q ∨ a = q - 1 <;> simp [stuVertex, h, Fin.ne_succAbove]
  · by_cases ha : a = q ∨ a = q - 1 <;> by_cases hb : b = q ∨ b = q - 1 <;>
      simp [stuVertex, ha, hb]
    · rintro rfl; exact hb ha
    · rintro rfl; exact ha hb

/-- The merged diagram has a small loop exactly when the diagram has one or an edge between the
merged legs. -/
theorem isLoopFree_stuDiagram_iff (R : Diagram (Fin t) (Fin (m + 2))) :
    (stuDiagram v i q l R).IsLoopFree ↔
      R.IsLoopFree ∧ R.pair (Sum.inr (q - 1)) ≠ Sum.inr q := by
  have key : ∀ h, vertexOf ((stuDiagram v i q l R).pair (stuEquiv v i q l (Sum.inl h))) =
      vertexOf (stuEquiv v i q l (Sum.inl h)) ↔ vertexOf (R.pair h) = vertexOf h ∨
        (vertexOf (R.pair h) = Sum.inr q ∨ vertexOf (R.pair h) = Sum.inr (q - 1)) ∧
          (vertexOf h = Sum.inr q ∨ vertexOf h = Sum.inr (q - 1)) := fun h => by
    rw [stuDiagram_pair, vertexOf_stuEquiv, vertexOf_stuEquiv, stuVertex_eq_iff]
  refine ⟨fun H => ⟨fun h e => H _ ((key h).2 (Or.inl e)), fun e => ?_⟩, fun ⟨H, hpq⟩ => ?_⟩
  · exact H _ ((key (Sum.inr (q - 1))).2 (Or.inr ⟨Or.inl (by rw [e]; rfl), Or.inr rfl⟩))
  · intro z e
    obtain ⟨y, rfl⟩ := (stuEquiv v i q l).surjective z
    rcases y with h | j
    · rcases (key h).1 e with e | ⟨h1, h2⟩
      · exact H h e
      · have hleg : ∀ (x : HalfEdge (Fin t) (Fin (m + 2))) (a : Fin (m + 2)),
            vertexOf x = Sum.inr a → x = Sum.inr a := fun x a hx => by
          rcases x with ⟨x, k⟩ | x
          · exact absurd hx Sum.inl_ne_inr
          · exact congrArg Sum.inr (Sum.inr_injective hx)
        rcases h2 with h2 | h2 <;> obtain rfl := hleg h _ h2 <;>
          rcases h1 with h1 | h1 <;> have h3 := hleg _ _ h1
        · exact R.pair_ne _ h3
        · exact hpq ((R.pair_eq_iff).1 h3).symm
        · exact hpq h3
        · exact R.pair_ne _ h3
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [stuEquiv_zero,
          ((stuDiagram v i q l R).pair_eq_iff).2 (stuDiagram_pair_leg v i q l R).symm] at e
        exact Sum.inr_ne_inl e
      · rw [stuEquiv_one, stuDiagram_pair_leg] at e
        exact Sum.inl_ne_inr e

/-- Every diagram with an edge from the slot to the leg is a merged one. -/
theorem exists_stuDiagram_eq {D : Diagram (Fin (t + 1)) (Fin (m + 1))}
    (hD : D.pair (Sum.inr l) = Sum.inl (v, i)) : ∃ R, stuDiagram v i q l R = D := by
  set P : HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2 → HalfEdge (Fin t) (Fin (m + 2)) ⊕ Fin 2 :=
    fun x => (stuEquiv v i q l).symm (D.pair ((stuEquiv v i q l) x)) with hP
  have h1 : P (Sum.inr 1) = Sum.inr 0 := by
    simp only [hP, stuEquiv_one, hD, ← stuEquiv_zero v i q l, Equiv.symm_apply_apply]
  have hPP : ∀ x, P (P x) = x := fun x => by simp [hP]
  have h0 : P (Sum.inr 0) = Sum.inr 1 := by rw [← h1, hPP]
  have hl : ∀ h, ∃ h', P (Sum.inl h) = Sum.inl h' := fun h => by
    rcases hx : P (Sum.inl h) with h' | j
    · exact ⟨h', rfl⟩
    · have := hPP (Sum.inl h)
      rw [hx] at this
      fin_cases j
      · exact absurd (h0.symm.trans this) Sum.inr_ne_inl
      · exact absurd (h1.symm.trans this) Sum.inr_ne_inl
  choose r hr using hl
  have hrr : ∀ h, r (r h) = h := fun h => Sum.inl_injective (β := Fin 2) (by
    rw [← hr, ← hr, hPP])
  refine ⟨⟨Function.Involutive.toPerm r hrr, hrr, fun h e => ?_⟩, Diagram.ext fun z => ?_⟩
  · refine D.pair_ne ((stuEquiv v i q l) (Sum.inl h)) ((stuEquiv v i q l).symm.injective ?_)
    rw [Equiv.symm_apply_apply]
    exact (hr h).trans (congrArg Sum.inl e)
  · obtain ⟨y, rfl⟩ := (stuEquiv v i q l).surjective z
    refine (stuEquiv v i q l).symm.injective ?_
    rcases y with h | j
    · rw [stuDiagram_pair, Equiv.symm_apply_apply]
      exact (hr h).symm
    · obtain rfl | rfl : j = 0 ∨ j = 1 := by omega
      · rw [show (stuEquiv v i q l).symm (D.pair (stuEquiv v i q l (Sum.inr 0))) = Sum.inr 1
          from h0]
        simp [stuDiagram, ofPerm]
      · rw [show (stuEquiv v i q l).symm (D.pair (stuEquiv v i q l (Sum.inr 1))) = Sum.inr 0
          from h1]
        simp [stuDiagram, ofPerm]

/-- A component without legs of the diagram stays one after the merging. -/
theorem isLegLinked_of_stuDiagram {R : Diagram (Fin t) (Fin (m + 2))}
    (h : (stuDiagram v i q l R).IsLegLinked) : R.IsLegLinked := by
  have key : ∀ {a b}, (stuDiagram v i q l R).Linked a b → ∀ (k : Fin (m + 1)), b = Sum.inr k →
      ∀ x, a = Sum.inl (v.succAbove x) → ∃ a, R.Linked (Sum.inl x) (Sum.inr a) := by
    intro a b hab k hb
    induction hab using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun x hx => absurd (hb.symm.trans hx) Sum.inr_ne_inl
    | head hac _ ih =>
      intro x hx
      obtain ⟨z, hz, hz'⟩ := hac
      rcases z with ⟨w, j⟩ | z
      · obtain rfl : w = v.succAbove x := Sum.inl_injective (hz.trans hx)
        rw [← stuEquiv_inl_inl v i q l, stuDiagram_pair, vertexOf_stuEquiv] at hz'
        rcases hp : R.pair (Sum.inl (x, j)) with ⟨y, j'⟩ | a
        · rw [hp] at hz'
          obtain ⟨a, ha⟩ := ih y hz'.symm
          refine ⟨a, Linked.trans ?_ ha⟩
          simpa [hp, vertexOf] using R.linked_pair (Sum.inl (x, j))
        · exact ⟨a, by simpa [hp, vertexOf] using R.linked_pair (Sum.inl (x, j))⟩
      · exact absurd (hz.trans hx) Sum.inr_ne_inl
  intro x
  obtain ⟨k, hk⟩ := h (v.succAbove x)
  exact key hk k rfl x rfl

variable (k : Type*) [Field k] [CharZero k]

/-- **STU for named diagrams.** -/
theorem closedClass_stuDiagram (R : Diagram (Fin t) (Fin (m + 2))) :
    (stuDiagram v i q l R).closedClass k = R.closedClass k -
      (R.conj (Equiv.swap (Sum.inr (q - 1)) (Sum.inr q))).closedClass k := by
  classical
  set p := q - 1
  set σ : Equiv.Perm (HalfEdge (Fin t) (Fin (m + 2))) := Equiv.swap (Sum.inr p) (Sum.inr q)
  have hσ : R.conj σ = R.map (halfEdgeEquiv (Equiv.refl _) (Equiv.swap p q)) := by
    refine congrArg (fun e => R.map e) (Equiv.ext fun z => ?_)
    rcases z with ⟨x, j⟩ | a
    · simp [σ, halfEdgeEquiv, Equiv.swap_apply_of_ne_of_ne]
    · simp [σ, halfEdgeEquiv, Equiv.swap_apply_def]
      split_ifs <;> rfl
  by_cases h : R.IsLegLinked
  · have hq : q + 1 + Fin.last (m + 1) = q := by
      rw [add_assoc, add_comm (1 : Fin (m + 2)), Fin.last_add_one, add_zero]
    set L := (List.finRange (m + 2)).map (q + 1 + ·) with hL
    have hrot : (List.finRange (m + 2)).IsRotated L := finRange_isRotated_map_add (q + 1)
    set G : TangleDiagram Unit :=
      { R.toTangleDiagram h with
        legs := fun _ => L
        legs_nodup := fun _ => hrot.perm.nodup_iff.1 (List.nodup_finRange _)
        legs_disjoint := fun x y hxy => absurd (Subsingleton.elim x y) hxy
        legs_cover := fun a => ⟨(), hrot.mem_iff.1 (List.mem_finRange a)⟩ } with hG
    have hl1 : (List.finRange (m + 1)).map (fun x : Fin (m + 1) => q + 1 + x.castSucc) ++ [q] =
        L := by
      rw [hL, List.finRange_succ_last (n := m + 1), List.map_append, List.map_map,
        List.map_singleton, hq]
      rfl
    have hpm : q + 1 + (Fin.last m).castSucc = p := by
      rw [show p = q - 1 from rfl, eq_sub_iff_add_eq, add_assoc, Fin.coeSucc_eq_succ,
        Fin.succ_last, hq]
    have hl2 : G.legs () = (List.finRange m).map
        (fun x : Fin m => q + 1 + x.castSucc.castSucc) ++ p :: q :: [] := by
      show L = _
      rw [← hl1, List.finRange_succ_last, List.map_append, List.map_map, List.map_singleton, hpm,
        List.append_assoc]
      rfl
    have hstu := TangleSpace.of_stu (k := k) (κ := fun _ : Unit => SiteKind.circle) G (s := ())
      (p := p) (q := q) (sub_one_ne q) (Or.inr rfl) hl2
    have h1 : R.closedClass k = TangleSpace.of k _ G := by
      rw [closedClass, dif_pos h]
      refine TangleSpace.of_iso ⟨Equiv.refl _, Equiv.refl _, ?_, fun _ => ?_⟩
      · show R = R.map (halfEdgeEquiv (Equiv.refl (Fin t)) (Equiv.refl (Fin (m + 2))))
        rw [show halfEdgeEquiv (Equiv.refl (Fin t)) (Equiv.refl (Fin (m + 2))) = Equiv.refl _ from
          Equiv.ext fun z => by rcases z with ⟨x, j⟩ | a <;> rfl, map_refl]
      · show List.IsRotated (List.finRange (m + 2)) (L.map id)
        rwa [List.map_id]
    have hlσ : (R.conj σ).IsLegLinked := hσ ▸ isLegLinked_rename _ _ h
    have h2 : (R.conj σ).closedClass k =
        TangleSpace.of k _ (G.permLegs (Equiv.swap p q)) := by
      rw [closedClass, dif_pos hlσ]
      refine TangleSpace.of_iso ⟨Equiv.refl _, Equiv.swap p q, ?_, fun _ => ?_⟩
      · exact hσ
      · show List.IsRotated _ ((L.map (Equiv.swap p q)).map (Equiv.swap p q))
        rw [List.map_map]
        simpa [toTangleDiagram, Function.comp_def] using hrot
    set f := (finSuccEquiv' v).symm
    set g := legShift q l
    set E₀ := (G.fuse p q (sub_one_ne q)).graph.map (halfEdgeEquiv f g) with hE₀
    have he : stuDiagram v i q l R = E₀.conj (slotShift v i) := by
      ext z
      simp [hE₀, stuDiagram, stuEquiv, TangleDiagram.fuse, ofPerm, p, f, g]
      rfl
    have hlf : E₀.IsLegLinked := isLegLinked_rename f g (G.fuse p q (sub_one_ne q)).linked_leg
    rw [he, closedClass_conj_slotShift, closedClass, dif_pos hlf, h1, h2, ← hstu]
    refine TangleSpace.of_iso ⟨f, g, rfl, fun _ => ?_⟩
    show List.IsRotated (List.finRange (m + 1)) (((G.fuse p q (sub_one_ne q)).legs ()).map g)
    have hlegs : ((G.fuse p q (sub_one_ne q)).legs ()).map g =
        (List.finRange (m + 1)).map (l + 1 + ·) := by
      show (L.filterMap fun a : Fin (m + 2) =>
        if h : a ≠ q then some (⟨a, h⟩ : {a // a ≠ q}) else none).map g = _
      rw [← hl1, List.filterMap_append, List.filterMap_map]
      simp only [List.filterMap_cons, List.filterMap_nil, ne_eq, not_true_eq_false,
        dite_false, List.append_nil]
      rw [List.map_filterMap, ← List.filterMap_eq_map]
      refine List.filterMap_congr fun x _ => ?_
      have hx : q + 1 + x.castSucc ≠ q := fun e =>
        (Fin.castSucc_lt_last x).ne (add_left_cancel (e.trans hq.symm))
      simp only [Function.comp_apply, dif_pos hx, Option.map_some, Option.some.injEq]
      have : g.symm (x + (l + 1)) = ⟨q + 1 + x.castSucc, hx⟩ := by
        simp [g, legShift]
      rw [← this, Equiv.apply_symm_apply, add_comm x]
    rw [hlegs]
    exact finRange_isRotated_map_add (l + 1)
  · have hD : ¬(stuDiagram v i q l R).IsLegLinked :=
      fun e => h (isLegLinked_of_stuDiagram v i q l e)
    have hlσ : ¬(R.conj σ).IsLegLinked := fun e => h (by
      have := isLegLinked_rename (Equiv.refl (Fin t)) (Equiv.swap p q) e
      rwa [hσ, map_map, show (halfEdgeEquiv (Equiv.refl (Fin t)) (Equiv.swap p q)).trans
        (halfEdgeEquiv (Equiv.refl _) (Equiv.swap p q)) = Equiv.refl _ from by
          ext z; rcases z with ⟨x, j⟩ | a <;> simp [halfEdgeEquiv], map_refl] at this)
    rw [closedClass, closedClass, closedClass, dif_neg h, dif_neg hD, dif_neg hlσ, sub_zero]

end

end Jacobi.Invariance
