import Canon.GaussDiagram.Based
import Canon.GaussDiagram.Reidemeister
import Mathlib.GroupTheory.Perm.Cycle.Concrete
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Cutting a Gauss diagram on a circle open at a base point

A based Gauss diagram `D` is the Gauss diagram `G` on one circle cut open at a base point if the
arrow ends `e 0, e 1, …` of `G`, met along the circle from the base point, are the points
`0, 1, …` of `D`, with the same heads, the same pairs and the same signs.  Then the points of `D`
are in bijection with the arrow ends of `G`, the walk along the circle of `G` is the walk through
the points of `D`, and `G` is determined by `D` up to the numbering of its arrows.
-/

namespace BasedGaussDiagram

variable {D : BasedGaussDiagram} {G G' : GaussDiagramB 1}

/-- The points of a cut-open diagram are in bijection with the arrow ends of the diagram on the
circle; the partner of a point is the other end of its arrow. -/
theorem exists_equiv_of_cut
    (h : ∃ e : Fin (2 * D.arrows) → Fin G.arrows × Bool, G.circle 0 = ↑(List.ofFn e) ∧
      ∀ i, (e i).2 = D.isHead i ∧ (e (D.partner i)).1 = (e i).1 ∧ G.sign (e i).1 = D.sign i) :
    ∃ e : Fin (2 * D.arrows) ≃ Fin G.arrows × Bool, G.circle 0 = ↑(List.ofFn e) ∧
      ∀ i, (e i).2 = D.isHead i ∧ e (D.partner i) = ((e i).1, !(e i).2) ∧
        G.sign (e i).1 = D.sign i := by
  obtain ⟨e, he, h⟩ := h
  have hinj : Function.Injective e := by
    have := G.nodup 0
    rwa [he, Cycle.nodup_coe_iff, List.nodup_ofFn] at this
  have hsurj : Function.Surjective e := by
    intro x
    obtain ⟨i, hi⟩ := G.mem_iff x
    have hx : x ∈ G.circle 0 := (hi 0).2 (Subsingleton.elim _ _)
    rwa [he, Cycle.mem_coe_iff, List.mem_ofFn] at hx
  refine ⟨Equiv.ofBijective e ⟨hinj, hsurj⟩, he, fun i => ⟨(h i).1, ?_, (h i).2.2⟩⟩
  refine Prod.ext (h i).2.1 ?_
  change (e (D.partner i)).2 = !(e i).2
  rw [(h (D.partner i)).1, D.isHead_partner, (h i).1]

/-- On one circle, the walk to the next arrow end is the cyclic permutation of the circle. -/
theorem next_eq_formPerm (G : GaussDiagramB 1) (l : List (Fin G.arrows × Bool))
    (hl : G.circle 0 = ↑l) : G.next = l.formPerm := by
  have key : ∀ (s : Cycle (Fin G.arrows × Bool)) (hs : s.Nodup), s = ↑l →
      s.formPerm hs = l.formPerm := by
    rintro _ hs rfl
    exact Cycle.formPerm_coe _ _
  simpa [GaussDiagramB.next] using key _ (G.nodup 0) hl

/-- `m` steps along the circle from the end at the point `i` lead to the end at the point
`i + m`, counted modulo the number of points. -/
theorem next_pow_apply (e : Fin (2 * D.arrows) ≃ Fin G.arrows × Bool)
    (he : G.circle 0 = ↑(List.ofFn e)) (i : Fin (2 * D.arrows)) (m : ℕ) :
    (G.next ^ m) (e i) =
      e ⟨((i : ℕ) + m) % (2 * D.arrows), Nat.mod_lt _ (Nat.pos_of_ne_zero fun h0 =>
        absurd i.2 (by omega))⟩ := by
  have hnd : (List.ofFn e).Nodup := List.nodup_ofFn.2 e.injective
  have hi : (i : ℕ) < (List.ofFn e).length := by rw [List.length_ofFn]; exact i.2
  have h1 := List.formPerm_pow_apply_getElem (List.ofFn e) hnd m i hi
  rw [next_eq_formPerm G _ he]
  simpa [List.getElem_ofFn, List.length_ofFn] using h1

/-- The Gauss diagram on the circle is determined by the cut-open diagram up to the numbering of
its arrows. -/
theorem iso_of_cut
    (h : ∃ e : Fin (2 * D.arrows) → Fin G.arrows × Bool, G.circle 0 = ↑(List.ofFn e) ∧
      ∀ i, (e i).2 = D.isHead i ∧ (e (D.partner i)).1 = (e i).1 ∧ G.sign (e i).1 = D.sign i)
    (h' : ∃ e : Fin (2 * D.arrows) → Fin G'.arrows × Bool, G'.circle 0 = ↑(List.ofFn e) ∧
      ∀ i, (e i).2 = D.isHead i ∧ (e (D.partner i)).1 = (e i).1 ∧ G'.sign (e i).1 = D.sign i) :
    G.Iso G' := by
  obtain ⟨e, he, hD⟩ := exists_equiv_of_cut h
  obtain ⟨e', he', hD'⟩ := exists_equiv_of_cut h'
  have h2 : ∀ i, (e' i).2 = (e i).2 := fun i => by rw [(hD i).1, (hD' i).1]
  -- the ends of `G'` at the points of the two ends of an arrow of `G`
  have hfst : ∀ i, (e' (e.symm ((e i).1, false))).1 = (e' i).1 := by
    intro i
    cases hb : (e i).2
    · rw [show ((e i).1, false) = e i from Prod.ext rfl hb.symm, Equiv.symm_apply_apply]
    · rw [show ((e i).1, false) = e (D.partner i) by rw [(hD i).2.1, hb]; rfl,
        Equiv.symm_apply_apply, (hD' i).2.1]
  have hfst' : ∀ i, (e (e'.symm ((e' i).1, false))).1 = (e i).1 := by
    intro i
    cases hb : (e' i).2
    · rw [show ((e' i).1, false) = e' i from Prod.ext rfl hb.symm, Equiv.symm_apply_apply]
    · rw [show ((e' i).1, false) = e' (D.partner i) by rw [(hD' i).2.1, hb]; rfl,
        Equiv.symm_apply_apply, (hD i).2.1]
  let σ : Fin G.arrows ≃ Fin G'.arrows :=
    { toFun := fun a => (e' (e.symm (a, false))).1
      invFun := fun a' => (e (e'.symm (a', false))).1
      left_inv := fun a => by
        have := hfst' (e.symm (a, false))
        simpa using this
      right_inv := fun a' => by
        have := hfst (e'.symm (a', false))
        simpa using this }
  have hσ : ∀ i, σ (e i).1 = (e' i).1 := hfst
  refine ⟨1, σ, fun i => ?_, fun a => ?_⟩
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [Equiv.Perm.one_apply, he, he', Cycle.map_coe, List.map_ofFn]
    congr 2
    funext i
    exact Prod.ext (hσ i) (h2 i).symm
  · have h1 := hσ (e.symm (a, false))
    rw [Equiv.apply_symm_apply] at h1
    have h3 := (hD (e.symm (a, false))).2.2
    rw [Equiv.apply_symm_apply] at h3
    rw [h1, (hD' _).2.2, ← h3]

/-- Reading a list from its second entry on, the first entry moved to the end, rotates it. -/
theorem ofFn_comp_finRotate {α : Type*} {N : ℕ} (f : Fin N → α) :
    List.ofFn (f ∘ finRotate N) = (List.ofFn f).rotate 1 := by
  refine List.ext_getElem (by simp) fun k h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_rotate, List.getElem_ofFn]
  simp only [List.length_ofFn, Function.comp_apply]
  congr 1
  have hk : k < N := by simpa using h1
  have : NeZero N := ⟨by omega⟩
  rw [finRotate_apply]
  ext
  simp [Fin.val_add]

/-- Reading a circle from its second arrow end on gives the same circle. -/
theorem coe_ofFn_comp_finRotate {α : Type*} {N : ℕ} (f : Fin N → α) :
    (↑(List.ofFn (f ∘ finRotate N)) : Cycle α) = ↑(List.ofFn f) := by
  rw [ofFn_comp_finRotate]
  exact Cycle.coe_eq_coe.2 (List.IsRotated.symm ⟨1, rfl⟩)

end BasedGaussDiagram
