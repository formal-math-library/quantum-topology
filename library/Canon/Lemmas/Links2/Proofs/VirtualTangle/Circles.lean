import Canon.Lemmas.Links2.Proofs.Virtual.VirtualLink
import Canon.Lemmas.StateCircles.TwoCycles
import Canon.Other.Proofs.Lemmas.Knot.DiagramIso
import Canon.Other.Proofs.Lemmas.Knot.GaussCircles
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CodeIso

/-!
# The components of a virtual link diagram

`Canon.UnorientedVirtualTangleDiagram.numComponents` counts the components that a tangle code draws.
A code without ends is a virtual link diagram, and officially the components of a virtual link are
the circles of its Gauss diagram, counted by `LinkGaussDiagram.numCircles`.  The two numbers are
equal, whatever orientation is used to read off the Gauss diagram, and every code has an
orientation.  For codes with ends see `Canon/Lemmas/Links2/Proofs/VirtualTangle/Components.lean`.

## Main results

* `Published2.Links.VirtualTangle.numComponents_eq_numCircles`: the two numbers agree.
* `Published2.Links.VirtualTangle.exists_isIso_toUnorientedDiagram`: every code can be oriented.
-/

open Canon

namespace Published2.Links.VirtualTangle

/-- Two involutions without fixed points on a finite set exchange the two classes of one division of
the set. -/
theorem exists_forall_eq_not {α : Type*} [Finite α] {f g : Equiv.Perm α} (hf : ∀ x, f (f x) = x)
    (hf' : ∀ x, f x ≠ x) (hg : ∀ x, g (g x) = x) (hg' : ∀ x, g x ≠ x) :
    ∃ out : α → Bool, ∀ x, out (f x) = !out x ∧ out (g x) = !out x := by
  classical
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin (Quotient (Equiv.Perm.SameCycle.setoid (g * f)))
  let c : α → Fin m := fun x => e (Quotient.mk _ x)
  have hc : ∀ x y, c x = c y ↔ (g * f).SameCycle x y := fun x y =>
    e.apply_eq_iff_eq.trans Quotient.eq
  have hne : ∀ x, c (f x) ≠ c x := fun x h =>
    StateCircles.not_sameCycle_alpha hf hf' hg hg' x ((hc _ _).1 h).symm
  have h1 : ∀ x, c (g x) = c (f x) := fun x =>
    (hc _ _).2 ⟨-1, by rw [zpow_neg_one, Equiv.Perm.inv_eq_iff_eq, Equiv.Perm.mul_apply, hf]⟩
  have h2 : ∀ x, c (f (g x)) = c x := fun x =>
    (hc _ _).2 ⟨1, by rw [zpow_one, Equiv.Perm.mul_apply, hf, hg]⟩
  refine ⟨fun x => decide (c x < c (f x)), fun x => ⟨?_, ?_⟩⟩
  · dsimp only
    rw [hf]
    by_cases h : c x < c (f x)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne x)]
  · dsimp only
    rw [h1, h2]
    by_cases h : c x < c (f x)
    · simp [h, not_lt.2 h.le]
    · simp [h, lt_of_le_of_ne (not_lt.1 h) (hne x)]

/-- Every code of a virtual link diagram can be oriented. -/
theorem exists_isIso_toUnorientedDiagram (D : UnorientedDiagram) :
    ∃ L : LinkDiagram, D.IsIso L.toUnorientedDiagram := by
  obtain ⟨out, h⟩ := exists_forall_eq_not (f := D.edge)
    (g := (Equiv.refl _).prodCongr (Equiv.addRight (2 : Fin 4))) D.edge_edge D.edge_ne
    (fun x => Prod.ext rfl (by simp [add_assoc])) (fun x hx => by
      have := congrArg Prod.snd hx
      simp at this)
  have hopp : ∀ c s, out (c, s + 2) = !out (c, s) := fun c s => (h (c, s)).2
  let k : Fin D.numCrossings → Fin 4 := fun c => if out (c, 0) then 2 else 0
  have hk : ∀ c (s : Fin 4), s + k c + k c = s := fun c s => by
    have : ∀ (b : Bool) (s : Fin 4), s + (if b then 2 else 0) + (if b then 2 else 0) = s := by
      decide
    exact this _ s
  have hk' : ∀ c (s : Fin 4), s - k c = s + k c := fun c s => by
    rw [sub_eq_iff_eq_add, hk]
  have hout : ∀ c s, out (c, s + k c) =
      (![false, out (c, 1 + k c), true, !out (c, 1 + k c)] : Fin 4 → Bool) s := fun c s => by
    have h0 : out (c, 0 + k c) = false := by
      cases h0 : out (c, 0)
      · simp [k, h0]
      · have := hopp c 0
        simp only [k, h0, if_true]
        simpa [h0] using this
    fin_cases s
    · exact h0
    · rfl
    · show out (c, 2 + k c) = true
      rw [show (2 : Fin 4) + k c = 0 + k c + 2 by rw [zero_add, add_comm], hopp, h0]
      rfl
    · show out (c, 3 + k c) = !out (c, 1 + k c)
      rw [show (3 : Fin 4) + k c = 1 + k c + 2 by rw [add_right_comm]; rfl, hopp]
  refine ⟨⟨D.rotate k, fun c => out (c, 1 + k c), fun x => ?_⟩, rfl, Equiv.refl _,
    fun c => out (c, 0), fun x => ?_⟩
  · refine (hout _ _).symm.trans (Eq.trans ?_ (congrArg (!·) (hout x.1 x.2)))
    refine Eq.trans ?_ (h (x.1, x.2 + k x.1)).1
    exact congrArg out (Prod.ext rfl (sub_add_cancel _ _))
  · show ((D.edge x).1, (D.edge x).2 + k (D.edge x).1) = (D.rotate k).edge (x.1, x.2 + k x.1)
    refine Eq.trans ?_ (D.rotate_edge k (x.1, x.2 + k x.1)).symm
    dsimp only
    rw [show (x.1, x.2 + k x.1 + k x.1) = x from Prod.ext rfl (hk x.1 x.2), hk']

/-- **The number of components of a virtual link diagram** without ends is the number of circles of
its Gauss diagram, for every orientation `L` of the diagram. -/
theorem numComponents_eq_numCircles (D : UnorientedVirtualTangleDiagram 0) {L : LinkDiagram}
    (h : D.toUnorientedDiagram.IsIso L.toUnorientedDiagram) :
    D.numComponents = (Virtual.gaussDiagramEquiv.symm L.gaussDiagram).numCircles := by
  rw [← D.numComponents_toUnorientedDiagram, h.numComponents_eq, ← L.numCircles_gaussDiagram,
    ← SharedLemmasB.numCircles_successorForm]
  exact congrArg GaussDiagram.numCircles (Virtual.gaussDiagramEquiv.apply_symm_apply _).symm

end Published2.Links.VirtualTangle
