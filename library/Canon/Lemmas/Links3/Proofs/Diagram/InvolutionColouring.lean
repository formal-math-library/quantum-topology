import Canon.Bridge.Proofs.Montesinos.TangleRow
import Canon.Diagram.QuandleCocycle

/-!
# Colourings by involutions are quandle colourings

The proofs colour the slots and the free circles of a code of a link diagram by involutions of a
group that form a set closed under conjugation, `Canon.UnorientedDiagram.Colouring`.  Such a set is
a quandle under conjugation, and these colourings are the official colourings
`Diagram.PD.QuandleColouring` of the diagram by this quandle, whatever the orientation of the
diagram.

The colourings `Diagram.IsTangleColouring` of the darts and ends of a tangle diagram obey the same
rules.  Those with equal colours at the two top ends and at the two bottom ends are the official
colourings of the diagram in which the ends of the tangle are joined in these pairs.

## Main definitions

* `Published3.Links.InvolutionColouring.conjugationQuandle`

## Main results

* `Published3.Links.InvolutionColouring.exists_equiv_quandleColouring`: the colourings of a code.
* `Published3.Links.InvolutionColouring.exists_quandleColouring_numerator_iff`: the colourings of a
  tangle diagram.
-/

open Canon Diagram Quandles

namespace Published3.Links.InvolutionColouring

variable {G : Type*} [Group G]

/-- A set of involutions that is closed under conjugation is a quandle, `x` acting on `y` by
conjugation. -/
abbrev conjugationQuandle (M : InvolutionClass G) : Quandle M.carrier where
  act x y := ⟨x * y * (x : G)⁻¹, M.conj_mem y y.2 x⟩
  self_distrib := Subtype.ext (by simp [mul_assoc])
  invAct x y := ⟨(x : G)⁻¹ * y * x, by simpa using M.conj_mem y y.2 (x : G)⁻¹⟩
  left_inv x y := Subtype.ext (by simp [mul_assoc])
  right_inv x y := Subtype.ext (by simp [mul_assoc])
  fix := Subtype.ext (by simp)

attribute [local instance] conjugationQuandle

variable {M : InvolutionClass G}

/-- An involution acts by conjugation, and it is its own inverse. -/
theorem eq_act_iff {x y z : M.carrier} : z = x ◃ y ↔ (z : G) = x * y * x := by
  rw [← Subtype.coe_inj]
  show (z : G) = x * y * (x : G)⁻¹ ↔ _
  rw [M.inv_eq x.2]

/-- Acting twice by an involution changes nothing. -/
theorem eq_act_comm {x y z : M.carrier} : z = x ◃ y ↔ y = x ◃ z := by
  have h := M.mul_self x x.2
  rw [eq_act_iff, eq_act_iff]
  constructor <;> intro e <;> rw [e] <;> simp only [← mul_assoc, h, one_mul] <;>
    rw [mul_assoc, h, mul_one]

variable (P : PD) (o : P.Orientation)

/-- The under dart to the right of the over strand is at one of the even slots. -/
theorem rightUnderDart_eq (c : P.Crossing) :
    P.rightUnderDart o c = P.slotMap (c, 0) ∨ P.rightUnderDart o c = P.slotMap (c, 2) := by
  have h : ∀ i : ZMod 4, P.slotMap (c, i) = (c, i + if P.oddOver c then 0 else 1) := fun _ => rfl
  rw [h, h, PD.rightUnderDart]
  cases P.oddOver c
  · cases o.out (c, 0)
    exacts [Or.inl rfl, Or.inr rfl]
  · cases o.out (c, 1)
    exacts [Or.inr rfl, Or.inl rfl]

/-- A function on the darts obeys the rules of a quandle colouring at the crossings exactly when on
the slots it obeys those of a colouring by involutions. -/
theorem rules_iff (f : P.Dart → M.carrier) :
    ((∀ d, P.isOver d = true → f (P.opp d) = f d) ∧
      ∀ c, f (P.opp (P.rightUnderDart o c)) =
        f (P.rot (P.rightUnderDart o c)) ◃ f (P.rightUnderDart o c)) ↔
    (∀ c, f (P.slotMap (c, 1)) = f (P.slotMap (c, 3))) ∧
      ∀ c, f (P.slotMap (c, 2)) = f (P.slotMap (c, 1)) ◃ f (P.slotMap (c, 0)) := by
  have hopp : ∀ (c : P.Crossing) (i : ZMod 4), P.opp (P.slotMap (c, i)) = P.slotMap (c, i + 2) :=
    fun c i => Prod.ext rfl (add_right_comm _ _ _)
  have hrot : ∀ (c : P.Crossing) (i : ZMod 4), P.rot (P.slotMap (c, i)) = P.slotMap (c, i + 1) :=
    fun c i => Prod.ext rfl (add_right_comm _ _ _)
  have h₁ : (∀ d, P.isOver d = true → f (P.opp d) = f d) ↔
      ∀ c, f (P.slotMap (c, 1)) = f (P.slotMap (c, 3)) := by
    constructor
    · intro h c
      have := h (P.slotMap (c, 3)) (by rw [P.isOver_slotMap]; rfl)
      rwa [hopp] at this
    · intro h d hd
      obtain ⟨⟨c, i⟩, rfl⟩ := P.slotMap.surjective d
      rw [P.isOver_slotMap, decide_eq_true_iff] at hd
      rw [hopp]
      rcases hd with rfl | rfl
      exacts [(h c).symm, h c]
  rw [h₁]
  refine and_congr_right fun h => forall_congr' fun c => ?_
  rcases rightUnderDart_eq P o c with e | e
  · rw [e, hopp, hrot]
    exact Iff.rfl
  · rw [e, hopp, hrot, h c]
    exact eq_act_comm

/-- **Colourings by involutions are quandle colourings.**  The colourings of a link diagram by a
set of involutions correspond to the colourings of the oriented diagram by the quandle that the
set forms under conjugation, with the same colours. -/
theorem exists_equiv_quandleColouring (M : InvolutionClass G) :
    ∃ e : P.toUnoriented.Colouring M ≃ P.QuandleColouring o M.carrier,
      ∀ C, (∀ x, ((e C).dart (P.slotMap x) : G) = C.slot x) ∧
        ∀ i, ((e C).loop i : G) = C.circle i := by
  have hC (C : P.toUnoriented.Colouring M) := (rules_iff P o (M := M)
    fun d => ⟨C.slot (P.slotMap.symm d), C.slot_mem _⟩).2 (by
      simp only [Equiv.symm_apply_apply]
      exact ⟨fun c => Subtype.ext (C.slot_over c), fun c => eq_act_iff.2 (C.slot_under c)⟩)
  have hQ (Q : P.QuandleColouring o M.carrier) := (rules_iff P o Q.dart).1 ⟨Q.dart_opp, Q.dart_act⟩
  refine ⟨{
    toFun := fun C =>
      { dart := fun d => ⟨C.slot (P.slotMap.symm d), C.slot_mem _⟩
        loop := fun i => ⟨C.circle i, C.circle_mem i⟩
        dart_edge := fun d => Subtype.ext ?_
        dart_opp := (hC C).1
        dart_act := (hC C).2 }
    invFun := fun Q =>
      { slot := fun x => Q.dart (P.slotMap x)
        circle := fun i => Q.loop i
        slot_mem := fun x => (Q.dart _).2
        circle_mem := fun i => (Q.loop i).2
        slot_edge := fun x => ?_
        slot_over := fun c => congrArg Subtype.val ((hQ Q).1 c)
        slot_under := fun c => eq_act_iff.1 ((hQ Q).2 c) }
    left_inv := fun C => ?_
    right_inv := fun Q => ?_ }, fun C => ⟨fun x => ?_, fun i => rfl⟩⟩
  · exact (congrArg (fun y => C.slot (P.slotMap.symm (P.edge y)))
      (P.slotMap.apply_symm_apply d)).symm.trans (C.slot_edge _)
  · exact congrArg Subtype.val ((congrArg Q.dart (P.slotMap_edge_toUnoriented x)).trans
      (Q.dart_edge _))
  · exact UnorientedDiagram.Colouring.ext
      (funext fun x => congrArg C.slot (P.slotMap.symm_apply_apply x)) rfl
  · exact PD.QuandleColouring.ext
      (funext fun d => congrArg Q.dart (P.slotMap.apply_symm_apply d)) rfl
  · exact congrArg C.slot (P.slotMap.symm_apply_apply x)

/-- **Colourings of tangle diagrams by involutions are quandle colourings.**  Colours of the darts
at the crossings of a tangle diagram belong to a colouring of the tangle by involutions that has
equal colours at the two top ends and at the two bottom ends exactly when they are the colours of
a quandle colouring of the numerator closure, in which the ends are joined in these pairs. -/
theorem exists_quandleColouring_numerator_iff (hM : M.carrier.Nonempty) (T : TangleB.PD 2 2)
    (o : (numerator T).Orientation) (f : (numerator T).Dart → M.carrier) :
    (∃ c, IsTangleColouring M T c ∧ c (.inr endNW) = c (.inr endNE) ∧
        c (.inr endSW) = c (.inr endSE) ∧ ∀ d, c (.inl d) = f d) ↔
      ∃ Q : (numerator T).QuandleColouring o M.carrier, Q.dart = f := by
  obtain ⟨e, he⟩ := exists_equiv_quandleColouring (numerator T) o M
  have hdart (C) (d : (numerator T).Dart) :
      ((e C).dart d : G) = C.slot ((numerator T).slotMap.symm d) :=
    (congrArg (fun d => ((e C).dart d : G)) ((numerator T).slotMap.apply_symm_apply d)).symm.trans
      ((he C).1 _)
  constructor
  · rintro ⟨c, hc, hN, hS, hf⟩
    obtain ⟨C, hC⟩ := hc.exists_colouring_numerator hN hS
    exact ⟨e C, funext fun d => Subtype.ext ((hdart C d).trans ((hC d).trans (hf d)))⟩
  · rintro ⟨Q, rfl⟩
    obtain ⟨C, rfl⟩ := e.surjective Q
    obtain ⟨c, hc, hN, hS, hC⟩ := exists_tangleColouring_of_numerator C hM.some_mem
    exact ⟨c, hc, hN, hS, fun d => (hC d).symm.trans (hdart C d).symm⟩

end Published3.Links.InvolutionColouring
