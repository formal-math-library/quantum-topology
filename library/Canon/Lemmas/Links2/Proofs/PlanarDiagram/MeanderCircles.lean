import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.ClosingCircles
import Canon.Lemmas.BarNatan.JonesWenzl.SummandBound
import Canon.Lemmas.TemperleyLieb.MarkovTrace
import Canon.Published2.PlanarDiagram

/-!
# The circles of two smoothings glued along their boundary

When a smoothing is closed by another one with the same boundary points, the proofs count the closed
curves made of arcs of the two. Officially these are the circles that the two Temperley–Lieb
diagrams form together, as in a meander.

## Main statements

* `Published2.Links.PlanarDiagram.closingCircles_eq`: both numbers are equal.
-/

open BarNatan TemperleyLiebB

namespace Published2.Links.PlanarDiagram

variable {m n : ℕ}

/-- The colourings of the boundary points that are constant on the arcs of two diagrams are counted
by the circles of the meander. -/
theorem card_compat (a b : Diagram m n) :
    Nat.card {g : Fin m ⊕ Fin n → Bool // Compat a.1 g ∧ Compat b.1 g} =
      2 ^ Published2.PlanarDiagram.meanderCircles a b := by
  classical
  have h1 : (colMatrix Bool a.1 * colMatrix Bool b.flip.1).trace =
      2 ^ Published2.PlanarDiagram.meanderCircles a b := by
    rw [colMatrix_mul a.isPairing b.flip.isPairing, Matrix.trace_smul,
      trace_colMatrix (isPairing_stack a.isPairing b.flip.isPairing), Fintype.card_bool,
      smul_eq_mul, ← pow_add]
    rfl
  have h2 : colMatrix Bool b.flip.1 = (colMatrix Bool b.1).transpose := colMatrix_flipPartner _ _
  rw [← h1, h2, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Matrix.trace,
    ← (Equiv.sumArrowEquivProdArrow (Fin m) (Fin n) Bool).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Matrix.transpose_apply]
  unfold colMatrix wt
  change (if Compat a.1 (Sum.elim x y) ∧ Compat b.1 (Sum.elim x y) then 1 else 0) = _
  split_ifs <;> simp_all

/-- The colourings of the boundary points that are constant on the arcs of two smoothings are
counted by the circles of the closure. -/
theorem card_compat_toDiagram (Q O : Smoothing (m + n)) :
    Nat.card {g : Fin m ⊕ Fin n → Bool // Compat O.toDiagram.1 g ∧ Compat Q.toDiagram.1 g} =
      2 ^ Q.closingCircles O := by
  classical
  let F : ((Q.closing.SubstLoop fun _ => O.toArcDiagram) → Bool) →
      {g : Fin m ⊕ Fin n → Bool // Compat O.toDiagram.1 g ∧ Compat Q.toDiagram.1 g} := fun h =>
    ⟨fun x => h (Q.circleAt O (boundaryEquiv m n x)),
      fun x => by
        show h (Q.circleAt O (boundaryEquiv m n ((boundaryEquiv m n).symm _))) = _
        rw [Equiv.apply_symm_apply, Smoothing.circleAt_pair'],
      fun x => by
        show h (Q.circleAt O (boundaryEquiv m n ((boundaryEquiv m n).symm _))) = _
        rw [Equiv.apply_symm_apply, Smoothing.circleAt_pair]⟩
  have hF : Function.Bijective F := by
    refine ⟨fun h h' e => funext fun c => ?_, fun ⟨g, hO, hQ⟩ => ?_⟩
    · obtain ⟨q, rfl⟩ := Q.circleAt_surjective O c
      have := congrFun (congrArg Subtype.val e) ((boundaryEquiv m n).symm q)
      simpa [F] using this
    · have hO' : ∀ p, g ((boundaryEquiv m n).symm (O.pair p)) = g ((boundaryEquiv m n).symm p) :=
        fun p => by simpa [Smoothing.toDiagram] using hO ((boundaryEquiv m n).symm p)
      have hQ' : ∀ p, g ((boundaryEquiv m n).symm (Q.pair p)) = g ((boundaryEquiv m n).symm p) :=
        fun p => by simpa [Smoothing.toDiagram] using hQ ((boundaryEquiv m n).symm p)
      let φ : ArcDiagram.SubstEnd (Fin 1) (fun _ => m + n) 0 (fun _ => Fin 0)
          (fun _ i => i.elim0) → Bool :=
        Sum.elim (Sum.elim (fun x => x.elim0) fun y => g ((boundaryEquiv m n).symm y.2))
          fun y => Sum.elim (fun p => g ((boundaryEquiv m n).symm p)) (fun z => z.1.elim0) y.2
      have hφ : ∀ w w', ((curveSetoid
          (ArcDiagram.substArc_involutive Q.closing fun _ : Fin 1 => O.toArcDiagram)
          ArcDiagram.substSeam_involutive).r w w') → φ w = φ w' := fun w w' h =>
        apply_eq_of_curveSetoid _ _ φ
          (by
            rintro ((x | ⟨i, p⟩) | ⟨i, (p | y)⟩)
            exacts [x.elim0, hQ' p, hO' p, y.1.elim0])
          (by
            rintro ((x | ⟨i, p⟩) | ⟨i, (p | y)⟩)
            exacts [x.elim0, rfl, rfl, y.1.elim0]) h
      refine ⟨fun c => Quotient.lift φ hφ c.1, Subtype.ext (funext fun x => ?_)⟩
      show g ((boundaryEquiv m n).symm (boundaryEquiv m n x)) = g x
      rw [Equiv.symm_apply_apply]
  rw [← Nat.card_eq_of_bijective F hF, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_bool]
  rfl

/-- **The circles of a meander.** The number of closed curves made of arcs of two smoothings with
the same boundary points is the official number of circles that their diagrams form together. -/
theorem closingCircles_eq (Q O : Smoothing (m + n)) :
    Q.closingCircles O =
      Published2.PlanarDiagram.meanderCircles (O.toDiagram : Diagram m n) Q.toDiagram :=
  Nat.pow_right_injective le_rfl ((card_compat_toDiagram Q O).symm.trans (card_compat _ _))

end Published2.Links.PlanarDiagram
