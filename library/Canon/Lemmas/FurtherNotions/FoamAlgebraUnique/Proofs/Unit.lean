/-
The value of the empty diagram in two algebras of foam homology.
-/
import Canon.Lemmas.FurtherTheory.TreeChart.Proofs.EmptyRow
import Canon.Lemmas.FurtherTheory.TreeChart.ShellReading
import Canon.Lemmas.Lasagna.TwoHandle.KhR.Foam

/-!
# The value of the empty diagram in two algebras of foam homology

Maps between two lasagna algebras of foam homology that keep the classes of drawn links send the
value of the diagram without balls and without surface to its value: in both algebras it is the
class of the empty foam.

## Main results

* `FoamCat.evaluate_comm_of_isEmpty`: the theorem.
-/

open FurtherTheory.TreeChart GlFoam Lasagna
open scoped DirectSum

noncomputable section

namespace FoamCat

variable {k : Type} [CommRing k] {N : ℕ} {A B : Theory.{0} k N}
  {e : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, A.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}
  {e' : ∀ (X : DrawnLink) (K : SphereLink), IsVerticalLink K X.link →
    ∀ p : ℤ × ℤ, B.space K p ≃ₗ[k] KhR.part N k X.diagram (framedDegree N X p)}

/-- Every reading sends the value of a diagram without balls and without surface to the class of
the empty foam. -/
theorem coe_reading_of_isEmpty (he : IsReading A e) {O : SphereLink}
    (hO : IsVerticalLink O DrawnExamples.empty.link)
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) O) (hZ : Z.surface.carrier = ∅) :
    (e _ O hO _ (A.evaluate Z (fun e => e.elim) fun e => e.elim)).1 =
      KhovanovStudies.LasagnaAlgebra.emptyUnit N k := by
  let r := Equiv.equivOfIsEmpty (Fin 0) Empty
  refine (coe_eq_of_of_eq hO ?_).trans (eval_of_isEmptyClass he rfl hO (Z.reindex r) hZ
    (fun i => (r i).elim) (fun i => (r i).elim) isEmptyClass_emptyUnit)
  exact (A.of_evaluate_reindex Z r (fun i => i.elim0) (fun e : Empty => e.elim)
    fun e => e.elim).symm

/-- **The value of the empty diagram** goes to the value of the empty diagram. -/
theorem evaluate_comm_of_isEmpty (he : IsReading A e) (he' : IsReading B e')
    (θ : ∀ K p, A.space K p →ₗ[k] B.space K p)
    (hθ : ∀ X K hK p x, (e' X K hK p (θ K p x)).1 = (e X K hK p x).1) {O : SphereLink}
    (Z : Diagram (fun e : Empty => (e.elim : SphereLink)) O) (hZ : Z.surface.carrier = ∅) :
    θ O _ (A.evaluate Z (fun e => e.elim) fun e => e.elim) =
      B.evaluate Z (fun e => e.elim) fun e => e.elim := by
  obtain rfl : O = emptySphereLink := (OrientedFramedLink.eq_empty_iff_carrier_eq_empty O).2 <| by
    have h := Z.crosses_standard'.1
    rw [hZ, Set.empty_inter] at h
    exact Set.image_eq_empty.1 h.symm
  have hO : IsVerticalLink emptySphereLink DrawnExamples.empty.link :=
    isVerticalLink_empty DrawnExamples.empty.link rfl
  refine (e' _ _ hO _).injective (Subtype.ext ?_)
  rw [hθ, coe_reading_of_isEmpty he hO Z hZ, coe_reading_of_isEmpty he' hO Z hZ]

end FoamCat

end
