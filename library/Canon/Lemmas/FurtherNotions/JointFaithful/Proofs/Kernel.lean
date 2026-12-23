/-
The skeins that act by zero on the spaces of a surface with coloured banded points.
-/
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.Descent
import Canon.Lemmas.FurtherNotions.JointFaithful.Proofs.FlatTest
import Canon.Lemmas.FurtherNotions.PointAction.Proofs.PointedSurface

/-!
# The kernel of the action of the skeins

Let `S` be a connected surface with banded points whose colours are colours of the theory `V_p`.
The skeins of the thickened surface without the centres of the points act on the space `V_p` of `S`
with these points.  Only the relations of the operator space act by zero.  Only the skeins of the
radical act by zero for all the colourings.

## Main results

* `FurtherNotions.JointFaithful.ker_markedMap_le`: the kernel for one colouring.
* `FurtherNotions.JointFaithful.mem_radical_of_markedMap_eq_zero`: the kernel for all colourings.
-/

open scoped Manifold ContDiff
open BordismB Function Manifold Set WRT

noncomputable section

namespace FurtherNotions.JointFaithful

open PointAction MarkedPoints

variable {S : ExtendedSurface} [ConnectedSpace S.surface.carrier] {P : BandedPoints S} {p : ℕ}
  {A : ℂˣ} (hp : 3 ≤ p) (hA : orderOf A = 2 * p) (hP : (markedPoints P).Nonempty)
include hP

/-- **The kernel for one colouring.**  If the colours of the banded points are colours of the theory
`V_p`, only the relations of the operator space act by zero on the space of a connected surface with
these points. -/
theorem ker_markedMap_le (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ)
    {d : S.surface.carrier → ℕ} (hd : ∀ i, d (P.interval i 0) = P.colour i)
    (hdp : ∀ i, P.colour i ∈ theoryColours p) :
    LinearMap.ker (markedMap P hp hA) ≤ QuantumRep.relations (markedOrientation P) A c d := by
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨e, hec, he⟩ := exists_mem_relations_iff S.surface.orientation hS (finite_markedPoints P)
    hp hA' c (d := d) (by
      rintro _ ⟨i, rfl⟩
      exact ⟨_, hdp i, congrArg _ (hd i).symm⟩)
  intro x hx
  rw [he, ← (offEquiv P A).apply_symm_apply (e * x)]
  exact mem_radical_of_pairing_eq_zero hp hA hP (markedPairing_mul_eq_zero hp hA hS hP c hd hdp
    (fun x => (he x).1) hec hx)

/-- **The kernel for all colourings.**  Only the skeins of the radical act by zero on the spaces of
a connected surface with banded points for all their colourings by colours of the theory `V_p`. -/
theorem mem_radical_of_markedMap_eq_zero {x : Skein.SkeinModule (markedOrientation P) ℂ A}
    (hx : ∀ n : Fin P.count → ℕ, (∀ i, n i ∈ theoryColours p) →
      markedMap { P with colour := n } hp hA x = 0) :
    x ∈ QuantumRep.radical (markedOrientation P) A := by
  obtain ⟨g, hS⟩ := exists_isOfType S.surface
  have hA' : IsPrimitiveRoot (A : ℂ) (2 * p) :=
    IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)
  obtain ⟨Φ, hΦ⟩ := exists_operatorSpace_equiv_pi S.surface.orientation hS (finite_markedPoints P)
    hp hA' fun _ => 0
  rw [← Submodule.Quotient.mk_eq_zero, ← Φ.map_eq_zero_iff]
  funext δ
  let m : Fin P.count → markedPoints P := fun i => ⟨P.interval i 0, i, rfl⟩
  have h1 := ker_markedMap_le (P := { P with colour := fun i => δ (m i) }) hp hA hP (fun _ => 0)
    (d := extend Subtype.val (fun x => (δ x : ℕ)) 0)
    (fun i => Subtype.val_injective.extend_apply _ _ (m i)) (fun i => (δ (m i)).2)
    (hx _ fun i => (δ (m i)).2)
  have h2 : (LinearMap.proj δ).comp (Φ.toLinearMap.comp (Submodule.mkQ _)) = Submodule.mkQ _ :=
    Skein.SkeinModule.hom_ext _ ℂ A fun L => hΦ L δ
  exact (LinearMap.congr_fun h2 x).trans ((Submodule.Quotient.mk_eq_zero _).2 h1)

end FurtherNotions.JointFaithful
