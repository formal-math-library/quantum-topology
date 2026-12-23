import Canon.Lemmas.CharacterVariety.CoordinateRings
import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationFunctions

/-!
# Polynomial functions on representations and the universal representation ring

`Canon.CharacterVariety.representationFunctions k G` is the algebra of the functions on the
representations of a group `G` in `SL₂(k)` that are polynomials in the matrix entries.  The official
`CharacterVariety.RepRing k G` has the same generators, subject only to the relations that hold in
every commutative `k`-algebra.

## Main results

* `Published2.Links.CharacterVariety.range_evalRepresentations`: over every field, the polynomial
  functions are the functions given by the elements of the official ring.
* `Published2.Links.CharacterVariety.quotientNilradicalEquiv`: over an algebraically closed field,
  for a finitely generated group, they are the official ring modulo its nilpotent elements.
* `Published2.Links.CharacterVariety.representationFunctions_complex`: over `ℂ` they are the
  official coordinate ring of the representation variety.
-/

open Canon.CharacterVariety CharacterVariety
open scoped MatrixGroups

noncomputable section

namespace Published2.Links.CharacterVariety

variable (k : Type*) [Field k] (G : Type*) [Group G]

/-- The elements of the universal representation ring as functions on the representations: the
value at `ρ` is the image under the homomorphism that classifies `ρ`. -/
def evalRepresentations : RepRing k G →ₐ[k] ((G →* SL(2, k)) → k) :=
  AlgHom.pi fun ρ => RepRing.liftHom ρ

variable {k G}

/-- The entries of the universal matrices give the entries of the images. -/
theorem evalRepresentations_univMatrix (g : G) (i j : Fin 2) (ρ : G →* SL(2, k)) :
    evalRepresentations k G (RepRing.univMatrix k G g i j) ρ = (ρ g).1 i j :=
  congrFun (congrFun (RepRing.map_liftHom_univMatrix ρ g) i) j

/-- **Polynomial functions.**  Over every field and for every group, the polynomial functions on the
representations are the functions given by the elements of the official universal representation
ring. -/
theorem range_evalRepresentations :
    (evalRepresentations k G).range = representationFunctions k G := by
  have h : (evalRepresentations k G).comp (RepRing.mk k G) =
      MvPolynomial.aeval fun (x : G × Fin 2 × Fin 2) (ρ : G →* SL(2, k)) =>
        (ρ x.1).1 x.2.1 x.2.2 :=
    MvPolynomial.algHom_ext fun x => funext fun ρ => by
      rw [MvPolynomial.aeval_X]
      exact evalRepresentations_univMatrix x.1 x.2.1 x.2.2 ρ
  rw [representationFunctions, Algebra.adjoin_range_eq_range_aeval, ← h, AlgHom.range_comp,
    (AlgHom.range_eq_top _).2 (RepRing.mk_surjective k G), Algebra.map_top]

/-- Over an algebraically closed field, for a finitely generated group, the elements of the
universal representation ring that vanish at every representation are the nilpotent ones. -/
theorem ker_evalRepresentations [IsAlgClosed k] [Group.FG G] :
    RingHom.ker (evalRepresentations k G) = nilradical (RepRing k G) := by
  ext x
  rw [RingHom.mem_ker, mem_nilradical]
  refine ⟨fun h => ?_, fun h => (h.map (evalRepresentations k G)).eq_zero⟩
  have := RepRing.finiteType (G := G) k
  refine Algebra.FiniteType.isNilpotent_of_forall_algHom_eq_zero (k := k) fun f => ?_
  rw [← RepRing.lift.apply_symm_apply f]
  exact congrFun h (RepRing.lift.symm f)

variable (k G) in
/-- **Polynomial functions and nilpotent elements.**  Over an algebraically closed field, for a
finitely generated group, the algebra of polynomial functions on the representations is the official
universal representation ring modulo its nilpotent elements. -/
def quotientNilradicalEquiv [IsAlgClosed k] [Group.FG G] :
    (RepRing k G ⧸ nilradical (RepRing k G)) ≃ₐ[k] representationFunctions k G :=
  (Ideal.quotientEquivAlgOfEq k ker_evalRepresentations.symm).trans
    ((Ideal.quotientKerEquivRange (evalRepresentations k G)).trans
      (Subalgebra.equivOfEq _ _ range_evalRepresentations))

/-- The isomorphism sends the class of an element to the function that the element gives. -/
theorem quotientNilradicalEquiv_mk [IsAlgClosed k] [Group.FG G] (x : RepRing k G) :
    (quotientNilradicalEquiv k G (Ideal.Quotient.mk _ x) : (G →* SL(2, k)) → k) =
      evalRepresentations k G x :=
  rfl

/-- Over the complex numbers the polynomial functions are the official coordinate ring of the
representation variety, for every group. -/
theorem representationFunctions_complex : representationFunctions ℂ G = coordinateRing G :=
  rfl

end Published2.Links.CharacterVariety
