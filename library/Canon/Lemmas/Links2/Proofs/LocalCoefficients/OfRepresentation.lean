import Canon.KnotResurgence.OneLoopTorsion.Proofs.Invariance.Representation
import Canon.Lemmas.Links2.Proofs.LocalCoefficients.SingularLocalSystem
import Canon.Published2.LocalCoefficients.OfRepresentation

/-!
# The local system of a matrix representation

The proof that the one-loop torsion is invariant attaches a local system to a representation of the
fundamental group by invertible matrices.  It is the official local system of this representation.
-/

noncomputable section

open CategoryTheory

namespace Published2.Links.LocalCoefficients

open SpineCalculus.Singular

variable {X : Type*} [TopologicalSpace X] {x₀ : X} (γ : ∀ x, Path.Homotopic.Quotient x₀ x)
  {R : Type*} [CommRing R] {r : ℕ}
  (ρ : FundamentalGroup X x₀ →* Matrix.GeneralLinearGroup (Fin r) R)

/-- A representation by invertible matrices, as a representation on column vectors. -/
def matrixRepresentation : Representation R (FundamentalGroup X x₀) (Fin r → R) :=
  (Units.coeHom _).comp (Matrix.GeneralLinearGroup.toLin.toMonoidHom.comp ρ)

/-- **The two local systems agree.**  The local system that the proof attaches to a representation
by invertible matrices is the official local system of the representation, for every choice of
paths from the base point. -/
theorem system_ofRepresentation :
    system (SpineCalculus.Singular.LocalSystem.ofRepresentation γ ρ) =
      Published2.LocalCoefficients.ofRepresentation γ (matrixRepresentation ρ) := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun x y q => ?_
  induction q using _root_.Quotient.inductionOn with | _ p => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  refine congrArg (fun g => ModuleCat.ofHom (matrixRepresentation ρ g)) ((loopOf_eq γ
    ((pathEdge p).comp edgePoint) p fun t => ?_).trans ?_)
  · exact congrArg p (stdSimplexHomeomorphUnitInterval.apply_symm_apply t).symm
  · exact Path.Homotopic.Quotient.trans_assoc _ _ _

end Published2.Links.LocalCoefficients
