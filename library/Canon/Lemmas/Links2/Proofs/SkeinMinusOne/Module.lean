import Canon.Bridge.Proofs.Skein.Equiv
import Canon.Other.Proofs.Lemmas.Skein.MinusOneEquiv
import Canon.Skein.SkeinModuleNegOne

/-!
# The skein module at `A = -1`

The proofs take the skein module at `A = -1` to be the tensor product of `ℂ`, on which `A` acts as
`-1`, with the skein module over `ℤ[A, A⁻¹]`.  The official `Skein.SkeinModuleNegOne` is the
quotient of the complex vector space on the isotopy classes of framed links by the relations at
`A = -1`.  For every oriented three-manifold without boundary the two are isomorphic, in exactly one
way that takes the class of a link, given by framed curves, to the class of the annuli around it.

## Main results

* `Published2.Links.SkeinMinusOne.existsUnique_linearEquiv`: there is one such isomorphism.
* `Published2.Links.SkeinMinusOne.moduleEquiv`: the isomorphism.
* `Published2.Links.SkeinMinusOne.moduleEquiv_mk`: its values on the classes of links.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.SkeinMinusOne

open _root_.Skein _root_.Skein.OtherBridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M] [BoundarylessManifold I M]
  (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)

include hE in
/-- In an oriented three-manifold without boundary there is exactly one linear isomorphism from the
skein module at `A = -1` of the proofs to the official one that takes the class of every link to the
class of the annuli around it. -/
theorem existsUnique_linearEquiv :
    ∃! e : Canon.SkeinModuleAtMinusOne o.toOther ≃ₗ[ℂ] SkeinModuleNegOne o,
      ∀ (L : Canon.FramedLink I M) (U : FramedLink I M),
        linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U →
          e (Canon.SkeinModuleAtMinusOne.mk o.toOther L) = SkeinModuleNegOne.mk o U := by
  obtain ⟨e, he⟩ := Canon.SkeinModuleAtMinusOne.exists_linearEquiv_skeinModule (o := o.toOther)
  refine ⟨e.trans (skeinModuleEquiv o hE ℂ (-1)), fun L U h => ?_, fun e' he' => ?_⟩
  · exact (congrArg (skeinModuleEquiv o hE ℂ (-1)) (he L)).trans
      (skeinModuleEquiv_mk o hE ℂ (-1) L U h)
  · have key : (e.symm.trans e').toLinearMap = (skeinModuleEquiv o hE ℂ (-1)).toLinearMap :=
      Canon.SkeinModule.hom_ext fun L => by
        obtain ⟨U, hU⟩ := Quotient.exists_rep (linkClass L)
        have h1 : e.symm (Canon.SkeinModule.mk o.toOther ℂ (-1) L) =
            Canon.SkeinModuleAtMinusOne.mk o.toOther L := by rw [← he, e.symm_apply_apply]
        exact ((congrArg e' h1).trans (he' L U hU.symm)).trans
          (skeinModuleEquiv_mk o hE ℂ (-1) L U hU.symm).symm
    refine LinearEquiv.ext fun x => ?_
    exact (congrArg e' (e.symm_apply_apply x)).symm.trans (LinearMap.congr_fun key (e x))

/-- The isomorphism of the two skein modules at `A = -1`, for an oriented three-manifold without
boundary. -/
def moduleEquiv : Canon.SkeinModuleAtMinusOne o.toOther ≃ₗ[ℂ] SkeinModuleNegOne o :=
  (existsUnique_linearEquiv o hE).choose

/-- The class of a link in the module of the proofs goes to the official class of the annuli around
the link. -/
theorem moduleEquiv_mk (L : Canon.FramedLink I M) (U : FramedLink I M)
    (h : linkClass L = Quotient.mk (FramedLink.isotopySetoid I M) U) :
    moduleEquiv o hE (Canon.SkeinModuleAtMinusOne.mk o.toOther L) = SkeinModuleNegOne.mk o U :=
  (existsUnique_linearEquiv o hE).choose_spec.1 L U h

end Published2.Links.SkeinMinusOne
