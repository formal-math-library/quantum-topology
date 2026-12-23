/-
Struts and their exponentials among the open Jacobi diagrams of one colour.
-/
import Canon.Aarhus.Proofs.RationalSurgery.ChainClosure
import Canon.FiniteTypeFoundations.JacobiCategory.Space
import Canon.Lemmas.SharedLemmasB.JacobiReading.Legs
import Canon.Lemmas.Links2.Proofs.JacobiDiagrams.ColouredOperator

/-!
# Struts of one colour

The strut `Aarhus.openStrut` of the proofs is an open Jacobi diagram, whose legs have no colour.
It is the official strut `Jacobi.colouredStrut` in the case of one colour.  The exponential
`Aarhus.strutExp s` of `s` times it is the official exponential of struts
`FiniteTypeFoundations.JacobiSeries.expStruts`, for one colour and the matrix with the entry `s`.
The official series may have components without legs, and the open diagrams form a subalgebra.

## Main definition

* `Published2.Links.Aarhus.openInclusion`: the inclusion of the open diagrams in the official
  diagrams with one colour.

## Main statements

* `Published2.Links.Aarhus.oneColour_openStrut`: the struts agree.
* `Published2.Links.Aarhus.map_openInclusion_strutExp`: their exponentials agree.
-/

noncomputable section

open Jacobi FiniteTypeFoundations

namespace Published2.Links.Aarhus

universe u

/-- **The struts agree.**  The strut of the proofs is the official strut whose ends have the same
colour, when there is only one colour. -/
theorem oneColour_openStrut :
    JacobiDiagrams.oneColour ℂ _root_.Aarhus.openStrut = colouredStrut ℂ 0 0 :=
  GaussianParts.atColour_strut 0

variable (k : Type u) [CommRing k]

/-- The one place for the legs of an open diagram is the one colour. -/
theorem isPartialInv_inr : Function.IsPartialInv (Sum.inr : Unit → Empty ⊕ Unit)
    (Sum.elim Empty.elim some) := by
  rintro ⟨⟩ (x | ⟨⟩)
  exacts [x.elim, by simp]

theorem basedKinds_inr (c : Unit) :
    BasedSpace.basedKinds (Empty.elim : Empty → Bool) Unit (.inr c) = SiteKind.asterisk :=
  rfl

/-- Open diagrams as diagrams without skeleton whose legs have one colour. -/
def toBasedSpace : OpenSpace k →ₗ[k] BasedSpace k (Empty.elim : Empty → Bool) Unit :=
  BasedSpace.ofTangle k _ Unit ∘ₗ TangleSpace.embedSites k _ _ isPartialInv_inr basedKinds_inr

/-- The inclusion `openInclusion` as a linear map. -/
def openInclusionLinear : OpenSpace k →ₗ[k] DiagramSpace k Unit :=
  toBasedSpace k

theorem openInclusionLinear_of (D : TangleDiagram Unit) :
    openInclusionLinear k (TangleSpace.of k _ D) = DiagramSpace.of k D.graph fun _ => () := by
  have h : toBasedSpace k (TangleSpace.of k _ D) =
      BasedSpace.of k _ Unit (D.embedSites isPartialInv_inr).toSupport := by
    rw [toBasedSpace, LinearMap.comp_apply, TangleSpace.embedSites_of, BasedSpace.ofTangle_of]
  exact h.trans (DiagramSpace.basedOf_eq _)

variable [Invertible (2 : k)]

/-- The inclusion of the algebra of open diagrams, in which every component has a leg, in the
official algebra of diagrams with one colour. -/
def openInclusion : OpenSpace k →ₐ[k] DiagramSpace k Unit :=
  AlgHom.ofLinearMap (openInclusionLinear k)
    (by
      rw [OpenSpace.one_def, openInclusionLinear_of, DiagramSpace.one_def,
        ← DiagramSpace.of_map (TangleDiagram.empty Unit).graph (Equiv.equivOfIsEmpty Empty (Fin 0))
          (Equiv.equivOfIsEmpty Empty (Fin 0)) _ Fin.elim0 fun l => l.elim]
      exact congrArg (DiagramSpace.of k · Fin.elim0)
        (Diagram.ext fun x => by rcases x with ⟨v, -⟩ | l; exacts [v.elim0, l.elim0]))
    (LinearMap.congr_fun₂ (f := (LinearMap.mul k _).compr₂ (openInclusionLinear k))
      (g := (LinearMap.mul k _).compl₁₂ (openInclusionLinear k) (openInclusionLinear k))
      (TangleSpace.hom_ext fun D => TangleSpace.hom_ext fun E => by
        rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          LinearMap.mul_apply', OpenSpace.of_mul_of, openInclusionLinear_of, openInclusionLinear_of,
          openInclusionLinear_of, DiagramSpace.of_mul_of]
        exact congrArg (DiagramSpace.of k _) (funext fun l => Subsingleton.elim _ _)))

/-- The inclusion takes a diagram to the class of the same graph. -/
theorem openInclusion_of (D : TangleDiagram Unit) :
    openInclusion k (TangleSpace.of k _ D) = DiagramSpace.of k D.graph fun _ => () :=
  openInclusionLinear_of k D

/-- The inclusion is injective. -/
theorem openInclusion_injective : Function.Injective (openInclusion k) :=
  (SharedLemmasB.JacobiReading.ofTangle_injective k _).comp (TangleSpace.embedSites_injective ..)

/-- The inclusion keeps the degree. -/
theorem openInclusion_mem_degreePart (d : ℕ) (x : OpenSpace k)
    (hx : x ∈ TangleSpace.degreePart k (fun _ : Unit => SiteKind.asterisk) d) :
    openInclusion k x ∈ DiagramSpace.degreePart k Unit d := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    rw [openInclusion_of]
    refine DiagramSpace.of_mem_degreePart D.graph _ ?_
    obtain ⟨r, hr⟩ := DiagramSpace.even_card_vertices D.graph
    rw [TangleDiagram.degree] at hD
    omega
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul r x _ hx => rw [map_smul]; exact Submodule.smul_mem _ r hx

/-- The strut of the proofs is the strut of the one colour also where components without legs are
allowed. -/
theorem openInclusion_openStrut :
    openInclusion ℂ _root_.Aarhus.openStrut = DiagramSpace.strut ℂ () () :=
  (openInclusion_of ℂ SmallDiagram.strut).trans
    (congrArg (DiagramSpace.of ℂ SmallDiagram.strut.graph) (Subsingleton.elim _ _))

/-- **The exponentials agree.**  The series `exp (s ⌢)` of the proofs is the official exponential of
struts, for one colour and the matrix with the one entry `s`. -/
theorem map_openInclusion_strutExp (s : ℂ) :
    GradedCompletion.map (openInclusion ℂ) (openInclusion_mem_degreePart ℂ)
        (_root_.Aarhus.strutExp s) =
      JacobiSeries.expStruts ℂ (.of fun _ _ : Unit => s) := by
  rw [_root_.Aarhus.strutExp, GradedCompletion.map_exp, JacobiSeries.expStruts]
  refine congrArg _ (GradedCompletion.ext fun d => ?_)
  rw [GradedCompletion.component_map, GradedCompletion.component_ofHomogeneous,
    GradedCompletion.component_ofHomogeneous]
  split_ifs
  · simp [openInclusion_openStrut, DiagramSpace.strutsOfMatrix]
  · exact map_zero _

end Published2.Links.Aarhus
