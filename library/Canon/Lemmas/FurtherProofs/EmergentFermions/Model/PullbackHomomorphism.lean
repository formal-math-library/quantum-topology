import Canon.Lemmas.Bicategory.CompositeHomomorphismHTA2
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.MarkedDatum
import Canon.Lemmas.FurtherProofs.EmergentFermions.Model.PresentationHomomorphism

/-!
# Pullbacks of data as monoidal homomorphisms

The pullback of a datum along a homomorphism of groups has the cochains of the datum. So the functor
that relabels the objects is monoidal with trivial cochains.

## Main definitions

* `FurtherProofs.EmergentFermions.FermionDatum.pullbackHom`
* `FurtherProofs.EmergentFermions.FermionDatum.pullbackHomomorphism`
* `FurtherProofs.EmergentFermions.FermionDatum.Presentation.markedHomomorphism`: a presentation as
  a homomorphism from the delooping of the marked data.
-/

universe w v₀ v u₀ u

open CategoryTheory MonoidalCategory

noncomputable section

namespace FurtherProofs.EmergentFermions

/-- The trivial automorphism of the tensor product. -/
def ComparisonCochain.trivial {K : Type w} [Group K] (c : CentralInvolution K) :
    ComparisonCochain c where
  twist _ := 0
  charge _ _ := 0
  twist_shift _ _ := rfl
  charge_shift _ _ _ _ := by simp

namespace FermionDelooping

variable {K : Type w} [Group K] {c : CentralInvolution K} (x : AssociatorCochain c)

theorem compares_trivial : (ComparisonCochain.trivial c).Compares x x where
  twist k l := by simp [ComparisonCochain.trivial]
  charge k l m := by simp [ComparisonCochain.trivial]

theorem isAssocScalar_trivial : IsAssocScalar x x (.trivial c) (fun _ _ _ => 1) := by
  intro e₁ e₂ e₃ k l m
  simp [ComparisonCochain.trivial, pairScalar]

theorem isHomomorphismScalar_trivial (L : K → K → K → K → ℂˣ) :
    IsHomomorphismScalar x x (.trivial c) L L (fun _ _ _ => 1) := by
  intro k l m p
  simp [ComparisonCochain.trivial]

end FermionDelooping

open FermionDelooping

namespace FermionDatum

variable {M : Type u₀} [Category.{v₀} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M] [MonoidalPreadditive M] [MonoidalLinear ℂ M] {F : FermionLines M}
  (P : LineCrossing F) (d : FermionDatum) {G : Type} [Group G] [Finite G] {c : CentralInvolution G}
  (hc : c.elt ≠ 1) (φ : G →* d.group) (hφ : φ c.elt = d.involution.elt)

/-- The homomorphism of data of a pullback. -/
def pullbackHom : (d.pullback hc φ hφ).Hom d where
  map := φ
  map_involution := hφ
  cochain := .trivial c
  compares := compares_trivial _
  scalar _ _ _ := 1
  isAssocScalar := isAssocScalar_trivial _
  isHomomorphismScalar := isHomomorphismScalar_trivial _ _

open Bicategory in
/-- The homomorphism of a pullback of data. -/
def pullbackHomomorphism : MonoidalHomomorphism ((d.pullback hc φ hφ).monoidal P) (d.monoidal P) :=
  (d.pullbackHom hc φ hφ).homomorphism P

variable {P d} in
open Bicategory in
/-- A presentation as a homomorphism from the delooping of the marked data. -/
def Presentation.markedHomomorphism {D : Type u} [Bicategory.{w, v} D]
    [∀ a b : D, Preadditive (a ⟶ b)] [∀ a b : D, Linear ℂ (a ⟶ b)] {MD : MonoidalBicategory D}
    (p : d.Presentation P MD) : MonoidalHomomorphism (d.marked.monoidal P) MD :=
  let π := d.pullbackHomomorphism P d.marked.ne_one d.markedProj rfl
  let H := p.homomorphism
  .ofData (SymBicatComp.compMonoidal π.toMonoidalHomomorphismData H.toMonoidalHomomorphismData)
    (MonoidalHomomorphismData.compMonoidal_hta1 _ _ π.hta1 H.hta1)
    (MonoidalHomomorphismData.compMonoidal_hta2 _ _ π.hta2 H.hta2)

end FermionDatum

end FurtherProofs.EmergentFermions

end
