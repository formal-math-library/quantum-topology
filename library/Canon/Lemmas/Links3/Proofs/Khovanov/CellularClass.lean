/-
The class in Khovanov homology of a cochain on the cube of a Khovanov functor.
-/
import Canon.Lemmas.Links3.Proofs.Khovanov.DiagramComplex
import Canon.Lemmas.Links3.Proofs.LinkHomology.GeneratorMatching
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.RealizationCohomology.KhovanovClasses
import Canon.Published3.Khovanov.CellularClass

/-!
# Cochain classes of a Khovanov functor

Some proofs identify the cochain classes of the complex of a Khovanov functor on the cube with the
Khovanov homology of a diagram.  Officially the class of a cellular cocycle is that of the Khovanov
chain with the values of the cocycle as coefficients.  The two signs of the cube differ by a sign
that depends on the degree only.

## Main results

* `Published3.Links.CellularClass.khovanovClassesEquiv_mk`: the class of a cocycle.
-/

open CategoryTheory Burnside Diagram Diagram.PD Canon.LinkHomology
open Canon.LinkHomology.RealizationCohomology Published3.Links.KhovanovFunctors

namespace Published3.Links.CellularClass

section Code

open KhovanovB

variable (R : Type) [CommRing R] {D : PD} {o : D.Orientation} {j : ℤ}
  {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  {e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
    {l : D.Circle s → Bool //
      (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ ({j} : Set ℤ)}}

/-- The class of a Khovanov cycle is that of the cellular cocycle with its coefficients as
values. -/
private theorem exists_cellularClass_eq (he : IsGeneratorMatching D o {j} F e) (m : ℕ) {i : ℤ}
    (hm : i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card = m)
    {a : EnhancedState D → R} (ha : a ∈ LinearMap.ker (KhovanovB.differential R D) ⊓
      bracketPiece R D (i + (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)
        (j - (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = 1).card +
          2 * (Finset.univ.filter fun c : Fin D.numCrossings => D.sign o c = -1).card)) :
    ∃ c, (∀ v x, c.1 v x = a ⟨v.1.vertex, (e v.1.vertex x).1⟩) ∧
      (Submodule.Quotient.mk ⟨a, ha⟩ : bracketHomology R D _ _) =
        Published3.Khovanov.cellularClass R he m hm c := by
  have h2 := BurnsideCochain.toChain_ofChain R (Published3.Khovanov.bracketMatching e) m
    (Published3.Khovanov.mem_bracketPiece_of_eq R hm ha.2)
  refine ⟨⟨BurnsideCochain.ofChain R (Published3.Khovanov.bracketMatching e) m a,
    LinearMap.mem_ker.2 (BurnsideCochain.toChain_injective R
      (Published3.Khovanov.bracketMatching e) (m + 1) ?_)⟩,
    fun _ _ => rfl, congrArg Submodule.Quotient.mk (Subtype.ext h2.symm)⟩
  rw [← BurnsideCochain.differential_toChain R (Published3.Khovanov.bracketMatching e)
    (fun s x hs f a b => he.1 s x hs f a b), h2, LinearMap.mem_ker.1 ha.1, map_zero]

end Code

variable (R : Type) [CommRing R] {D : Canon.LinkDiagram} (h : D.IsPlanar) {i j : ℤ}
  {L : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Cube D.numCrossings)) FiniteSet.{0}}
  {e : ∀ v : CubeVertex D.numCrossings, (L.obj ⟨⟨v⟩⟩).carrier ≃
    {l : (ofUnoriented D.toUnorientedDiagram h).Circle v → Bool // HasDegreeIn h {j} ⟨v, l⟩}}

/-- **The class of a cocycle on the cube.** The isomorphism from the cochain classes of the complex
of a Khovanov functor on the cube to Khovanov homology sends the class of a cocycle to the official
class of the cellular cocycle with the same values, up to the sign between the two cubes, under the
identification `E` of the Khovanov homology of the diagram with that of its code. -/
theorem khovanovClassesEquiv_mk
    (he : KhovanovB.IsGeneratorMatching (ofUnoriented D.toUnorientedDiagram h)
      (ofLinkOrientation D h) {j} L e) {k q m : ℕ} (hk : 0 < k)
    (hdd : ∀ p x, cubicalBoundary (toCubeFunctor L) k p
      (cubicalBoundary (toCubeFunctor L) k (p + 1) x) = 0)
    (hq : (q : ℤ) = i + D.numNegative + k)
    (hm : i + (Finset.univ.filter fun c =>
      (ofUnoriented D.toUnorientedDiagram h).sign (ofLinkOrientation D h) c = -1).card = m)
    (hmq : m + k = q) :
    ∃ E : khovanovHomology R D i j ≃ₗ[R] KhovanovB.homology R _ (ofLinkOrientation D h) i j,
      (∀ z : khovanovCycles R D i j, ∃ hz, E (Submodule.Quotient.mk z) =
        (Submodule.Quotient.mk ⟨Khovanov.chainsEquiv R D h z, hz⟩ :
          KhovanovB.bracketHomology R (ofUnoriented D.toUnorientedDiagram h) _ _)) ∧
      ∀ f : (vertexComplex hdd).cocycles R q, ∃ c,
        (∀ (v : {v : Cube D.numCrossings // v.weight = m}) (x : (L.obj ⟨v.1⟩).carrier),
          c.1 v x = (-1) ^ m.choose 2 *
            f.1 (Finsupp.single ⟨⟨v.1.vertex, x⟩, (congrArg (· + k) v.2).trans hmq⟩ 1)) ∧
        E (khovanovClassesEquiv R hdd hk h ((isGeneratorMatching_iff h {j} e).1 he).1 hq
          (QuotientAddGroup.mk f)) = Published3.Khovanov.cellularClass R he m hm c := by
  obtain ⟨E, hE⟩ := Khovanov.khovanovHomology_agreement R D h i j
  refine ⟨E, hE, fun f => ?_⟩
  have hedge := ((isGeneratorMatching_iff h {j} e).1 he).1
  let z : khovanovCycles R D i j := ⟨(cubeCochainEquiv _ hq f.1).1,
    (mem_khovanovCycles_cubeCochain_iff _ h hedge hq _).2 (comp_vertexBoundary_eq_zero R hdd f.2)⟩
  obtain ⟨hz, hEz⟩ := hE z
  obtain ⟨c, hc, hcl⟩ := exists_cellularClass_eq R he m hm hz
  refine ⟨c, fun v x => (hc v x).trans ?_, hEz.trans hcl⟩
  rw [Khovanov.chainsEquiv_apply]
  refine congrArg₂ (· * ·) ?_ (cubeCochainEquiv_apply_generatorOf
    (fun v => (e v).trans (labellingEquiv h {j} v)) hq f.1
    ⟨⟨v.1.vertex, x⟩, (congrArg (· + k) v.2).trans hmq⟩)
  rw [KhovanovB.stateTwist, Int.cast_pow, Int.cast_neg, Int.cast_one]
  exact congrArg (fun n : ℕ => (-1 : R) ^ n.choose 2) v.2

end Published3.Links.CellularClass
