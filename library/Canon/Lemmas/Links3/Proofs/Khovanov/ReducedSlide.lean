import Canon.Lemmas.Khovanov.Basepoint.Equiv
import Canon.Lemmas.Khovanov.HomologyEuler
import Canon.Lemmas.Khovanov.ReducedSlide
import Canon.Published3.Khovanov.LeeSummand
import Canon.Published3.Khovanov.ReducedLift

/-!
# Reduced chains and the Lee complex modulo four

The proof that reduced Khovanov homology depends only on the component of the marked point works on
the generators of the cube of circles.  These generators are the enhanced states
(`KhovanovB.BasepointEquiv.chainsEquiv`).

## Main results

* `mem_leeSummandStep_iff`: the chains of the proof whose degrees lie in one class modulo four form
  a step of the quantum filtration of a summand of the Lee complex.
* `chainsEquiv_reducedLift`: the extension of a reduced chain by zero is its lift.
-/

namespace Published3.Links.ReducedSlide

open Diagram Khovanov KhovanovB KhovanovB.BasepointEquiv

variable {R : Type*} [CommRing R] {D : PD}

/-- A combination of some of the generators vanishes at the others. -/
theorem mem_span_basisFun_iff (s : Set (EnhancedState D)) (f : EnhancedState D → R) :
    f ∈ Submodule.span R (Pi.basisFun R (EnhancedState D) '' s) ↔ ∀ x, f x ≠ 0 → x ∈ s := by
  rw [Module.Basis.mem_span_image]
  simp [Set.subset_def]

/-- **The Lee complex modulo four.** The chains of height `i` whose degrees are at least `q` and
congruent to `q` modulo `4` form a step of the quantum filtration of a summand of the Lee complex,
up to the shifts of the gradings by the numbers of positive and negative crossings. -/
theorem mem_leeSummandStep_iff (o : D.Orientation) (i q : ℤ) (f : EnhancedState D → R) :
    f ∈ leeSummandStep R D o i q ↔ chainsEquiv R D f ∈ classPiece R D
      (q - (Finset.univ.filter fun c => D.sign o c = 1).card +
        2 * (Finset.univ.filter fun c => D.sign o c = -1).card)
      (i + (Finset.univ.filter fun c => D.sign o c = -1).card) := by
  have h1 : leeSummandStep R D o i q = Submodule.span R (Pi.basisFun R (EnhancedState D) ''
      {x | x.homologicalDegree o = i ∧ q ≤ x.quantumDegree o ∧
        x.quantumDegree o ≡ q [ZMOD 4]}) := by
    refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro v ⟨j, hj, hq, hv⟩
      refine (mem_span_basisFun_iff _ v).2 fun x hx => ?_
      obtain rfl := (mem_span_basisFun_iff _ v).1 hv.2 x hx
      exact ⟨(mem_span_basisFun_iff _ v).1 hv.1 x hx, hq, hj⟩
    · rintro _ ⟨x, ⟨h1, h2, h3⟩, rfl⟩
      exact Submodule.subset_span ⟨_, h3, h2, Submodule.subset_span ⟨x, h1, rfl⟩,
        Submodule.subset_span ⟨x, rfl, rfl⟩⟩
  rw [h1, mem_span_basisFun_iff]
  refine (EnhancedState.equivSigma D).forall_congr fun x => imp_congr Iff.rfl ?_
  rw [height_equivSigma, qDegree_equivSigma, Set.mem_ofPred_eq, Int.modEq_iff_dvd,
    EnhancedState.quantumDegree, EnhancedState.homologicalDegree, EnhancedState.pDegree,
    EnhancedState.qDegree, EnhancedState.height]
  omega

/-- **The lift of reduced chains.** A reduced chain is extended by zero to the generators whose
marked circle carries the label `x`. -/
theorem chainsEquiv_reducedLift (p : D.Edge) (z : ReducedState D p → R) :
    chainsEquiv R D (reducedLift R D p z) = extendReduced p z := by
  funext g
  change Function.extend (fun S : ReducedState D p => S.1) z 0
    ((EnhancedState.equivSigma D).symm g) = if h : g.2 (D.circleOf g.1 p) = false then
      z ⟨(EnhancedState.equivSigma D).symm g, h⟩ else 0
  split_ifs with h
  · exact Subtype.val_injective.extend_apply z 0 ⟨(EnhancedState.equivSigma D).symm g, h⟩
  · refine Function.extend_apply' _ _ _ ?_
    rintro ⟨⟨x, hx⟩, rfl⟩
    exact h hx

end Published3.Links.ReducedSlide
