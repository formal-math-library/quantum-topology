import Canon.Lemmas.LambdaLattice.CommutingSquaresTracial
import Canon.Lemmas.LambdaLattice.Dual
import Canon.Lemmas.Subfactor.Gap.Dual

/-!
# The dual of a tracial λ-lattice

The proofs build the dual of a tracial λ-lattice from its algebras one step up.  The official notion
`CommutingSquareLattice.IsDual` is a relation between λ-lattices of commuting squares, which fixes
the dual up to isomorphism.

## Main results

* `Published2.Links.LambdaLattice.isDual_iff`: the official duals of a tracial λ-lattice are the
  λ-lattices isomorphic to the dual of the proofs.
* `Published2.Links.LambdaLattice.isDual_toCommutingSquareLattice_iff`: for tracial duals the
  isomorphism keeps the trace.
-/

namespace Published2.Links.LambdaLattice

variable {𝔄 𝔅 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅] (L : _root_.LambdaLattice 𝔄)

/-- The dual of a tracial λ-lattice in the sense of the proofs is a dual in the official sense. -/
theorem isDual_dual : L.toCommutingSquareLattice.IsDual L.dual.toCommutingSquareLattice :=
  ⟨L.dualCarrier.subtype, Subtype.val_injective, fun _ _ _ => Iff.rfl,
    fun i j y hy => ⟨⟨y, L.alg_succ_le_dualCarrier i j hy⟩, rfl⟩, fun _ hj => L.dual_e hj,
    fun i j _ _ h => congrArg (L.cond (i + 1) (j + 1)) h,
    fun i j _ _ h => congrArg (L.cond (i + 1 + 1) (j + 1)) h⟩

/-- The official duals of a tracial λ-lattice are the λ-lattices of commuting squares isomorphic to
its dual in the sense of the proofs, for all tracial λ-lattices. -/
theorem isDual_iff {K : CommutingSquareLattice 𝔅} :
    L.toCommutingSquareLattice.IsDual K ↔ L.dual.toCommutingSquareLattice.Isomorphic K :=
  ⟨(isDual_dual L).isomorphic, (isDual_dual L).congr (.refl _)⟩

/-- A tracial λ-lattice is an official dual of `L` exactly when it is isomorphic, with its trace, to
the dual of `L` in the sense of the proofs. -/
theorem isDual_toCommutingSquareLattice_iff {K : _root_.LambdaLattice 𝔅} :
    L.toCommutingSquareLattice.IsDual K.toCommutingSquareLattice ↔ L.dual.Isomorphic K :=
  (isDual_iff L).trans LambdaLattice.isomorphic_toCommutingSquareLattice_iff

end Published2.Links.LambdaLattice
