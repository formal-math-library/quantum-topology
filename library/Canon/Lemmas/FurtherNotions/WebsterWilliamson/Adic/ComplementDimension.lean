import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ComplementPoints
import Canon.StatementNotions.WebsterWilliamson.Adic.Perverse
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# The dimension of a closed substack of an affine quotient stack

Let the space of a quotient stack be the functor of points of an algebra. A closed substack is given
by an ideal of the algebra, and its dimension is that of the zeros of the ideal.

## Main results

* `FurtherNotions.WebsterWilliamson.isComplementDim_iff`: the dimension.
* `FurtherNotions.WebsterWilliamson.exists_isComplementDim`: its existence.
-/

open CategoryTheory WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k}

/-- The dimension of a closed substack of the quotient of an affine space is the dimension of the
zeros of its ideal. -/
theorem isComplementDim_iff {A : Type} [CommRing A] [Algebra k A] {x : S.Points A}
    (hx : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Points B),
      ∃! f : A →ₐ[k] B, mapPoint f x = y) {U : OpenPart S} {I : Ideal A}
    (hI : ∀ (B : Type) [CommRing B] [Algebra k B] (f : A →ₐ[k] B),
      mapPoint f x ∈ U.1 B ↔ I.map f = ⊤) {d : ℕ} :
    Adic.IsComplementDim U d ↔ topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set A)) = d := by
  let h : S.space.CorepresentableBy (.of k A) := corepresentableByOfExistsUnique x fun B y ↦
    let ⟨f, hf, hf'⟩ := hx B y
    ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩
  have h' : Adic.complement U (isoAlgSpec h) = PrimeSpectrum.zeroLocus (I : Set A) :=
    setOf_notMem_isoAlgSpec h fun B _ _ f ↦ by
      rw [← hI]
      exact .of_eq (congrArg (mapPoint f · ∈ U.1 B) (mapPoint_id x))
  have h₁ : topologicalKrullDim (Adic.complement U (isoAlgSpec h)) =
      topologicalKrullDim (PrimeSpectrum.zeroLocus (I : Set A)) :=
    congrArg (fun s : Set (PrimeSpectrum A) ↦ topologicalKrullDim s) h'
  rw [← h₁]
  exact ⟨fun ⟨X, e, he⟩ ↦ (Adic.topologicalKrullDim_complement_eq U _ e).trans he,
    fun h ↦ ⟨_, _, h⟩⟩

/-- The closed substacks of the quotient of an affine variety have a dimension. -/
theorem exists_isComplementDim {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
    {x : S.Points A} (hx : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Points B),
      ∃! f : A →ₐ[k] B, mapPoint f x = y) {U : OpenPart S} (hU : U.1 ≠ ⊤) :
    ∃ d, Adic.IsComplementDim U d := by
  obtain ⟨I, hI⟩ := U.2 _ x
  simp_rw [isComplementDim_iff hx hI]
  let Z := PrimeSpectrum.zeroLocus (I : Set A)
  have h₀ : Z ≠ ∅ := fun h ↦ hU (top_le_iff.1 fun B _ _ y _ ↦ by
    obtain ⟨f, rfl, -⟩ := hx B y
    rw [hI, PrimeSpectrum.zeroLocus_empty_iff_eq_top.1 h, Ideal.map_top])
  obtain ⟨n, f, hf⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.1 ‹Algebra.FiniteType k A›
  have h₁ : topologicalKrullDim Z ≤ n :=
    Topology.IsInducing.subtypeVal.topologicalKrullDim_le.trans
      ((PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans_le
        ((ringKrullDim_le_of_surjective f.toRingHom hf).trans (by simp)))
  have h₂ : Nonempty (TopologicalSpace.IrreducibleCloseds Z) :=
    (Set.nonempty_iff_ne_empty.2 h₀).to_subtype.map fun z ↦
      ⟨_, isIrreducible_singleton.closure, isClosed_closure (s := {z})⟩
  obtain ⟨c, hc⟩ := WithBot.ne_bot_iff_exists.1 (Order.krullDim_ne_bot_iff.2 h₂)
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.1 (ne_top_of_le_ne_top (ENat.natCast_ne_top _)
    (WithBot.coe_le_coe.1 (hc.trans_le h₁)))
  exact ⟨d, hc.symm.trans (congrArg _ hd.symm)⟩

end FurtherNotions.WebsterWilliamson
