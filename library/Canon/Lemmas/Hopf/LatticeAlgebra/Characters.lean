/-
Characters of a Hopf algebra over `ℂ` as one-dimensional representations; ciliated graphs from a
ranking of the links.
-/
import Canon.Combinatorics.CiliatedLinkGraph
import Canon.Lemmas.Hopf.LatticeAlgebra.SignRMatrix
import Mathlib.Data.Finsupp.Single
import Mathlib.Data.Matrix.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.RingTheory.Bialgebra.Hom

/-!
# Characters

A character `χ : A →ₐ[ℂ] ℂ` of a Hopf algebra `A` over `ℂ` is a one-dimensional representation.

* `Hopf.charPair χ χ' x` is the value `(χ ⊗ χ')(x)` on a two-tensor `x`;
* `Hopf.charMul χ χ'` is the product `(χ ⊗ χ') ∘ Δ` of two characters;
* `Hopf.charTwist χ` is the map `ξ ↦ (χ ⊗ id)(Δ ξ)`.

The file also builds a ciliated graph from a reversal, a target map and an injective ranking of
the links, `Combinatorics.CiliatedLinkGraph.ofRank`: the links that point to a vertex are counted
from its cilium by increasing rank.
-/

open TensorProduct

namespace Combinatorics.CiliatedLinkGraph

variable {S L : Type*}

/-- The ciliated graph with the given reversal and target map in which the links that point to
a vertex are counted from the cilium by increasing rank. -/
def ofRank (reverse : L → L) (target : L → S) (hrr : ∀ i, reverse (reverse i) = i)
    (hrn : ∀ i, reverse i ≠ i) (rank : L → ℕ) (hrank : Function.Injective rank) :
    CiliatedLinkGraph S L where
  reverse := reverse
  target := target
  reverse_reverse := hrr
  reverse_ne := hrn
  cyclic x := @LinearOrder.toCircularOrder _
    (LinearOrder.lift' (fun i : {i : L // target i = x} => rank i.1)
      fun _ _ h => Subtype.ext (hrank h))
  order x := LinearOrder.lift' (fun i : {i : L // target i = x} => rank i.1)
    fun _ _ h => Subtype.ext (hrank h)
  btw_iff _ _ _ _ := Iff.rfl

end Combinatorics.CiliatedLinkGraph

namespace Hopf

variable {A : Type*} [Ring A] [HopfAlgebra ℂ A]

/-- The value `(χ ⊗ χ')(x)` of two characters on a two-tensor, a homomorphism of algebras. -/
noncomputable def charPair (χ χ' : A →ₐ[ℂ] ℂ) : A ⊗[ℂ] A →ₐ[ℂ] ℂ :=
  (Algebra.TensorProduct.lmul' ℂ).comp (Algebra.TensorProduct.map χ χ')

/-- On a pure tensor, `charPair χ χ' (a ⊗ₜ b)` is the product `χ a * χ' b`. -/
theorem charPair_tmul (χ χ' : A →ₐ[ℂ] ℂ) (a b : A) : charPair χ χ' (a ⊗ₜ[ℂ] b) = χ a * χ' b := by
  simp [charPair]

/-- The product of two characters, `ξ ↦ (χ ⊗ χ')(Δ ξ)`. -/
noncomputable def charMul (χ χ' : A →ₐ[ℂ] ℂ) : A →ₐ[ℂ] ℂ :=
  (charPair χ χ').comp (Bialgebra.comulAlgHom ℂ A)

/-- The map `ξ ↦ (χ ⊗ id)(Δ ξ)`, a homomorphism of algebras. -/
noncomputable def charTwist (χ : A →ₐ[ℂ] ℂ) : A →ₐ[ℂ] A :=
  (Algebra.TensorProduct.lid ℂ A).toAlgHom.comp
    ((Algebra.TensorProduct.map χ (AlgHom.id ℂ A)).comp (Bialgebra.comulAlgHom ℂ A))

/-- The map `charTwist χ` multiplies a group-like element `g` by the number `χ g`. -/
theorem charTwist_of_isGroupLikeElem (χ : A →ₐ[ℂ] ℂ) {g : A} (hg : IsGroupLikeElem ℂ g) :
    charTwist χ g = χ g • g := by
  simp [charTwist, hg.comul_eq_tmul_self]

/-- On a group-like element `g`, the product `charMul χ χ'` of two characters takes the value `χ g *
χ' g`. -/
theorem charMul_of_isGroupLikeElem (χ χ' : A →ₐ[ℂ] ℂ) {g : A} (hg : IsGroupLikeElem ℂ g) :
    charMul χ χ' g = χ g * χ' g := by
  simp [charMul, charPair_tmul, hg.comul_eq_tmul_self]

/-- A label that occurs in the product of `I` and `J` with the multiplicities
`Finsupp.single (I + J) 1` is `I + J`. -/
theorem eq_add_of_fin_single {ι : Type*} [AddZeroClass ι] {I J K : ι}
    (a : Fin ((Finsupp.single (I + J) 1 : ι →₀ ℕ) K)) : K = I + J := by
  classical
  by_contra h
  rw [Finsupp.single_eq_of_ne h] at a
  exact a.elim0

/-- In a sum over the labels `K` and the multiplicity indices for the multiplicities
`Finsupp.single (I + J) 1` only the term of `K = I + J` occurs. -/
theorem sum_single_mult {ι M : Type*} [AddZeroClass ι] [AddCommMonoid M] (f : ι → M) (I J : ι) :
    ∑ K ∈ (Finsupp.single (I + J) 1 : ι →₀ ℕ).support,
      ∑ _a : Fin ((Finsupp.single (I + J) 1 : ι →₀ ℕ) K), f K = f (I + J) := by
  classical
  rw [Finsupp.support_single _ one_ne_zero, Finset.sum_singleton, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, Finsupp.single_eq_same, one_smul]

section Sign

variable {B : Type*} [CommRing B] [HopfAlgebra ℂ B]

/-- The value of two characters on a sign tensor: `charPair χ χ' (signTensor s t)` is `2⁻¹ * (1 + χ'
t + χ s - χ s * χ' t)`. -/
theorem charPair_signTensor (χ χ' : B →ₐ[ℂ] ℂ) (s t : B) :
    charPair χ χ' (signTensor s t) = 2⁻¹ * (1 + χ' t + χ s - χ s * χ' t) := by
  simp [signTensor, charPair_tmul]

end Sign

end Hopf
