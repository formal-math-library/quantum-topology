import Canon.LambdaLattice.Standard
import Canon.Lemmas.LambdaLattice.Family

/-!
# Isomorphisms of standard λ-lattices and isomorphisms of their unions

An isomorphism of standard λ-lattices is a compatible family of `*`-isomorphisms of the algebras
`A i j` that preserves the traces and the Jones projections, that is a `LambdaLattice.Family`
of the underlying λ-lattices; the clause on the trace holds for every family. Hence the results
on families apply: an isomorphism glues to one star-algebra isomorphism of the unions, and two
standard λ-lattices have an isomorphism exactly when their λ-lattices are
`LambdaLattice.Isomorphic`.
-/

namespace StandardLambdaLattice

namespace Iso

variable {𝔄 𝔅 ℭ : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  [Ring 𝔅] [StarRing 𝔅] [Algebra ℂ 𝔅] [StarModule ℂ 𝔅]
  [Ring ℭ] [StarRing ℭ] [Algebra ℂ ℭ] [StarModule ℂ ℭ]
  {A : StandardLambdaLattice 𝔄} {B : StandardLambdaLattice 𝔅} {C : StandardLambdaLattice ℭ}

/-- The family of maps of an isomorphism. -/
def toFamily (φ : A.Iso B) : LambdaLattice.Family A.toLambdaLattice B.toLambdaLattice :=
  ⟨φ.map, φ.map_of_le, φ.map_e⟩

/-- A family between the λ-lattices of two standard λ-lattices is an isomorphism: it preserves
the trace. -/
def ofFamily (F : LambdaLattice.Family A.toLambdaLattice B.toLambdaLattice) : A.Iso B :=
  ⟨F.map, F.tr_map, F.map_of_le, F.map_e⟩

/-- The isomorphism made from the family of an isomorphism of standard λ-lattices is that
isomorphism. -/
theorem ofFamily_toFamily (φ : A.Iso B) : ofFamily φ.toFamily = φ := rfl

/-- The family of the isomorphism made from a family is that family. -/
theorem toFamily_ofFamily (F : LambdaLattice.Family A.toLambdaLattice B.toLambdaLattice) :
    (ofFamily F).toFamily = F := rfl

/-- The star-algebra isomorphism of the unions glued from an isomorphism of standard
λ-lattices. -/
noncomputable def toStarAlgEquiv (φ : A.Iso B) : 𝔄 ≃⋆ₐ[ℂ] 𝔅 :=
  φ.toFamily.toStarAlgEquiv

/-- The glued isomorphism is given on `A i j` by `map i j`. -/
theorem toStarAlgEquiv_apply_of_mem (φ : A.Iso B) {i j : ℕ} {x : 𝔄} (hx : x ∈ A.alg i j) :
    φ.toStarAlgEquiv x = φ.map i j ⟨x, hx⟩ :=
  φ.toFamily.toStarAlgEquiv_apply_of_mem hx

/-- The glued isomorphism carries the conditional expectations of the first lattice to those of
the second. -/
theorem toStarAlgEquiv_cond (φ : A.Iso B) (i j : ℕ) (x : 𝔄) :
    B.cond i j (φ.toStarAlgEquiv x) = φ.toStarAlgEquiv (A.cond i j x) :=
  φ.toFamily.toStarAlgEquiv_cond i j x

/-- Two standard λ-lattices have an isomorphism exactly when some star-algebra isomorphism of
their unions carries the algebras, the Jones projections and the trace of the first to those of
the second. -/
theorem nonempty_iff_isomorphic :
    Nonempty (A.Iso B) ↔ A.toLambdaLattice.Isomorphic B.toLambdaLattice :=
  ⟨fun ⟨φ⟩ => φ.toFamily.isomorphic, fun h =>
    (LambdaLattice.Family.nonempty_iff_isomorphic.2 h).map ofFamily⟩

/-- The identity isomorphism of a standard λ-lattice. -/
def refl (A : StandardLambdaLattice 𝔄) : A.Iso A :=
  ofFamily (LambdaLattice.Family.refl A.toLambdaLattice)

/-- The inverse of an isomorphism of standard λ-lattices. -/
def symm (φ : A.Iso B) : B.Iso A :=
  ofFamily φ.toFamily.symm

/-- The composite of two isomorphisms of standard λ-lattices. -/
def trans (φ : A.Iso B) (ψ : B.Iso C) : A.Iso C :=
  ofFamily (φ.toFamily.trans ψ.toFamily)

/-- An isomorphism is determined by its maps on the algebras `A 0 n`. -/
theorem ext_of_map_zero {φ ψ : A.Iso B} (h : ∀ n x, φ.map 0 n x = ψ.map 0 n x) : φ = ψ :=
  congrArg ofFamily (LambdaLattice.Family.ext_of_map_zero (F := φ.toFamily) (G := ψ.toFamily) h)

/-- Standard λ-lattices with an isomorphism have the same modulus, that is the same
parameter `λ`. -/
theorem modulus_eq (φ : A.Iso B) : A.modulus = B.modulus :=
  φ.toFamily.isomorphic.modulus_eq

end Iso

end StandardLambdaLattice
