import Canon.Lemmas.Duality.Oriented.SelfPairing
import Canon.Lemmas.RelativeCohomology.Basic
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.SelfPairing
import Canon.Published3.AlgebraicTopology.SupportedClasses

/-!
# Rational classes with compact support in a subset

The proofs on the signature of a closed manifold use, for a subset `U` of a space `M`, the classes
in `H^k(M; ℚ)` of the rational cocycles with compact support in `U`.  They are the official classes
with compact support in `U`, for every space, every subset and every degree.
-/

open AlgebraicTopology TopologicalSpace

namespace Published3.Links.SupportedClasses

variable {M : Type} [TopologicalSpace M] (U : Set M) (k : ℕ)

/-- The classes of the rational cocycles with compact support in `U`, as the duality proofs take
them, are the official ones. -/
theorem classesIn_eq : _root_.AlgebraicTopology.classesIn U k = supportedClasses ℚ ℚ U k := by
  ext c
  constructor
  · intro hc
    obtain ⟨φ, ⟨⟨K, hK, hKU, hφ⟩, hδ⟩, rfl⟩ := exists_mk_eq_of_mem_classesIn hc
    exact ⟨⟨K, hK⟩, hKU, Submodule.Quotient.mk ⟨φ, mem_relativeCochains_iff_forall.2 hφ, hδ⟩, rfl⟩
  · rintro ⟨K, hKU, c, rfl⟩
    obtain ⟨⟨φ, hφ, hδ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have h : IsVanishingOn φ (K : Set M)ᶜ := mem_relativeCochains_iff_forall.1 hφ
    exact mk_mem_classesIn ⟨⟨K, K.isCompact, hKU, h⟩, hδ⟩

/-- The same submodule, as the proof on rational surgery writes it, is the official one too. -/
theorem rationalSurgery_classesIn_eq :
    FurtherProofs.RationalSurgery.AlgebraicTopology.classesIn U k = supportedClasses ℚ ℚ U k :=
  classesIn_eq U k

end Published3.Links.SupportedClasses
