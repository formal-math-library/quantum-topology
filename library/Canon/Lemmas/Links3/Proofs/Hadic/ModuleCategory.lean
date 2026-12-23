import Canon.Published3.Hadic.RestrictMonoidal

/-!
# The braided category of topologically free modules

Some proofs bundle the tensor products, the unit and the constraints of the topologically free
modules over a bialgebra over `k⟦X⟧` into a monoidal category, and the braidings of a universal
R-matrix into a braided category. These carry the official structure and the official braidings. The
comparison isomorphisms of restriction along a homomorphism of bialgebras are those of the official
monoidal functor.

## Main results

* `Published3.Links.HadicModules.monoidalCategory_toStruct`: the monoidal structure.
* `Published3.Links.HadicModules.braidedCategory_braiding`,
  `Published3.Links.HadicModules.braidIso_hom`: the braiding.
* `Published3.Links.HadicModules.μIso_restrictMonoidal`,
  `Published3.Links.HadicModules.εIso_restrictMonoidal`: restriction.
-/

universe u v w

open CategoryTheory PowerSeries Hadic Hadic.TopologicallyFreeModule

namespace Published3.Links.HadicModules

variable {k : Type u} [CommRing k] {A : Type v} [Ring A] [Algebra k⟦X⟧ A]
  {Δ : A →ₐ[k⟦X⟧] completedTensor k A A} {ε : A →ₐ[k⟦X⟧] k⟦X⟧}

/-- **The monoidal category of topologically free modules** has the official tensor products, unit
and constraints. -/
theorem monoidalCategory_toStruct (h : IsBialgebra k Δ ε) :
    (monoidalCategory h).toMonoidalCategoryStruct = monoidalStruct h :=
  rfl

/-- The isomorphism that a universal R-matrix gives is the official braiding morphism. -/
theorem braidIso_hom {R : completedTensor k A A} (hR : IsUniversalRMatrix k Δ R)
    (M N : TopologicallyFreeModule k A) : (braidIso hR M N).hom = braidHom Δ R M N :=
  rfl

/-- **The braided category of topologically free modules** has the official braiding morphisms. -/
theorem braidedCategory_braiding (h : IsBialgebra k Δ ε) {R : completedTensor k A A}
    (hR : IsUniversalRMatrix k Δ R) (M N : TopologicallyFreeModule k A) :
    letI := monoidalCategory h
    letI := braidedCategory h hR
    (β_ M N).hom = braidHom Δ R M N :=
  rfl

variable {B : Type w} [Ring B] [Algebra k⟦X⟧ B] {Δ' : B →ₐ[k⟦X⟧] completedTensor k B B}
  {ε' : B →ₐ[k⟦X⟧] k⟦X⟧}

/-- **Restriction and tensor products.** The comparison isomorphism of the tensor products is that
of the official monoidal functor. -/
theorem μIso_restrictMonoidal (hA : IsBialgebra k Δ ε) (hB : IsBialgebra k Δ' ε')
    (ψ : B →ₐ[k⟦X⟧] A) (hΔ : ∀ b, completedTensorMap k ψ ψ (Δ' b) = Δ (ψ b))
    (hε : ∀ b, ε (ψ b) = ε' b) (M N : TopologicallyFreeModule k A) :
    letI := monoidalCategory hA
    letI := monoidalCategory hB
    letI := restrictMonoidal hA hB ψ hΔ hε
    Functor.Monoidal.μIso (restrict ψ) M N = restrictTensorIso ψ hΔ M N :=
  rfl

/-- **Restriction and units.** The comparison isomorphism of the units is that of the official
monoidal functor. -/
theorem εIso_restrictMonoidal (hA : IsBialgebra k Δ ε) (hB : IsBialgebra k Δ' ε')
    (ψ : B →ₐ[k⟦X⟧] A) (hΔ : ∀ b, completedTensorMap k ψ ψ (Δ' b) = Δ (ψ b))
    (hε : ∀ b, ε (ψ b) = ε' b) :
    letI := monoidalCategory hA
    letI := monoidalCategory hB
    letI := restrictMonoidal hA hB ψ hΔ hε
    Functor.Monoidal.εIso (restrict ψ) = restrictUnitIso ψ hε :=
  rfl

end Published3.Links.HadicModules
