import Canon.LanglandsStatement.DetRatio
import Canon.LanglandsStatement.SemilinearTransfer
import Canon.Lemmas.LanglandsSpectral.HK.RootLines.RunDetLine

/-!
# Ratios of a line are unique up to units

A semilinear map of invertible modules is a multiple of one whose values span.  So two maps from
the quotient of the values of a line to the relative determinant of a run, both with spanning
values, differ by a unit.

## Main results

* `FurtherNotions.CrossChains.exists_eq_smul`: for semilinear maps of invertible modules.
* `FurtherNotions.CrossChains.exists_eq_smul_ratio`: for ratios of a line on the stack of bundles.
-/

universe u w

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement

namespace FurtherNotions.CrossChains

/-- Two semilinear maps of lines whose values span differ by a unit. -/
theorem exists_eq_smul {R S M N : Type u} [CommRing R] [CommRing S] {σ : R →+* S} [AddCommGroup M]
    [Module R M] [Module.Invertible R M] [AddCommGroup N] [Module S N] [Module.Invertible S N]
    {p q : M →ₛₗ[σ] N} (hp : Submodule.span S (Set.range p) = ⊤)
    (hq : Submodule.span S (Set.range q) = ⊤) : ∃ c : Sˣ, ∀ x, q x = c • p x := by
  obtain ⟨v, hv, -⟩ := existsUnique_transfer hp q .id
  obtain ⟨w, hw, -⟩ := existsUnique_transfer hq p .id
  obtain ⟨c, rfl⟩ := (Module.Invertible.toModuleEnd_bijective S N).2 v
  obtain ⟨d, rfl⟩ := (Module.Invertible.toModuleEnd_bijective S N).2 w
  have h : d * c = 1 := (Module.Invertible.toModuleEnd_bijective S N).1 <|
    LinearMap.ext_on_range hp fun x => by
      rw [map_mul, Module.End.mul_apply, hv, LinearMap.id_apply, hw, map_one]
      rfl
  exact ⟨⟨c, d, (mul_comm c d).trans h, h⟩, fun x => (hv x).symm⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))}

/-- Two families that identify the ratios of a line differ by a unit at each run. -/
theorem exists_eq_smul_ratio (hH : IsReductive k H) {χ χ' : RatioFamily.{u, w} L}
    (hχ : IsDetRatio χ) (hχ' : IsDetRatio χ') {A : GlobalChain.{u, w} X (hopfGroup k H)}
    {B : ColourChain.{u, w} X (hopfGroup k H)} (f : CrossChain A B)
    (D : RootSet B.chain.operation) :
    ∃ c : B.chain.algebraˣ, ∀ a, χ' f D a = c • χ f D a :=
  have := LanglandsSpectral.invertible_runDet_chainPoint hH B.chain D
  have : Module.Invertible A.algebra (f.cutLine L D.before rfl) :=
    L.invertible (f.cutPoint D.before rfl)
  have : Module.Invertible A.algebra (f.cutLine L D.after rfl) :=
    L.invertible (f.cutPoint D.after rfl)
  have : Module.Invertible A.algebra (f.LineRatio L D.before D.after rfl rfl) :=
    LanglandsSpectral.invertible_linearMap
  exists_eq_smul (hχ.span_range f D) (hχ'.span_range f D)

end FurtherNotions.CrossChains
