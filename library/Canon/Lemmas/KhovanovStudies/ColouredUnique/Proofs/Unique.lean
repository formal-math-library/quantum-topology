/-
The homology of a coloured framed link does not depend on the choices in its definition.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.ColouredValues
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Unique.Cabling
import Canon.Lemmas.KhovanovStudies.ColouredUnique.Extension

/-!
# Coloured Khovanov homology is well defined

The definition of the homology of a coloured framed link quantifies over a tubed link of space
that presents it, a cabling functor along that tube and an extension of this functor to colours.
Any two such choices give isomorphic spaces in every bidegree, for every tuple of colours.

## Main results

* `KhovanovStudies.nonempty_natIso_of_isCablingFunctor`: cabling functors of one tube agree.
* `KhovanovStudies.nonempty_natIso_of_isKhovanovCablingFunctor`: so do those of isotopic links.
* `KhovanovStudies.nonempty_iso_of_isColouredKhR`: coloured homologies agree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat FoamCat.KirbyColour
open scoped Manifold

attribute [local instance] PrTensorLemmas.gradedObjectPreadditive

namespace KhovanovStudies

variable {k : Type} [Field k] [CharZero k] {n : ℕ} {A : Lasagna.Theory.{0} k 2}

/-- **Cabling functors of one tube agree** for functorial `gl₂` Khovanov–Rozansky homology, with any
regrading `d`. -/
theorem nonempty_natIso_of_isCablingFunctor (hA : A.IsKhRTwo)
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube L}
    {Φ Φ' : MultilinearFunctor k n} {d : (Fin n → ZMod 2) → ℤ × ℤ}
    (hΦ : IsCablingFunctor A T Φ d) (hΦ' : IsCablingFunctor A T Φ' d) :
    Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) := by
  obtain ⟨x, -, hcap⟩ := exists_isHandleValue hA
  obtain ⟨α, -⟩ := hΦ.exists_natIso (hasUniqueGeneratorShells_of_cap hA hcap T) hΦ'
  exact ⟨α⟩

/-- **Cabling functors agree**: those along tubes of isotopic links of space whose components
have the same linking numbers with their parallels are naturally isomorphic. -/
theorem nonempty_natIso_of_isKhovanovCablingFunctor
    {K K' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube K} {T' : Knot.Tube K'}
    (h : K.IsotopicB K')
    (hlk : ∀ i, (T.corePair i).linkingNumber 0 1 = (T'.corePair i).linkingNumber 0 1)
    {Φ Φ' : MultilinearFunctor k n} (hΦ : IsKhovanovCablingFunctor A T Φ)
    (hΦ' : IsKhovanovCablingFunctor A T' Φ') : Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) := by
  obtain ⟨x, -, hcap⟩ := exists_isHandleValue hΦ.isKhRTwo
  obtain ⟨α, -⟩ := (hΦ.toCablingFunctor.of_linkingNumber_eq h hlk).exists_natIso
    (hasUniqueGeneratorShells_of_cap hΦ.isKhRTwo hcap T') hΦ'.toCablingFunctor
  exact ⟨α⟩

/-- **Coloured homologies agree**: any two homologies of one coloured framed link are isomorphic
in every bidegree. -/
theorem nonempty_iso_of_isColouredKhR
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {X : Fin n → AnnularColour k} {H H' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hH : IsColouredKhR A L X H) (hH' : IsColouredKhR A L X H') (p : ℤ × ℤ) :
    Nonempty (H p ≅ H' p) := by
  obtain ⟨K, T, hK, hT, Φ, Ψ, hΦ, -, hΨ, value⟩ := hH
  obtain ⟨K', T', hK', hT', Φ', Ψ', hΦ', -, hΨ', value'⟩ := hH'
  obtain ⟨α⟩ := nonempty_natIso_of_isKhovanovCablingFunctor
    (Knot.Link.isotopic_toSphere_iff.1 (hK.trans hK'.symm))
    (fun i => (hT i).trans (hT' i).symm) hΦ hΦ'
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  obtain ⟨β⟩ := nonempty_iso_of_isColourExtension hΨ hΨ' α
  obtain ⟨e⟩ := value p
  obtain ⟨e'⟩ := value' p
  exact ⟨e ≪≫ (GradedObject.eval p).mapIso (β.app X) ≪≫ e'.symm⟩

end KhovanovStudies

end
