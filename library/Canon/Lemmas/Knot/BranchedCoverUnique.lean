/-
The double covering of the 3-sphere branched along a knot is unique.
-/
import Canon.Lemmas.BranchedCover.Homeomorph
import Canon.Lemmas.BranchedCover.Unique
import Canon.Lemmas.Knot.GroupHomCount
import Canon.Lemmas.Knot.IsotopyExtensionSphere

/-!
# Uniqueness of the double branched covering of a knot

The group of a knot in the 3-sphere has cyclic abelianisation, so it has only one non-trivial
homomorphism to the group with two elements, and the complement of the knot has only one
connected covering with two sheets.  Hence any two double coverings of the 3-sphere branched
along the same knot are isomorphic.

## Main results

* `Knot.Link.monoidHom_zmod_two_eq_of_knot`: two non-trivial homomorphisms from the group of a
  knot to the group with two elements are equal.
* `Knot.Link.exists_homeomorph_of_isDoubleBranchedCover_knot`: two double coverings of the
  3-sphere branched along a knot are related by a homeomorphism over the sphere.
* `Knot.Link.nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic`: the covering spaces of
  double coverings of the 3-sphere branched along isotopic knots are homeomorphic.
-/

open scoped Manifold
open Metric

namespace Knot.Link

/-- The group of a knot in the 3-sphere has at most one non-trivial homomorphism to the group
with two elements. -/
theorem monoidHom_zmod_two_eq_of_knot
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (x : ↥K.complement)
    {χ χ' : FundamentalGroup ↥K.complement x →* Multiplicative (ZMod 2)} (hχ : χ ≠ 1)
    (hχ' : χ' ≠ 1) : χ = χ' := by
  by_contra hne
  have hfin := finite_monoidHom_fundamentalGroup_complement_knot K x (Multiplicative (ZMod 2))
  have hle := card_monoidHom_fundamentalGroup_complement_knot_le K x (Multiplicative (ZMod 2))
  have hz : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card]
    rfl
  have hinj : Function.Injective
      (![1, χ, χ'] : Fin 3 → (FundamentalGroup ↥K.complement x →* Multiplicative (ZMod 2))) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have h3 := Nat.card_le_card_of_injective _ hinj
  rw [Nat.card_fin] at h3
  omega

/-- **The double covering of the 3-sphere branched along a knot is unique.**  Two double
coverings of the 3-sphere branched along the same knot are related by a homeomorphism of the
covering spaces over the sphere. -/
theorem exists_homeomorph_of_isDoubleBranchedCover_knot
    (K : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) {M M' : Type*}
    [TopologicalSpace M] [TopologicalSpace M']
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {p' : M' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Manifold3.IsDoubleBranchedCover p K.carrier)
    (h' : Manifold3.IsDoubleBranchedCover p' K.carrier) :
    ∃ φ : M ≃ₜ M', ∀ y, p' (φ y) = p y := by
  have hpc : PathConnectedSpace ↥(K.carrierᶜ) := pathConnectedSpace_complement_knot K
  have hS : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  have hlpc : LocallyPathConnectedSpace ↥(K.carrierᶜ) :=
    K.isClosed_carrier.isOpen_compl.locallyPathConnectedSpace
  obtain ⟨x⟩ := (inferInstance : Nonempty ↥(K.carrierᶜ))
  have hne : K.carrier.Nonempty := ⟨K 0 0, Set.mem_iUnion.2 ⟨0, 0, rfl⟩⟩
  exact BranchedCover.exists_homeomorph_of_isDoubleBranchedCover h h' hne (x := x)
    fun χ χ' hχ hχ' => monoidHom_zmod_two_eq_of_knot K x hχ hχ'

/-- **The double branched covering space is an invariant of the knot.**  The covering spaces of
two double coverings of the 3-sphere branched along isotopic knots are homeomorphic. -/
theorem nonempty_homeomorph_of_isDoubleBranchedCover_of_isotopic
    {K K' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} (hKK' : K.IsotopicB K')
    {M M' : Type*} [TopologicalSpace M] [TopologicalSpace M']
    {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {p' : M' → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : Manifold3.IsDoubleBranchedCover p K.carrier)
    (h' : Manifold3.IsDoubleBranchedCover p' K'.carrier) : Nonempty (M ≃ₜ M') := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  obtain ⟨φ, hφ⟩ := hKK'.coarseEquivalent_carrier_sphere
  have h1 := BranchedCover.isDoubleBranchedCover_homeomorph_comp h φ
  rw [hφ] at h1
  obtain ⟨ψ, -⟩ := exists_homeomorph_of_isDoubleBranchedCover_knot K' h1 h'
  exact ⟨ψ⟩

end Knot.Link
