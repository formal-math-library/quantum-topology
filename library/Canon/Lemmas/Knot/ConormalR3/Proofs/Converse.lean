/-
Knots of three-space with Legendrian isotopic conormal tori are isotopic up to mirroring.
-/
import Canon.Lemmas.Knot.ConormalR3.FarSlices
import Canon.Lemmas.Knot.ConormalR3.Proofs.MatchingGroups
import Canon.Lemmas.Knot.ConormalR3.Proofs.UniqueProds
import Canon.Lemmas.Knot.ConormalR3.SliceGroup
import Canon.Lemmas.Knot.ConormalR3.Slices

/-!
# Knots with Legendrian isotopic conormal tori

A Legendrian isotopy of the conormal tori of two knots compares sheaves on three-space stratified by
the one knot with sheaves stratified by the other, without changing them far from both.  So it
gives an isomorphism of the knot groups that matches the loops near the knots, and the knots are
isotopic or mirror images.

## Main results

* `KnotContact.ambientIsotopic_of_legendrianIsotopic`
-/

open CategoryTheory TopologicalSpace
open scoped Manifold

namespace KnotContact

/-- **Knots with Legendrian isotopic conormal tori are ambient isotopic or mirror images.** -/
theorem ambientIsotopic_of_legendrianIsotopic {K K' : SpaceKnot}
    (h : LegendrianIsotopic (unitConormal K) (unitConormal K')) :
    Skein.AmbientIsotopic 𝓘(ℝ, Space) K.carrier K'.carrier ∨
      Skein.AmbientIsotopic 𝓘(ℝ, Space) K.mirror.carrier K'.carrier := by
  let _ : ∀ X : TopCat.{0}, HasDerivedCategory (TopCat.Sheaf (ModuleCat.{0} (ZMod 2)) X) :=
    fun X => HasDerivedCategory.standard _
  let _ : HasDerivedCategory (ModuleCat.{0} (ZMod 2)) := HasDerivedCategory.standard _
  obtain ⟨Λ, r, hr, h₀, h₁⟩ := exists_isEquivalenceOn_timeSlice (ZMod 2) h
  have hK : ∀ L : SpaceKnot, IsCompact L.carrier := fun L => by
    rw [L.carrier_eq_range]
    exact L.isCompact_range_component 0
  have hc : ∀ L : SpaceKnot, IsPathConnected L.carrierᶜ := fun L =>
    isPathConnected_iff_pathConnectedSpace.2 (pathConnectedSpace_compl_carrier L)
  have hs : ∀ L : SpaceKnot, SemilocallySimplyConnected ↥L.carrierᶜ := fun L =>
    ChartedSpace.semilocallySimplyConnected Space
      (⟨L.carrierᶜ, L.isClosed_carrier.isOpen_compl⟩ : Opens Space)
  -- a point that is far from the knots and the isotopy
  obtain ⟨s, hs'⟩ := ((hK K).union (hK K')).isBounded.subset_closedBall 0
  obtain ⟨m, hm⟩ := NormedSpace.exists_lt_norm ℝ Space (max r s)
  have hmK : m ∉ K.carrier ∪ K'.carrier := fun h' =>
    ((le_max_right r s).trans_lt hm).not_ge (mem_closedBall_zero_iff.1 (hs' h'))
  obtain ⟨W, hW⟩ := exists_isSlice_timeSlice (k := ZMod 2) hr ((le_max_left r s).trans_lt hm)
  let m₀ : ↥K.carrierᶜ := ⟨m, fun h' => hmK (.inl h')⟩
  let m₁ : ↥K'.carrierᶜ := ⟨m, fun h' => hmK (.inr h')⟩
  have := uniqueProds_fundamentalGroup K m₀
  have := uniqueProds_fundamentalGroup K' m₁
  obtain ⟨θ, hθ⟩ := (hW 0 _ h₀).exists_matchesLoopsNear (m := m₀) (m' := m₁) (hK K) (hK K') (hc K)
    (hc K') (hs K) (hs K') rfl (hW 1 _ h₁) (isStratifiedClass_microClass K)
    (isStratifiedClass_microClass K') (microClass_constant_spaceTime Λ _)
  exact ambientIsotopic_of_matchesLoopsNear hθ

end KnotContact
