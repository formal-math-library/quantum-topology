/-
The group of a closed braid in the 3-sphere is presented by the Artin relators of its word.
-/
import Canon.Knot.Complement
import Canon.Lemmas.Braid.ClosedBraidGroup
import Canon.Lemmas.Knot.IsotopyExtensionSphere
import Canon.Lemmas.Knot.Sphere
import Canon.Lemmas.Knot.SphereComplementGroup
import Canon.Lemmas.FurtherProofs.RationalSurgery.Knot.KnotGroupPresentation

/-!
# The group of a closed braid in the 3-sphere

The group of a closed braid in `ℝ³` is presented by the Artin relators of its word.  Adding the
point at infinity does not change the group of the complement, and homeomorphisms of the
3-sphere carry complements onto complements; so the group of every link of the 3-sphere that is
equivalent to the image of the closed braid has that presentation as well.

* `Braid.IsClosedBraid.nonempty_mulEquiv_presentedGroup_complement`: the group of a link of the
  3-sphere that is equivalent to the image of a closed braid of a nonempty word is presented by
  the Artin relators of the word.
-/

open scoped Manifold
open Set Metric

namespace FurtherProofs.RationalSurgery.Braid

open _root_.Braid

/-- **The group of a closed braid in the 3-sphere.**  Let `L` be a closed braid of a nonempty
word `w`, and `K` a link of the 3-sphere that is isotopic to the image of `L`.  Then the group
of `K`, at every base point, is presented by the Artin relators `x_k⁻¹ θ_w(x_k)` of `w`. -/
theorem IsClosedBraid.nonempty_mulEquiv_presentedGroup_complement {n m : ℕ}
    {w : List (Fin (n - 1) × Bool)} (hw : w ≠ [])
    {L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m}
    (hL : IsClosedBraid w L)
    {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
    (hK : K.IsotopicB L.toSphere) (x : ↥K.complement) :
    Nonempty (PresentedGroup (Set.range (artinRelator w)) ≃*
      FundamentalGroup ↥K.complement x) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨hpc, hT⟩ := hL.exists_mulEquiv_presentedGroup hw
  -- the complement of the closed braid, of its image in the sphere, and of `K`
  obtain ⟨-, hW⟩ :=
    Knot.nonempty_mulEquiv_fundamentalGroup_compl_stereoInv L.isCompact_carrier hpc
  obtain ⟨Φ, hΦ⟩ := hK.exists_homeomorph_sphere
  have hΦ' : Knot.stereoInv '' L.carrier = Φ '' K.carrier := by
    rw [Knot.Link.image_carrier_eq_of_forall hΦ, Knot.Link.carrier_toSphere]
  obtain ⟨x₀, hx₀⟩ := hpc.nonempty
  obtain ⟨E₁⟩ := Knot.nonempty_mulEquiv_fundamentalGroup_compl_image Φ hΦ' x
  obtain ⟨E₂⟩ := hW ⟨x₀, hx₀⟩ (Knot.complHomeomorph Φ hΦ' x)
  obtain ⟨E₄⟩ := hT ⟨x₀, hx₀⟩
  exact ⟨E₄.trans (E₂.symm.trans E₁.symm)⟩

end FurtherProofs.RationalSurgery.Braid
