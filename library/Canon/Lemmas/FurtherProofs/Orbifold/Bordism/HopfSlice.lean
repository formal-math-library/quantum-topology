/-
The bundle of a slice which presents a link with an arc is that of each Hopf map of the link.
-/
import Canon.Lemmas.Manifold.Orientation.HomeomorphPullback
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.HopfParts
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Seen
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Presents
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Pullback
import Canon.Lemmas.FurtherProofs.SingularForms.Isomorphism

/-!
# Slices of links with an arc

Two complex functions on the three-sphere describe a link with an arc, and they have a bundle over
an orbifold.  A slice which presents the same link with an arc has the same orbifold and the same
bundle up to isomorphism.  So it is the three-sphere with the bundle of these functions.  The slice
of the Hopf link has a single generator, which is a cycle and a cocycle.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.exists_isHopf_of_presents`
* `FurtherProofs.Orbifold.FloerSlice.exists_pairing`: slices with one generator.
-/

open scoped Manifold ContDiff
open Function SingularInstanton

namespace FurtherProofs.Orbifold

/-- **A slice which presents a link with an arc** is the three-sphere with the bundle of each Hopf
map of the link. -/
theorem FloerSlice.exists_isHopf_of_presents {n : ℕ}
    {Γ : ArcLink (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {N : FloerSlice}
    (hN : N.bundle.Presents Γ) {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℂ × ℂ}
    (hψ : Γ.toTwistedLink.IsHopfMap ψ) :
    ∃ a m, N.IsHopf (Manifold.sphereOrientation 3) ψ a m ∧ Bijective a := by
  obtain ⟨M, _, _, _, _, Φ, o, T, F, U, hΦ, hT, hs, hU, hF⟩ := exists_isHopfBy hψ
  obtain ⟨j, V, hjs, hjt, hj, hV, hjV⟩ := hN.exists_isCovered hF
  obtain ⟨_, _, o', Ψ, hΨ, ho'⟩ :=
    (j.toHomeomorphOfSourceEqUnivTargetEqUniv hjs hjt).exists_orientation_pullback o
  have h1 : ⇑j = Ψ := funext fun x => (hΨ x).symm
  have h2 : ⇑j.symm = Ψ.symm := funext fun x => Ψ.bijective.1 <|
    (congrFun h1 _).symm.trans ((j.right_inv (hjt ▸ Set.mem_univ x)).trans
      (Ψ.apply_symm_apply x).symm)
  have h3 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j j.source := h1 ▸ Ψ.contMDiff.contMDiffOn
  have h4 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ j.symm j.target := h2 ▸ Ψ.symm.contMDiff.contMDiffOn
  have h5 : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ fun x => Φ (j x) :=
    h1 ▸ (Ψ.trans Φ).isLocalDiffeomorph
  have h6 := hs.comp h3 h4 hjs fun x =>
    (hjV x (hjs ▸ Set.mem_univ x)).imp fun _ ⟨_, h⟩ => h.toIsLift
  have h7 : IsHopfMap (𝓡 3) ψ :=
    ⟨hψ.contMDiff, hψ.ne_zero, hψ.surjective_fst _, hψ.surjective_snd _⟩
  rw [← h1] at ho'
  refine ⟨fun x => Φ (j x), _, ⟨_, inferInstance, o', h5, fun x => ?_,
    { toIsHopfBy := hU.comp hV hjV hjs
      isHopfMap := h7.comp h5
      isHopfSpace := h6
      isOver := hT.comp hs.contMDiff_proj h6.contMDiff_proj hj h3 hjs ho' }⟩, ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hΦ _) (ho' x)
      (Φ.contMDiff.mdifferentiableAt (by simp))
      ((h1 ▸ Ψ.contMDiff : ContMDiff (𝓡 3) (𝓡 3) ∞ j).mdifferentiableAt (by simp))
  · rw [h1]
    exact Φ.bijective.comp Ψ.bijective

/-- On a slice with one generator a cycle pairs with a cocycle. -/
theorem FloerSlice.exists_pairing {N : FloerSlice} (h : Nat.card N.Generator = 1) :
    ∃ p χ η, N.IsCycle p χ ∧ N.IsCocycle p η ∧ ∑ s, χ s * η s ≠ 0 := by
  obtain ⟨s, hs⟩ := Nat.card_eq_one_iff_exists.1 h
  have h1 : N.complexDifferential = 0 := Matrix.ext fun x y => by
    rw [hs x, hs y]
    exact (congrArg _ (N.differential_self s)).trans Int.cast_zero
  have h2 : InstantonKnot.IsInDegree N.degree (N.degree s) (1 : N.Generator → ℂ) := fun x _ =>
    congrArg _ (hs x)
  refine ⟨N.degree s, 1, 1, ⟨h2, by rw [h1, Matrix.vecMul_zero]⟩,
    ⟨h2, by rw [h1, Matrix.transpose_zero, Matrix.vecMul_zero]⟩, ?_⟩
  simp [← Nat.card_eq_fintype_card, h]

end FurtherProofs.Orbifold
