/-
Lemmas only: a link exterior with a bounded sheet follows an isotopy of the link.
-/
import Canon.Bridge.Proofs.Knot.CircleTube
import Canon.Lemmas.FloerLinks.Detection.Hierarchy.Proofs.FirstPieceExterior
import Canon.Lemmas.Knot.TubeCone
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.EulerBound
import Canon.Manifold3.ThurstonNorm.Proofs.DoubleSum.Sheet
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Comap

/-!
# Exteriors under isotopies of links

An isotopy of links of the sphere extends to an ambient one, whose last diffeomorphism carries
tubes, their exterior, a sheet of it and its Euler bound to the link at the end.

## Main results

* `FloerLinks.GrigsbyNi.exists_linkExterior_of_isotopicB`
-/

noncomputable section

open Set Metric Function Topology Canon Canon.Sutured Manifold3.DoubleSum Knot
open scoped Manifold ContDiff

namespace FloerLinks.GrigsbyNi

/-- The exterior of oriented tubes, its sheet and the Euler bound of the sheet follow an isotopy
of the link. -/
theorem exists_linkExterior_of_isotopicB {n : ℕ}
    {L L' : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (h : L.IsotopicB L')
    {T : Tube L} {E : Piece SphereThree} {φ : SphereThree → ℂ} {m : ℕ}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hX : Detection.IsLinkExterior L T.circleTube E φ)
    (hb : EulerBound (sheet E.height φ) m) :
    ∃ (T' : Tube L') (E' : Piece SphereThree) (φ' : SphereThree → ℂ),
      T'.PreservesOrientation (Manifold.sphereOrientation 3) ∧
        Detection.IsLinkExterior L' T'.circleTube E' φ' ∧
        EulerBound (sheet E'.height φ') m := by
  obtain ⟨ψ, hψ, hψ0, hψ1⟩ := h.exists_diffeomorph_family_sphere
  set Φ := ψ 1 with hΦ
  have hΦo := (Manifold.sphereOrientation 3).preserves_of_diffeomorph_family ψ hψ hψ0 1
  set T' : Tube L' := (T.mapDiffeo Φ).copy L' fun i t => (hψ1 i t).symm
  have hτ : ∀ i p, T'.circleTube i p = Φ (T.circleTube i p) := fun _ _ => rfl
  refine ⟨T', E.comap Φ.symm, φ ∘ Φ.symm, fun i => (hT.mapDiffeo hΦo) i, ?_, ?_⟩
  · constructor
    · exact T'.isOpenEmbedding_circleTube
    · exact T'.isLocalDiffeomorph_circleTube
    · exact fun i j hij => T'.disjoint_range_circleTube hij
    · exact T'.range_circleTube_core
    · rw [Piece.comap_side, hX.side_eq, preimage_compl, preimage_iUnion]
      congr 1
      refine iUnion_congr fun i => ?_
      rw [show T'.circleTube i = Φ ∘ T.circleTube i from funext (hτ i), image_comp]
      exact (Φ.toEquiv.image_eq_preimage_symm _).symm
    · intro i z w hw
      rw [hτ]
      show E.height (Φ.symm (Φ _)) = _
      rw [Φ.symm_apply_apply]
      exact hX.height_tube i z w hw
    · intro x hx
      refine hX.one_le_height _ fun i hi => hx i ?_
      obtain ⟨p, hp, hpx⟩ := hi
      exact ⟨p, hp, by rw [hτ, hpx, Φ.apply_symm_apply]⟩
    · exact fun x => hX.sign_eq _
    · rw [Piece.comap_filled, hX.filled_eq, preimage_empty]
    · exact hX.isSheet.comap Φ.symm
    · intro i z w h₁ h₂
      rw [hτ]
      show φ (Φ.symm (Φ _)) = _
      rw [Φ.symm_apply_apply]
      exact hX.angle_tube i z w h₁ h₂
  · have hc : IsCompact (sheet E.height φ) :=
      ((isClosed_le continuous_const E.isCompactSide.contMDiff.continuous).inter
        (isClosed_singleton.preimage hX.isSheet.contMDiff.continuous)).isCompact
    exact hb.of_homeomorph hc
      (Φ.symm.toHomeomorph.subtype (p := fun x => x ∈ sheet (E.comap Φ.symm).height (φ ∘ Φ.symm))
        (q := fun x => x ∈ sheet E.height φ) fun _ => Iff.rfl).symm

end FloerLinks.GrigsbyNi

end
