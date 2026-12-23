/-
The instanton homology of an unlink with a meridian circle.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GraphLinks
import Canon.Lemmas.FurtherProofs.SingularDetection.ArcLinks
import Canon.Lemmas.FurtherProofs.SingularDetection.Disks
import Canon.Lemmas.FurtherProofs.SplitCircles.Homology
import Canon.Lemmas.FurtherProofs.SplitCircles.Proofs.SphereModel

/-!
# The homology of an unlink with a meridian circle

Each circle of an unlink, other than the one with the meridian, gives two generators, and there are
no differentials.

## Main result

* `FurtherProofs.Orbifold.FloerSlice.nonempty_equiv_of_unlink`
-/

open scoped Manifold
open Set SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

/-- An unlink with its components in another order. -/
private theorem isotopicB_unlink_reindex {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    ((Knot.unlink n).reindex σ).IsotopicB (Knot.unlink n) :=
  SingularCube.isotopicB_unlink_of_graph (H := 0) contDiff_const isClosed_empty (injOn_empty _)
    (fun _ _ h => h.elim) (fun _ h => h.elim) fun q hq => by
      obtain ⟨i, s, rfl⟩ := mem_iUnion.1 hq.1
      rfl

/-- The same theorem, when the meridian is that of the first circle. -/
private theorem nonempty_equiv_of_unlink_zero {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (n + 1)}
    (hK : (Knot.unlink (n + 1)).toSphere.IsotopicB K) {t : ℝ} {v : TangentSpace (𝓡 3) (K 0 t)}
    (D : MeridianDisk K 0 t v) {N : FloerSlice} (hN : N.bundle.IsModelled D.arcLink) :
    Nonempty (N.homology ≃+ ((Fin n → Bool) → ℤ)) := by
  obtain ⟨L, s, w, D', ψ, C, r, R, q, hL, hψ, hC, hn, hq⟩ := exists_isSplitMap_arcLink n
  obtain ⟨Ξ, hΞ, hΞK, hΞD⟩ := D.exists_diffeomorph_link (hK.symm.trans hL) D'
  obtain ⟨h1, h2⟩ := image_arcLink hΞK hΞD
  obtain ⟨e⟩ := FloerSlice.nonempty_equiv_of_isSplitMap hψ hC hq (hN.map hΞ h1 h2)
  have := (hC.finite_inter_Ico 0 (2 * Real.pi)).to_subtype
  let c := Finite.equivFinOfCardEq hn
  exact ⟨e.trans (AddEquiv.arrowCongr ((Equiv.Set.congr c).trans
    (Equiv.arrowCongr (.refl _) Equiv.propEquivBool)) (.refl ℤ))⟩

/-- **The homology of an unlink with a meridian circle** is that of `2 ^ n` points, if there are `n`
circles without the one with the meridian. -/
theorem FloerSlice.nonempty_equiv_of_unlink {n : ℕ}
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    (hK : (Knot.unlink n).toSphere.IsotopicB K) {i : Fin n} {t : ℝ} {v : TangentSpace (𝓡 3) (K i t)}
    (D : MeridianDisk K i t v) {N : FloerSlice} (hN : N.bundle.IsModelled D.arcLink) :
    Nonempty (N.homology ≃+ (({j // j ≠ i} → Bool) → ℤ)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  obtain ⟨σ, rfl⟩ : ∃ σ : Equiv.Perm (Fin (n + 1)), σ 0 = i :=
    ⟨.swap 0 i, Equiv.swap_apply_left 0 i⟩
  let v' : TangentSpace (𝓡 3) (K.reindex σ 0 t) := v
  let D' : MeridianDisk (K.reindex σ) 0 t v' :=
    ⟨D, D.contMDiff, fun _ hw => D.mfderiv_injective hw, D.injOn, D.apply_zero,
      fun _ hw j _ h => D.eq_zero_of_apply_eq hw (j := σ j) h, D.mfderiv_ne, D.mfderiv_one⟩
  obtain ⟨e⟩ := nonempty_equiv_of_unlink_zero
    ((isotopicB_unlink_reindex σ).symm.toSphere.trans (hK.reindex σ)) D'
      (hN.map (Φ := .refl _ _ _) (.id _) ((image_id _).trans (by
        rw [SingularCube.carrier_arcLink, SingularCube.carrier_arcLink,
          Knot.Link.carrier_reindex])) (image_id _))
  exact ⟨e.trans (AddEquiv.arrowCongr
    (Equiv.arrowCongr (finSuccAboveEquiv (σ 0)) (.refl _)) (.refl ℤ))⟩

end FurtherProofs.Orbifold
