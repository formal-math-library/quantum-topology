/-
The new core of a surgery has a tube.
-/
import Canon.Lemmas.Clasper.DualSurgery
import Canon.Lemmas.Clasper.SurgeryTube
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Proofs.OrientedTube

/-!
# The tube of the new core

The new solid torus of a surgery is parametrised by an open solid torus.  A thinner one belongs to a
tube of the new core.

## Main results

* `InstantonKnot.exists_tube_newCore`: the tube.
-/

open scoped Manifold ContDiff
open Set Knot Clasper

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The new solid torus of a surgery**, made thinner, belongs to a tube of the new core. -/
theorem exists_tube_newCore {M N : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [T2Space N]
    {o : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {κ : ℝ × ℂ → M}
    {f : M → N} {ν : ℝ × ℂ → N} (h : IsFramedSurgery o (fun _ : Unit => κ) oN f fun _ => ν) :
    ∃ (K : Link (𝓡 3) N 1) (T : Tube K), ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 1 → T 0 p = ν (halfDisc p) := by
  obtain ⟨-, -, -, -, hνs, hνo, hνi, -⟩ := h
  have hρ := isDiscCompression_discCompress
  let A : ℝ × ℂ → ℝ × ℂ := fun p => halfDisc (discMap discCompress p)
  have hA : ContDiff ℝ ∞ A := contDiff_halfDisc.comp (contDiff_discMap hρ)
  have hA1 : ∀ p, A p ∈ univ ×ˢ Metric.ball (0 : ℂ) 1 := fun p => ⟨mem_univ _, by
    rw [mem_ball_zero_iff, norm_halfDisc_snd, discMap, norm_discCompress]
    linarith [strictMono_compressProfile (lt_add_one (‖p.2‖ - 1)),
      compressProfile_le_one (‖p.2‖ - 1 + 1)]⟩
  have hν : ∀ p, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ ν (A p) := fun p =>
    (hνs ()).contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds (hA1 p))
  obtain ⟨K, T, hT⟩ := exists_tube_of_isLocalDiffeomorph (κ := fun p => ν (A p)) (fun p =>
    Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (.of_forall fun q => (hν q).comp q hA.contMDiff.contMDiffAt)
      (Manifold3.SurgeryData.bijective_mfderiv_of_preservesAt ((hνo () _ (hA1 p)).comp
        ((preservesAt_halfDisc _).comp (preservesAt_discMap hρ p)
          (contDiff_halfDisc.contMDiff.mdifferentiableAt (by simp))
          ((contDiff_discMap hρ).contMDiff.mdifferentiableAt (by simp)))
        ((hν p).mdifferentiableAt (by simp)) (hA.contMDiff.mdifferentiableAt (by simp)))))
    (fun t w => (hνi () () _ (hA1 _) _ (hA1 _)).2 ⟨rfl, rfl, by
      simpa [A, discMap, halfDisc] using Complex.exp_mul_I_periodic t⟩) fun s t w w' h1 => by
      obtain ⟨-, h2, h3⟩ := (hνi () () _ (hA1 _) _ (hA1 _)).1 h1
      obtain ⟨k, hk⟩ := exists_int_of_exp_mul_I_eq h3
      exact ⟨discCompress_injective (smul_right_injective ℂ (by norm_num : (1 / 2 : ℝ) ≠ 0) h2), k,
        hk⟩
  exact ⟨K, T, fun p hp => by
    rw [hT]
    exact congrArg (fun w => ν (halfDisc (p.1, w))) (discCompress_of_norm_le_one hp)⟩

end FurtherProofs.InstantonKnot
