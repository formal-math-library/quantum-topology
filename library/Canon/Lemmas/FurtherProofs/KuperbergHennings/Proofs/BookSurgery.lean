/-
Every closed connected oriented 3-manifold has the open book of a pure braid framed zero.
-/
import Canon.Bridge.Proofs.Skein.Transfer
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ArcCode
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.BookDiffeomorph
import Canon.Lemmas.FurtherProofs.KuperbergHennings.Proofs.ZeroFramed
import Canon.Lemmas.FurtherProofs.SurgeryCounts.Proofs.SurgeryUnique
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.Book.PureSurgery

/-!
# Surgery on pure braids framed zero, and open books

A closed connected oriented 3-manifold is the result of surgery on the closure of a pure braid whose
strands are all framed zero. It is diffeomorphic, preserving the orientation, to every oriented
3-manifold with the open book of that braid.

## Main results

* `FurtherProofs.KuperbergHennings.exists_isSurgery_and_forall_isOrientedBook`.
-/

open Braid Filter Manifold Module
open Canon.BraidGroup (ofWord toPerm)
open scoped Manifold ContDiff Topology
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.KuperbergHennings

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- A point outside the box is far from the slots. -/
theorem one_div_twelve_lt_norm_sub_slot {n : ℕ} {p : ℂ} (hp : p ∉ box n) (k : Fin n) :
    1 / 12 < ‖p - k.val‖ := by
  have hk : (k.val : ℝ) + 1 ≤ n := by exact_mod_cast k.isLt
  have h := normSq_ge_of_notMem_box (c := (k.val : ℂ)) (r := 1 / 2) hp (by norm_num)
    (by rw [Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) k.val])
    (by rw [Complex.natCast_re]; linarith) (Complex.natCast_im _) (by norm_num)
  rw [Complex.normSq_eq_norm_sq] at h
  linarith [le_of_sq_le_sq h (norm_nonneg _)]

/-- **Every closed connected oriented 3-manifold** is surgery on the closure of a pure braid framed
zero, and is diffeomorphic to every oriented 3-manifold with the open book of the braid. -/
theorem exists_isSurgery_and_forall_isOrientedBook (hE : finrank ℝ E = 3)
    (o : Manifold.Orientation I M) :
    ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)), 0 < n ∧ strandPerm w = 1 ∧
      ∃ L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n, IsClosedBraidFrom w id L ∧
        Kirby.IsSurgery ⟨L.toSphere, 0⟩ M o ∧
        ∀ N : BordismB.ClosedOrientedManifold 3,
          IsOrientedBook n (framedMonodromy w 0) N.orientation →
            ∃ D : N.carrier ≃ₘ^∞⟮𝓡 3, I⟯ M, N.orientation.Preserves o D := by
  have := FiniteDimensional.of_finrank_eq_succ hE
  obtain ⟨X₀, _, _, _, _, _, o', P, hP⟩ := Skein.OtherBridge.exists_euclidean_model hE o
  let X : BordismB.ClosedOrientedManifold 3 := { carrier := X₀, orientation := o' }
  have : ConnectedSpace X.carrier := P.toHomeomorph.surjective.connectedSpace P.continuous
  obtain ⟨n, γ, hγ, hX⟩ := exists_zeroFramed_pure_presented X
  obtain ⟨w, rfl⟩ := Canon.BraidGroup.ofWord_surjective γ
  have hw : strandPerm w = 1 := by
    rw [strandPerm_eq_toPerm_inv, ← toPerm_groupEquiv, groupEquiv_mk, hγ, inv_one]
  obtain ⟨L, hL, hS⟩ := PureSurgery.exists_isSurgery_of_mem_presented hw hX
  have hS' : Kirby.IsSurgery ⟨L.toSphere, 0⟩ X₀ o' := hS
  refine ⟨n + 1, w, n.succ_pos, hw, L, hL, hS'.of_diffeomorphic ⟨P.symm, hP.diffeomorph_symm⟩, ?_⟩
  rintro N ⟨Φ, hΦ, y₀, hy₀, hb, ht, h⟩
  obtain ⟨Y, _, _, _, _, oY, Ψ, hY, hΨ, h'⟩ := exists_isSurgery_isBookMap hL hw 0
  have := hY.connectedSpace
  have := hY.compactSpace
  have hfar : ∀ᶠ y in 𝓝 y₀, (slab y).1 ∈ pageInterior (n + 1) ∧
      (∀ k : Fin (n + 1), 1 / 12 < ‖(slab y).1 - k.val‖) ∧ (slab y).2 ∈ Set.Ioo (0 : ℝ) 1 :=
    (continuous_slab.fst.continuousAt.eventually_mem
      ((isOpen_pageInterior _).mem_nhds hy₀)).and <| .and (eventually_all.2 fun k =>
      (continuous_slab.fst.sub continuous_const).norm.continuousAt.eventually
        (lt_mem_nhds (one_div_twelve_lt_norm_sub_slot hb k)))
      (continuous_slab.snd.continuousAt.eventually_mem (isOpen_Ioo.mem_nhds ht))
  obtain ⟨D₁, hD₁⟩ := exists_diffeomorph_of_isBookMap (oY := oY) (oZ := N.orientation) hΨ hΦ hy₀ ht
    (hfar.mono fun y hy => h' y hy.1 hy.2.1 hy.2.2) h
  obtain ⟨D₂, hD₂⟩ := SurgeryCounts.diffeomorphic_of_isSurgery hY hS'
  exact ⟨(D₁.symm.trans D₂).trans P.symm,
    (hD₁.diffeomorph_symm.diffeomorph_trans hD₂).diffeomorph_trans hP.diffeomorph_symm⟩

end FurtherProofs.KuperbergHennings

end
