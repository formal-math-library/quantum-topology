/-
Maps to the circle which are constant along collars.
-/
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingClass
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps

/-!
# Maps which are constant along collars

A part of a collar is collapsed onto its middle, and stretched near its ends.  This is homotopic to
the identity, so a map to the circle keeps its class if it is made constant along the collar.

## Main result

* `FurtherProofs.InstantonKnot.Join.exists_constant_along`
-/

open scoped Manifold ContDiff Topology
open Set Topology Function
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot.Join

variable {Y S' : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [TopologicalSpace S'] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [CompactSpace S']

/-- Maps to the circle may be made constant along collars. -/
theorem exists_constant_along [T2Space Y] {j : S' × ℝ → Y} (hj : IsOpenEmbedding j)
    (hj' : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ j) {θ : Y → ℂ} (hθ : IsCircleMap θ)
    (c : ℝ) : ∃ g : Y → ℂ, IsCircleMap g ∧ SameClassOn univ θ g ∧
      (∀ p x, |x| ≤ c → g (j (p, x)) = θ (j (p, 0))) ∧ ∀ y ∉ range j, g y = θ y := by
  -- the collapse of the line
  let k : ℝ → ℝ → ℝ := fun t x => x * (1 - t + t * Real.smoothTransition (x ^ 2 - c ^ 2))
  have hk : ContDiff ℝ ∞ (uncurry k) := contDiff_snd.mul
    ((contDiff_const.sub contDiff_fst).add (contDiff_fst.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_snd.pow 2).sub contDiff_const))))
  have hk0 {x : ℝ} (hx : |x| ≤ c) : k 1 x = 0 := by
    have h := sq_le_sq' (neg_le_of_abs_le hx) (le_of_abs_le hx)
    simp [k, Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)]
  have hkR (t : ℝ) {x : ℝ} (hx : |c| + 1 ≤ |x|) : k t x = x := by
    have h : 1 ≤ x ^ 2 - c ^ 2 := by
      rw [← sq_abs x, ← sq_abs c]
      nlinarith [abs_nonneg c]
    simp [k, Real.smoothTransition.one_of_one_le h]
  -- the collapse of the collar
  let κ : ℝ → Y → Y := fun t => extend j (fun p => j (p.1, k t p.2)) id
  have hκj (t : ℝ) (p : S' × ℝ) : κ t (j p) = j (p.1, k t p.2) := hj.injective.extend_apply _ _ _
  have hκ (t : ℝ) {y : Y} (hy : y ∉ j '' {p | |p.2| ≤ |c| + 1}) : κ t y = y := by
    by_cases hyj : y ∈ range j
    · obtain ⟨p, rfl⟩ := hyj
      rw [hκj, hkR t (not_le.1 fun h => hy ⟨p, h, rfl⟩).le]
    · exact extend_apply' _ _ _ hyj
  have hC : IsClosed (j '' {p | |p.2| ≤ |c| + 1}) := by
    have h : {p : S' × ℝ | |p.2| ≤ |c| + 1} = univ ×ˢ Metric.closedBall 0 (|c| + 1) := by
      ext p
      simp
    rw [h]
    exact ((isCompact_univ.prod (isCompact_closedBall _ _)).image hj.continuous).isClosed
  have hκc : Continuous (uncurry κ) := continuous_iff_continuousAt.2 fun ⟨t, y⟩ => by
    by_cases hy : y ∈ range j
    · obtain ⟨p, rfl⟩ := hy
      refine ((IsOpenEmbedding.id.prodMap hj).continuousAt_iff (x := (t, p))).1 ?_
      have h : Continuous fun q : ℝ × (S' × ℝ) => j (q.2.1, k q.1 q.2.2) :=
        hj.continuous.comp ((continuous_fst.comp continuous_snd).prodMk
          (hk.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))))
      exact (h.congr fun q => (hκj q.1 q.2).symm).continuousAt
    · refine continuousAt_snd.congr ?_
      filter_upwards [continuousAt_snd.preimage_mem_nhds (hC.isOpen_compl.mem_nhds
        fun h => hy (image_subset_range _ _ h))] with q hq using (hκ q.1 hq).symm
  have hg : IsCircleMap (θ ∘ κ 1) := ⟨fun y => by
    by_cases hy : y ∈ range j
    · obtain ⟨p, rfl⟩ := hy
      refine (hj' p).contMDiffAt_comp_iff.1 ?_
      have h : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
          fun p : S' × ℝ => (p.1, k 1 p.2) :=
        contMDiff_fst.prodMk ((hk.comp (contDiff_const.prodMk contDiff_id)).contMDiff.comp
          contMDiff_snd)
      exact ((hθ.contMDiff.comp (hj'.contMDiff.comp h)).congr
        fun p => congrArg θ (hκj 1 p)) p
    · refine (hθ.contMDiff y).congr_of_eventuallyEq ?_
      filter_upwards [hC.isOpen_compl.mem_nhds fun h => hy (image_subset_range _ _ h)] with z hz
      exact congrArg θ (hκ 1 hz), fun y => hθ.norm_eq_one _⟩
  refine ⟨θ ∘ κ 1, hg, ?_, fun p x hx => ?_, fun y hy => ?_⟩
  · obtain ⟨u, hu, h⟩ := PropertyP.exists_angle_of_homotopy (F := fun t => θ ∘ κ t)
      (hθ.contMDiff.continuous.comp hκc).continuousOn fun t _ x => hθ.norm_eq_one _
    refine ⟨u, hu.continuousOn, fun y _ => (h y).symm.trans ?_⟩
    have h0 : κ 0 y = y := by
      by_cases hy : y ∈ range j
      · obtain ⟨p, rfl⟩ := hy
        simp [hκj, k]
      · exact extend_apply' _ _ _ hy
    rw [comp_apply, h0]
  · rw [comp_apply, hκj, hk0 hx]
  · exact congrArg θ (hκ 1 fun h => hy (image_subset_range _ _ h))

end FurtherProofs.InstantonKnot.Join
