/-
A curve along which a map to the circle winds, from its pairing.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.PairingTransfer
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.PairingClass

/-!
# Curves from pairings

If the pairing of two maps to the circle on a closed surface is not zero, and the second map is `1`
outside a compact part of a connected open set, the first map winds along some closed curve in the
open set.

## Main results

* `FurtherProofs.PropertyP.exists_hasDegree_of_circlePairing_ne_zero`
-/

noncomputable section

open Set Filter Function Topology Complex
open scoped Manifold ContDiff

namespace FurtherProofs.PropertyP

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] {f b : S → ℂ}

/-- The pairing vanishes if the first map has an angle where the second is not constant. -/
theorem circlePairing_eq_zero_of_angle (o : Manifold.Orientation (𝓡 2) S) {K : Set S} {η : S → ℝ}
    (hη : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η) (hf : ∀ s ∈ K, f =ᶠ[𝓝 s] fun s => exp (η s * I))
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1)
    (hbK : ∀ s ∉ K, b =ᶠ[𝓝 s] fun _ => 1) : circlePairing o f b = 0 := by
  rw [← circlePairing_exp_left o hη hb hb1]
  refine congrArg (Manifold.integral (𝓡 2) o) (funext fun s => ?_)
  by_cases hs : s ∈ K
  · have h1 : Manifold.angularForm (𝓡 2) f s =
        Manifold.angularForm (𝓡 2) (fun s => exp (η s * I)) s :=
      ContinuousAlternatingMap.ext fun v => by
        rw [angularForm_apply_eq v (hf s hs).mfderiv_eq, angularForm_apply_eq v rfl,
          (hf s hs).self_of_nhds]
    exact congrArg (Manifold.wedgeOneAt (ContinuousLinearMap.mul ℝ ℝ) · _) h1
  · rw [angularWedge_eq_zero (hbK s hs), angularWedge_eq_zero (hbK s hs)]

/-- **A map with a pairing winds along a curve.** -/
theorem exists_hasDegree_of_circlePairing_ne_zero (o : Manifold.Orientation (𝓡 2) S) {Ω K : Set S}
    (hΩ : IsOpen Ω) (hΩc : IsPreconnected Ω) (hK : IsClosed K) (hKΩ : K ⊆ Ω)
    (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ f) (hf1 : ∀ s, ‖f s‖ = 1)
    (hb : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ b) (hb1 : ∀ s, ‖b s‖ = 1) (hbK : ∀ s ∉ K, b =ᶠ[𝓝 s] fun _ => 1)
    (hne : circlePairing o f b ≠ 0) :
    ∃ (c : ℝ → S) (n : ℤ), IsClosedCurve Ω c ∧ n ≠ 0 ∧ HasDegree f c n := by
  classical
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ0
  · exact absurd (circlePairing_eq_zero_of_angle o (K := K) (η := fun _ => 0) contMDiff_const
      (fun s hs => (hKΩ hs).elim) hb hb1 hbK) hne
  let M : TopologicalSpace.Opens S := ⟨Ω, hΩ⟩
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have : LocallyPathConnectedSpace M := hΩ.locallyPathConnectedSpace
  have : PathConnectedSpace M := isPathConnected_iff_pathConnectedSpace.1
    (hΩ.isConnected_iff_isPathConnected.1 ⟨hΩ0, hΩc⟩)
  have hfM : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (f ∘ (Subtype.val : M → S)) :=
    hf.comp contMDiff_subtype_val
  rcases exists_angle_or_hasDegree hfM.continuous fun s => hf1 _ with
    ⟨u, hu, hu1⟩ | ⟨c, n, hc, hn, hd⟩
  · have hus : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ u := contMDiff_of_mul_exp_eq (g := fun _ => 1)
      contMDiff_const hfM (fun _ => one_ne_zero) hu fun s => by rw [one_mul, hu1]
    obtain ⟨κ, hκ0, hκ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := 𝓡 2) (n := ⊤)
      hΩ.isClosed_compl hK (disjoint_compl_left_iff_subset.2 hKΩ)
    let η : S → ℝ := fun s => if h : s ∈ Ω then κ s * u ⟨s, h⟩ else 0
    have hη : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ η := fun s => by
      by_cases hs : s ∈ Ω
      · refine (contMDiffAt_subtype_iff (U := M) (x := ⟨s, hs⟩)).1 ?_
        refine (((κ.contMDiff.comp contMDiff_subtype_val).mul hus) ⟨s, hs⟩).congr_of_eventuallyEq
          (.of_forall fun y => dif_pos y.2)
      · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
        filter_upwards [eventually_nhdsSet_iff_forall.1 hκ0 s hs] with y hy
        simp [η, hy]
    refine absurd (circlePairing_eq_zero_of_angle o (K := K) hη (fun s hs => ?_) hb hb1 hbK) hne
    filter_upwards [eventually_nhdsSet_iff_forall.1 hκ1 s hs, hΩ.mem_nhds (hKΩ hs)] with y hy hyΩ
    simp only [η, dif_pos hyΩ, hy, one_mul]
    exact hu1 ⟨y, hyΩ⟩
  · exact ⟨Subtype.val ∘ c, n, ⟨continuous_subtype_val.comp hc.continuous,
      fun t => congrArg Subtype.val (hc.periodic t), fun t => (c t).2⟩, hn, hd⟩

end FurtherProofs.PropertyP

end
