/-
The shift of a 3-manifold along a frame near a compact set.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.ImmersedLoop
import Canon.Lemmas.Manifold.SmoothFlow

/-!
# The shift along a frame near a compact set

On a manifold which need not be compact the flows of the fields of a frame, cut off away from a
compact set, give a smooth map `E (x, u)` with `E (x, 0) = x` whose differential in `u` at `u = 0`
carries the unit vectors to the fields of the frame at the points of the set.

## Main results

* `FurtherProofs.InstantonKnot.exists_frameShift_of_isCompact`: the shift.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonFloer.Closed FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [SigmaCompactSpace M] {o : Manifold.Orientation (𝓡 3) M}

/-- **The shift along a frame near a compact set.**  There is a smooth `E` with `E (x, 0) = x` whose
differential in the second variable at `0` has the speeds of the vector, for `x` in the set. -/
theorem exists_frameShift_of_isCompact (e : OrientedFrame o) {K : Set M} (hK : IsCompact K) :
    ∃ E : M × (Fin 3 → ℝ) → M, ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 3 → ℝ)) (𝓡 3) ∞ E ∧
      (∀ x, E (x, 0) = x) ∧ ∀ x ∈ K, ∀ v, frameSpeed e (fun u => E (x, u)) 0 v = v := by
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) M
  obtain ⟨K', hK', hKK'⟩ := exists_compact_superset hK
  obtain ⟨f, hf1, hf0, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (𝓡 3) (n := ⊤)
    hK.isClosed hKK'
  have hf1' : ∀ x ∈ K, f x = 1 := fun x hx => hf1.self_of_nhdsSet x hx
  choose Θ hΘ hΘ0 hΘf _ _ _ _ using fun a : Fin 3 => Manifold.exists_contMDiff_flow
    (v := fun x => f x • e.toFun a x)
    (f.contMDiff.smul_section (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame a)) hK'
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => by rw [hf0 x hx, zero_smul]
  set E : M × (Fin 3 → ℝ) → M := fun p => Θ 0 (p.2 0) (Θ 1 (p.2 1) (Θ 2 (p.2 2) p.1))
  have hE : ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 3 → ℝ)) (𝓡 3) ∞ E := by
    have hu : ∀ a : Fin 3, ContMDiff ((𝓡 3).prod 𝓘(ℝ, Fin 3 → ℝ)) 𝓘(ℝ, ℝ) ∞
        fun p : M × (Fin 3 → ℝ) => p.2 a := fun a =>
      ((contDiff_apply ℝ ℝ a).contMDiff).comp contMDiff_snd
    exact (hΘ 0).comp ((hu 0).prodMk ((hΘ 1).comp ((hu 1).prodMk ((hΘ 2).comp
      ((hu 2).prodMk contMDiff_fst)))))
  refine ⟨E, hE, fun x => by simp [E, hΘ0], fun x hx v => ?_⟩
  have hEx : ContMDiff 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) ∞ fun u => E (x, u) :=
    hE.comp (contMDiff_const.prodMk contMDiff_id)
  -- the speeds of the unit vectors are those of the flows
  have hax : ∀ a : Fin 3, frameSpeed e (fun u => E (x, u)) 0 (Pi.single a 1) = Pi.single a 1 := by
    intro a
    have h1 := frameSpeed_comp_curve e (Φ := fun u => E (x, u)) (τ := 0)
      (f := fun t : ℝ => (Pi.single a t : Fin 3 → ℝ)) ((hEx _).mdifferentiableAt (by simp))
      (ContinuousLinearMap.single ℝ (fun _ : Fin 3 => ℝ) a).hasDerivAt
    have h2 : (fun u => E (x, u)) ∘ (fun t : ℝ => (Pi.single a t : Fin 3 → ℝ)) =
        fun t => Θ a t x := funext fun t => by fin_cases a <;> simp [E, hΘ0]
    rw [h2, Pi.single_zero] at h1
    refine h1.symm.trans (funext fun b => ?_)
    have h3 : f (Θ a 0 x) = 1 := by rw [hΘ0, hf1' x hx]
    have h4 := coeff_sum_frame e (Θ a 0 x) (Pi.single a 1) b
    rw [Finset.sum_eq_single a (fun c _ hc => by rw [Pi.single_eq_of_ne hc, zero_smul]) (by simp),
      Pi.single_eq_same, one_smul] at h4
    refine (congrArg (e.isFrame.coeff b (Θ a 0 x)) ?_).trans h4
    rw [(hΘf a x 0).mfderiv]
    exact (one_smul ℝ _).trans
      ((congrArg (· • e.toFun a (Θ a 0 x)) h3).trans (one_smul ℝ _))
  have hlin : frameSpeedMap e (fun u => E (x, u)) 0 = ContinuousLinearMap.id ℝ _ :=
    ContinuousLinearMap.coe_injective (LinearMap.pi_ext' fun a => LinearMap.ext_ring (hax a))
  exact DFunLike.congr_fun hlin v

end FurtherProofs.InstantonKnot
