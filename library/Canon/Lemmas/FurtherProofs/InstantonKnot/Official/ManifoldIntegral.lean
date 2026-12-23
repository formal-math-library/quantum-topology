/-
The integral over a moduli space of trajectories is the integral over an oriented manifold.
-/
import Canon.Lemmas.InstantonFloer.Admissible.MapOperator
import Canon.Lemmas.Manifold.Integral.Pieces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.ModuliIntegral

/-!
# Integrals over moduli spaces as integrals over manifolds

The operators `μ` on the instanton homology of an admissible bundle are integrals over the spaces of
parametrised trajectories, computed through parametrised pieces.  If the space is an oriented
manifold whose charts are such pieces, this is the usual integral of a form over the manifold.

## Main result

* `isModuliIntegral_iff_eq_integral`
-/

open scoped Manifold ContDiff
open Set Module InstantonWeb InstantonFloer.Admissible MeasureTheory

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {k : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin k)) N]

/-- Countably many charts cut a manifold into measurable pieces. -/
private theorem exists_pieces [IsManifold (𝓡 k) ∞ N] [SigmaCompactSpace N] [Nonempty N] :
    ∃ (c : ℕ → N) (K : ℕ → Set (EuclideanSpace ℝ (Fin k))),
      (∀ n, K n ⊆ (extChartAt (𝓡 k) (c n)).target ∧ MeasurableSet (K n)) ∧
        ∀ p, ∃! q : ℕ × EuclideanSpace ℝ (Fin k), q.2 ∈ K q.1 ∧
          (extChartAt (𝓡 k) (c q.1)).symm q.2 = p := by
  obtain ⟨S, hS, h⟩ := countable_cover_nhds_of_sigmaCompact fun c : N =>
    extChartAt_source_mem_nhds (I := 𝓡 k) c
  obtain ⟨p⟩ := ‹Nonempty N›
  obtain ⟨q, hq, -⟩ := mem_iUnion₂.1 (h ▸ mem_univ p)
  obtain ⟨c, rfl⟩ := hS.exists_eq_range ⟨q, hq⟩
  set A : ℕ → Set N := fun n => (extChartAt (𝓡 k) (c n)).source
  have hA : ⋃ n, disjointed A n = univ := by
    rw [iUnion_disjointed, ← h, biUnion_range]
  refine ⟨c, fun n => (extChartAt (𝓡 k) (c n)).target ∩
    (extChartAt (𝓡 k) (c n)).symm ⁻¹' disjointed A n, fun n => ⟨inter_subset_left, ?_⟩, fun p => ?_⟩
  · have h1 (i : ℕ) : MeasurableSet ((extChartAt (𝓡 k) (c n)).target ∩
        (extChartAt (𝓡 k) (c n)).symm ⁻¹' A i) :=
      ((continuousOn_extChartAt_symm (c n)).isOpen_inter_preimage
        (isOpen_extChartAt_target (c n)) (isOpen_extChartAt_source (c i))).measurableSet
    refine disjointedRec (p := fun B => MeasurableSet ((extChartAt (𝓡 k) (c n)).target ∩
      (extChartAt (𝓡 k) (c n)).symm ⁻¹' B)) (fun B i hB => ?_) (h1 n)
    rw [preimage_sdiff, inter_sdiff_distrib_left]
    exact hB.diff (h1 i)
  · obtain ⟨n, hn⟩ := mem_iUnion.1 (hA ▸ mem_univ p)
    have hp := disjointed_subset A n hn
    refine ⟨(n, extChartAt (𝓡 k) (c n) p), ⟨⟨(extChartAt (𝓡 k) (c n)).map_source hp, ?_⟩,
      (extChartAt (𝓡 k) (c n)).left_inv hp⟩, ?_⟩
    · rwa [mem_preimage, (extChartAt (𝓡 k) (c n)).left_inv hp]
    · rintro ⟨m, z⟩ ⟨⟨hz, hm⟩, rfl⟩
      obtain rfl : m = n := by_contra fun hmn =>
        disjoint_left.1 (disjoint_disjointed A hmn) hm hn
      exact Prod.ext rfl ((extChartAt (𝓡 k) (c m)).right_inv hz).symm

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w}
  {d : OrientationData a} {x y : a.CriticalClass} {Ω : TrajectoryForm a.atlas k} {r : ℝ}

/-- **The integral over a moduli space** of trajectories is that over an oriented manifold.  Let `F`
be a bijection from the manifold `N` to the moduli space, and `D p` its derivative at `p` moved to
the gauge slice.  If the charts of `N` are parametrised pieces and the orientation is the coherent
one, then the integral of `Ω` is that of its pull-back to `N`. -/
theorem isModuliIntegral_iff_eq_integral [IsManifold (𝓡 k) ∞ N] [T2Space N] [SigmaCompactSpace N]
    {oN : Manifold.Orientation (𝓡 k) N} {F : N → ℝ → FrameOneForm a.atlas}
    (hF : BijOn F univ (d.trajectories x y k))
    {D : (p : N) → TangentSpace (𝓡 k) p → FramePairPath a.atlas}
    (hD : ∀ c, ∃ σ, d.IsParametrisation x y (extChartAt (𝓡 k) c).target
      (F ∘ (extChartAt (𝓡 k) c).symm) (fun s j => D _ (mfderiv (𝓡 k) (𝓡 k)
        (extChartAt (𝓡 k) c).symm s (EuclideanSpace.single j 1))) σ)
    (ho : ∀ p u σ, d.IsFrameSign x y (F p) (fun j => D p (u j)) σ →
      σ = Manifold.frameSign (oN.toFun p) (u ∘ Fin.cast finrank_euclideanSpace_fin))
    {α : (p : N) → TangentSpace (𝓡 k) p [⋀^Fin k]→L[ℝ] ℝ}
    (hα : Manifold.ContinuousInCharts (𝓡 k) α) (hc : IsCompact (closure {p | α p ≠ 0}))
    (hΩ : ∀ p u, α p u = Ω (F p) fun j => D p (u j)) :
    d.IsModuliIntegral x y Ω r ↔ r = Manifold.integral (𝓡 k) oN α := by
  suffices h : d.IsModuliIntegral x y Ω (Manifold.integral (𝓡 k) oN α) from
    ⟨fun h' => eq_of_isModuliIntegral (fun _ _ _ _ => rfl) h' h, fun h' => h' ▸ h⟩
  rcases isEmpty_or_nonempty N with hN | hN
  · refine (OrientationData.isModuliIntegral_iff_of_eq_empty ?_).2 ?_
    · rw [← hF.image_eq, univ_eq_empty_iff.2 hN, image_empty]
    · simp [Manifold.integral, finsum_of_isEmpty]
  obtain ⟨c, K, hK, hu⟩ := exists_pieces (k := k) (N := N)
  choose σ hσ using hD
  have h := finrank_euclideanSpace_fin (𝕜 := ℝ) (n := k)
  set b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin k)))) ℝ (EuclideanSpace ℝ (Fin k)) :=
    (EuclideanSpace.basisFun (Fin k) ℝ).toBasis.reindex (finCongr h.symm)
  have hb : b.addHaar = volume :=
    (Basis.addHaar_reindex _ _).trans (EuclideanSpace.basisFun (Fin k) ℝ).addHaar_eq_volume
  have hg (n : ℕ) (z) (hz : z ∈ K n) : MDifferentiableAt (𝓡 k) (𝓡 k)
      (extChartAt (𝓡 k) (c n)).symm z :=
    ((contMDiffOn_extChartAt_symm (n := ∞) (c n)).contMDiffAt
      ((isOpen_extChartAt_target (c n)).mem_nhds ((hK n).1 hz))).mdifferentiableAt (by simp)
  obtain ⟨h1, h2, h3⟩ := Manifold.integral_eq_tsum_of_pieces (𝓡 k) (fun n => (hK n).2) hg hu oN hα
    hc h.symm b
  rw [hb] at h1 h2 h3
  set v : ℕ → EuclideanSpace ℝ (Fin k) → Fin k → FramePairPath a.atlas := fun n s j =>
    D _ (mfderiv (𝓡 k) (𝓡 k) (extChartAt (𝓡 k) (c n)).symm s (EuclideanSpace.single j 1))
  have hf (n : ℕ) : EqOn (fun z => Manifold.frameSign (oN.toFun ((extChartAt (𝓡 k) (c n)).symm z))
      (fun i => mfderiv (𝓡 k) (𝓡 k) (extChartAt (𝓡 k) (c n)).symm z (b i)) •
        α ((extChartAt (𝓡 k) (c n)).symm z) fun i =>
          mfderiv (𝓡 k) (𝓡 k) (extChartAt (𝓡 k) (c n)).symm z (b (Fin.cast h.symm i)))
      (fun z => σ (c n) z * Ω (F ((extChartAt (𝓡 k) (c n)).symm z)) (v n z)) (K n) := by
    intro z hz
    have h4 := ho _ _ _ ((hσ (c n)).2.2.2 z ((hK n).1 hz)).2.1
    simp only [v, h4, ← hΩ]
    simp [b, Function.comp_def]
  refine ⟨fun n => (extChartAt (𝓡 k) (c n)).target, K, fun n => F ∘ (extChartAt (𝓡 k) (c n)).symm,
    v, fun n => σ (c n), fun n => ⟨hσ (c n), hK n⟩, fun B hB => ?_,
    fun n => (h1 n).congr_fun (hf n) (hK n).2, h2.congr fun n => ?_, h3.trans ?_⟩
  · obtain ⟨p, -, rfl⟩ := hF.surjOn hB
    exact (existsUnique_congr fun q => and_congr_right' (hF.injOn.eq_iff trivial trivial)).2 (hu p)
  · exact setIntegral_congr_fun (hK n).2 fun z hz => congrArg abs (hf n hz)
  · exact tsum_congr fun n => setIntegral_congr_fun (hK n).2 (hf n)

end FurtherProofs.InstantonKnot.Official
