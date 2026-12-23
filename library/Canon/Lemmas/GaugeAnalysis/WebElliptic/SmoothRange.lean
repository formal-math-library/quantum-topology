/-
The range of an elliptic operator among smooth sections.
-/
import Canon.Lemmas.Manifold.DifferentialOperator.AdjointSymbol
import Canon.Lemmas.Manifold.EllipticGlobal.ExtensionRange

/-!
# Smooth solutions of elliptic equations

On a closed manifold a smooth section lies in the image of an elliptic operator on smooth sections
as soon as it is orthogonal to the smooth kernel of the formal adjoint.

## Main results

* `GaugeAnalysis.exists_apply_eq_of_isAdapted`: in an adapted atlas.
* `GaugeAnalysis.exists_apply_eq_of_isEllipticOperator`: for an elliptic operator.
-/

open Bundle Filter Manifold EllipticPatch
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace GaugeAnalysis

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {𝕜 : Type*} [RCLike 𝕜]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedSpace 𝕜 F] [IsScalarTower ℝ 𝕜 F]
  [FiniteDimensional 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace 𝕜 (V x)] [∀ x, Module ℝ (V x)] [FiberBundle F V] [VectorBundle 𝕜 F V]
  [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F V]
  {F' : Type*} [NormedAddCommGroup F'] [NormedSpace ℝ F'] [NormedSpace 𝕜 F']
  [IsScalarTower ℝ 𝕜 F'] [FiniteDimensional 𝕜 F']
  {W : M → Type*} [TopologicalSpace (TotalSpace F' W)] [∀ x, NormedAddCommGroup (W x)]
  [∀ x, InnerProductSpace 𝕜 (W x)] [∀ x, Module ℝ (W x)] [FiberBundle F' W]
  [VectorBundle 𝕜 F' W] [VectorBundle ℝ F' W] [ContMDiffVectorBundle ∞ F' W (𝓡 n)]
  [IsSmoothHermitianBundle (𝓡 n) 𝕜 F' W]
  {D : contMDiffSections (𝓡 n) 𝕜 F V →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F' W}
  {D' : contMDiffSections (𝓡 n) 𝕜 F' W →ₗ[𝕜] contMDiffSections (𝓡 n) 𝕜 F V} {m : ℕ}

/-- In an atlas adapted to an operator and to its adjoint, a smooth section orthogonal to the
kernel of the adjoint is the image of a smooth section. -/
theorem exists_apply_eq_of_isAdapted {A : EllipticPatch.Atlas n M} (h : A.IsAdapted (m + 1) D)
    (h' : A.IsAdapted (m + 1) D') (hadj : IsFormalAdjoint g D D')
    (t : contMDiffSections (𝓡 n) 𝕜 F' W)
    (hperp : ∀ u ∈ LinearMap.ker D', sectionInner g u t = 0) : ∃ s, D s = t := by
  have hz : ∀ k : ℤ, A.size k (0 : contMDiffSections (𝓡 n) 𝕜 F' W) = 0 := fun k =>
    nonpos_iff_eq_zero.1 (by simpa using Atlas.size_sum_le h.fits' (∅ : Finset ℕ) k fun _ => 0)
  have hz' : ∀ k : ℤ, A.size k (0 : contMDiffSections (𝓡 n) 𝕜 F V) = 0 := fun k =>
    nonpos_iff_eq_zero.1 (by simpa using Atlas.size_sum_le h.fits (∅ : Finset ℕ) k fun _ => 0)
  have hc : ∀ k : ℤ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ N : ℕ, ∀ a ≥ N, ∀ b ≥ N, A.size k (t - t) ≤ ε :=
    fun k ε _ => ⟨0, fun a _ b _ => by simp [hz k]⟩
  obtain ⟨s, hs⟩ := h'.exists_image_seq hadj (gs := fun _ => t) (hc 0) fun u hu => by
    rw [hperp u hu]
    exact tendsto_const_nhds
  obtain ⟨s', hs', hsg'⟩ := h.exists_cauchy_preimage (g := fun _ => t) (hc 0) hs
  obtain ⟨s₀, hs₀⟩ := Atlas.exists_tendsto_size_zero h.fits (s := s') fun k => by
    obtain ⟨w, hw, hws⟩ := h.exists_seq_of_tendsto (Atlas.exists_size_le_sobNorm_coeffs g h.fits) k
      (fun ε hε => (hs' ε hε).imp fun N hN a ha b hb =>
        (Atlas.size_mono (Int.natCast_nonneg _) _).trans (hN a ha b hb))
      (g := fun _ => t) (hc k) hsg'
    exact ⟨w, fun ε hε => (hw ε hε).imp fun N hN a ha b hb =>
      (Atlas.size_mono (by push_cast; omega) _).trans (hN a ha b hb), hws⟩
  refine ⟨s₀, sub_eq_zero.1 (Atlas.eq_zero_of_size h.fits' (k := 0) ?_)⟩
  obtain ⟨C₀, hC₀, hD0⟩ := h.bounded (m + 1) D h.isDifferentialOperator 0
  simp only [zero_add, Nat.cast_zero] at hD0
  have hm : Tendsto (fun j => A.size ((m + 1 : ℕ) : ℤ) (s' j - s₀)) atTop (𝓝 0) :=
    Atlas.tendsto_size_zero_of_cauchy h.fits (Atlas.cauchy_sub h.fits hs' (t := fun _ => s₀)
      fun ε _ => ⟨0, fun a _ b _ => by simp [hz']⟩) hs₀
  refine tendsto_nhds_unique tendsto_const_nhds (tendsto_of_tendsto_of_tendsto_of_le_of_le
    tendsto_const_nhds (show Tendsto (fun j => C₀ * A.size ((m + 1 : ℕ) : ℤ) (s' j - s₀) +
      A.size 0 (D (s' j) - t)) atTop (𝓝 0) by
        simpa using (ENNReal.Tendsto.const_mul hm (Or.inr hC₀)).add hsg')
    (fun _ => bot_le) fun j => ?_)
  rw [Atlas.size_sub_comm h.fits' 0 (D s₀) t]
  refine (Atlas.size_sub_le h.fits' 0 t (D s₀) (D (s' j))).trans ?_
  rw [Atlas.size_sub_comm h.fits' 0 t (D (s' j)), Atlas.size_sub_comm h.fits' 0 (D s₀) (D (s' j)),
    add_comm, ← map_sub]
  exact add_le_add (hD0 _) le_rfl

/-- A smooth section orthogonal to the kernel of the adjoint of an elliptic operator is the image
of a smooth section. -/
theorem exists_apply_eq_of_isEllipticOperator (hm : 1 ≤ m) (hD : IsEllipticOperator m D)
    (hadj : IsFormalAdjoint g D D') (t : contMDiffSections (𝓡 n) 𝕜 F' W)
    (hperp : ∀ u ∈ LinearMap.ker D', sectionInner g u t = 0) : ∃ s, D s = t := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  have : ∀ x, FiniteDimensional 𝕜 (V x) := fun x =>
    ((trivializationAt F V x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F V x)).toLinearEquiv.symm.finiteDimensional
  have : ∀ x, FiniteDimensional 𝕜 (W x) := fun x =>
    ((trivializationAt F' W x).continuousLinearEquivAt 𝕜 x
      (mem_baseSet_trivializationAt F' W x)).toLinearEquiv.symm.finiteDimensional
  obtain ⟨A, hA, hA'⟩ := EllipticPatch.exists_atlas_isAdapted g hm hD (hadj.isEllipticOperator hD)
  exact exists_apply_eq_of_isAdapted hA hA' hadj t hperp

end GaugeAnalysis

end
