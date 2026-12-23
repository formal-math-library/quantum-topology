/-
A compact part of an embedded piece is moved into a neighbourhood of a point.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.FurtherNotions.KirbySlide.MovedPiece

/-!
# Shrinking a part of a piece

A compact subset of a star-shaped part of an embedded piece is shrunk into any given neighbourhood
of the centre, by an isotopy of the manifold inside this part of the piece.

## Main results

* `FurtherNotions.KirbySlide.exists_isSupportedFamily_smul`: the isotopy in the vector space.
* `FurtherNotions.KirbySlide.IsPiece.exists_shrinking`: the isotopy of the manifold.
-/

open Set Function Filter Topology TopologicalSpace Skein FurtherNotions.KirbyIsotopy
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KirbySlide

open Manifold

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K O : Set F}

/-- A compact subset of a star-shaped open set is shrunk by a homothety near the centre, at the end
of a family of diffeomorphisms supported in the open set. -/
theorem exists_isSupportedFamily_smul (hK : IsCompact K) (hO : IsOpen O) (hs : StarConvex ℝ 0 O)
    (hKO : K ⊆ O) {V : Set F} (hV : V ∈ 𝓝 0) :
    ∃ η > (0 : ℝ), ∃ Θ, IsSupportedFamily O Θ ∧ ∀ y ∈ K, Θ 1 y = η • y ∧ η • y ∈ V := by
  obtain ⟨η, hη, hη1, hηV⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ y ∈ K, η • y ∈ V := by
    obtain ⟨δ, hδ, hδV⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨C, hC0, hC⟩ := hK.isBounded.exists_pos_norm_le
    have hm : 0 < δ / (2 * C) := by positivity
    refine ⟨min 1 (δ / (2 * C)), lt_min one_pos hm, min_le_left _ _, fun y hy => hδV ?_⟩
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (lt_min one_pos hm).le]
    calc min 1 (δ / (2 * C)) * ‖y‖ ≤ δ / (2 * C) * C :=
          mul_le_mul (min_le_right _ _) (hC y hy) (norm_nonneg y) hm.le
      _ = δ / 2 := by field_simp
      _ < δ := half_lt_self hδ
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, 0 < 1 - s * (1 - η) := fun s hs => by nlinarith [hs.1, hs.2]
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ1, -, hev⟩ := exists_supportedFamily_extending
    (f := fun s (x : F) => (1 - s * (1 - η)) • x) hK isOpen_univ (subset_univ _) (by fun_prop)
    (by simp) hO (V := ∅) isOpen_empty (by simp)
    (fun s hs x _ y _ e => smul_right_injective _ (hpos s hs).ne' e)
    (fun s hs x _ => by
      rw [show fderiv ℝ (fun x : F => (1 - s * (1 - η)) • x) x = _ from
        ((hasFDerivAt_id x).const_smul (1 - s * (1 - η))).fderiv]
      have hi : Injective ((1 - s * (1 - η)) • ContinuousLinearMap.id ℝ F) :=
        fun y z e => smul_right_injective _ (hpos s hs).ne' e
      exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩)
    fun s hs' y hy => Or.inl (hs.smul_mem (hKO hy) (hpos s hs').le
      (by nlinarith [mul_nonneg hs'.1 (sub_nonneg.2 hη1)]))
  refine ⟨η, hη, Θ, hΘ, fun y hy => ⟨?_, hηV y hy⟩⟩
  rw [hev.self_of_nhdsSet y hy, hτ1, one_mul, sub_sub_cancel]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {p : F → M} {V : Opens F} {C : FramedLink I M}

/-- **Shrinking a part of a piece.** -/
theorem IsPiece.exists_shrinking (h : IsPiece p V C)
    (hF : Module.finrank ℝ F = Module.finrank ℝ E) (hK : IsCompact K) (hO : IsOpen O)
    (hs : StarConvex ℝ 0 O) (hKO : K ⊆ O) (hOV : O ⊆ V) {U : Set F} (hU : U ∈ 𝓝 0) :
    ∃ η > (0 : ℝ), ∃ f, IsIsotopyEnd I (p '' O) f ∧ ∀ z ∈ K, f (p z) = p (η • z) ∧ η • z ∈ U := by
  obtain ⟨η, hη, Θ, hΘ, hΘU⟩ := exists_isSupportedFamily_smul hK hO hs hKO hU
  obtain ⟨f, hf, hfΘ⟩ := exists_isIsotopyEnd_of_isSupportedFamily hO
    (fun z hz => h.isLocalDiffeomorphAt hF (hOV hz)) (h.injOn.mono hOV) hΘ
  exact ⟨η, hη, f, hf, fun z hz => ⟨by rw [hfΘ z (hKO hz), (hΘU z hz).1], (hΘU z hz).2⟩⟩

end FurtherNotions.KirbySlide

end
