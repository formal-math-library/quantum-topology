/-
Derivatives of sections over a cylinder in a gauge and along a map to the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.GaugeBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.ChartFrame

/-!
# Derivatives of sections over a cylinder

A section of a metric bundle over a cylinder, read in a gauge and along a map from a vector space to
the slice, is a function of the time and of a point of this space.  Over compact sets its
derivatives are comparable to the covariant derivatives of the section, with constants which do not
depend on the time.

## Main results

* `FurtherProofs.InstantonKnot.exists_enorm_iteratedFDeriv_snd_le`: images under fields of linear
  maps.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_enorm_iteratedFDeriv_cylinder_le`,
  `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_cylinder_le`: the two estimates.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **Derivatives of images** under a smooth field of linear maps which does not depend on the
time. -/
theorem exists_enorm_iteratedFDeriv_snd_le {E V W : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {U : Set E} (hU : IsOpen U) {Φ : E → V →L[ℝ] W} (hΦ : ContDiffOn ℝ ∞ Φ U)
    {K : Set E} (hKU : K ⊆ U) (hK : IsCompact K) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u : ℝ × E → V, ContDiffOn ℝ ∞ u (univ ×ˢ U) → ∀ t, ∀ x ∈ K, ∀ B : ℝ≥0∞,
      (∀ i ≤ m, ‖iteratedFDeriv ℝ i u (t, x)‖ₑ ≤ B) → ∀ i ≤ m,
        ‖iteratedFDeriv ℝ i (fun q : ℝ × E => Φ q.2 (u q)) (t, x)‖ₑ ≤ C * B := by
  obtain ⟨C, hC⟩ := exists_enorm_iteratedFDeriv_field_le (isOpen_univ.prod hU)
    (Φ := fun q : ℝ × E => Φ q.2) (hΦ.comp contDiffOn_snd fun q hq => hq.2)
    (prod_mono (subset_univ {0}) hKU) (isCompact_singleton.prod hK) m
  refine ⟨C, fun u hu t x hx B hB i hi => ?_⟩
  set v := fun q : ℝ × E => Φ q.2 (u q)
  have h := hC (fun q => u (q + (t, 0))) (hu.comp (by fun_prop) fun q hq =>
    ⟨mem_univ _, by simpa using hq.2⟩) (0, x) ⟨rfl, hx⟩ B (fun j hj => by
      rw [iteratedFDeriv_comp_add_right]
      simpa using hB j hj) i hi
  have e : (fun q : ℝ × E => Φ q.2 (u (q + (t, 0)))) = fun q => v (q + (t, 0)) :=
    funext fun q => by simp [v]
  rw [e, iteratedFDeriv_comp_add_right] at h
  simpa using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M] {n : ℕ} {T : MetricFrame I M n}
  {k : T.Index} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z] {θ : Z → M}

namespace MetricBundle

/-- **Derivatives along a map** are bounded by covariant derivatives, uniformly in the time. -/
theorem exists_enorm_iteratedFDeriv_cylinder_le (F : MetricBundle T V)
    (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ) {C : Set Z} (hC : IsCompact C) (hCk : C ⊆ θ ⁻¹' T.source k)
    (m : ℕ) : ∃ K : ℝ≥0, ∀ f, F.cylinder.IsSmooth f → ∀ t, ∀ y ∈ C, ∀ l ≤ m,
      ‖iteratedFDeriv ℝ l (fun q : ℝ × Z => F.cylinder.read k f (q.1, θ q.2)) (t, y)‖ₑ ≤
        K * F.cylinder.orderSize m f (t, θ y) := by
  obtain ⟨B, -, hB⟩ := F.exists_isGaugeBound hθ hC hCk m
  obtain ⟨K, N, hK⟩ := F.cylinder.exists_enorm_iteratedFDeriv_read_le_of_isGaugeBound (Z := ℝ × Z) m
  exact ⟨K * (B + 1) ^ N, fun f hf t y hy => hK k _ (B + 1) (t, y)
    (contDiff_fst.contMDiff.prodMk (hθ.comp contDiff_snd.contMDiff)) le_add_self
      ((hB y hy).cylinder hθ t) f hf⟩

/-- **Covariant derivatives** are bounded by derivatives along a local diffeomorphism, uniformly in
the time. -/
theorem exists_orderSize_cylinder_le (F : MetricBundle T V) (hθ : ContMDiff 𝓘(ℝ, Z) I ∞ θ)
    {C : Set Z} (hC : IsCompact C) (hCk : C ⊆ θ ⁻¹' T.source k) {w : Fin n → Z → Z}
    (hw : ∀ y ∈ C, ∀ i, ContDiffAt ℝ ∞ (w i) y)
    (hwθ : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, ∀ i, mfderiv 𝓘(ℝ, Z) I θ z (w i z) = T.gauge k i (θ z)) (m : ℕ) :
    ∃ K : ℝ≥0, ∀ f, F.cylinder.IsSmooth f → ∀ t, ∀ y ∈ C,
      F.cylinder.orderSize m f (t, θ y) ≤ K * ∑ l ∈ Finset.range (m + 1),
        ‖iteratedFDeriv ℝ l (fun q : ℝ × Z => F.cylinder.read k f (q.1, θ q.2)) (t, y)‖ₑ := by
  obtain ⟨B, -, hB⟩ := F.exists_isGaugeBound hθ hC hCk m
  obtain ⟨K, N, hK⟩ := F.cylinder.exists_orderSize_le (Z := ℝ × Z) m
  choose b hb using fun (i : Fin n) (l : ℕ) => hC.exists_bound_of_continuousOn fun y hy =>
    ((hw y hy i).iteratedFDeriv_right (m := 0) (i := l)
      (by rw [zero_add]; exact_mod_cast le_top)).continuousAt.continuousWithinAt
  set B' : ℝ≥0 := B + ∑ i, ∑ l ∈ Finset.range (m + 1), (b i l).toNNReal
  refine ⟨K * (B' + 1) ^ N, fun f hf t y hy => hK k _ _ (B' + 1) (t, y)
    (contDiff_fst.contMDiff.prodMk (hθ.comp contDiff_snd.contMDiff)) le_add_self
      (((hB y hy).mono le_rfl le_self_add).cylinder hθ t)
        (MetricFrame.IsFieldBound.cylinder ⟨hw y hy, hwθ y hy, fun i l hl => ?_⟩ hθ t) f hf⟩
  refine (NNReal.le_toNNReal_of_coe_le (hb i l y hy)).trans (le_trans ?_ le_add_self)
  exact (Finset.single_le_sum (f := fun l => (b i l).toNNReal) (fun _ _ => zero_le)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hl))).trans
      (Finset.single_le_sum (f := fun i => ∑ l ∈ Finset.range (m + 1), (b i l).toNNReal)
        (fun _ _ => zero_le) (Finset.mem_univ i))

end MetricBundle

end FurtherProofs.InstantonKnot
