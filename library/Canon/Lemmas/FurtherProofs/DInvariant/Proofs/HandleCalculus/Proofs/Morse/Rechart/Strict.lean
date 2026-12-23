import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart

/-!
# Strict charts of pseudo-gradients

A field linear in a chart at a critical point of a function only needs to increase it weakly to
second order.  A chart is strict when the second derivative pairs every vector with its linear
field positively.  A small multiple of the normal forms of the linear charts of a pseudo-gradient
can be added to the function so that the field stays a pseudo-gradient and these charts become
strict, while an adapted pseudo-gradient stays one too.  So two such fields share a function for
which both are strict.

## Main definitions

* `HandleCalculus.Rechart.IsStrictChart g X p i e`: a linear chart of `X` which is strict for `g`.
-/

noncomputable section

open Set Filter Function Canon

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.HandleCalculus.Rechart

open _root_.HandleCalculus

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {f g : M → ℝ} {X Y : M → EuclideanSpace ℝ (Fin n)} {p : M} {i j : ℕ}
  {e e' : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}

omit [IsManifold (𝓡 n) ∞ M] in
/-- In a linear chart the field reads as the linear field. -/
theorem differential_eq_linField (h : IsLinearChart X p i e) {x : M} (hx : x ∈ e.source) :
    differential (𝓡 n) (𝓡 n) e x (X x) = linField i (e x) :=
  PiLp.ext fun l => by rw [h.differential_apply x hx l, linField_apply]

omit [IsManifold (𝓡 n) ∞ M] in
/-- The rate of a function along a field linear in a chart, read in the chart. -/
theorem differential_apply_eq_fderiv (h : IsLinearChart X p i e)
    (hg : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ g) {x : M} (hx : x ∈ e.source) :
    differential (𝓡 n) 𝓘(ℝ, ℝ) g x (X x) = fderiv ℝ (g ∘ e.symm) (e x) (linField i (e x)) := by
  rw [MorseDynamics.differential_apply_of_eq_comp h.mem_atlas hx (g := g ∘ e.symm)
    ((contDiffAt_comp_symm hg h.mem_atlas (e.map_source hx)).differentiableAt (by simp))
    (fun y hy => by simp [e.left_inv hy]), differential_eq_linField h hx]

/-- If near a critical point a function rises along the linear field at `c` times the squared
length at least, so does its second derivative. -/
theorem le_apply_linField {h : EuclideanSpace ℝ (Fin n) → ℝ} (hh : ContDiffAt ℝ 2 h 0)
    (h0 : fderiv ℝ h 0 = 0) {c : ℝ}
    (hev : ∀ᶠ y in 𝓝 0, c * ‖y‖ ^ 2 ≤ fderiv ℝ h y (linField i y))
    (v : EuclideanSpace ℝ (Fin n)) :
    c * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ h) 0 v (linField i v) := by
  have hd : HasDerivAt (fun r : ℝ => fderiv ℝ h (r • v) (linField i v))
      (fderiv ℝ (fderiv ℝ h) 0 v (linField i v)) 0 := by
    have := hasDerivAt_fderiv_apply_segment (h := h) (s := 0) (w := v) (v := linField i v)
      (by simpa using hh)
    simpa using this
  have hlim := (hasDerivAt_iff_tendsto_slope.1 hd).mono_left
    (nhdsWithin_mono (0 : ℝ) fun r (hr : r ∈ Ioi (0 : ℝ)) => ne_of_gt hr)
  have ht : Tendsto (fun r : ℝ => r • v) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.smul continuous_const).tendsto (0 : ℝ) (f := fun r : ℝ => r • v)
  refine ge_of_tendsto hlim ?_
  filter_upwards [nhdsWithin_le_nhds (ht.eventually hev), self_mem_nhdsWithin] with r hr
    (hr0 : 0 < r)
  rw [← linFieldCLM_apply, map_smul, map_smul, smul_eq_mul, linFieldCLM_apply, norm_smul,
    Real.norm_of_nonneg hr0.le] at hr
  rw [slope_def_field, zero_smul, h0, zero_apply, sub_zero, sub_zero,
    le_div_iff₀ hr0]
  nlinarith

end FurtherProofs.DInvariant.HandleCalculus.Rechart

end
