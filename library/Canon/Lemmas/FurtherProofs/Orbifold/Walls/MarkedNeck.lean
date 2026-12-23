/-
Marked necks of four-orbifolds as walls.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Marks
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedFibres
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Graph

/-!
# Marked necks

A piece of a cylinder in a four-orbifold where the fibres of the bundle are identified by a mark
becomes a wall if the metric, the connection and the fibres are changed near its middle.

## Main result

* `FurtherProofs.Orbifold.IsMark.exists_wall`.
-/

open scoped Manifold Quaternion
open Set

noncomputable section

namespace FurtherProofs.Orbifold

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [OrbifoldSpace (𝓘(ℝ, ℝ).prod (𝓡 3)) M] {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4}
  {F : QuaternionBundle T} {K : FloerSlice} {c : OpenPartialHomeomorph (ℝ × K.Space) M}
  {n : ℝ × K.Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **A marked neck becomes a wall** of a bundle which is changed only near it.  The function `f` is
the time on the neck. -/
theorem IsMark.exists_wall (h : IsMark F K c n) (hc : c.source = Ioo (-1) 1 ×ˢ univ) {f : M → ℝ}
    (hf : Continuous f) (hfc : ∀ p ∈ c.source, f (c p) = p.1) (hft : ∀ x, |f x| < 1 → x ∈ c.target)
    {r : ℝ} (hr : -4 < r) :
    ∃ (T₁ : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 3)) M 4) (F₁ : QuaternionBundle T₁)
      (V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (D : Set M) (hD : IsOpen D) (w : Wall F₁ K.datum r),
      T₁.IsPositive T (.refl M) ∧ (∀ x p q, V x (p * q) = V x p * V x q) ∧
        F.IsCovered F₁.toMetricBundle (.refl M) V ∧ (∀ x ∈ D, V x = .refl ℝ ℍ[ℝ]) ∧
        EqOnRegular (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun p => V (c p)) (fun p => (n p).symm)
          {p | |p.1| < 1 / 8} ∧ {x | 1 / 2 ≤ |f x|} ⊆ D ∧
        F.toMetricBundle.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) ∧
        (∀ x, w.place x = 16 * (r + 4) * f x) ∧ (∀ x ∈ w.core, |f x| < 1 / 2) ∧
        ∀ p, w.map p = c (1 / (16 * (r + 4)) * p.1, p.2) := by
  have hs : IsOpen {p : ℝ × K.Space | |p.1| < 1 / 2} :=
    isOpen_lt (continuous_abs.comp continuous_fst) continuous_const
  have hcs {p : ℝ × K.Space} (hp : |p.1| < 1) : p ∈ c.source := hc ▸ ⟨abs_lt.1 hp, mem_univ _⟩
  set j := c.restrOpen _ hs
  have hj {x : M} (hx : |f x| < 1 / 2) : x ∈ j.target := by
    have h1 := hft x (hx.trans (by norm_num))
    have h2 := hfc _ (c.map_target h1)
    rw [c.right_inv h1] at h2
    exact ⟨h1, show |(c.symm x).1| < 1 / 2 by rwa [← h2]⟩
  obtain ⟨T₁, F₁, V, s, hs', D, hD, hT, hVm, hV, hVD, hVn, hCs, hjD, hF, hFD⟩ :=
    QuaternionBundle.exists_isIdentification_restrOpen (j := j)
      (h.isPositive.restrOpen hs) h.map_mul (F := F) (F' := K.datum.bundle.cylinder)
      (fun x hx => by
        obtain ⟨e, W, he⟩ := h.isCovered x hx.1
        exact ⟨_, W, he.toIsLift.restrOpen hs hx.2, fun k l y hy => he.isCovered k l y hy.1,
          fun hy => he.apply_eq hy.1⟩)
      (isClosed_le hf.abs (continuous_const (y := 1 / 4))) fun x hx =>
        hj (lt_of_le_of_lt (show |f x| ≤ 1 / 4 from hx) (by norm_num))
  have hps {p : ℝ × K.Space} (hp : |p.1| ≤ 1 / 4) : p ∈ (j.restrOpen s hs').source := by
    have h1 := hcs (hp.trans_lt (by norm_num))
    have h2 : c p ∈ (j.restrOpen s hs').target := hCs (by
      show |f (c p)| ≤ 1 / 4
      rwa [hfc p h1])
    have h3 := (j.restrOpen s hs').map_target h2
    exact (congrArg (· ∈ (j.restrOpen s hs').source) (c.left_inv h1)).mp h3
  obtain ⟨w₀, hw₀, hw₀c, hw₀m⟩ := Orbifold.exists_wall hF (h := fun _ => 0) contMDiff_const hf
    (fun p hp => (hfc p hp.1.1).trans (sub_zero _).symm) (d := 1 / 8) (by norm_num)
    (fun p hp => hps (by linarith [sub_zero p.1 ▸ hp])) fun x hx => hCs (by
      show |f x| ≤ 1 / 4
      linarith)
  obtain ⟨w, hw, hw', hwm⟩ := w₀.exists_longer (by norm_num) hr
  refine ⟨T₁, F₁, V, D, hD, w, hT, hVm, hV, hVD,
    fun z hz hp => hVn z hz (hps (le_trans (le_of_lt hp) (by norm_num))).2,
    fun x hx => hjD fun h => ?_, hFD, fun x => ?_, fun x hx => ?_, fun p => ?_⟩
  · have h1 : |(c.symm x).1| < 1 / 2 := h.2
    rw [← hfc _ (c.map_target h.1), c.right_inv h.1] at h1
    exact h1.not_ge hx
  · rw [hw', hw₀]
    ring
  · have h1 : |f x| ≤ 3 / 2 * (1 / 8) := hw₀c (hw hx)
    linarith
  · rw [hwm, hw₀m, zero_add]
    have h1 : (1 / 8 - 4 + 4) / (2 * (r + 4)) = 1 / (16 * (r + 4)) := by
      field_simp
      norm_num
    rw [h1]
    rfl

end FurtherProofs.Orbifold
