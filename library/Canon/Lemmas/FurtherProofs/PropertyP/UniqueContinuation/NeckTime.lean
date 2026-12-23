/-
The time of a neck of a framed manifold and the derivative along its gradient.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Garding

/-!
# The time of a neck

On a neck `(a, b) × N` of a framed manifold with a product metric the frame is invariant under
translations in the direction of time, but may be turned against the slices.  In terms of the time
`t` this says that its gradient `T = ∑ i, (e i t) • e i` has length one and commutes with the fields
of the frame.

## Main definitions

* `FurtherProofs.PropertyP.IsNeckTime he t N`: the function `t` is the time of a product on the
  open set `N`.
* `FurtherProofs.PropertyP.timeDeriv e t v`: the derivative of `v` along the gradient of `t`.

## Main results

* `FurtherProofs.PropertyP.IsNeckTime.timeDeriv_frameDeriv`: it commutes with the derivatives
  along the frame.
* `FurtherProofs.PropertyP.IsNeckTime.integral_timeDeriv`: it integrates to zero.
-/

open Set MeasureTheory Filter Topology Manifold
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The derivative along the gradient of `t`. -/
def timeDeriv (e : ι → (x : M) → TangentSpace I x) (t : M → ℝ) (v : M → V) (x : M) : V :=
  ∑ i, frameDeriv e i t x • frameDeriv e i v x

variable [IsManifold I ∞ M]

/-- On the open set `N` the function `t` is the time of a product with a translation invariant
frame: its gradient has length one and commutes with the fields of the frame. -/
structure IsNeckTime (he : IsLocalFrameOn I E ∞ e univ) (t : M → ℝ) (N : Set M) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ) ∞ t
  isOpen : IsOpen N
  sum_sq (x : M) : x ∈ N → ∑ i, frameDeriv e i t x ^ 2 = 1
  frameDeriv_frameDeriv (x : M) (i k : ι) : x ∈ N →
    frameDeriv e i (frameDeriv e k t) x = ∑ j, frameDeriv e j t x * structureFunction he j i k x

variable {he : IsLocalFrameOn I E ∞ e univ} {t : M → ℝ} {N : Set M}

omit [Fintype ι] in
/-- The structure functions change sign when the first two indices are exchanged. -/
private theorem structureFunction_swap (he : IsLocalFrameOn I E ∞ e univ) (i j k : ι) (x : M) :
    structureFunction he i j k x = -structureFunction he j i k x := by
  unfold structureFunction
  rw [VectorField.mlieBracket_swap_apply, map_neg]

/-- The derivative of the time along its gradient. -/
theorem IsNeckTime.timeDeriv_self (h : IsNeckTime he t N) {x : M} (hx : x ∈ N) :
    timeDeriv e t t x = 1 := by
  rw [← h.sum_sq x hx]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, sq]

/-- The components of the gradient are invariant under translation. -/
theorem IsNeckTime.timeDeriv_frameDeriv_self (h : IsNeckTime he t N) {x : M} (hx : x ∈ N) (k : ι) :
    timeDeriv e t (frameDeriv e k t) x = 0 := by
  have h1 : timeDeriv e t (frameDeriv e k t) x =
      ∑ i, ∑ j, frameDeriv e i t x * (frameDeriv e j t x * structureFunction he j i k x) :=
    Finset.sum_congr rfl fun i _ => by
      rw [h.frameDeriv_frameDeriv x i k hx, smul_eq_mul, Finset.mul_sum]
  have h2 : timeDeriv e t (frameDeriv e k t) x = -timeDeriv e t (frameDeriv e k t) x := by
    conv_lhs => rw [h1, Finset.sum_comm]
    rw [h1, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [structureFunction_swap he i j k x]
    ring
  linarith

/-- The gradient has no divergence. -/
theorem IsNeckTime.sum_frameDeriv_add (h : IsNeckTime he t N) {x : M} (hx : x ∈ N) :
    ∑ i, (frameDeriv e i (frameDeriv e i t) x + frameDivergence he i x * frameDeriv e i t x) =
      0 := by
  have h1 : ∑ i, frameDivergence he i x * frameDeriv e i t x =
      -∑ i, frameDeriv e i (frameDeriv e i t) x := by
    simp only [h.frameDeriv_frameDeriv x _ _ hx, frameDivergence, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [structureFunction_swap he i j i x]
    ring
  rw [Finset.sum_add_distrib, h1, add_neg_cancel]

/-- The derivative along the gradient of a smooth function is smooth. -/
theorem contMDiff_timeDeriv (he : IsLocalFrameOn I E ∞ e univ) (ht : ContMDiff I 𝓘(ℝ) ∞ t)
    {v : M → V} (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) : ContMDiff I 𝓘(ℝ, V) ∞ (timeDeriv e t v) :=
  ContMDiff.sum fun i _ =>
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) ht).smul
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hv)

omit [IsManifold I ∞ M] in
/-- The derivative along the gradient is supported where the function is. -/
theorem timeDeriv_eq_zero {v : M → V} {x : M} (hx : x ∉ tsupport v) : timeDeriv e t v x = 0 :=
  Finset.sum_eq_zero fun i _ => by
    rw [frameDeriv_eq_zero_of_notMem_tsupport e i hx, smul_zero]

omit [IsManifold I ∞ M] in
/-- The Leibniz rule for a bilinear map. -/
theorem timeDeriv_bilin {V₁ V₂ : Type*} [NormedAddCommGroup V₁] [NormedSpace ℝ V₁]
    [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (B : V₁ →L[ℝ] V₂ →L[ℝ] V) {f : M → V₁} {g : M → V₂}
    {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V₁) f x) (hg : MDifferentiableAt I 𝓘(ℝ, V₂) g x) :
    timeDeriv e t (fun y => B (f y) (g y)) x =
      B (timeDeriv e t f x) (g x) + B (f x) (timeDeriv e t g x) := by
  simp only [timeDeriv, frameDeriv_fun_bilin e _ B hf hg, map_sum, map_smul, _root_.sum_apply,
    _root_.smul_apply, smul_add, Finset.sum_add_distrib]

omit [IsManifold I ∞ M] in
/-- The derivative along the gradient of a finite sum. -/
theorem timeDeriv_finsetSum {κ : Type*} (s : Finset κ) {f : κ → M → V} {x : M}
    (hf : ∀ k ∈ s, MDifferentiableAt I 𝓘(ℝ, V) (f k) x) :
    timeDeriv e t (fun y => ∑ k ∈ s, f k y) x = ∑ k ∈ s, timeDeriv e t (f k) x := by
  simp only [timeDeriv, frameDeriv_finsetSum e _ s hf, Finset.smul_sum]
  exact Finset.sum_comm

omit [IsManifold I ∞ M] in
/-- The derivative along the gradient commutes with continuous linear maps. -/
theorem timeDeriv_clm_apply {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℝ V']
    (L : V →L[ℝ] V') {f : M → V} {x : M} (hf : MDifferentiableAt I 𝓘(ℝ, V) f x) :
    timeDeriv e t (fun y => L (f y)) x = L (timeDeriv e t f x) := by
  simp only [timeDeriv, frameDeriv_clm_apply e _ L hf, map_sum, map_smul]

omit [Fintype ι] [IsManifold I ∞ M] in
/-- The derivative along a field of a function of a real function. -/
theorem frameDeriv_comp_real {p : ℝ → ℝ} {x : M} (hp : DifferentiableAt ℝ p (t x))
    (ht : MDifferentiableAt I 𝓘(ℝ) t x) (i : ι) :
    frameDeriv e i (fun y => p (t y)) x = deriv p (t x) * frameDeriv e i t x := by
  have h1 := ((hasMFDerivAt_iff_hasFDerivAt.mpr hp.hasFDerivAt).comp x ht.hasMFDerivAt).mfderiv
  refine (congrArg (fun L : TangentSpace I x →L[ℝ] ℝ => L (e i x)) h1).trans ?_
  change fderiv ℝ p (t x) (frameDeriv e i t x) = _
  rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]

/-- The derivative along the gradient of a function of the time. -/
theorem IsNeckTime.timeDeriv_comp (h : IsNeckTime he t N) {p : ℝ → ℝ} (hp : Differentiable ℝ p)
    {x : M} (hx : x ∈ N) : timeDeriv e t (fun y => p (t y)) x = deriv p (t x) := by
  have h1 : timeDeriv e t (fun y => p (t y)) x =
      deriv p (t x) * ∑ i, frameDeriv e i t x ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [frameDeriv_comp_real (hp (t x)) (h.contMDiff.mdifferentiableAt (by simp)), smul_eq_mul]
    ring
  rw [h1, h.sum_sq x hx, mul_one]

variable [FiniteDimensional ℝ E] [BoundarylessManifold I M]

/-- **The gradient commutes with the fields of the frame.** -/
theorem IsNeckTime.timeDeriv_frameDeriv (h : IsNeckTime he t N) {v : M → V}
    (hv : ContMDiff I 𝓘(ℝ, V) ∞ v) {x : M} (hx : x ∈ N) (i : ι) :
    timeDeriv e t (frameDeriv e i v) x = frameDeriv e i (timeDeriv e t v) x := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hn := fun j => (contMDiff_frameDeriv (hei j) h.contMDiff).mdifferentiableAt (x := x)
    (by simp)
  have hd := fun j => (contMDiff_frameDeriv (hei j) hv).mdifferentiableAt (x := x) (by simp)
  have h1 : frameDeriv e i (timeDeriv e t v) x =
      ∑ j, (frameDeriv e j t x • frameDeriv e i (frameDeriv e j v) x +
        frameDeriv e i (frameDeriv e j t) x • frameDeriv e j v x) := by
    refine (frameDeriv_finsetSum e i Finset.univ fun j _ => (hn j).smul (hd j)).trans ?_
    exact Finset.sum_congr rfl fun j _ => frameDeriv_fun_smul e i (hn j) (hd j)
  have h2 : ∑ j, frameDeriv e i (frameDeriv e j t) x • frameDeriv e j v x =
      ∑ j, frameDeriv e j t x •
        (frameDeriv e j (frameDeriv e i v) x - frameDeriv e i (frameDeriv e j v) x) := by
    simp only [h.frameDeriv_frameDeriv x _ _ hx, frameDeriv_frameDeriv_sub he _ i hv x,
      Finset.sum_smul, Finset.smul_sum, smul_smul]
    exact Finset.sum_comm
  rw [h1, Finset.sum_add_distrib, h2, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by rw [smul_sub]; abel

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [T2Space M]
  [SigmaCompactSpace M]

/-- **The derivative along the gradient integrates to zero** for functions with compact support in
the neck. -/
theorem IsNeckTime.integral_timeDeriv (h : IsNeckTime he t N) {g : M → ℝ}
    (hg : ContMDiff I 𝓘(ℝ) ∞ g) (hgc : HasCompactSupport g) (hgN : tsupport g ⊆ N) :
    ∫ x, timeDeriv e t g x ∂frameVolume e = 0 := by
  have hei := contMDiff_totalSpace_of_isLocalFrameOn he
  have hn := fun i => contMDiff_frameDeriv (hei i) h.contMDiff
  have h1 : ∀ i, Integrable (fun x => frameDeriv e i (fun y => frameDeriv e i t y * g y) x +
      frameDivergence he i x • (frameDeriv e i t x * g x)) (frameVolume e) := fun i =>
    integrable_frameDeriv_add_frameDivergence_smul he i (((hn i).mul hg).of_le (by simp))
      hgc.mul_left
  have h2 : ∀ x, timeDeriv e t g x = ∑ i, (frameDeriv e i (fun y => frameDeriv e i t y * g y) x +
      frameDivergence he i x • (frameDeriv e i t x * g x)) := fun x => by
    by_cases hx : x ∈ N
    · have h3 := congrArg (fun r => r * g x) (h.sum_frameDeriv_add hx)
      simp only [Finset.sum_mul, zero_mul] at h3
      rw [← add_zero (timeDeriv e t g x), ← h3, timeDeriv, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h4 := frameDeriv_fun_smul e i ((hn i).mdifferentiableAt (x := x) (by simp))
        (hg.mdifferentiableAt (x := x) (by simp))
      simp only [smul_eq_mul] at h4 ⊢
      rw [h4]
      ring
    · have hx' : x ∉ tsupport g := fun h' => hx (hgN h')
      rw [timeDeriv_eq_zero hx', Finset.sum_eq_zero fun i _ => ?_]
      rw [image_eq_zero_of_notMem_tsupport hx', mul_zero, smul_zero, add_zero]
      exact frameDeriv_eq_zero_of_notMem_tsupport e i
        fun h' => hx' (tsupport_mul_subset_right h')
  simp only [h2]
  rw [integral_finsetSum _ fun i _ => h1 i]
  exact Finset.sum_eq_zero fun i _ => integral_frameDeriv_add_frameDivergence_smul he i
    (((hn i).mul hg).of_le (by simp)) hgc.mul_left

end FurtherProofs.PropertyP
