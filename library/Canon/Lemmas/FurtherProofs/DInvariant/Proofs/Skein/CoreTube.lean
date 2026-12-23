import Canon.Lemmas.Manifold3.FlatCrossing
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.BallExistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.ChartInverse
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.CoverBand
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.CoverFrame
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Skein.TripleProduct
import Canon.Lemmas.Skein.Embedding
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# A tube along the core of a band

Let `b : ℝ × ℝ → M` be a band in an oriented three-manifold `M`: a smooth map of period `1` in the
first variable whose differential is injective along its core `s ↦ b (s, 0)`, an embedded closed
curve in the interior of `M`. This file constructs a *tube* along the core inside any given open set
`V` containing it: a smooth orientation-preserving map `π : ℝ³ → M` with values in `V` whose fibres
are the cosets of the integer multiples of the first basis vector, with `π (s, 0, 0) = b (s, 0)`.
Such a map is a `FurtherProofs.DInvariant.Skein.IsLatticeCover`, so the explicit constructions of
bands and isotopies modulo a lattice apply to the framed links of `M` which run along the core. No
boundary or compactness condition is put on `M`.

The construction first extends the band to a smooth map `Ψ` of `ℝ³` of period the first basis
vector which preserves orientation at the points of the first axis.  It starts from
`(x, y, z) ↦ b (x, y)` and adds the third direction over finitely many periodic windows, one
at a time: in an orientation-preserving chart `ι` containing the core over the window, a
multiple of `z` times a fixed vector `m₀` completing the two tangent directions of the band to
a positive frame is added, cut off by a window function of `x` and by cutoffs of `y` and `z`.
The Jacobian determinant at a point of the axis changes by a nonnegative amount, positive over
the interior of the window.  Near the axis `Ψ` then preserves orientation and is injective
modulo the period, and precomposing with a squeeze of `ℝ³` onto a thin tube gives `π`.

## Main definitions and results

* `FurtherProofs.DInvariant.Skein.CoreTube.windowBump`: the periodic window function.
* `FurtherProofs.DInvariant.Skein.CoreTube.preservesAt_iff_det_pos`: orientation read in a chart.
* `FurtherProofs.DInvariant.Skein.CoreTube.stepMap`,
  `FurtherProofs.DInvariant.Skein.CoreTube.stepMap_spec`,
  `FurtherProofs.DInvariant.Skein.CoreTube.exists_step`: one step of the construction.
* `FurtherProofs.DInvariant.Skein.CoreTube.exists_window`: windows exist around every parameter of
  the core.
* `FurtherProofs.DInvariant.Skein.CoreTube.exists_preservesAt_axis`: the extension `Ψ` of the
  band.
* `FurtherProofs.DInvariant.Skein.CoreTube.exists_pos_forall_preservesAt_box`: a box about the
  axis on which `Ψ` preserves orientation and is injective modulo the period.
* `FurtherProofs.DInvariant.Skein.CoreTube.squeeze`: the squeeze of `ℝ³` onto a tube about the
  first axis.
* `FurtherProofs.DInvariant.Skein.CoreTube.exists_isLatticeCover_tube`: the tube along the core.
  -/

open Set Filter Topology

open scoped Manifold ContDiff InnerProductSpace

noncomputable section

namespace FurtherProofs.DInvariant.Skein.CoreTube

open _root_.Skein

/-! ### Periodic windows -/

/-- The periodic window function about `s₀` of half-width `δ`: a smooth function of period `1`
which is positive exactly at the points `s` with `cos (2π δ) < cos (2π (s - s₀))`, that is, for
`0 < δ ≤ 1/2`, at the points within `δ` of `s₀` modulo the integers. -/
def windowBump (s₀ δ s : ℝ) : ℝ :=
  Real.smoothTransition (Real.cos (2 * Real.pi * (s - s₀)) - Real.cos (2 * Real.pi * δ))

/-- The window function is smooth. -/
theorem contDiff_windowBump (s₀ δ : ℝ) : ContDiff ℝ ∞ (windowBump s₀ δ) := by
  unfold windowBump
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The window function has period `1`. -/
theorem windowBump_add_one (s₀ δ s : ℝ) : windowBump s₀ δ (s + 1) = windowBump s₀ δ s := by
  unfold windowBump
  rw [show 2 * Real.pi * (s + 1 - s₀) = 2 * Real.pi * (s - s₀) + 2 * Real.pi by ring,
    Real.cos_add_two_pi]

/-- The window function is nonnegative. -/
theorem windowBump_nonneg (s₀ δ s : ℝ) : 0 ≤ windowBump s₀ δ s :=
  Real.smoothTransition.nonneg _

/-- The window function is positive where the cosine exceeds its threshold. -/
theorem windowBump_pos {s₀ δ s : ℝ}
    (h : Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀))) :
    0 < windowBump s₀ δ s :=
  Real.smoothTransition.pos_of_pos (sub_pos.2 h)

/-- The window function vanishes where the cosine is below its threshold. -/
theorem windowBump_eq_zero {s₀ δ s : ℝ}
    (h : Real.cos (2 * Real.pi * (s - s₀)) ≤ Real.cos (2 * Real.pi * δ)) :
    windowBump s₀ δ s = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.2 h)

/-- A point where the cosine is above the threshold of a window of half-width `δ ≤ 1/2` lies
within `δ` of an integer. -/
theorem exists_int_abs_sub_le_of_cos_le {δ x : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2)
    (h : Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * x)) : ∃ k : ℤ, |x - k| ≤ δ := by
  refine ⟨round x, ?_⟩
  by_contra hcon
  have hlt : δ < |x - round x| := not_le.1 hcon
  have hle : |x - round x| ≤ 1 / 2 := abs_sub_round x
  have hpi := Real.pi_pos
  have hcos : Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * |x - round x|) := by
    have h1 : Real.cos (2 * Real.pi * |x - round x|) = Real.cos (2 * Real.pi * (x - round x)) := by
      rw [← Real.cos_abs (2 * Real.pi * (x - round x)), abs_mul,
        abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    rw [h1, show 2 * Real.pi * (x - round x) = 2 * Real.pi * x - round x * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
  rw [hcos] at h
  have h2 : Real.cos (2 * Real.pi * |x - round x|) < Real.cos (2 * Real.pi * δ) :=
    Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith) (by nlinarith)
  exact absurd h (not_le.2 h2)

/-- The centre of a window of half-width `0 < δ ≤ 1/2` is above the threshold. -/
theorem cos_lt_cos_self {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 2) (s₀ : ℝ) :
    Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s₀ - s₀)) := by
  rw [sub_self, mul_zero, Real.cos_zero]
  have hpi := Real.pi_pos
  have h := Real.cos_lt_cos_of_nonneg_of_le_pi (x := 0) (y := 2 * Real.pi * δ) le_rfl
    (by nlinarith) (by positivity)
  rwa [Real.cos_zero] at h

/-! ### Reading a map in an orientation-preserving chart -/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

section Chart

variable {o : Manifold.Orientation I M} {ι : EuclideanSpace ℝ (Fin 3) → M}

/-- **Orientation in a chart.**  Let `ι` be a smooth injective orientation-preserving map of
`ℝ³` into `M`, and `f` a map of `ℝ³` into `M`, smooth at `p`, with `f p` in the range of `ι`.
Then `f` preserves orientation at `p` exactly when the map `ι⁻¹ ∘ f` of `ℝ³` has positive
Jacobian determinant at `p`. -/
theorem preservesAt_iff_det_pos (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Function.Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) {f : EuclideanSpace ℝ (Fin 3) → M}
    {p : EuclideanSpace ℝ (Fin 3)}
    (hf : ContMDiffAt (𝓡 3) I ∞ f p) (hp : f p ∈ range ι) :
    (Manifold.Orientation.euclidean 3).PreservesAt o f p ↔
      0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det fun j =>
        fderiv ℝ (Function.invFunOn ι univ ∘ f) p (EuclideanSpace.single j (1 : ℝ)) := by
  set κ : M → EuclideanSpace ℝ (Fin 3) := Function.invFunOn ι univ with hκ
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hκsm : ContMDiffAt I (𝓡 3) ∞ κ (f p) :=
    (contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hp)
  have hg : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (κ ∘ f) p := hκsm.comp p hf
  have hgd : MDifferentiableAt (𝓡 3) (𝓡 3) (κ ∘ f) p := hg.mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt (𝓡 3) I ι ((κ ∘ f) p) := hι.mdifferentiableAt (by simp)
  have heq : f =ᶠ[𝓝 p] ι ∘ (κ ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds hp)] with q hq
    obtain ⟨x, hx⟩ := hq
    simp only [Function.comp_apply, hκ, ← hx]
    rw [hinj.injOn.leftInvOn_invFunOn (mem_univ x)]
  rw [← Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  constructor
  · intro h
    exact Manifold.Orientation.PreservesAt.of_comp_left (ho _) (h.congr_of_eventuallyEq heq)
      hιd hgd
  · intro h
    exact (Manifold.Orientation.PreservesAt.comp (ho _) h hιd hgd).congr_of_eventuallyEq heq.symm

/-- The differential of `ι⁻¹ ∘ f`, for a smooth injective orientation-preserving map `ι` of
`ℝ³` and a map `f` of a normed space smooth at `p` with `f p` in the range of `ι`, vanishes on
the vectors on which the differential of `f` vanishes. -/
theorem fderiv_invFunOn_comp_eq_zero (hι : ContMDiff (𝓡 3) I ∞ ι)
    (hinj : Function.Injective ι) (ho : (Manifold.Orientation.euclidean 3).Preserves o ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M} {p : F}
    (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p) (hp : f p ∈ range ι) {v : F}
    (hv : mfderiv 𝓘(ℝ, F) I f p v = 0) :
    fderiv ℝ (Function.invFunOn ι univ ∘ f) p v = 0 := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hκd : MDifferentiableAt I (𝓡 3) (Function.invFunOn ι univ) (f p) :=
    ((contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt
      (hopen.mem_nhds hp)).mdifferentiableAt (by simp)
  have hfd : MDifferentiableAt 𝓘(ℝ, F) I f p := hf.mdifferentiableAt (by simp)
  have h := mfderiv_comp p hκd hfd
  rw [mfderiv_eq_fderiv] at h
  refine (DFunLike.congr_fun h v).trans ?_
  exact (congrArg (mfderiv I (𝓡 3) (Function.invFunOn ι univ) (f p)) hv).trans (map_zero _)

/-- The differential of `f`, for a map `f` smooth at `p` with `f p` in the range of a smooth
injective orientation-preserving map `ι` of `ℝ³`, vanishes on the vectors on which the
differential of `ι⁻¹ ∘ f` vanishes. -/
theorem mfderiv_eq_zero_of_fderiv_invFunOn_comp (hι : ContMDiff (𝓡 3) I ∞ ι)
    (hinj : Function.Injective ι) (ho : (Manifold.Orientation.euclidean 3).Preserves o ι)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M} {p : F}
    (hf : ContMDiffAt 𝓘(ℝ, F) I ∞ f p) (hp : f p ∈ range ι) {v : F}
    (hv : fderiv ℝ (Function.invFunOn ι univ ∘ f) p v = 0) :
    mfderiv 𝓘(ℝ, F) I f p v = 0 := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hκsm : ContMDiffAt I (𝓡 3) ∞ (Function.invFunOn ι univ) (f p) :=
    (contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hp)
  have hgd : MDifferentiableAt 𝓘(ℝ, F) (𝓡 3) (Function.invFunOn ι univ ∘ f) p :=
    (hκsm.comp p hf).mdifferentiableAt (by simp)
  have hιd : MDifferentiableAt (𝓡 3) I ι ((Function.invFunOn ι univ ∘ f) p) :=
    hι.mdifferentiableAt (by simp)
  have heq : f =ᶠ[𝓝 p] ι ∘ (Function.invFunOn ι univ ∘ f) := by
    filter_upwards [hf.continuousAt.preimage_mem_nhds (hopen.mem_nhds hp)] with q hq
    obtain ⟨x, hx⟩ := hq
    simp only [Function.comp_apply, ← hx]
    rw [hinj.injOn.leftInvOn_invFunOn (mem_univ x)]
  have h := mfderiv_comp p hιd hgd
  rw [mfderiv_eq_fderiv] at h
  have h2 : mfderiv 𝓘(ℝ, F) I f p = mfderiv 𝓘(ℝ, F) I (ι ∘ (Function.invFunOn ι univ ∘ f)) p :=
    heq.mfderiv_eq
  refine (DFunLike.congr_fun (h2.trans h) v).trans ?_
  exact (congrArg (mfderiv (𝓡 3) I ι ((Function.invFunOn ι univ ∘ f) p)) hv).trans
    (map_zero _)

end Chart

/-! ### Cutoffs and periodic maps of `ℝ³` -/

/-- A smooth cutoff of the line: equal to `1` at the origin and to `0` outside `(-ρ, ρ)`. -/
def cutoff (ρ t : ℝ) : ℝ :=
  Real.smoothTransition (2 - 4 * (t / ρ) ^ 2)

/-- The cutoff is smooth. -/
theorem contDiff_cutoff (ρ : ℝ) : ContDiff ℝ ∞ (cutoff ρ) := by
  unfold cutoff
  exact Real.smoothTransition.contDiff.comp (by fun_prop)

/-- The cutoff is `1` at the origin. -/
theorem cutoff_zero (ρ : ℝ) : cutoff ρ 0 = 1 := by
  unfold cutoff
  exact Real.smoothTransition.one_of_one_le (by norm_num)

/-- The cutoff vanishes outside `(-ρ, ρ)`. -/
theorem cutoff_eq_zero {ρ t : ℝ} (hρ : 0 < ρ) (ht : ρ ≤ |t|) : cutoff ρ t = 0 := by
  unfold cutoff
  refine Real.smoothTransition.zero_of_nonpos ?_
  have h1 : 1 ≤ (t / ρ) ^ 2 := by
    rw [div_pow, le_div_iff₀ (by positivity), one_mul, ← sq_abs t]
    exact pow_le_pow_left₀ hρ.le ht 2
  linarith

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A map of `ℝ³` with period the first basis vector is invariant under its integer
multiples. -/
theorem apply_add_int_smul {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) (k : ℤ) (q : EuclideanSpace ℝ (Fin 3)) :
    Ψ (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) = Ψ q := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [show q + ((n : ℤ) + 1) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
      (q + (n : ℤ) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) +
        EuclideanSpace.single 0 1 by
        rw [add_smul, one_smul, add_assoc], hper, ih]
  | pred n ih =>
    have h := hper (q + (-(n : ℤ) - 1) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    rw [show q + (-(n : ℤ) - 1) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
        EuclideanSpace.single 0 1 =
      q + (-(n : ℤ)) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) by
        rw [sub_smul, one_smul]; abel] at h
    rw [← h, ih]

/-- The coordinates of a point of `ℝ³` moved along the first axis. -/
theorem add_smul_single_apply (q : EuclideanSpace ℝ (Fin 3)) (c : ℝ) (j : Fin 3) :
    (q + c • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) j =
      q j + if j = 0 then c else 0 := by
  fin_cases j <;> simp

/-- The points of the first axis depend continuously on their coordinate. -/
theorem continuous_axis : Continuous fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) := by
  have h : (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) =
      fun s => s • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
    funext s
    ext j
    fin_cases j <;> simp
  rw [h]
  fun_prop

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A set of points of `ℝ³` invariant under the translation by the first basis vector is
invariant under the translations by its integer multiples. -/
theorem mem_add_int_smul_iff {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hper : ∀ q, q + EuclideanSpace.single 0 1 ∈ O ↔ q ∈ O) (k : ℤ) (q : EuclideanSpace ℝ (Fin 3)) :
    q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ∈ O ↔ q ∈ O :=
  iff_of_eq (apply_add_int_smul (Ψ := fun q => q ∈ O) (fun q => propext (hper q)) k q)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- **A uniform radius over a window.**  If an open set of `ℝ³` invariant under the translation
by the first basis vector contains the points of the first axis over a periodic window, it
contains a neighbourhood of uniform radius of these points. -/
theorem exists_pos_forall_mem_of_window {O : Set (EuclideanSpace ℝ (Fin 3))} (hO : IsOpen O)
    (hper : ∀ q, q + EuclideanSpace.single 0 1 ∈ O ↔ q ∈ O) {s₀ δ : ℝ}
    (h : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) ∈ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ q : EuclideanSpace ℝ (Fin 3),
      Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (q 0 - s₀)) →
      |q 1| ≤ ρ → |q 2| ≤ ρ → q ∈ O := by
  set W : Set ℝ := {s | Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀))} with hW
  have hWc : IsClosed W := isClosed_le continuous_const (by fun_prop)
  set K₀ : Set (EuclideanSpace ℝ (Fin 3)) :=
    (fun s : ℝ => (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3))) '' (W ∩ Icc 0 1) with hK₀
  have hK₀c : IsCompact K₀ := (isCompact_Icc.inter_left hWc).image continuous_axis
  have hsub : K₀ ⊆ O := by
    rintro _ ⟨s, ⟨hs, -⟩, rfl⟩
    exact h s hs
  obtain ⟨d, hd, hthick⟩ := hK₀c.exists_thickening_subset_open hO hsub
  refine ⟨d / 2, by positivity, fun q hq h1 h2 => ?_⟩
  set k : ℤ := ⌊q 0⌋ with hk
  set q' : EuclideanSpace ℝ (Fin 3) :=
    q + (-(k : ℝ)) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) with hq'
  have e0 : q' 0 = Int.fract (q 0) := by
    rw [hq', add_smul_single_apply, if_pos rfl, Int.fract]
    ring
  have e1 : q' 1 = q 1 := by
    rw [hq', add_smul_single_apply]
    simp
  have e2 : q' 2 = q 2 := by
    rw [hq', add_smul_single_apply]
    simp
  have hW' : q' 0 ∈ W := by
    rw [hW, mem_ofPred_eq, e0, Int.fract, ← hk,
      show 2 * Real.pi * (q 0 - k - s₀) = 2 * Real.pi * (q 0 - s₀) - k * (2 * Real.pi) by ring,
      Real.cos_sub_int_mul_two_pi]
    exact hq
  have hmem : q' ∈ Metric.thickening d K₀ := by
    rw [Metric.mem_thickening_iff]
    refine ⟨!₂[q' 0, 0, 0], ⟨q' 0, ⟨hW', ?_⟩, rfl⟩, ?_⟩
    · rw [e0]
      exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    · rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hd, Fin.sum_univ_three]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, e1, e2, Real.dist_eq, sub_self, sub_zero, abs_zero, sq_abs]
      have a1 := abs_le.1 h1
      have a2 := abs_le.1 h2
      nlinarith [a1.1, a1.2, a2.1, a2.2]
  have hval : q' ∈ O ↔ q ∈ O := by
    have := mem_add_int_smul_iff hper (-k) q
    rw [← Int.cast_smul_eq_zsmul ℝ] at this
    rw [hq', ← this]
    push_cast
    rfl
  exact hval.1 (hthick hmem)

/-! ### Calculus in `ℝ³` -/

/-- The Jacobian determinant of a linear map of `ℝ³` is the triple product of the images of the
basis vectors. -/
theorem det_apply_single (L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
        (fun j => L (EuclideanSpace.single j (1 : ℝ))) =
      ⟪Knot.cross (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)),
        L (EuclideanSpace.single 2 1)⟫_ℝ := by
  rw [← basisFun_det_eq_inner_cross]
  congr 1
  funext j
  fin_cases j <;> rfl

/-- The inclusion of the plane of the first two coordinates into `ℝ³`. -/
def planeMap : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3))

/-- The points of the plane of the first two coordinates. -/
theorem planeMap_apply (v : ℝ × ℝ) : planeMap v = !₂[v.1, v.2, 0] := by
  ext j
  fin_cases j <;> simp [planeMap]

/-- The derivatives along the plane of the first two coordinates of a map of `ℝ³` are the
partial derivatives of its restriction to the plane. -/
theorem fderiv_plane {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hgβ : ∀ v : ℝ × ℝ, g !₂[v.1, v.2, 0] = β v) {v : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g !₂[v.1, v.2, 0]) :
    fderiv ℝ β v (1, 0) = fderiv ℝ g !₂[v.1, v.2, 0] (EuclideanSpace.single 0 1) ∧
      fderiv ℝ β v (0, 1) = fderiv ℝ g !₂[v.1, v.2, 0] (EuclideanSpace.single 1 1) := by
  have hβ : β = g ∘ planeMap := by
    funext w
    rw [Function.comp_apply, planeMap_apply, hgβ]
  have hg' : DifferentiableAt ℝ g (planeMap v) := by
    rw [planeMap_apply]
    exact hg
  have hd : HasFDerivAt β ((fderiv ℝ g (planeMap v)).comp planeMap) v := by
    rw [hβ]
    exact hg'.hasFDerivAt.comp v planeMap.hasFDerivAt
  rw [hd.fderiv, planeMap_apply]
  constructor
  · rw [ContinuousLinearMap.comp_apply, planeMap_apply]
    congr 1
    ext j
    fin_cases j <;> simp
  · rw [ContinuousLinearMap.comp_apply, planeMap_apply]
    congr 1
    ext j
    fin_cases j <;> simp

/-- The derivative, at a point of the plane of the first two coordinates, of a map of `ℝ³`
to which a multiple of the third coordinate times a fixed vector is added. -/
theorem hasFDerivAt_add_weight {g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {p : EuclideanSpace ℝ (Fin 3)} (hg : DifferentiableAt ℝ g p)
    {w : EuclideanSpace ℝ (Fin 3) → ℝ} (hw : DifferentiableAt ℝ w p) (hp : p 2 = 0)
    (m₀ : EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => g q + (w q * q 2) • m₀)
      (fderiv ℝ g p +
        (w p • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight m₀) p := by
  have hproj : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => q 2)
      (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) p :=
    (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hmul := hw.hasFDerivAt.mul hproj
  simp only [hp, zero_smul, add_zero] at hmul
  exact hg.hasFDerivAt.add (hmul.smul_const m₀)

/-! ### One step: adding the third direction over a window -/

/-- The weight of a step: the window function of the first coordinate times cutoffs of the two
others. -/
def stepWeight (s₀ δ ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  windowBump s₀ δ (q 0) * cutoff ρ (q 1) * cutoff ρ (q 2)

/-- The weight of a step is smooth. -/
theorem contDiff_stepWeight (s₀ δ ρ : ℝ) : ContDiff ℝ ∞ (stepWeight s₀ δ ρ) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  unfold stepWeight
  exact (((contDiff_windowBump s₀ δ).comp (h 0)).mul ((contDiff_cutoff ρ).comp (h 1))).mul
    ((contDiff_cutoff ρ).comp (h 2))

/-- The weight of a step vanishes outside the box over the window. -/
theorem stepWeight_eq_zero {s₀ δ ρ : ℝ} (hρ : 0 < ρ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : ¬ (Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (q 0 - s₀)) ∧ |q 1| ≤ ρ ∧
      |q 2| ≤ ρ)) : stepWeight s₀ δ ρ q = 0 := by
  unfold stepWeight
  by_cases h0 : Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (q 0 - s₀))
  · by_cases h1 : |q 1| ≤ ρ
    · have h2 : ρ ≤ |q 2| := le_of_not_ge fun h2 => hq ⟨h0, h1, h2⟩
      rw [cutoff_eq_zero hρ h2, mul_zero]
    · rw [cutoff_eq_zero hρ (not_le.1 h1).le, mul_zero, zero_mul]
  · rw [windowBump_eq_zero (not_le.1 h0).le, zero_mul, zero_mul]

/-- The weight of a step at a point of the first axis is the window function. -/
theorem stepWeight_axis (s₀ δ ρ s : ℝ) : stepWeight s₀ δ ρ !₂[s, 0, 0] = windowBump s₀ δ s := by
  simp [stepWeight, cutoff_zero]

/-- One step of the construction of a tube: the map `Ψ` is changed, where its values lie in the
range of the chart `ι`, by adding in the chart the weight of the step times the third coordinate
times the vector `m₀`. -/
def stepMap (ι : EuclideanSpace ℝ (Fin 3) → M) (Ψ : EuclideanSpace ℝ (Fin 3) → M)
    (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : M :=
  open Classical in
  if Ψ q ∈ range ι then
    ι (Function.invFunOn ι univ (Ψ q) + (stepWeight s₀ δ ρ q * q 2) • m₀)
  else Ψ q

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The step at a point which `Ψ` sends into the range of the chart. -/
theorem stepMap_of_mem {ι : EuclideanSpace ℝ (Fin 3) → M} {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ ρ : ℝ) {q : EuclideanSpace ℝ (Fin 3)}
    (hq : Ψ q ∈ range ι) : stepMap ι Ψ m₀ s₀ δ ρ q =
      ι (Function.invFunOn ι univ (Ψ q) + (stepWeight s₀ δ ρ q * q 2) • m₀) :=
  if_pos hq

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Where the weight times the third coordinate vanishes the step changes nothing. -/
theorem stepMap_of_eq_zero {ι : EuclideanSpace ℝ (Fin 3) → M} {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (m₀ : EuclideanSpace ℝ (Fin 3)) {s₀ δ ρ : ℝ} {q : EuclideanSpace ℝ (Fin 3)}
    (h : stepWeight s₀ δ ρ q * q 2 = 0) : stepMap ι Ψ m₀ s₀ δ ρ q = Ψ q := by
  unfold stepMap
  split_ifs with hq
  · rw [h, zero_smul, add_zero]
    obtain ⟨x, hx⟩ := hq
    exact Function.invFunOn_eq ⟨x, mem_univ x, hx⟩
  · rfl

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A step keeps the period. -/
theorem stepMap_add_single {ι : EuclideanSpace ℝ (Fin 3) → M} {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) (m₀ : EuclideanSpace ℝ (Fin 3))
    (s₀ δ ρ : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    stepMap ι Ψ m₀ s₀ δ ρ (q + EuclideanSpace.single 0 1) = stepMap ι Ψ m₀ s₀ δ ρ q := by
  have hw : stepWeight s₀ δ ρ (q + EuclideanSpace.single 0 1) = stepWeight s₀ δ ρ q := by
    simp [stepWeight, windowBump_add_one]
  have h2 : (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 2 = q 2 := by simp
  unfold stepMap
  rw [hper, hw, h2]

section Step

variable {o : Manifold.Orientation I M} {ι : EuclideanSpace ℝ (Fin 3) → M}
  {Ψ : EuclideanSpace ℝ (Fin 3) → M} {m₀ : EuclideanSpace ℝ (Fin 3)} {s₀ δ ρ : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- Near a point which `Ψ` does not send into the range of the chart, a step changes nothing. -/
theorem stepMap_eventuallyEq_of_notMem (hρ : 0 < ρ)
    (hbox : ∀ q : EuclideanSpace ℝ (Fin 3), Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q 0 - s₀)) →
      |q 1| ≤ ρ → |q 2| ≤ ρ → Ψ q ∈ range ι)
    (m₀ : EuclideanSpace ℝ (Fin 3)) {q : EuclideanSpace ℝ (Fin 3)} (hq : Ψ q ∉ range ι) :
    stepMap ι Ψ m₀ s₀ δ ρ =ᶠ[𝓝 q] Ψ := by
  have hcoord : ∀ j : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  have hC : IsClosed {q : EuclideanSpace ℝ (Fin 3) | Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q 0 - s₀)) ∧
      |q 1| ≤ ρ ∧ |q 2| ≤ ρ} :=
    (isClosed_le continuous_const (Real.continuous_cos.comp
      (continuous_const.mul ((hcoord 0).sub continuous_const)))).and
      ((isClosed_le (hcoord 1).abs continuous_const).and
        (isClosed_le (hcoord 2).abs continuous_const))
  have hqC : q ∈ {q : EuclideanSpace ℝ (Fin 3) | Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q 0 - s₀)) ∧
      |q 1| ≤ ρ ∧ |q 2| ≤ ρ}ᶜ := fun h => hq (hbox q h.1 h.2.1 h.2.2)
  filter_upwards [hC.isOpen_compl.mem_nhds hqC] with q' hq'
  exact stepMap_of_eq_zero m₀ (by rw [stepWeight_eq_zero hρ hq', zero_mul])

/-- A step is smooth, when the values of `Ψ` on the box over the window lie in the range of the
chart. -/
theorem contMDiff_stepMap (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Function.Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) (hΨ : ContMDiff (𝓡 3) I ∞ Ψ)
    (m₀ : EuclideanSpace ℝ (Fin 3)) (hρ : 0 < ρ)
    (hbox : ∀ q : EuclideanSpace ℝ (Fin 3), Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q 0 - s₀)) →
      |q 1| ≤ ρ → |q 2| ≤ ρ → Ψ q ∈ range ι) :
    ContMDiff (𝓡 3) I ∞ (stepMap ι Ψ m₀ s₀ δ ρ) := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hcoord : ∀ j : Fin 3, Continuous fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous
  intro q
  by_cases hq : Ψ q ∈ range ι
  · have hκ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (fun q => Function.invFunOn ι univ (Ψ q)) q :=
      ((contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hq)).comp q
        hΨ.contMDiffAt
    have hw : ContMDiffAt (𝓡 3) (𝓡 3) ∞
        (fun q : EuclideanSpace ℝ (Fin 3) => (stepWeight s₀ δ ρ q * q 2) • m₀) q :=
      (((contDiff_stepWeight s₀ δ ρ).mul
        (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff).smul
          contDiff_const).contMDiff.contMDiffAt
    have hG : ContMDiffAt (𝓡 3) I ∞ (fun q => ι (Function.invFunOn ι univ (Ψ q) +
        (stepWeight s₀ δ ρ q * q 2) • m₀)) q :=
      hι.contMDiffAt.comp q (hκ.add hw)
    refine hG.congr_of_eventuallyEq ?_
    filter_upwards [(hopen.preimage hΨ.continuous).mem_nhds hq] with q' hq'
    exact stepMap_of_mem m₀ s₀ δ ρ hq'
  · exact hΨ.contMDiffAt.congr_of_eventuallyEq (stepMap_eventuallyEq_of_notMem hρ hbox m₀ hq)

/-- The derivative of a step, read in the chart, at a point of the first axis which `Ψ` sends
into the range of the chart: the third basis vector gets the additional image `μ • m₀`, where
`μ` is the value of the window function. -/
theorem fderiv_invFunOn_comp_stepMap (hι : ContMDiff (𝓡 3) I ∞ ι)
    (hinj : Function.Injective ι) (ho : (Manifold.Orientation.euclidean 3).Preserves o ι)
    (hΨ : ContMDiff (𝓡 3) I ∞ Ψ) (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ ρ : ℝ) {s : ℝ}
    (hs : Ψ !₂[s, 0, 0] ∈ range ι) :
    fderiv ℝ (Function.invFunOn ι univ ∘ stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0] =
      fderiv ℝ (Function.invFunOn ι univ ∘ Ψ) !₂[s, 0, 0] +
        (windowBump s₀ δ s •
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight m₀ := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hκ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Function.invFunOn ι univ ∘ Ψ) !₂[s, 0, 0] :=
    ((contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hs)).comp _
      hΨ.contMDiffAt
  have hg : DifferentiableAt ℝ (Function.invFunOn ι univ ∘ Ψ) !₂[s, 0, 0] :=
    (contMDiffAt_iff_contDiffAt.1 hκ).differentiableAt (by simp)
  have hw : DifferentiableAt ℝ (stepWeight s₀ δ ρ) !₂[s, 0, 0] :=
    (contDiff_stepWeight s₀ δ ρ).differentiable (by simp) _
  have hd := hasFDerivAt_add_weight hg hw (by simp) m₀
  rw [stepWeight_axis] at hd
  rw [← hd.fderiv]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [(hopen.preimage hΨ.continuous).mem_nhds hs] with q hq
  rw [Function.comp_apply, stepMap_of_mem m₀ s₀ δ ρ hq]
  exact hinj.injOn.leftInvOn_invFunOn (mem_univ _)

/-- **One step of the construction of a tube, with its box.**  Let `Ψ` be a smooth map of `ℝ³`
into `M` with period the first basis vector which is the band `b` on the plane of the first two
coordinates, and such that at every point of the first axis the derivative in the third direction
vanishes or `Ψ` preserves orientation.  Let `ι` be a smooth injective orientation-preserving chart
which contains the core of the band over a periodic window, `m₀` a vector which, read in the
chart over the window, completes the two tangent directions of the band to a positive frame, and
`ρ` a radius such that `Ψ` maps the box of radius `ρ` over the window into the range of the chart.
Then the step map `Skein.CoreTube.stepMap ι Ψ m₀ s₀ δ ρ` has the same properties and moreover
preserves orientation at the points of the first axis over the interior of the window, and
wherever `Ψ` did. -/
theorem stepMap_spec (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Function.Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) {b : ℝ × ℝ → M}
    (hΨ : ContMDiff (𝓡 3) I ∞ Ψ) (hper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q)
    (hΨb : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1))
    (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ : ℝ)
    (hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      b (s, 0) ∈ range ι ∧
        0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (1, 0))
          (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (0, 1)), m₀⟫_ℝ)
    (hdich : ∀ s,
      mfderiv (𝓡 3) I Ψ !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
      (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0]) (hρ : 0 < ρ)
    (hbox : ∀ q : EuclideanSpace ℝ (Fin 3), Real.cos (2 * Real.pi * δ) ≤
      Real.cos (2 * Real.pi * (q 0 - s₀)) → |q 1| ≤ ρ → |q 2| ≤ ρ → Ψ q ∈ range ι) :
    ContMDiff (𝓡 3) I ∞ (stepMap ι Ψ m₀ s₀ δ ρ) ∧
      (∀ q, stepMap ι Ψ m₀ s₀ δ ρ (q + EuclideanSpace.single 0 1) = stepMap ι Ψ m₀ s₀ δ ρ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → stepMap ι Ψ m₀ s₀ δ ρ q = b (q 0, q 1)) ∧
      (∀ s,
        mfderiv (𝓡 3) I (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
        (Manifold.Orientation.euclidean 3).PreservesAt o (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]) ∧
      (∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] →
        (Manifold.Orientation.euclidean 3).PreservesAt o (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]) ∧
      ∀ s, Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
        (Manifold.Orientation.euclidean 3).PreservesAt o (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0] := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hax : ∀ s : ℝ, Ψ !₂[s, 0, 0] = b (s, 0) := fun s => by
    rw [hΨb _ (by simp)]
    simp
  have hrange : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      Ψ !₂[s, 0, 0] ∈ range ι := fun s hs => by
    rw [hax]
    exact (hwin s hs).1
  have hsm : ContMDiff (𝓡 3) I ∞ (stepMap ι Ψ m₀ s₀ δ ρ) :=
    contMDiff_stepMap hι hinj ho hΨ m₀ hρ hbox
  have hplane : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → stepMap ι Ψ m₀ s₀ δ ρ q = Ψ q :=
    fun q hq => stepMap_of_eq_zero m₀ (by rw [hq, mul_zero])
  -- the analysis at a point of the first axis
  have key : ∀ s : ℝ,
      (mfderiv (𝓡 3) I (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
        (Manifold.Orientation.euclidean 3).PreservesAt o (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]) ∧
      ((Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] →
        (Manifold.Orientation.euclidean 3).PreservesAt o (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]) ∧
      (Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
        (Manifold.Orientation.euclidean 3).PreservesAt o (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]) := by
    intro s
    by_cases hs : Ψ !₂[s, 0, 0] ∈ range ι
    · -- in the chart
      set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
          fderiv ℝ (Function.invFunOn ι univ ∘ Ψ) !₂[s, 0, 0] with hL
      set μ : ℝ := windowBump s₀ δ s with hμ
      have hμ0 : 0 ≤ μ := windowBump_nonneg _ _ _
      have hs' : stepMap ι Ψ m₀ s₀ δ ρ !₂[s, 0, 0] ∈ range ι := by
        rw [hplane _ (by simp)]
        exact hs
      have h1 : (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] ↔
          0 < ⟪Knot.cross (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)),
            L (EuclideanSpace.single 2 1)⟫_ℝ := by
        rw [preservesAt_iff_det_pos hι hinj ho hΨ.contMDiffAt hs, det_apply_single]
      have h2 : (Manifold.Orientation.euclidean 3).PreservesAt o (stepMap ι Ψ m₀ s₀ δ ρ)
          !₂[s, 0, 0] ↔
          0 < ⟪Knot.cross (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)),
            L (EuclideanSpace.single 2 1)⟫_ℝ + μ *
            ⟪Knot.cross (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)), m₀⟫_ℝ := by
        rw [preservesAt_iff_det_pos hι hinj ho hsm.contMDiffAt hs',
          fderiv_invFunOn_comp_stepMap hι hinj ho hΨ m₀ s₀ δ ρ hs, det_apply_single, ← hL, ← hμ]
        have e0 : (L + (μ •
            (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight m₀)
            (EuclideanSpace.single 0 1) = L (EuclideanSpace.single 0 1) := by simp
        have e1 : (L + (μ •
            (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight m₀)
            (EuclideanSpace.single 1 1) = L (EuclideanSpace.single 1 1) := by simp
        have e2 : (L + (μ •
            (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)).smulRight m₀)
            (EuclideanSpace.single 2 1) = L (EuclideanSpace.single 2 1) + μ • m₀ := by simp
        rw [e0, e1, e2, inner_add_right, inner_smul_right]
      have h3 : mfderiv (𝓡 3) I Ψ !₂[s, 0, 0]
          (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 →
          L (EuclideanSpace.single 2 1) = 0 := fun h =>
        fderiv_invFunOn_comp_eq_zero hι hinj ho hΨ.contMDiffAt hs h
      have h4 : L (EuclideanSpace.single 2 1) = 0 → μ = 0 →
          mfderiv (𝓡 3) I (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0]
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
        intro hc hμz
        refine mfderiv_eq_zero_of_fderiv_invFunOn_comp hι hinj ho hsm.contMDiffAt hs' ?_
        rw [fderiv_invFunOn_comp_stepMap hι hinj ho hΨ m₀ s₀ δ ρ hs, ← hL, ← hμ, hμz]
        simp [hc]
      have h5 : μ ≠ 0 → 0 < ⟪Knot.cross (L (EuclideanSpace.single 0 1))
          (L (EuclideanSpace.single 1 1)), m₀⟫_ℝ := by
        intro hμne
        have hsW : Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) := by
          by_contra hcon
          exact hμne (windowBump_eq_zero (not_le.1 hcon).le)
        have hκ : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (Function.invFunOn ι univ ∘ Ψ) !₂[s, 0, 0] :=
          ((contMDiffOn_invFunOn_of_preserves hι hinj ho).contMDiffAt (hopen.mem_nhds hs)).comp _
            hΨ.contMDiffAt
        have hg : DifferentiableAt ℝ (Function.invFunOn ι univ ∘ Ψ) !₂[s, 0, 0] :=
          (contMDiffAt_iff_contDiffAt.1 hκ).differentiableAt (by simp)
        have hpl := fderiv_plane (g := Function.invFunOn ι univ ∘ Ψ)
          (β := Function.invFunOn ι univ ∘ b) (fun v => by
            simp only [Function.comp_apply]
            rw [hΨb _ (by simp)]
            simp) (v := (s, 0)) hg
        rw [← hL] at hpl
        rw [← hpl.1, ← hpl.2]
        exact (hwin s hsW).2
      have h6 : 0 ≤ ⟪Knot.cross (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)),
          L (EuclideanSpace.single 2 1)⟫_ℝ := by
        rcases hdich s with h | h
        · rw [h3 h, inner_zero_right]
        · exact (h1.1 h).le
      have h7 : 0 ≤ μ * ⟪Knot.cross (L (EuclideanSpace.single 0 1))
          (L (EuclideanSpace.single 1 1)), m₀⟫_ℝ := by
        rcases eq_or_ne μ 0 with hμz | hμne
        · rw [hμz, zero_mul]
        · exact mul_nonneg hμ0 (h5 hμne).le
      refine ⟨?_, fun h => ?_, fun h => ?_⟩
      · by_cases hpos : 0 < ⟪Knot.cross (L (EuclideanSpace.single 0 1))
            (L (EuclideanSpace.single 1 1)), L (EuclideanSpace.single 2 1)⟫_ℝ + μ *
            ⟪Knot.cross (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)), m₀⟫_ℝ
        · exact Or.inr (h2.2 hpos)
        · left
          have hμz : μ = 0 := by
            by_contra hμne
            exact hpos (add_pos_of_nonneg_of_pos h6
              (mul_pos (lt_of_le_of_ne hμ0 (Ne.symm hμne)) (h5 hμne)))
          have hnot : ¬ (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
            intro hp
            exact hpos (add_pos_of_pos_of_nonneg (h1.1 hp) h7)
          exact h4 (h3 ((hdich s).resolve_right hnot)) hμz
      · exact h2.2 (add_pos_of_pos_of_nonneg (h1.1 h) h7)
      · have hμpos : 0 < μ := windowBump_pos h
        exact h2.2 (add_pos_of_nonneg_of_pos h6 (mul_pos hμpos (h5 hμpos.ne')))
    · -- away from the chart nothing changes
      have heq := stepMap_eventuallyEq_of_notMem hρ hbox m₀ hs
      have hmf : mfderiv (𝓡 3) I (stepMap ι Ψ m₀ s₀ δ ρ) !₂[s, 0, 0] =
          mfderiv (𝓡 3) I Ψ !₂[s, 0, 0] := heq.mfderiv_eq
      refine ⟨?_, fun h => h.congr_of_eventuallyEq heq.symm, fun h => ?_⟩
      · rcases hdich s with h | h
        · left
          rw [hmf]
          exact h
        · exact Or.inr (h.congr_of_eventuallyEq heq.symm)
      · exact absurd (hrange s h.le) hs
  refine ⟨hsm, stepMap_add_single hper m₀ s₀ δ ρ, fun q hq => ?_,
    fun s => (key s).1, fun s => (key s).2.1, fun s => (key s).2.2⟩
  rw [hplane q hq, hΨb q hq]

/-- **One step of the construction of a tube.**  Let `Ψ` be a smooth map of `ℝ³` into `M` with
period the first basis vector which is the band `b` on the plane of the first two coordinates,
and such that at every point of the first axis the derivative in the third direction vanishes or
`Ψ` preserves orientation.  Let `ι` be a smooth injective orientation-preserving chart which
contains the core of the band over a periodic window, and `m₀` a vector which, read in the
chart over the window, completes the two tangent directions of the band to a positive frame.
Then there is a map `Ψ'` with the same properties which moreover preserves orientation at the
points of the first axis over the interior of the window, and wherever `Ψ` did. -/
theorem exists_step (hι : ContMDiff (𝓡 3) I ∞ ι) (hinj : Function.Injective ι)
    (ho : (Manifold.Orientation.euclidean 3).Preserves o ι) {b : ℝ × ℝ → M}
    (hΨ : ContMDiff (𝓡 3) I ∞ Ψ) (hper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q)
    (hΨb : ∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1))
    (m₀ : EuclideanSpace ℝ (Fin 3)) (s₀ δ : ℝ)
    (hwin : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      b (s, 0) ∈ range ι ∧
        0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (1, 0))
          (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (0, 1)), m₀⟫_ℝ)
    (hdich : ∀ s,
      mfderiv (𝓡 3) I Ψ !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
      (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0]) :
    ∃ Ψ' : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) I ∞ Ψ' ∧
      (∀ q, Ψ' (q + EuclideanSpace.single 0 1) = Ψ' q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ' q = b (q 0, q 1)) ∧
      (∀ s,
        mfderiv (𝓡 3) I Ψ' !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ' !₂[s, 0, 0]) ∧
      (∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] →
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ' !₂[s, 0, 0]) ∧
      ∀ s, Real.cos (2 * Real.pi * δ) < Real.cos (2 * Real.pi * (s - s₀)) →
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ' !₂[s, 0, 0] := by
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  have hrange : ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
      Ψ !₂[s, 0, 0] ∈ range ι := fun s hs => by
    rw [hΨb _ (by simp)]
    exact (hwin s hs).1
  obtain ⟨ρ, hρ, hbox⟩ := exists_pos_forall_mem_of_window (O := Ψ ⁻¹' range ι)
    (hopen.preimage hΨ.continuous) (fun q => by rw [mem_preimage, mem_preimage, hper]) hrange
  exact ⟨stepMap ι Ψ m₀ s₀ δ ρ,
    stepMap_spec hι hinj ho hΨ hper hΨb m₀ s₀ δ hwin hdich hρ hbox⟩

end Step

/-! ### Windows along the core of a band -/

/-- The images of the two basis vectors of the plane under an injective linear map into `ℝ³`
have a nonzero cross product. -/
theorem cross_ne_zero_of_injective {D : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hD : Function.Injective D) :
    Knot.cross (D (1, 0)) (D (0, 1)) ≠ 0 := by
  intro h
  have hc : ∀ i j : Fin 3, D (1, 0) i * D (0, 1) j = D (1, 0) j * D (0, 1) i := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
    have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
    simp only [Knot.cross, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, PiLp.zero_apply] at h0 h1 h2
    intro i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have hw : ∀ j : Fin 3, D (D (0, 1) j, -D (1, 0) j) = 0 := by
    intro j
    have e : ((D (0, 1) j, -D (1, 0) j) : ℝ × ℝ) =
        D (0, 1) j • ((1, 0) : ℝ × ℝ) + (-D (1, 0) j) • ((0, 1) : ℝ × ℝ) := by simp
    rw [e, map_add, map_smul, map_smul]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    linarith [hc i j]
  have hz : ∀ j : Fin 3, D (1, 0) j = 0 := by
    intro j
    have := hD ((hw j).trans (map_zero D).symm)
    have h2 := congrArg Prod.snd this
    simpa using h2
  have hD0 : D (1, 0) = 0 := by
    ext j
    simpa using hz j
  have := hD (hD0.trans (map_zero D).symm)
  simpa using congrArg Prod.fst this

/-- **Windows exist.**  Around every parameter `s₀` of the core of a band `b` in an oriented
three-manifold there are a smooth injective orientation-preserving chart `ι`, a vector `m₀` and
a periodic window about `s₀` over which the core lies in the range of the chart and `m₀`
completes the two tangent directions of the band, read in the chart, to a positive frame. -/
theorem exists_window (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)))
    (hint : ∀ s, I.IsInteriorPoint (b (s, 0))) (s₀ : ℝ) :
    ∃ (ι : EuclideanSpace ℝ (Fin 3) → M) (m₀ : EuclideanSpace ℝ (Fin 3)) (δ : ℝ),
      ContMDiff (𝓡 3) I ∞ ι ∧ Function.Injective ι ∧
      (Manifold.Orientation.euclidean 3).Preserves o ι ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
      ∀ s, Real.cos (2 * Real.pi * δ) ≤ Real.cos (2 * Real.pi * (s - s₀)) →
        b (s, 0) ∈ range ι ∧
          0 < ⟪Knot.cross (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (1, 0))
            (fderiv ℝ (Function.invFunOn ι univ ∘ b) (s, 0) (0, 1)), m₀⟫_ℝ := by
  obtain ⟨ι, hι, hιinj, ho, hι0, -⟩ :=
    exists_contMDiff_injective_preserves o hE (hint s₀) univ_mem
  set β : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := Function.invFunOn ι univ ∘ b with hβdef
  have hopen : IsOpen (range ι) := isOpen_range_of_preserves hι ho
  set U : Set (ℝ × ℝ) := b ⁻¹' range ι with hUdef
  have hU : IsOpen U := hopen.preimage hb.continuous
  have h0U : ((s₀, 0) : ℝ × ℝ) ∈ U := ⟨0, hι0⟩
  have hβ : ContDiffOn ℝ ∞ β U :=
    contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_invFunOn_of_preserves hι hιinj ho).comp
      hb.contMDiffOn fun p hp => hp)
  have hcont : ContinuousOn (fun p => fderiv ℝ β p) U :=
    hβ.continuousOn_fderiv_of_isOpen hU (by simp)
  set m₀ : EuclideanSpace ℝ (Fin 3) := Knot.cross (fderiv ℝ β (s₀, 0) (1, 0))
      (fderiv ℝ β (s₀, 0) (0, 1)) with hm₀
  have hm₀ne : m₀ ≠ 0 := by
    refine cross_ne_zero_of_injective ((injective_iff_map_eq_zero _).2 fun w hw => ?_)
    exact (injective_iff_map_eq_zero _).1 (hinj s₀) w
      (mfderiv_eq_zero_of_fderiv_invFunOn_comp hι hιinj ho hb.contMDiffAt h0U hw)
  have hcr : Continuous fun z : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) =>
      Knot.cross z.1 z.2 :=
    (Knot.contDiff_cross (m := ∞) contDiff_fst contDiff_snd).continuous
  have hF : ContinuousOn (fun p : ℝ × ℝ =>
      ⟪Knot.cross (fderiv ℝ β p (1, 0)) (fderiv ℝ β p (0, 1)), m₀⟫_ℝ) U :=
    (hcr.comp_continuousOn ((hcont.clm_apply continuousOn_const).prodMk
      (hcont.clm_apply continuousOn_const))).inner continuousOn_const
  have hgood : U ∩ (fun p : ℝ × ℝ =>
      ⟪Knot.cross (fderiv ℝ β p (1, 0)) (fderiv ℝ β p (0, 1)), m₀⟫_ℝ) ⁻¹' Ioi 0 ∈
        𝓝 ((s₀, 0) : ℝ × ℝ) :=
    (hF.isOpen_inter_preimage hU isOpen_Ioi).mem_nhds ⟨h0U, real_inner_self_pos.2 hm₀ne⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hgood
  have hδ : 0 < min (r / 2) (1 / 2) := lt_min (by positivity) (by norm_num)
  have hδ' : min (r / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
  refine ⟨ι, m₀, min (r / 2) (1 / 2), hι, hιinj, ho, hδ, hδ', fun s hs => ?_⟩
  obtain ⟨k, hk⟩ := exists_int_abs_sub_le_of_cos_le hδ hδ' hs
  have hmem : ((s - k, 0) : ℝ × ℝ) ∈ Metric.ball ((s₀, 0) : ℝ × ℝ) r := by
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg, Real.dist_eq,
      show s - k - s₀ = s - s₀ - k by ring]
    exact lt_of_le_of_lt hk (lt_of_le_of_lt (min_le_left _ _) (by linarith))
  obtain ⟨h1, h2⟩ := hball hmem
  have hshift : (fun p : ℝ × ℝ => β (p + ((k : ℝ), 0))) = β := by
    funext ⟨p1, p2⟩
    simp only [hβdef, Function.comp_apply, Prod.mk_add_mk, add_zero]
    rw [apply_add_int_of_periodic hper]
  have hpt : ((s - k, 0) : ℝ × ℝ) + ((k : ℝ), 0) = (s, 0) := by simp
  have hfd : fderiv ℝ β (s, 0) = fderiv ℝ β (s - k, 0) := by
    have := fderiv_comp_add_right (𝕜 := ℝ) (f := β) (x := ((s - k, 0) : ℝ × ℝ)) ((k : ℝ), 0)
    rw [hshift, hpt] at this
    exact this.symm
  refine ⟨?_, ?_⟩
  · have := apply_add_int_of_periodic hper k (s - k) 0
    rw [sub_add_cancel] at this
    rw [this]
    exact h1
  · rw [hfd]
    exact h2

/-- The projection of `ℝ³` to the plane of the first two coordinates. -/
def planeProj : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ :=
  (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod
    (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)

/-- The projection of a point of `ℝ³` to the plane of the first two coordinates. -/
theorem planeProj_apply (q : EuclideanSpace ℝ (Fin 3)) : planeProj q = (q 0, q 1) := rfl

/-- **Orientation along the core.**  For a band `b` in an oriented three-manifold there is a
smooth map `Ψ` of `ℝ³` with period the first basis vector which is the band on the plane of the
first two coordinates and preserves orientation at every point of the first axis. -/
theorem exists_preservesAt_axis (o : Manifold.Orientation I M) (hE : Module.finrank ℝ E = 3)
    {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b) (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)))
    (hint : ∀ s, I.IsInteriorPoint (b (s, 0))) :
    ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1)) ∧
      ∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
  choose ι m₀ δ hι hιinj ho hδ hδ' hwin using exists_window o hE hb hper hinj hint
  set U : ℝ → Set ℝ := fun s₀ =>
    {s | Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (s - s₀))} with hU
  have hUo : ∀ s₀, IsOpen (U s₀) := fun s₀ => isOpen_lt continuous_const (by fun_prop)
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover U hUo
    (fun s (_ : s ∈ Icc (0 : ℝ) 1) => mem_iUnion.2 ⟨s, cos_lt_cos_self (hδ s) (hδ' s) s⟩)
  have key : ∀ t : Finset ℝ, ∃ Ψ : EuclideanSpace ℝ (Fin 3) → M, ContMDiff (𝓡 3) I ∞ Ψ ∧
      (∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), q 2 = 0 → Ψ q = b (q 0, q 1)) ∧
      (∀ s,
        mfderiv (𝓡 3) I Ψ !₂[s, 0, 0] (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 ∨
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0]) ∧
      ∀ s₀ ∈ t, ∀ s ∈ U s₀, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0] := by
    intro t
    induction t using Finset.induction_on with
    | empty =>
      refine ⟨b ∘ planeProj, hb.comp planeProj.contMDiff, fun q => ?_, fun q _ => rfl,
        fun s => Or.inl ?_, fun s₀ hs₀ => absurd hs₀ (Finset.notMem_empty _)⟩
      · simp only [Function.comp_apply, planeProj_apply]
        rw [show (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 = q 0 + 1 by simp,
          show (q + (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 1 = q 1 by simp, hper]
      · have h := mfderiv_comp (I := (𝓡 3)) (I' := 𝓘(ℝ, ℝ × ℝ)) (I'' := I)
          (!₂[s, 0, 0] : EuclideanSpace ℝ (Fin 3)) (g := b) (f := planeProj)
          (hb.mdifferentiableAt (by simp)) planeProj.differentiableAt.mdifferentiableAt
        have hz : planeProj (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
          rw [planeProj_apply]
          simp
        have h2 : mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) planeProj !₂[s, 0, 0]
            (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) = 0 := by
          rw [mfderiv_eq_fderiv, planeProj.fderiv]
          exact hz
        refine (DFunLike.congr_fun h _).trans ?_
        exact (congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (planeProj !₂[s, 0, 0])) h2).trans (map_zero _)
    | insert a t _ ih =>
      obtain ⟨Ψ, hΨ, hΨper, hΨb, hdich, hpres⟩ := ih
      obtain ⟨Ψ', hΨ', hΨ'per, hΨ'b, hdich', hkeep, hgain⟩ :=
        exists_step (hι a) (hιinj a) (ho a) hΨ hΨper hΨb (m₀ a) a (δ a) (hwin a) hdich
      refine ⟨Ψ', hΨ', hΨ'per, hΨ'b, hdich', fun s₀ hs₀ s hs => ?_⟩
      rcases Finset.mem_insert.1 hs₀ with rfl | h
      · exact hgain s hs
      · exact hkeep s (hpres s₀ h s hs)
  obtain ⟨Ψ, hΨ, hΨper, hΨb, -, hpres⟩ := key t
  refine ⟨Ψ, hΨ, hΨper, hΨb, fun s => ?_⟩
  have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  obtain ⟨s₀, hs₀, hmem⟩ := mem_iUnion₂.1 (ht hfr)
  refine hpres s₀ hs₀ s ?_
  have h1 : Real.cos (2 * Real.pi * (Int.fract s - s₀)) = Real.cos (2 * Real.pi * (s - s₀)) := by
    rw [Int.fract, show 2 * Real.pi * (s - ⌊s⌋ - s₀) = 2 * Real.pi * (s - s₀) -
      ⌊s⌋ * (2 * Real.pi) by ring, Real.cos_sub_int_mul_two_pi]
  have h2 : Real.cos (2 * Real.pi * δ s₀) < Real.cos (2 * Real.pi * (Int.fract s - s₀)) := hmem
  rw [h1] at h2
  exact h2

/-! ### The tube along the core -/

/-- The coordinates of a point of `ℝ³` moved along the first axis by an integer. -/
theorem add_zsmul_single_apply (q : EuclideanSpace ℝ (Fin 3)) (k : ℤ) (j : Fin 3) :
    (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) j =
      q j + if j = 0 then (k : ℝ) else 0 := by
  rw [← Int.cast_smul_eq_zsmul ℝ, add_smul_single_apply]

/-- A translation of `ℝ³` preserves the orientation. -/
theorem preservesAt_add_const (c x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (fun q : EuclideanSpace ℝ (Fin 3) => q + c) x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have h : (fun j =>
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => q + c) x (EuclideanSpace.single j (1 : ℝ))) =
      (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis := by
    funext j
    rw [fderiv_add_const, fderiv_fun_id]
    simp
  rw [h, Module.Basis.det_self]
  exact one_pos

/-- A map of `ℝ³` invariant under a translation preserves orientation at a point if it does at
the translated point. -/
theorem preservesAt_of_add {o : Manifold.Orientation I M} {Ψ : EuclideanSpace ℝ (Fin 3) → M}
    (hΨ : ContMDiff (𝓡 3) I ∞ Ψ) {c : EuclideanSpace ℝ (Fin 3)} (hper : ∀ q, Ψ (q + c) = Ψ q)
    {q : EuclideanSpace ℝ (Fin 3)}
    (h : (Manifold.Orientation.euclidean 3).PreservesAt o Ψ (q + c)) :
    (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q := by
  have hcomp : Ψ ∘ (fun q : EuclideanSpace ℝ (Fin 3) => q + c) = Ψ := funext hper
  have h2 := Manifold.Orientation.PreservesAt.comp
      (f := fun q : EuclideanSpace ℝ (Fin 3) => q + c) (g := Ψ) h
    (preservesAt_add_const c q) (hΨ.mdifferentiableAt (by simp))
    (differentiable_id.add_const c).differentiableAt.mdifferentiableAt
  rwa [hcomp] at h2

/-- The box `[0, 1] × [-1, 1] × [-1, 1]` of `ℝ³` is compact. -/
theorem isCompact_box :
    IsCompact {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc (0 : ℝ) 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1} := by
  have hg : Continuous fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3)) := by
    have h : (fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3))) = fun p =>
        p.1 • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
          p.2.1 • (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 3)) +
          p.2.2 • (EuclideanSpace.single 2 1 : EuclideanSpace ℝ (Fin 3)) := by
      funext p
      ext j
      fin_cases j <;> simp
    rw [h]
    fun_prop
  have h : {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc (0 : ℝ) 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1} =
      (fun p : ℝ × ℝ × ℝ => (!₂[p.1, p.2.1, p.2.2] : EuclideanSpace ℝ (Fin 3))) ''
        (Icc 0 1 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1) := by
    ext q
    constructor
    · rintro ⟨h0, h1, h2⟩
      refine ⟨(q 0, q 1, q 2), ⟨h0, abs_le.1 h1, abs_le.1 h2⟩, ?_⟩
      ext j
      fin_cases j <;> simp
    · rintro ⟨p, ⟨h0, h1, h2⟩, rfl⟩
      exact ⟨by simpa using h0, by simpa using abs_le.2 h1, by simpa using abs_le.2 h2⟩
  rw [h]
  exact (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image hg

/-- The map of `ℝ³` onto the open tube of radius `a π / 2` about the first axis: the first
coordinate is kept, the two others are replaced by `a` times their arc tangents. -/
def squeeze (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[q 0, a * Real.arctan (q 1), a * Real.arctan (q 2)]

/-- The coordinates of the image of a point under the squeeze. -/
theorem squeeze_apply (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    squeeze a q k = ![q 0, a * Real.arctan (q 1), a * Real.arctan (q 2)] k := by
  fin_cases k <;> simp [squeeze]

/-- The squeeze is smooth. -/
theorem contDiff_squeeze (a : ℝ) : ContDiff ℝ ∞ (squeeze a) := by
  have h : ∀ j : Fin 3, ContDiff ℝ ∞ fun q : EuclideanSpace ℝ (Fin 3) => q j := fun j =>
    (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  rw [contDiff_euclidean]
  intro k
  fin_cases k
  · simpa [squeeze] using h 0
  · simpa [squeeze] using contDiff_const.mul (Real.contDiff_arctan.comp (h 1))
  · simpa [squeeze] using contDiff_const.mul (Real.contDiff_arctan.comp (h 2))

/-- The derivative of the squeeze is diagonal. -/
theorem fderiv_squeeze_apply (a : ℝ) (x v : EuclideanSpace ℝ (Fin 3)) (k : Fin 3) :
    fderiv ℝ (squeeze a) x v k = ![1, a / (1 + x 1 ^ 2), a / (1 + x 2 ^ 2)] k * v k := by
  have hd : DifferentiableAt ℝ (squeeze a) x := (contDiff_squeeze a).differentiable (by simp) x
  have h1 := ((hasFDerivWithinAt_euclidean (t := univ)).1
    hd.hasFDerivAt.hasFDerivWithinAt k).hasFDerivAt Filter.univ_mem
  have hp : ∀ j : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y j)
      (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x :=
    fun j => (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => squeeze a y k)
      ((![1, a / (1 + x 1 ^ 2), a / (1 + x 2 ^ 2)] k : ℝ) •
        (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    fin_cases k
    · simpa [squeeze] using hp 0
    · have h := ((Real.hasDerivAt_arctan (x 1)).comp_hasFDerivAt x (hp 1)).const_mul a
      have e : (a • (1 / (1 + x 1 ^ 2)) •
          (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) =
          (a / (1 + x 1 ^ 2)) • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
        rw [smul_smul, mul_one_div]
      rw [e] at h
      simpa [squeeze] using h
    · have h := ((Real.hasDerivAt_arctan (x 2)).comp_hasFDerivAt x (hp 2)).const_mul a
      have e : (a • (1 / (1 + x 2 ^ 2)) •
          (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) =
          (a / (1 + x 2 ^ 2)) • (EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := by
        rw [smul_smul, mul_one_div]
      rw [e] at h
      simpa [squeeze] using h
  have h3 := h1.unique h2
  have h4 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v) h3
  simpa using h4

/-- The squeeze by a positive factor preserves the orientation. -/
theorem preservesAt_squeeze {a : ℝ} (ha : 0 < a) (x : EuclideanSpace ℝ (Fin 3)) :
    (Manifold.Orientation.euclidean 3).PreservesAt (Manifold.Orientation.euclidean 3)
      (squeeze a) x := by
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
  have hM : ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.toMatrix
      fun j => fderiv ℝ (squeeze a) x (EuclideanSpace.single j (1 : ℝ))) =
      Matrix.diagonal ![1, a / (1 + x 1 ^ 2), a / (1 + x 2 ^ 2)] := by
    ext i j
    rw [Module.Basis.toMatrix_apply]
    simp only [OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr]
    rw [fderiv_squeeze_apply, Matrix.diagonal_apply]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  rw [Module.Basis.det_apply, hM, Matrix.det_diagonal]
  simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons, one_mul]
  positivity

/-- The squeeze commutes with the translations along the first axis by integers. -/
theorem squeeze_add_zsmul (a : ℝ) (q : EuclideanSpace ℝ (Fin 3)) (k : ℤ) :
    squeeze a (q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) =
      squeeze a q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  ext j
  rw [add_zsmul_single_apply, squeeze_apply, squeeze_apply]
  fin_cases j <;> simp

/-- The squeeze by `a > 0` takes its values in the tube of radius `2 a`. -/
theorem abs_mul_arctan_lt {a : ℝ} (ha : 0 < a) (x : ℝ) : |a * Real.arctan x| < 2 * a := by
  rw [abs_mul, abs_of_pos ha]
  have h1 := Real.arctan_lt_pi_div_two x
  have h2 := Real.neg_pi_div_two_lt_arctan x
  have h3 := Real.pi_lt_four
  have h4 : |Real.arctan x| < 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  nlinarith

/-- **A uniform box about the axis.**  Let `Ψ` be a smooth map of `ℝ³` into `M` with period the
first basis vector which preserves orientation at the points of the first axis and carries the
axis to the core of `b`, an embedded closed curve, inside the open set `V`.  Then there is a
radius `r > 0` such that on the box of the points whose last two coordinates have absolute value
at most `r` the map `Ψ` preserves orientation, takes its values in `V`, and takes the same value
at two points only if they differ by an integer multiple of the first basis vector. -/
theorem exists_pos_forall_preservesAt_box [T2Space M] {o : Manifold.Orientation I M}
    {Ψ : EuclideanSpace ℝ (Fin 3) → M} (hΨ : ContMDiff (𝓡 3) I ∞ Ψ)
    (hΨper : ∀ q, Ψ (q + EuclideanSpace.single 0 1) = Ψ q) {b : ℝ × ℝ → M}
    (hax : ∀ s : ℝ, Ψ !₂[s, 0, 0] = b (s, 0))
    (hpres : ∀ s, (Manifold.Orientation.euclidean 3).PreservesAt o Ψ !₂[s, 0, 0])
    (hcore : ∀ s s', b (s, 0) = b (s', 0) → ∃ k : ℤ, s' = s + k) {V : Set M} (hV : IsOpen V)
    (hbV : ∀ s, b (s, 0) ∈ V) :
    ∃ r : ℝ, 0 < r ∧
      (∀ q : EuclideanSpace ℝ (Fin 3), |q 1| ≤ r → |q 2| ≤ r →
        (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q ∧ Ψ q ∈ V) ∧
      ∀ q q' : EuclideanSpace ℝ (Fin 3), |q 1| ≤ r → |q 2| ≤ r → |q' 1| ≤ r → |q' 2| ≤ r →
        Ψ q = Ψ q' →
        ∃ k : ℤ, q' = q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
  have hΨper' : ∀ q : EuclideanSpace ℝ (Fin 3),
      Ψ (q + -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) = Ψ q := fun q => by
    rw [← hΨper (q + -(EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))), neg_add_cancel_right]
  -- orientation and values near the axis
  obtain ⟨r₁, hr₁, hbox₁⟩ := exists_pos_forall_mem_of_window
    (O := {q | (Manifold.Orientation.euclidean 3).PreservesAt o Ψ q} ∩ Ψ ⁻¹' V)
    (by
      rw [isOpen_iff_mem_nhds]
      rintro q ⟨hq, hqV⟩
      exact Filter.inter_mem (hq.eventually (hΨ.contMDiffAt.of_le (by simp)))
        ((hV.preimage hΨ.continuous).mem_nhds hqV))
    (fun q => by
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨preservesAt_of_add hΨ hΨper h1, by rwa [mem_preimage, hΨper] at h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨preservesAt_of_add hΨ hΨper' ?_, by rwa [mem_preimage, hΨper]⟩
        rwa [add_neg_cancel_right])
    (s₀ := 0) (δ := 1 / 2) (fun s _ => ⟨hpres s, by rw [mem_preimage, hax]; exact hbV s⟩)
  have hall : ∀ x : ℝ, Real.cos (2 * Real.pi * (1 / 2)) ≤ Real.cos (2 * Real.pi * (x - 0)) :=
    fun x => by
      rw [show 2 * Real.pi * (1 / 2) = Real.pi by ring, Real.cos_pi]
      exact Real.neg_one_le_cos _
  -- injectivity near the axis modulo the period
  obtain ⟨ε, hε, hε'⟩ := NormalBand.exists_pos_forall_injOn_shift (ι := Unit)
    (Φ := fun _ => Ψ) (fun _ => hΨ.continuous)
    (τ := fun (k : ℤ) (q : EuclideanSpace ℝ (Fin 3)) =>
      q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)))
    (fun k => by fun_prop) isCompact_box (h := fun q : EuclideanSpace ℝ (Fin 3) => max |q 1| |q 2|)
    (((EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.abs).max
      ((EuclideanSpace.proj 2 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.abs))
    (by
      intro _ _ x _ y _ hx0 hy0 hxy
      refine ⟨rfl, ?_⟩
      have hx1 : x 1 = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hx0)
      have hx2 : x 2 = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans hx0)
      have hy1 : y 1 = 0 := abs_nonpos_iff.1 ((le_max_left _ _).trans hy0)
      have hy2 : y 2 = 0 := abs_nonpos_iff.1 ((le_max_right _ _).trans hy0)
      have hx : x = !₂[x 0, 0, 0] := by
        ext j
        fin_cases j <;> simp [hx1, hx2]
      have hy : y = !₂[y 0, 0, 0] := by
        ext j
        fin_cases j <;> simp [hy1, hy2]
      have hxy' : b (x 0, 0) = b (y 0, 0) := by
        rw [← hax, ← hax, ← hx, ← hy]
        exact hxy
      obtain ⟨k, hk⟩ := hcore _ _ hxy'
      obtain ⟨B, hB, -⟩ := hpres (x 0)
      obtain ⟨U, hU, hUinj⟩ := exists_nhds_injOn_of_injective_mfderiv hΨ
        (x₀ := !₂[x 0, 0, 0]) fun v w hvw => B.injective ((hB v).trans (hvw.trans (hB w).symm))
      have hxU : x ∈ interior U := by
        rw [hx]
        exact mem_interior_iff_mem_nhds.2 hU
      refine ⟨-k, interior U, isOpen_interior, hUinj.mono interior_subset, hxU, ?_⟩
      have e : y + (-k) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) = x := by
        ext j
        rw [add_zsmul_single_apply]
        fin_cases j
        · simp [hk]
        · simp [hx1, hy1]
        · simp [hx2, hy2]
      rw [e]
      exact hxU)
  set r : ℝ := min r₁ (min ε 1) with hr
  have hr0 : 0 < r := lt_min hr₁ (lt_min hε one_pos)
  have hinjtube : ∀ q q' : EuclideanSpace ℝ (Fin 3), |q 1| ≤ r → |q 2| ≤ r → |q' 1| ≤ r →
      |q' 2| ≤ r → Ψ q = Ψ q' →
      ∃ k : ℤ, q' = q + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
    intro q q' h1 h2 h1' h2' hqq'
    have hrε : r ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
    have hr1 : r ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
    have hbox : ∀ p : EuclideanSpace ℝ (Fin 3), |p 1| ≤ r → |p 2| ≤ r →
        p + (-⌊p 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) ∈
          {q : EuclideanSpace ℝ (Fin 3) | q 0 ∈ Icc (0 : ℝ) 1 ∧ |q 1| ≤ 1 ∧ |q 2| ≤ 1} ∧
        max |(p + (-⌊p 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 1|
          |(p + (-⌊p 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 2| ≤ ε := by
      intro p hp1 hp2
      have e0 : (p + (-⌊p 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 0 =
          Int.fract (p 0) := by
        rw [add_zsmul_single_apply, if_pos rfl, Int.fract]
        push_cast
        ring
      have e1 : (p + (-⌊p 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 1 =
          p 1 := by
        rw [add_zsmul_single_apply]
        simp
      have e2 : (p + (-⌊p 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) 2 =
          p 2 := by
        rw [add_zsmul_single_apply]
        simp
      refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
      · rw [e0]
        exact ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
      · rw [e1]
        exact hp1.trans hr1
      · rw [e2]
        exact hp2.trans hr1
      · rw [e1, e2]
        exact max_le (hp1.trans hrε) (hp2.trans hrε)
    obtain ⟨hxK, hxε⟩ := hbox q h1 h2
    obtain ⟨hyK, hyε⟩ := hbox q' h1' h2'
    have hΨx := apply_add_int_smul hΨper (-⌊q 0⌋) q
    have hΨy := apply_add_int_smul hΨper (-⌊q' 0⌋) q'
    obtain ⟨-, k, U, -, hUinj, hxU, hyU⟩ := hε' () () _ hxK _ hyK hxε hyε
      (by rw [hΨx, hΨy, hqq'])
    have hkey := hUinj hyU hxU (by rw [apply_add_int_smul hΨper, hΨy, hΨx, hqq'])
    refine ⟨⌊q' 0⌋ - ⌊q 0⌋ - k, ?_⟩
    have hkey' : q' + (-⌊q' 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) +
        k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) =
        q + (-⌊q 0⌋) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := hkey
    linear_combination (norm := module) hkey'
  exact ⟨r, hr0, fun q h1 h2 => hbox₁ q (hall _) (h1.trans (min_le_left _ _))
    (h2.trans (min_le_left _ _)), hinjtube⟩

/-- **A tube along the core of a band.**  Let `b` be a smooth map of the plane into an oriented
three-manifold `M`, of period `1` in the first variable, whose differential is injective at the
points of its core `s ↦ b (s, 0)`, whose core is an embedded closed curve in the interior of
`M`, and let `V` be an open set containing the core.  Then there is a smooth
orientation-preserving map `π : ℝ³ → M` with values in `V` whose fibres are the cosets of the
integer multiples of the first basis vector and which carries the first axis to the core:
`π (s, 0, 0) = b (s, 0)`. -/
theorem exists_isLatticeCover_tube [T2Space M] (o : Manifold.Orientation I M)
    (hE : Module.finrank ℝ E = 3) {b : ℝ × ℝ → M} (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ b)
    (hper : ∀ s t, b (s + 1, t) = b (s, t))
    (hinj : ∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I b (s, 0)))
    (hcore : ∀ s s', b (s, 0) = b (s', 0) → ∃ k : ℤ, s' = s + k)
    (hint : ∀ s, I.IsInteriorPoint (b (s, 0))) {V : Set M} (hV : IsOpen V)
    (hbV : ∀ s, b (s, 0) ∈ V) :
    ∃ π : EuclideanSpace ℝ (Fin 3) → M,
      IsLatticeCover I π (AddSubgroup.zmultiples
        (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3))) ∧
      (Manifold.Orientation.euclidean 3).Preserves o π ∧ (∀ s, π !₂[s, 0, 0] = b (s, 0)) ∧
      range π ⊆ V := by
  obtain ⟨Ψ, hΨ, hΨper, hΨb, hpres⟩ := exists_preservesAt_axis o hE hb hper hinj hint
  have hax : ∀ s : ℝ, Ψ !₂[s, 0, 0] = b (s, 0) := fun s => by
    rw [hΨb _ (by simp)]
    simp
  obtain ⟨r, hr0, hbox₁, hinjtube⟩ :=
    exists_pos_forall_preservesAt_box hΨ hΨper hax hpres hcore hV hbV
  -- the squeezed map
  have ha : 0 < r / 2 := by positivity
  have hsq : ∀ (q : EuclideanSpace ℝ (Fin 3)) (j : Fin 3), j ≠ 0 → |squeeze (r / 2) q j| ≤ r := by
    intro q j hj
    rw [squeeze_apply]
    fin_cases j
    · exact absurd rfl hj
    · have := abs_mul_arctan_lt ha (q 1)
      simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero]
      linarith
    · have := abs_mul_arctan_lt ha (q 2)
      simp only [Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      linarith
  have hin : ∀ q : EuclideanSpace ℝ (Fin 3),
      (Manifold.Orientation.euclidean 3).PreservesAt o Ψ (squeeze (r / 2) q) ∧
        Ψ (squeeze (r / 2) q) ∈ V := fun q =>
    hbox₁ _ (hsq q 1 (by decide)) (hsq q 2 (by decide))
  have hsm : ContMDiff (𝓡 3) I ∞ (Ψ ∘ squeeze (r / 2)) :=
    hΨ.comp (contDiff_squeeze (r / 2)).contMDiff
  have hpr : (Manifold.Orientation.euclidean 3).Preserves o (Ψ ∘ squeeze (r / 2)) := fun q =>
    Manifold.Orientation.PreservesAt.comp (hin q).1 (preservesAt_squeeze ha q)
      (hΨ.mdifferentiableAt (by simp))
      ((contDiff_squeeze (r / 2)).differentiable (by simp) q).mdifferentiableAt
  refine ⟨Ψ ∘ squeeze (r / 2), ⟨hsm, fun q => injective_mfderiv_of_preserves hpr q,
    fun q => isInteriorPoint_of_preserves hsm hpr BoundarylessManifold.isInteriorPoint,
    fun x y => ?_⟩, hpr, fun s => ?_, ?_⟩
  · rw [AddSubgroup.mem_zmultiples_iff]
    constructor
    · intro hxy
      obtain ⟨k, hk⟩ := hinjtube _ _ (hsq x 1 (by decide)) (hsq x 2 (by decide))
        (hsq y 1 (by decide)) (hsq y 2 (by decide)) hxy
      refine ⟨-k, ?_⟩
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
      have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
      simp only [add_zsmul_single_apply, squeeze_apply] at h0 h1 h2
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, if_true, Fin.reduceEq, if_false, add_zero,
        one_ne_zero] at h0 h1 h2
      have h1' : y 1 = x 1 := Real.arctan_injective (mul_left_cancel₀ ha.ne' h1)
      have h2' : y 2 = x 2 := Real.arctan_injective (mul_left_cancel₀ ha.ne' h2)
      have e : x = y + (-k) • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
        ext j
        rw [add_zsmul_single_apply]
        fin_cases j
        · simp [h0]
        · simp [h1']
        · simp [h2']
      rw [e]
      abel
    · rintro ⟨k, hk⟩
      have e : x = y + k • (EuclideanSpace.single 0 1 : EuclideanSpace ℝ (Fin 3)) := by
        rw [hk]
        abel
      rw [Function.comp_apply, Function.comp_apply, e, squeeze_add_zsmul,
        apply_add_int_smul hΨper]
  · rw [Function.comp_apply, ← hax]
    congr 1
    ext j
    rw [squeeze_apply]
    fin_cases j <;> simp
  · rintro _ ⟨q, rfl⟩
    exact (hin q).2

end FurtherProofs.DInvariant.Skein.CoreTube
