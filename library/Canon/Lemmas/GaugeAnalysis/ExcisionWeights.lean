/-
The one-sided growth conditions on cylindrical ends as one small exponential weight.
-/
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Canon.Lemmas.TopologicalTheories.Excision.EndOperators
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds
import Canon.Lemmas.GaugeAnalysis.WebElliptic.Covariance

/-!
# One small weight on a cobordism with cylindrical ends

A smooth path that grows slower than every exponential towards `-∞` and decays exponentially
towards `+∞` is the same as one that decays exponentially at both ends after multiplication by
`exp (ε t)`, for all small positive weights `ε`.  So the smooth sections with this growth lie in the
Sobolev spaces of all small weights over a cobordism.

## Main results

* `GaugeAnalysis.ExcisionWeights.hasSubexponentialGrowth_iff`: the end at `-∞`.
* `GaugeAnalysis.ExcisionWeights.isExpSmall_iff`: the end at `+∞`.
* `GaugeAnalysis.ExcisionWeights.eventually_mem_variations`,
  `GaugeAnalysis.ExcisionWeights.eventually_mem_values`: the sections over a cobordism.
-/

noncomputable section

namespace GaugeAnalysis.ExcisionWeights

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb FarTopology.Excision

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The derivatives of an exponential of the time are powers of the rate times the exponential. -/
theorem norm_iteratedFDeriv_exp_fst_le (b : ℝ) (j : ℕ) (p : ℝ × Coord 3) :
    ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => Real.exp (b * q.1)) p‖ ≤
      |b| ^ j * Real.exp (b * p.1) := by
  have hd : ContDiff ℝ (j : ℕ∞ω) (fun s : ℝ => Real.exp (b * s)) := by fun_prop
  show ‖iteratedFDeriv ℝ j
    ((fun s : ℝ => Real.exp (b * s)) ∘ ContinuousLinearMap.fst ℝ ℝ (Coord 3)) p‖ ≤ _
  rw [ContinuousLinearMap.iteratedFDeriv_comp_right _ hd _ le_rfl]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_exp_const_mul, norm_mul, norm_pow,
    Real.norm_eq_abs, Real.norm_eq_abs, Real.abs_exp]
  refine mul_le_of_le_one_right (mul_nonneg (by positivity) (Real.exp_pos _).le) ?_
  exact Finset.prod_le_one (fun _ _ => norm_nonneg _)
    fun _ _ => ContinuousLinearMap.norm_fst_le ℝ ℝ (Coord 3)

/-- Bounds on all derivatives multiply. -/
theorem exists_bound_smul {a : ℝ × Coord 3 → ℝ} {f : ℝ × Coord 3 → F} {U P : Set (ℝ × Coord 3)}
    (hU : IsOpen U) (hP : P ⊆ U) (ha : ContDiffOn ℝ ∞ a U) (hf : ContDiffOn ℝ ∞ f U) {s r : ℝ → ℝ}
    (hs : ∀ t, 0 ≤ s t) (hr : ∀ t, 0 ≤ r t)
    (h : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ P, ‖iteratedFDeriv ℝ j a p‖ ≤ c * s p.1)
    (h' : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ P, ‖iteratedFDeriv ℝ j f p‖ ≤ c * r p.1) (k : ℕ) :
    ∃ c : ℝ, ∀ p ∈ P, ‖iteratedFDeriv ℝ k (fun q => a q • f q) p‖ ≤ c * (s p.1 * r p.1) := by
  choose b hb using h
  choose c hc using h'
  refine ⟨∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * max (b j) 0 * max (c (k - j)) 0,
    fun p hp => ?_⟩
  have h1 := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) ha hf hU.uniqueDiffOn (hP hp) (n := k)
    (by exact_mod_cast le_top)
  simp only [iteratedFDerivWithin_of_isOpen _ hU (hP hp)] at h1
  refine h1.trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  calc (k.choose j : ℝ) * ‖iteratedFDeriv ℝ j a p‖ * ‖iteratedFDeriv ℝ (k - j) f p‖
      ≤ (k.choose j : ℝ) * (max (b j) 0 * s p.1) * (max (c (k - j)) 0 * r p.1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_left ((hb j p hp).trans ?_) (Nat.cast_nonneg _))
          ((hc (k - j) p hp).trans ?_) (norm_nonneg _) (by have := hs p.1; positivity)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hs _)
        · exact mul_le_mul_of_nonneg_right (le_max_left _ _) (hr _)
    _ = _ := by ring

/-- The derivatives of a function with finitely many components. -/
theorem norm_iteratedFDeriv_le_of_apply {ι X : Type*} [Fintype ι] [NormedAddCommGroup X]
    [NormedSpace ℝ X] {f : X → ι → F} {x : X} (hf : ∀ i, ContDiffAt ℝ ∞ (fun y => f y i) x) {k : ℕ}
    {c : ℝ} (hc : 0 ≤ c) (h : ∀ i, ‖iteratedFDeriv ℝ k (fun y => f y i) x‖ ≤ c) :
    ‖iteratedFDeriv ℝ k f x‖ ≤ c := by
  refine ContinuousMultilinearMap.opNorm_le_bound hc fun m =>
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  have e := congrArg (fun L => L m) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => F)
    i).iteratedFDeriv_comp_left (contDiffAt_pi.2 hf) (i := k) (by exact_mod_cast le_top))
  refine (congrArg norm e.symm).trans_le
    (((iteratedFDeriv ℝ k (fun y => f y i) x).le_opNorm m).trans ?_)
  exact mul_le_mul_of_nonneg_right (h i) (by positivity)

/-- Multiplication by an exponential of the time keeps exponential bounds on all derivatives. -/
theorem exists_bound_exp_smul {f : ℝ × Coord 3 → F} {U P : Set (ℝ × Coord 3)} (hU : IsOpen U)
    (hP : P ⊆ U) (hf : ContDiffOn ℝ ∞ f U) (b : ℝ) {r : ℝ → ℝ} (hr : ∀ t, 0 ≤ r t)
    (h : ∀ j : ℕ, ∃ c : ℝ, ∀ p ∈ P, ‖iteratedFDeriv ℝ j f p‖ ≤ c * r p.1) (k : ℕ) :
    ∃ c : ℝ, ∀ p ∈ P, ‖iteratedFDeriv ℝ k (fun q => Real.exp (b * q.1) • f q) p‖ ≤
      c * (Real.exp (b * p.1) * r p.1) :=
  exists_bound_smul hU hP (a := fun q => Real.exp (b * q.1)) (by fun_prop) hf
    (s := fun t => Real.exp (b * t)) (fun _ => (Real.exp_pos _).le) hr
    (fun j => ⟨|b| ^ j, fun p _ => norm_iteratedFDeriv_exp_fst_le b j p⟩) h k

/-- The derivatives of a smooth function of the place are bounded over compact parts of it. -/
theorem exists_bound_comp_snd (T : Set ℝ) {D C : Set (Coord 3)} (hD : IsOpen D) (h : C ⊆ D)
    (hC : IsCompact C) {a : Coord 3 → F} (ha : ContDiffOn ℝ ∞ a D) (j : ℕ) :
    ∃ c : ℝ, ∀ p ∈ T ×ˢ C, ‖iteratedFDeriv ℝ j (fun q : ℝ × Coord 3 => a q.2) p‖ ≤ c := by
  obtain ⟨c, hc⟩ := exists_bound_of_isCompact hD h hC ha j
  refine ⟨c, fun p hp => ?_⟩
  let L := ContinuousLinearMap.snd ℝ ℝ (Coord 3)
  have hD' : IsOpen (L ⁻¹' D) := hD.preimage L.continuous
  have e := L.iteratedFDerivWithin_comp_right ha hD.uniqueDiffOn hD'.uniqueDiffOn
    (x := p) (h hp.2) (i := j) (by exact_mod_cast le_top)
  rw [iteratedFDerivWithin_of_isOpen _ hD' (show p ∈ L ⁻¹' D from h hp.2),
    iteratedFDerivWithin_of_isOpen _ hD (show L p ∈ D from h hp.2)] at e
  refine (congrArg norm e).trans_le
    ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _)
        fun _ _ => ContinuousLinearMap.norm_snd_le ℝ ℝ (Coord 3))).trans (hc _ hp.2)))

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A : BifoldAtlas 3 (𝓡 3) M S}

/-- All derivatives of the path are bounded by the multiples of `r` on the times in `T`, on each
compact set of each chart. -/
def IsBoundedBy (T : Set ℝ) (r : ℝ → ℝ) (u : PairPaths A) : Prop :=
  ∀ i (C : Set (Coord 3)), IsCompact C → C ⊆ A.domain i → ∀ k : ℕ, ∃ c : ℝ,
    ∀ t ∈ T, ∀ x ∈ C,
      ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (t, x)‖ ≤ c * r t ∧
        ∀ μ, ‖iteratedFDeriv ℝ k (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (t, x)‖ ≤ c * r t

/-- A path of pairs that is smooth in the charts over the times in `U`. -/
def IsSmoothOver (U : Set ℝ) (u : PairPaths A) : Prop :=
  ∀ i, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).1 i p.2) (U ×ˢ A.domain i) ∧
    ∀ μ, ContDiffOn ℝ ∞ (fun p : ℝ × Coord 3 => (u p.1).2 i p.2 μ) (U ×ˢ A.domain i)

/-- A larger rate gives a weaker bound. -/
theorem IsBoundedBy.mono {T : Set ℝ} {r r' : ℝ → ℝ} {u : PairPaths A} (h : IsBoundedBy T r u)
    (hr : ∀ t ∈ T, r t ≤ r' t) (h0 : ∀ t, 0 ≤ r t) : IsBoundedBy T r' u := by
  intro i C hC hCd k
  obtain ⟨c, hc⟩ := h i C hC hCd k
  refine ⟨max c 0, fun t ht x hx => ?_⟩
  have key : ∀ {y : ℝ}, y ≤ c * r t → y ≤ max c 0 * r' t := fun hy =>
    hy.trans ((mul_le_mul_of_nonneg_right (le_max_left _ _) (h0 t)).trans
      (mul_le_mul_of_nonneg_left (hr t ht) (le_max_right _ _)))
  exact ⟨key (hc t ht x hx).1, fun μ => key ((hc t ht x hx).2 μ)⟩

variable {U T : Set ℝ} {u : PairPaths A}

/-- The path multiplied by the weight `exp (b t)`. -/
def weighted (b : ℝ) (u : PairPaths A) : PairPaths A :=
  fun t => Real.exp (b * t) • u t

/-- The weights compose: `exp (-b t)` undoes `exp (b t)`. -/
theorem weighted_neg_weighted (b : ℝ) (u : PairPaths A) : weighted (-b) (weighted b u) = u := by
  funext t
  simp only [weighted, smul_smul, ← Real.exp_add]
  simp

/-- A weighted smooth path is smooth. -/
theorem IsSmoothOver.weighted (hu : IsSmoothOver U u) (b : ℝ) :
    IsSmoothOver U (weighted b u) := fun i =>
  ⟨ContDiffOn.smul (f := fun p : ℝ × Coord 3 => Real.exp (b * p.1)) (by fun_prop) (hu i).1,
    fun μ => ContDiffOn.smul (f := fun p : ℝ × Coord 3 => Real.exp (b * p.1)) (by fun_prop)
      ((hu i).2 μ)⟩

/-- A weight multiplies the rate by the exponential. -/
theorem IsBoundedBy.weighted (hU : IsOpen U) (hT : T ⊆ U) (hu : IsSmoothOver U u) {r : ℝ → ℝ}
    (hr : ∀ t, 0 ≤ r t) (h : IsBoundedBy T r u) (b : ℝ) :
    IsBoundedBy T (fun t => Real.exp (b * t) * r t) (weighted b u) := by
  intro i C hC hCd k
  choose c hc using h i C hC hCd
  obtain ⟨a, ha⟩ := exists_bound_exp_smul (hU.prod (A.isOpen_domain i)) (prod_mono hT hCd)
    (hu i).1 b hr (fun j => ⟨c j, fun p hp => (hc j p.1 hp.1 p.2 hp.2).1⟩) k
  choose a' ha' using fun μ => exists_bound_exp_smul (hU.prod (A.isOpen_domain i))
    (prod_mono hT hCd) ((hu i).2 μ) b hr
    (fun j => ⟨c j, fun p hp => (hc j p.1 hp.1 p.2 hp.2).2 μ⟩) k
  refine ⟨|a| + ∑ μ, |a' μ|, fun t ht x hx => ?_⟩
  have hpos : 0 ≤ Real.exp (b * t) * r t := mul_nonneg (Real.exp_pos _).le (hr t)
  refine ⟨(ha (t, x) ⟨ht, hx⟩).trans (mul_le_mul_of_nonneg_right ?_ hpos),
    fun μ => (ha' μ (t, x) ⟨ht, hx⟩).trans (mul_le_mul_of_nonneg_right ?_ hpos)⟩
  · exact (le_abs_self a).trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => abs_nonneg _))
  · exact (le_abs_self (a' μ)).trans ((Finset.single_le_sum (f := fun ν => |a' ν|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ μ)).trans (le_add_of_nonneg_left (abs_nonneg a)))

/-- An end at `-∞`: slower than every exponential means exponentially small in every small positive
weight. -/
theorem hasSubexponentialGrowth_iff (hU : IsOpen U) (hT : T ⊆ U) (hT0 : T ⊆ Iic 0)
    (hu : IsSmoothOver U u) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    HasSubexponentialGrowth T u ↔ ∀ ε ∈ Ioo 0 ε₀, IsExpSmall T (weighted ε u) := by
  constructor
  · intro h ε hε
    refine ⟨ε / 2, half_pos hε.1, ?_⟩
    have h' : IsBoundedBy T (fun t => Real.exp (ε / 2 * |t|)) u := h (ε / 2) (half_pos hε.1)
    refine (h'.weighted hU hT hu (fun t => (Real.exp_pos _).le) ε).mono (fun t ht => ?_)
      fun t => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    rw [← Real.exp_add, abs_of_nonpos (hT0 ht)]
    exact (Real.exp_le_exp.2 (le_of_eq (by ring)))
  · intro h η hη
    obtain ⟨δ, hδ, hb⟩ := h (min η (ε₀ / 2))
      ⟨lt_min hη (half_pos hε₀), (min_le_right _ _).trans_lt (half_lt_self hε₀)⟩
    have hb' : IsBoundedBy T (fun t => Real.exp (-δ * |t|)) (weighted (min η (ε₀ / 2)) u) := hb
    have := hb'.weighted hU hT (hu.weighted _) (fun t => (Real.exp_pos _).le) (-min η (ε₀ / 2))
    rw [weighted_neg_weighted] at this
    refine this.mono (fun t ht => ?_) fun t => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h0 : t ≤ 0 := hT0 ht
    rw [abs_of_nonpos h0]
    nlinarith [min_le_left η (ε₀ / 2), hδ.le]

/-- An end at `+∞`: exponentially small means exponentially small in all small positive weights. -/
theorem isExpSmall_iff (hU : IsOpen U) (hT : T ⊆ U) (hT0 : T ⊆ Ici 0) (hu : IsSmoothOver U u) :
    IsExpSmall T u ↔ ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀, IsExpSmall T (weighted ε u) := by
  constructor
  · rintro ⟨δ, hδ, h⟩
    refine ⟨δ, hδ, fun ε hε => ⟨δ - ε, sub_pos.2 hε.2, ?_⟩⟩
    have h' : IsBoundedBy T (fun t => Real.exp (-δ * |t|)) u := h
    refine (h'.weighted hU hT hu (fun t => (Real.exp_pos _).le) ε).mono (fun t ht => ?_)
      fun t => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le
    rw [← Real.exp_add, abs_of_nonneg (show (0 : ℝ) ≤ t from hT0 ht)]
    exact (Real.exp_le_exp.2 (le_of_eq (by ring)))
  · rintro ⟨ε₀, hε₀, h⟩
    obtain ⟨δ, hδ, hb⟩ := h (ε₀ / 2) ⟨half_pos hε₀, half_lt_self hε₀⟩
    have hb' : IsBoundedBy T (fun t => Real.exp (-δ * |t|)) (weighted (ε₀ / 2) u) := hb
    have := hb'.weighted hU hT (hu.weighted _) (fun t => (Real.exp_pos _).le) (-(ε₀ / 2))
    rw [weighted_neg_weighted] at this
    refine ⟨δ, hδ, this.mono (fun t ht => ?_)
      fun t => (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le⟩
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have h0 : 0 ≤ t := hT0 ht
    rw [abs_of_nonneg h0]
    nlinarith [hδ.le, hε₀.le]

variable {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M']
  {S' : Set M'} {A' : BifoldAtlas 3 (𝓡 3) M' S'}

/-- Both ends together: one small positive weight on the whole line. -/
theorem growth_and_decay_iff {u' : PairPaths A'}
    (hu : IsSmoothOver (Iio (-1)) u) (hu' : IsSmoothOver (Ioi 1) u') :
    HasSubexponentialGrowth (Iic (-2)) u ∧ IsExpSmall (Ici 2) u' ↔
      ∃ ε₀ > 0, ∀ ε ∈ Ioo 0 ε₀,
        IsExpSmall (Iic (-2)) (weighted ε u) ∧ IsExpSmall (Ici 2) (weighted ε u') := by
  have hl : Iic (-2 : ℝ) ⊆ Iio (-1) := Iic_subset_Iio.2 (by norm_num)
  have hl0 : Iic (-2 : ℝ) ⊆ Iic 0 := Iic_subset_Iic.2 (by norm_num)
  have hr : Ici (2 : ℝ) ⊆ Ioi 1 := Ici_subset_Ioi.2 (by norm_num)
  have hr0 : Ici (2 : ℝ) ⊆ Ici 0 := Ici_subset_Ici.2 (by norm_num)
  constructor
  · rintro ⟨hs, he⟩
    obtain ⟨ε₀, hε₀, h⟩ := (isExpSmall_iff isOpen_Ioi hr hr0 hu').1 he
    exact ⟨ε₀, hε₀, fun ε hε =>
      ⟨(hasSubexponentialGrowth_iff isOpen_Iio hl hl0 hu hε₀).1 hs ε hε, h ε hε⟩⟩
  · rintro ⟨ε₀, hε₀, h⟩
    exact ⟨(hasSubexponentialGrowth_iff isOpen_Iio hl hl0 hu hε₀).2 fun ε hε => (h ε hε).1,
      (isExpSmall_iff isOpen_Ioi hr hr0 hu').2 ⟨ε₀, hε₀, fun ε hε => (h ε hε).2⟩⟩

/-- The point of the chart at a time and a point of space moves smoothly with both. -/
theorem contDiff_timeCons : ContDiff ℝ ∞ fun p : ℝ × Coord 3 => timeCons p.1 p.2 := by
  refine contDiff_euclidean.2 fun k => ?_
  cases k using Fin.cases <;> simp [timeCons] <;> fun_prop

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {B : BifoldAtlas 4 (𝓡 4) W S₄} {g : BifoldMetric B} {g₃ : BifoldMetric A}
  {collar : ℝ × M → W}

/-- The product chart of an end carries the times and the points of the slice to its domain. -/
theorem mapsTo_timeCons (e : CylindricalEnd g g₃ collar T) (i : A.Index) :
    MapsTo (fun p : ℝ × Coord 3 => timeCons p.1 p.2) (T ×ˢ A.domain i) (B.domain (e.index i)) := by
  intro p hp
  rw [e.domain_index]
  exact ⟨hp.1, by rw [show spacePart (timeCons p.1 p.2) = p.2 by ext k; rfl]; exact hp.2⟩

/-- A smooth 1-form reads as a smooth path on an end. -/
theorem isSmoothOver_oneFormPath (e : CylindricalEnd g g₃ collar T) {P : BifoldBundle B}
    {v : FrameOneForm B} (hv : P.IsOneForm v) : IsSmoothOver T (e.oneFormPath v) := fun i =>
  ⟨(hv.1 (e.index i) 0).comp contDiff_timeCons.contDiffOn (mapsTo_timeCons e i),
    fun μ => (hv.1 (e.index i) μ.succ).comp contDiff_timeCons.contDiffOn (mapsTo_timeCons e i)⟩

/-- A smooth section and 2-form read as a smooth path on an end. -/
theorem isSmoothOver_valuePath (e : CylindricalEnd g g₃ collar T) {P : BifoldBundle B}
    {v : FrameZeroForm B × FrameTwoForm B} (h₁ : P.IsZeroForm v.1) (h₂ : P.IsTwoForm v.2) :
    IsSmoothOver T (e.valuePath v) := fun i =>
  ⟨(h₁.1 (e.index i)).comp contDiff_timeCons.contDiffOn (mapsTo_timeCons e i),
    fun μ => (h₂.1 (e.index i) 0 μ.succ).comp contDiff_timeCons.contDiffOn (mapsTo_timeCons e i)⟩

set_option maxSynthPendingDepth 3 in
/-- On an end the spatial components of a self-dual form are combinations of the others. -/
theorem eq_sum_of_selfDual (e : CylindricalEnd g g₃ collar T) {i : A.Index} {t : ℝ} (ht : t ∈ T)
    {x : Coord 3} (hx : x ∈ A.domain i) {β : FrameTwoForm B}
    (hβ : ∀ μ ν, β (e.index i) (timeCons t x) ν μ = -β (e.index i) (timeCons t x) μ ν)
    (hs : ∀ μ ν, selfDual g β (e.index i) (timeCons t x) μ ν = β (e.index i) (timeCons t x) μ ν)
    (d : Fin 3) : β (e.index i) (timeCons t x) (d + 1).succ (d + 2).succ =
      ∑ μ : Fin 3, (Real.sqrt (g₃.gram i x).det * (g₃.gram i x)⁻¹ d μ) •
        β (e.index i) (timeCons t x) 0 μ.succ := by
  have hpos := (g₃.posDef_gram i x hx).det_pos
  have hne : Real.sqrt (g₃.gram i x).det ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  have h1 : ∀ μ : Fin 3, β (e.index i) (timeCons t x) 0 μ.succ = (Real.sqrt (g₃.gram i x).det)⁻¹ •
      ∑ d, g₃.gram i x μ d • β (e.index i) (timeCons t x) (d + 1).succ (d + 2).succ := fun μ => by
    have h := EndOperators.two_selfDual_end e ht hx β hβ μ
    rw [hs, two_smul] at h
    exact add_left_cancel h
  have h2 : ∀ d', ∑ μ, (g₃.gram i x)⁻¹ d μ * g₃.gram i x μ d' = if d = d' then 1 else 0 := by
    intro d'
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hpos.ne'),
      Matrix.one_apply]
  simp only [h1, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h3 : ∀ d', ∑ μ, Real.sqrt (g₃.gram i x).det * (g₃.gram i x)⁻¹ d μ *
      ((Real.sqrt (g₃.gram i x).det)⁻¹ * g₃.gram i x μ d') = if d = d' then (1 : ℝ) else 0 :=
    fun d' => (Finset.sum_congr rfl fun μ _ => by field_simp).trans (h2 d')
  simp only [h3]
  simp

section Decay

variable (e : CylindricalEnd g g₃ collar T) {P : BifoldBundle B} {T' : Set ℝ} (hT' : T' ⊆ T) {ε : ℝ}
include hT'

/-- A smooth 1-form whose path on an end is exponentially small in the weight decays there in the
weight. -/
theorem decays_of_oneFormPath {v : FrameOneForm B} (hv : P.IsOneForm v)
    (h : IsExpSmall T' (weighted ε (e.oneFormPath v))) : e.Decays T' ε v := by
  obtain ⟨δ, hδ, h⟩ := h
  intro i C hCA hC
  refine ⟨δ, hδ, fun j => ?_⟩
  obtain ⟨c, hc⟩ := h i C hC hCA j
  refine ⟨c, fun p hp => ?_⟩
  have hs := (isSmoothOver_oneFormPath e hv).weighted ε i
  have hn : T ×ˢ A.domain i ∈ 𝓝 p :=
    ((Excision.isOpen_halfLine e).prod (A.isOpen_domain i)).mem_nhds ⟨hT' hp.1, hCA hp.2⟩
  obtain ⟨h0, h1⟩ := hc p.1 hp.1 p.2 hp.2
  refine norm_iteratedFDeriv_le_of_apply (fun ν => ?_) ((norm_nonneg _).trans h0) fun ν => ?_
  · cases ν using Fin.cases
    exacts [hs.1.contDiffAt hn, (hs.2 _).contDiffAt hn]
  · cases ν using Fin.cases
    exacts [h0, h1 _]

/-- So does a smooth self-dual pair: the spatial components of its 2-form are combinations of the
others. -/
theorem decays_of_valuePath {v : FrameZeroForm B × FrameTwoForm B} (h₁ : P.IsZeroForm v.1)
    (h₂ : P.IsTwoForm v.2) (hs : ∀ i, ∀ z ∈ B.domain i, ∀ μ ν, selfDual g v.2 i z μ ν = v.2 i z μ ν)
    (h : IsExpSmall T' (weighted ε (e.valuePath v))) : e.Decays T' ε (valueAt v) := by
  obtain ⟨δ, hδ, h⟩ := h
  intro i C hCA hC
  refine ⟨δ, hδ, fun j => ?_⟩
  have hO := (Excision.isOpen_halfLine e).prod (A.isOpen_domain i)
  have hTC : T' ×ˢ C ⊆ T ×ˢ A.domain i := prod_mono hT' hCA
  let f (μ ν : Fin 4) (q : ℝ × Coord 3) : End3 :=
    Real.exp (ε * q.1) • v.2 (e.index i) (timeCons q.1 q.2) μ ν
  have hf : ∀ μ ν, ContDiffOn ℝ ∞ (f μ ν) (T ×ˢ A.domain i) := fun μ ν =>
    ContDiffOn.smul (f := fun p : ℝ × Coord 3 => Real.exp (ε * p.1)) (by fun_prop)
      ((h₂.1 (e.index i) μ ν).comp contDiff_timeCons.contDiffOn (mapsTo_timeCons e i))
  have hneg : ∀ μ ν, f ν μ = -f μ ν := fun μ ν => funext fun q =>
    (congrArg (Real.exp (ε * q.1) • ·) (h₂.2.2.2.1 (e.index i) _ μ ν)).trans (smul_neg _ _)
  have h0 : ∀ (μ : Fin 3) (j : ℕ), ∃ c : ℝ, ∀ p ∈ T' ×ˢ C,
      ‖iteratedFDeriv ℝ j (f 0 μ.succ) p‖ ≤ c * Real.exp (-δ * |p.1|) := fun μ j => by
    obtain ⟨c, hc⟩ := h i C hC hCA j
    exact ⟨c, fun p hp => (hc p.1 hp.1 p.2 hp.2).2 μ⟩
  have h1 : ∀ d : Fin 3, ∃ c : ℝ, ∀ p ∈ T' ×ˢ C,
      ‖iteratedFDeriv ℝ j (f (d + 1).succ (d + 2).succ) p‖ ≤ c * Real.exp (-δ * |p.1|) := by
    intro d
    let a (μ : Fin 3) (x : Coord 3) : ℝ := Real.sqrt (g₃.gram i x).det * (g₃.gram i x)⁻¹ d μ
    have ha : ∀ μ, ContDiffOn ℝ ∞ (a μ) (A.domain i) := fun μ =>
      (contDiffOn_sqrt_det g₃ i).mul (contDiffOn_inv_gram g₃ i d μ)
    have ha' : ∀ μ, ContDiffOn ℝ ∞ (fun q : ℝ × Coord 3 => a μ q.2) (T ×ˢ A.domain i) := fun μ =>
      (ha μ).comp contDiffOn_snd fun q hq => hq.2
    choose c hc using fun μ => exists_bound_smul hO hTC (ha' μ) (hf 0 μ.succ) (s := fun _ => 1)
      (r := fun t => Real.exp (-δ * |t|)) (fun _ => zero_le_one) (fun _ => (Real.exp_pos _).le)
      (by simpa using exists_bound_comp_snd T' (A.isOpen_domain i) hCA hC (ha μ)) (h0 μ) j
    refine ⟨∑ μ, c μ, fun p hp => ?_⟩
    have e1 : f (d + 1).succ (d + 2).succ =ᶠ[𝓝 p] fun q => ∑ μ, a μ q.2 • f 0 μ.succ q := by
      filter_upwards [hO.mem_nhds (hTC hp)] with q hq
      have hz := EndOperators.mem_domain e hq.1 hq.2
      simp only [f]
      rw [eq_sum_of_selfDual e hq.1 hq.2 (h₂.2.2.2.1 _ _) (hs _ _ hz) d, Finset.smul_sum]
      exact Finset.sum_congr rfl fun μ _ => smul_comm _ _ _
    have h2 : ∀ μ, ContDiffAt ℝ j (fun q : ℝ × Coord 3 => a μ q.2 • f 0 μ.succ q) p := fun μ =>
      (((ha' μ).smul (hf 0 μ.succ)).contDiffAt (hO.mem_nhds (hTC hp))).of_le
        (by exact_mod_cast le_top)
    rw [(e1.iteratedFDeriv ℝ j).eq_of_nhds, iteratedFDeriv_fun_sum_apply fun μ _ => h2 μ,
      Finset.sum_mul]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ => by simpa using hc μ p hp)
  have h2 : ∀ μ ν, ∃ c : ℝ, ∀ p ∈ T' ×ˢ C,
      ‖iteratedFDeriv ℝ j (f μ ν) p‖ ≤ c * Real.exp (-δ * |p.1|) := fun μ ν => by
    have hd : μ = ν ∨ (∃ κ : Fin 3, (μ, ν) = (0, κ.succ) ∨ (ν, μ) = (0, κ.succ)) ∨
        ∃ d : Fin 3, (μ, ν) = ((d + 1).succ, (d + 2).succ) ∨
          (ν, μ) = ((d + 1).succ, (d + 2).succ) := by
      revert μ ν
      decide
    have hswap : ∀ μ ν, (∃ c : ℝ, ∀ p ∈ T' ×ˢ C,
        ‖iteratedFDeriv ℝ j (f μ ν) p‖ ≤ c * Real.exp (-δ * |p.1|)) → ∃ c : ℝ, ∀ p ∈ T' ×ˢ C,
          ‖iteratedFDeriv ℝ j (f ν μ) p‖ ≤ c * Real.exp (-δ * |p.1|) := fun μ ν ⟨c, hc⟩ =>
      ⟨c, fun p hp => by
        rw [hneg, iteratedFDeriv_neg_apply, norm_neg]
        exact hc p hp⟩
    rcases hd with rfl | ⟨κ, h | h⟩ | ⟨d, h | h⟩
    · have e0 : f μ μ = fun _ => 0 := funext fun q => by
        have h2 : (2 : ℝ) • f μ μ q = 0 :=
          (two_smul ℝ (f μ μ q)).trans (add_eq_zero_iff_eq_neg.2 (congrFun (hneg μ μ) q))
        exact (smul_eq_zero_iff_right (two_ne_zero' ℝ)).1 h2
      exact ⟨0, fun p _ => by simp [e0]⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact h0 κ j
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hswap _ _ (h0 κ j)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact h1 d
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact hswap _ _ (h1 d)
  choose c hc using h2
  obtain ⟨c₀, hc₀⟩ := h i C hC hCA j
  refine ⟨|c₀| + ∑ μ, ∑ ν, |c μ ν|, fun p hp => ?_⟩
  have hn := hO.mem_nhds (hTC hp)
  have hpos := (Real.exp_pos (-δ * |p.1|)).le
  have hsum : 0 ≤ ∑ μ, ∑ ν, |c μ ν| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hle : ∀ μ ν, c μ ν ≤ |c₀| + ∑ μ, ∑ ν, |c μ ν| := fun μ ν =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun ν => |c μ ν|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ ν)).trans ((Finset.single_le_sum (f := fun μ => ∑ ν, |c μ ν|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ μ)).trans
          (le_add_of_nonneg_left (abs_nonneg _))))
  have hC' : 0 ≤ (|c₀| + ∑ μ, ∑ ν, |c μ ν|) * Real.exp (-δ * |p.1|) := by positivity
  have s0 := ((isSmoothOver_valuePath e h₁ h₂).weighted ε i).1.contDiffAt hn
  have s1 : ContDiffAt ℝ ∞ (fun q μ ν => f μ ν q) p :=
    contDiffAt_pi.2 fun μ => contDiffAt_pi.2 fun ν => (hf μ ν).contDiffAt hn
  have hj : (j : ℕ∞ω) ≤ ∞ := by exact_mod_cast le_top
  refine (congrArg norm (iteratedFDeriv_prodMk s0 s1 hj)).trans_le ?_
  rw [ContinuousMultilinearMap.opNorm_prod]
  refine max_le ((hc₀ p.1 hp.1 p.2 hp.2).1.trans (mul_le_mul_of_nonneg_right
    ((le_abs_self _).trans (le_add_of_nonneg_right hsum)) hpos)) ?_
  refine norm_iteratedFDeriv_le_of_apply (fun μ => contDiffAt_pi.2 fun ν => (hf μ ν).contDiffAt hn)
    hC' fun μ => norm_iteratedFDeriv_le_of_apply (fun ν => (hf μ ν).contDiffAt hn) hC' fun ν =>
      (hc μ ν p hp).trans (mul_le_mul_of_nonneg_right (hle μ ν) hpos)

end Decay

section Cobordism

variable {L L' : TwistedLink} {φ : AddSubgroup (signClasses L.Y)}
  {φ' : AddSubgroup (signClasses L'.Y)} {V : Type} [TopologicalSpace V]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) V] [T2Space V] [IsManifold (𝓡 4) ∞ V]
  {a : TwistedFloerData L φ} {b : TwistedFloerData L' φ'} {left : ℝ × L.Y → V}
  {right : ℝ × L'.Y → V} {Z₄ w₄ : Set V} {φ₄ : AddSubgroup (signClasses V)}
  (X : CobordismData a b left right Z₄ w₄ φ₄) (c : MarkedConnection X.atlas univ w₄)

/-- A smooth 1-form that grows slower than every exponential towards `-∞` and decays exponentially
towards `+∞` is a variation of all small positive weights. -/
theorem eventually_mem_variations {v : FrameOneForm X.atlas} (hv : c.bundle.IsOneForm v)
    (h : HasSubexponentialGrowth (Iic (-2)) (X.leftEnd.oneFormPath v))
    (h' : IsExpSmall (Ici 2) (X.rightEnd.oneFormPath v)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), v ∈ X.variations c ε := by
  obtain ⟨ε₀, hε₀, hw⟩ := (growth_and_decay_iff (isSmoothOver_oneFormPath X.leftEnd hv)
    (isSmoothOver_oneFormPath X.rightEnd hv)).1 ⟨h, h'⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact mem_weightedForms_of_decays X.leftEnd X.rightEnd X.isEndPair hv
    (decays_of_oneFormPath X.leftEnd (Iic_subset_Iio.2 (by norm_num)) hv (hw ε hε).1)
    (decays_of_oneFormPath X.rightEnd (Ici_subset_Ioi.2 (by norm_num)) hv (hw ε hε).2)

/-- A smooth pair of a section and a self-dual 2-form of the same growth is a value of all small
positive weights. -/
theorem eventually_mem_values {v : FrameZeroForm X.atlas × FrameTwoForm X.atlas}
    (h₁ : c.bundle.IsZeroForm v.1) (h₂ : c.bundle.IsTwoForm v.2)
    (hs : ∀ i, ∀ z ∈ X.atlas.domain i, ∀ μ ν, selfDual X.metric v.2 i z μ ν = v.2 i z μ ν)
    (h : HasSubexponentialGrowth (Iic (-2)) (X.leftEnd.valuePath v))
    (h' : IsExpSmall (Ici 2) (X.rightEnd.valuePath v)) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), v ∈ X.values c ε := by
  obtain ⟨ε₀, hε₀, hw⟩ := (growth_and_decay_iff (isSmoothOver_valuePath X.leftEnd h₁ h₂)
    (isSmoothOver_valuePath X.rightEnd h₁ h₂)).1 ⟨h, h'⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  exact mem_weightedValues_of_decays X.leftEnd X.rightEnd X.isEndPair h₁ h₂ hs
    (decays_of_valuePath X.leftEnd (Iic_subset_Iio.2 (by norm_num)) h₁ h₂ hs (hw ε hε).1)
    (decays_of_valuePath X.rightEnd (Ici_subset_Ioi.2 (by norm_num)) h₁ h₂ hs (hw ε hε).2)

end Cobordism

end GaugeAnalysis.ExcisionWeights

end
