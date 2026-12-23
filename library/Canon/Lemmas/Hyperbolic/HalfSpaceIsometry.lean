/-
Similarities of the upper half-space and the invariance of the hyperbolic volume.
-/
import Canon.Lemmas.Hyperbolic.HalfSpaceTopology
import Canon.Lemmas.MeasureTheory.UniformlyDistributed
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Convex.Contractible
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Isometries of the upper half-space preserve the hyperbolic volume

The Euclidean similarities `(z, t) ↦ (s • L z + b, s t)` of the upper half-space, for a linear
isometry `L` of the plane, a factor `s > 0` and a translation vector `b`, are isometries of the
hyperbolic distance that preserve the hyperbolic volume and act transitively. Hence all balls of a
given radius have the same volume, and therefore *every* isometry of the upper half-space preserves
the hyperbolic volume.

## Main results

* `Hyperbolic.UpperHalfSpace.similarity`: the similarities, as isometries.
* `Hyperbolic.UpperHalfSpace.measurePreserving_similarity`: they preserve the volume.
* `Hyperbolic.UpperHalfSpace.measurePreserving_isometryEquiv`: every isometry preserves the
  volume.
* `Hyperbolic.UpperHalfSpace.volume_image_isometryEquiv`: the volume of the image of a set under
  an isometry.
* `Hyperbolic.UpperHalfSpace.volume_tubeSlab`: the volume `π l sinh² r` of a piece of length `l`
  of the tube of radius `r` about the vertical axis.
-/

open Complex MeasureTheory Metric Set
open scoped ENNReal

noncomputable section

namespace Hyperbolic

namespace UpperHalfSpace

/-- The Euclidean similarity `(z, t) ↦ (s • L z + b, s t)` of the upper half-space, as a map. -/
def similarityFun (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) (p : UpperHalfSpace) :
    UpperHalfSpace :=
  mk (s • L p.z + b) (s * p.t) (mul_pos hs p.t_pos)

/-- The `ℂ`-coordinate of the image of a point under a similarity. -/
@[simp]
theorem similarityFun_z (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) (p : UpperHalfSpace) :
    (similarityFun L s hs b p).z = s • L p.z + b :=
  rfl

/-- The height of the image of a point under a similarity. -/
@[simp]
theorem similarityFun_t (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) (p : UpperHalfSpace) :
    (similarityFun L s hs b p).t = s * p.t :=
  rfl

/-- Similarities preserve the hyperbolic distance. -/
theorem dist_similarityFun (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) (p q : UpperHalfSpace) :
    dist (similarityFun L s hs b p) (similarityFun L s hs b q) = dist p q := by
  have hp := p.t_pos
  have hq := q.t_pos
  have h1 : normSq (s • L p.z + b - (s • L q.z + b)) + (s * p.t - s * q.t) ^ 2 =
      s ^ 2 * (normSq (p.z - q.z) + (p.t - q.t) ^ 2) := by
    have e : s • L p.z + b - (s • L q.z + b) = s • L (p.z - q.z) := by
      rw [map_sub, smul_sub]
      ring
    rw [e, normSq_eq_norm_sq, norm_smul, L.norm_map, normSq_eq_norm_sq, Real.norm_eq_abs, mul_pow,
      sq_abs]
    ring
  have h2 : √(s * p.t * (s * q.t)) = s * √(p.t * q.t) := by
    rw [show s * p.t * (s * q.t) = s ^ 2 * (p.t * q.t) by ring, Real.sqrt_mul (sq_nonneg s),
      Real.sqrt_sq hs.le]
  rw [dist_eq, dist_eq, similarityFun_z, similarityFun_z, similarityFun_t, similarityFun_t, h1, h2,
    Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le]
  congr 2
  have h3 : √(p.t * q.t) ≠ 0 := (Real.sqrt_pos.2 (mul_pos hp hq)).ne'
  field_simp

/-- The similarity with factor `s⁻¹` and the inverse linear isometry undoes a similarity. -/
theorem similarityFun_similarityFun_symm (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ)
    (p : UpperHalfSpace) :
    similarityFun L s hs b (similarityFun L.symm s⁻¹ (inv_pos.2 hs) (-(s⁻¹ • L.symm b)) p) = p := by
  refine ext ?_ ?_
  · simp only [similarityFun_z, map_add, map_smul, map_neg, LinearIsometryEquiv.apply_symm_apply,
      smul_add, smul_neg, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    ring
  · simp only [similarityFun_t]
    field_simp

/-- The Euclidean similarity `(z, t) ↦ (s • L z + b, s t)`, for a linear isometry `L` of the
plane, a factor `s > 0` and a vector `b`, as an isometry of the upper half-space. -/
def similarity (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) :
    UpperHalfSpace ≃ᵢ UpperHalfSpace :=
  IsometryEquiv.mk' (similarityFun L s hs b)
    (similarityFun L.symm s⁻¹ (inv_pos.2 hs) (-(s⁻¹ • L.symm b)))
    (similarityFun_similarityFun_symm L s hs b)
    (Isometry.of_dist_eq (dist_similarityFun L s hs b))

/-- The `ℂ`-coordinate of the image of a point under a similarity. -/
@[simp]
theorem similarity_apply_z (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) (p : UpperHalfSpace) :
    (similarity L s hs b p).z = s • L p.z + b :=
  rfl

/-- The height of the image of a point under a similarity. -/
@[simp]
theorem similarity_apply_t (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) (p : UpperHalfSpace) :
    (similarity L s hs b p).t = s * p.t :=
  rfl

/-- The similarities act transitively on the upper half-space: the one with trivial linear part,
factor `q.t / p.t` and a suitable translation vector sends `p` to `q`. -/
theorem exists_similarity_apply_eq (p q : UpperHalfSpace) :
    ∃ (s : ℝ) (hs : 0 < s) (b : ℂ), similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b p = q := by
  have hp := p.t_pos
  refine ⟨q.t / p.t, div_pos q.t_pos hp, q.z - (q.t / p.t) • p.z, ext ?_ ?_⟩
  · simp
  · simp only [similarity_apply_t]
    field_simp

/-- The Euclidean similarity of `ℂ × ℝ` underlying a similarity of the upper half-space scales
the Lebesgue measure by `s⁻³`. -/
theorem map_similarity_volume (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) :
    Measure.map (fun q : ℂ × ℝ => (s • L q.1 + b, s * q.2)) (volume : Measure (ℂ × ℝ)) =
      ENNReal.ofReal (s ^ 3)⁻¹ • (volume : Measure (ℂ × ℝ)) := by
  have : Measure.IsAddHaarMeasure (volume : Measure (ℂ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have h1 : MeasurePreserving (Prod.map L (id : ℝ → ℝ)) (volume : Measure (ℂ × ℝ)) volume :=
    L.measurePreserving.prod (MeasurePreserving.id volume)
  have h2 : Measure.map (fun q : ℂ × ℝ => s • q) (volume : Measure (ℂ × ℝ)) =
      ENNReal.ofReal (s ^ 3)⁻¹ • (volume : Measure (ℂ × ℝ)) := by
    have h := Measure.map_addHaar_smul (volume : Measure (ℂ × ℝ)) hs.ne'
    have hd : Module.finrank ℝ (ℂ × ℝ) = 3 := by
      rw [Module.finrank_prod, Complex.finrank_real_complex, Module.finrank_self]
    rw [hd, abs_of_pos (inv_pos.2 (pow_pos hs 3))] at h
    exact h
  have h3 : Measure.map (fun q : ℂ × ℝ => (b, (0 : ℝ)) + q) (volume : Measure (ℂ × ℝ)) = volume :=
    map_add_left_eq_self _ _
  have e : (fun q : ℂ × ℝ => (s • L q.1 + b, s * q.2)) =
      (fun q : ℂ × ℝ => (b, (0 : ℝ)) + q) ∘ (fun q : ℂ × ℝ => s • q) ∘ Prod.map L (id : ℝ → ℝ) := by
    funext q
    refine Prod.ext ?_ ?_
    · simp [add_comm]
    · simp
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop), ← Measure.map_map (by fun_prop) h1.measurable,
    h1.map_eq, h2, Measure.map_smul, h3]

/-- Similarities preserve the hyperbolic volume. -/
theorem measurePreserving_similarity (L : ℂ ≃ₗᵢ[ℝ] ℂ) (s : ℝ) (hs : 0 < s) (b : ℂ) :
    MeasurePreserving (similarity L s hs b) (volume : Measure UpperHalfSpace) volume := by
  have hmeas : Measurable (similarity L s hs b) := (similarity L s hs b).continuous.measurable
  refine ⟨hmeas, Measure.ext fun S hS => ?_⟩
  set A : ℂ × ℝ → ℂ × ℝ := fun q => (s • L q.1 + b, s * q.2) with hA
  have hAm : Measurable A := by fun_prop
  set f : ℂ × ℝ → ℝ≥0∞ := fun q => ENNReal.ofReal (1 / q.2 ^ 3) with hf
  have hfm : Measurable f := by fun_prop
  have hE : MeasurableSet (coords '' S) := measurableEmbedding_coords.measurableSet_image.2 hS
  have himg : coords '' (similarity L s hs b ⁻¹' S) = A ⁻¹' (coords '' S) := by
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, rfl⟩
    · rintro ⟨p, hp, hpx⟩
      have hx2 : 0 < x.2 := by
        have h1 : p.t = s * x.2 := congrArg Prod.snd hpx
        have h2 := p.t_pos
        rw [h1] at h2
        by_contra hneg
        push Not at hneg
        nlinarith
      refine ⟨mk x.1 x.2 hx2, ?_, rfl⟩
      have : similarity L s hs b (mk x.1 x.2 hx2) = p := coords_injective hpx.symm
      rw [mem_preimage, this]
      exact hp
  have hfA : ∀ x : ℂ × ℝ, 0 < x.2 → f x = ENNReal.ofReal (s ^ 3) * f (A x) := by
    intro x hx
    simp only [hf, hA]
    rw [← ENNReal.ofReal_mul (pow_pos hs 3).le]
    congr 1
    field_simp
  rw [Measure.map_apply hmeas hS, volume_eq_withDensity, volume_eq_withDensity, himg,
    withDensity_apply _ (hAm hE), withDensity_apply _ hE]
  have hpos : ∀ x ∈ A ⁻¹' (coords '' S), 0 < x.2 := by
    rintro x ⟨p, -, hpx⟩
    have h1 : p.t = s * x.2 := congrArg Prod.snd hpx
    have h2 := p.t_pos
    rw [h1] at h2
    by_contra hneg
    push Not at hneg
    nlinarith
  calc ∫⁻ x in A ⁻¹' (coords '' S), f x
      = ∫⁻ x in A ⁻¹' (coords '' S), ENNReal.ofReal (s ^ 3) * f (A x) :=
        setLIntegral_congr_fun (hAm hE) fun x hx => hfA x (hpos x hx)
    _ = ENNReal.ofReal (s ^ 3) * ∫⁻ x in A ⁻¹' (coords '' S), f (A x) :=
        lintegral_const_mul _ (hfm.comp hAm)
    _ = ENNReal.ofReal (s ^ 3) * ∫⁻ y in coords '' S, f y ∂(Measure.map A volume) := by
        rw [setLIntegral_map hE hfm hAm]
    _ = ∫⁻ y in coords '' S, f y := by
        rw [map_similarity_volume L s hs b, Measure.restrict_smul, lintegral_smul_measure,
          smul_eq_mul, ← mul_assoc, ← ENNReal.ofReal_mul (pow_pos hs 3).le,
          mul_inv_cancel₀ (pow_pos hs 3).ne', ENNReal.ofReal_one, one_mul]

/-- Nonempty open subsets of the upper half-space have positive hyperbolic volume. -/
instance : (volume : Measure UpperHalfSpace).IsOpenPosMeasure := by
  refine ⟨fun U hU hne => ?_⟩
  rw [volume_eq_withDensity, Ne, withDensity_apply_eq_zero (by fun_prop)]
  have hopen : IsOpen (coords '' U) := isOpenEmbedding_coords.isOpenMap _ hU
  have h : {x : ℂ × ℝ | ENNReal.ofReal (1 / x.2 ^ 3) ≠ 0} ∩ coords '' U = coords '' U := by
    refine inter_eq_right.2 ?_
    rintro _ ⟨p, -, rfl⟩
    have := p.t_pos
    simp only [coords_snd, mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  rw [h]
  exact (hopen.measure_pos volume (hne.image _)).ne'

/-- All balls of a given radius in the upper half-space have the same hyperbolic volume. -/
theorem volume_ball_eq (p q : UpperHalfSpace) (r : ℝ) :
    volume (ball p r) = volume (ball q r) := by
  obtain ⟨s, hs, b, h⟩ := exists_similarity_apply_eq p q
  have h1 := (measurePreserving_similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b).measure_preimage
    (measurableSet_ball (x := q) (ε := r)).nullMeasurableSet
  rw [IsometryEquiv.preimage_ball] at h1
  have h2 : (similarity (LinearIsometryEquiv.refl ℝ ℂ) s hs b).symm q = p := by
    rw [← h, IsometryEquiv.symm_apply_apply]
  rw [h2] at h1
  exact h1

/-- Every isometry of the upper half-space preserves the hyperbolic volume. -/
theorem measurePreserving_isometryEquiv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    MeasurePreserving g (volume : Measure UpperHalfSpace) volume :=
  IsometryEquiv.measurePreserving_of_forall_measure_ball_eq volume
    (fun r => volume (ball (mk 0 1 one_pos) r))
    (fun _ hr => (isOpen_ball.measure_pos volume (nonempty_ball.2 hr)).ne')
    (fun _ => measure_ball_lt_top.ne) (fun x r => volume_ball_eq x _ r) g

/-- The image of a set under an isometry of the upper half-space has the same hyperbolic volume
as the set. -/
theorem volume_image_isometryEquiv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace) (s : Set UpperHalfSpace) :
    volume (g '' s) = volume s := by
  have h := (measurePreserving_isometryEquiv g.symm).measure_preimage_emb
    g.symm.toHomeomorph.measurableEmbedding s
  rw [← h]
  congr 1
  exact g.toEquiv.image_eq_preimage_symm s

/-- The image of a measurable set under an isometry of the upper half-space is measurable. -/
theorem measurableSet_image_isometryEquiv (g : UpperHalfSpace ≃ᵢ UpperHalfSpace)
    {s : Set UpperHalfSpace} (hs : MeasurableSet s) : MeasurableSet (g '' s) :=
  g.toHomeomorph.toMeasurableEquiv.measurableSet_image.2 hs

/-- The upper half-space is contractible. -/
instance : ContractibleSpace UpperHalfSpace := by
  have hc : Convex ℝ {q : ℂ × ℝ | 0 < q.2} := by
    intro x hx y hy a b ha hb hab
    simp only [mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hx hy ⊢
    rcases ha.lt_or_eq with ha' | rfl
    · have := mul_pos ha' hx
      have := mul_nonneg hb hy.le
      linarith
    · simp only [zero_add] at hab
      subst hab
      simpa using hy
  have : ContractibleSpace {q : ℂ × ℝ // 0 < q.2} :=
    hc.contractibleSpace ⟨((0 : ℂ), (1 : ℝ)), (one_pos : (0 : ℝ) < 1)⟩
  exact homeomorphSubtype.contractibleSpace

/-- The upper half-space is not compact. -/
instance : NoncompactSpace UpperHalfSpace := by
  refine ⟨fun hc => ?_⟩
  obtain ⟨C, hC⟩ := Metric.isBounded_iff.1 hc.isBounded
  have h := abs_log_t_sub_log_t_le (mk 0 (Real.exp (|C| + 1)) (Real.exp_pos _)) (mk 0 1 one_pos)
  have h' := hC (mem_univ (mk 0 (Real.exp (|C| + 1)) (Real.exp_pos _))) (mem_univ (mk 0 1 one_pos))
  simp only [mk_t, Real.log_exp, Real.log_one, sub_zero] at h
  have := le_abs_self C
  have := abs_nonneg C
  rw [abs_of_pos (by linarith)] at h
  linarith

/-- The upper half-space has infinite hyperbolic volume. -/
theorem volume_univ : volume (univ : Set UpperHalfSpace) = ⊤ := by
  set c : ℕ → UpperHalfSpace := fun n => mk 0 (Real.exp (3 * n)) (Real.exp_pos _) with hc
  have hdisj : Pairwise (Function.onFun Disjoint fun n => ball (c n) 1) := by
    intro m n hmn
    refine ball_disjoint_ball ?_
    have h := abs_log_t_sub_log_t_le (c m) (c n)
    simp only [hc, mk_t, Real.log_exp] at h
    have h1 : (1 : ℝ) ≤ |(m : ℝ) - n| := by
      have : (m : ℤ) - n ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hmn)
      have := Int.one_le_abs this
      exact_mod_cast this
    have h2 : |3 * (m : ℝ) - 3 * n| = 3 * |(m : ℝ) - n| := by
      rw [← mul_sub, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    rw [h2] at h
    linarith
  have h1 : volume (⋃ n, ball (c n) 1) = ∑' n : ℕ, volume (ball (c n) 1) :=
    measure_iUnion hdisj fun n => measurableSet_ball
  have h2 : ∑' n : ℕ, volume (ball (c n) 1) = ⊤ := by
    have h3 : ∀ n, volume (ball (c n) 1) = volume (ball (c 0) 1) := fun n => volume_ball_eq _ _ _
    simp only [h3]
    exact ENNReal.tsum_const_eq_top_of_ne_zero
      (isOpen_ball.measure_pos volume (nonempty_ball.2 one_pos)).ne'
  exact top_unique (by rw [← h2, ← h1]; exact measure_mono (subset_univ _))

/-- In the coordinates `(z, t)`, the part between the heights `1` and `e^l` of the cone
`‖z‖ < t sinh r` is measurable. -/
theorem measurableSet_tubeSlab_coords (l r : ℝ) :
    MeasurableSet {q : ℂ × ℝ | ‖q.1‖ < q.2 * Real.sinh r ∧ 1 ≤ q.2 ∧ q.2 < Real.exp l} := by
  have h1 : MeasurableSet {q : ℂ × ℝ | ‖q.1‖ < q.2 * Real.sinh r} :=
    measurableSet_lt measurable_fst.norm (measurable_snd.mul_const _)
  have h2 : MeasurableSet {q : ℂ × ℝ | 1 ≤ q.2} :=
    measurableSet_le measurable_const measurable_snd
  have h3 : MeasurableSet {q : ℂ × ℝ | q.2 < Real.exp l} :=
    measurableSet_lt measurable_snd measurable_const
  exact h1.inter (h2.inter h3)

/-- The part between the heights `1` and `e^l` of the cone `‖z‖ < t sinh r`, which is the tube of
radius `r` about the vertical axis, is measurable. -/
theorem measurableSet_tubeSlab (l r : ℝ) :
    MeasurableSet {p : UpperHalfSpace | ‖p.z‖ < p.t * Real.sinh r ∧ 1 ≤ p.t ∧
      p.t < Real.exp l} :=
  continuous_coords.measurable (measurableSet_tubeSlab_coords l r)

/-- The volume of a tube: the part between the heights `1` and `e^l` of the cone
`‖z‖ < t sinh r`, a fundamental piece for the dilation by `e^l` of the tube of radius `r` about
the vertical axis, has hyperbolic volume `π l sinh² r`. -/
theorem volume_tubeSlab {l r : ℝ} (hl : 0 ≤ l) (hr : 0 ≤ r) :
    volume {p : UpperHalfSpace | ‖p.z‖ < p.t * Real.sinh r ∧ 1 ≤ p.t ∧ p.t < Real.exp l} =
      ENNReal.ofReal (Real.pi * l * Real.sinh r ^ 2) := by
  have hs : 0 ≤ Real.sinh r := Real.sinh_nonneg_iff.2 hr
  set E : Set (ℂ × ℝ) := {q | ‖q.1‖ < q.2 * Real.sinh r ∧ 1 ≤ q.2 ∧ q.2 < Real.exp l} with hE
  have hEm : MeasurableSet E := measurableSet_tubeSlab_coords l r
  have himg : coords '' {p : UpperHalfSpace | ‖p.z‖ < p.t * Real.sinh r ∧ 1 ≤ p.t ∧
      p.t < Real.exp l} = E := by
    ext q
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact hp
    · rintro ⟨h1, h2, h3⟩
      exact ⟨mk q.1 q.2 (lt_of_lt_of_le one_pos h2), ⟨h1, h2, h3⟩, rfl⟩
  rw [volume_eq_lintegral (measurableSet_tubeSlab l r), himg, ← lintegral_indicator hEm]
  have hprod : (volume : Measure (ℂ × ℝ)) = (volume : Measure ℂ).prod (volume : Measure ℝ) := rfl
  rw [hprod, lintegral_prod_symm' _ ((by fun_prop : Measurable fun q : ℂ × ℝ =>
    ENNReal.ofReal (1 / q.2 ^ 3)).indicator hEm)]
  -- the inner integral
  have hinner : ∀ t : ℝ, ∫⁻ z : ℂ, E.indicator (fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3)) (z, t) =
      (Ico 1 (Real.exp l)).indicator
        (fun t => ENNReal.ofReal (Real.pi * Real.sinh r ^ 2 * t⁻¹)) t := by
    intro t
    by_cases ht : t ∈ Ico 1 (Real.exp l)
    · have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
      rw [indicator_of_mem ht]
      have h1 : ∀ z : ℂ, E.indicator (fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3)) (z, t) =
          (Metric.ball (0 : ℂ) (t * Real.sinh r)).indicator
            (fun _ => ENNReal.ofReal (1 / t ^ 3)) z := by
        intro z
        by_cases hz : ‖z‖ < t * Real.sinh r
        · rw [indicator_of_mem (show (z, t) ∈ E from ⟨hz, ht.1, ht.2⟩),
            indicator_of_mem (by simpa using hz)]
        · rw [indicator_of_notMem (fun h : (z, t) ∈ E => hz h.1),
            indicator_of_notMem (by simpa using hz)]
      simp_rw [h1]
      rw [lintegral_indicator measurableSet_ball, setLIntegral_const, Complex.volume_ball,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow (mul_nonneg ht0.le hs),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [NNReal.coe_real_pi]
      field_simp
    · rw [indicator_of_notMem ht]
      have h1 : ∀ z : ℂ, E.indicator (fun q : ℂ × ℝ => ENNReal.ofReal (1 / q.2 ^ 3)) (z, t) = 0 :=
        fun z => indicator_of_notMem (fun h : (z, t) ∈ E => ht ⟨h.2.1, h.2.2⟩) _
      simp_rw [h1]
      exact lintegral_zero
  simp_rw [hinner]
  rw [lintegral_indicator measurableSet_Ico]
  -- the outer integral
  have hle : (1 : ℝ) ≤ Real.exp l := Real.one_le_exp hl
  have hint : IntervalIntegrable (fun t : ℝ => Real.pi * Real.sinh r ^ 2 * t⁻¹) volume 1
      (Real.exp l) := by
    refine ((intervalIntegral.intervalIntegrable_inv ?_ continuousOn_id).const_mul _)
    · intro x hx
      rw [uIcc_of_le hle] at hx
      exact (lt_of_lt_of_le one_pos hx.1).ne'
  have h2 : ∫ t in (1 : ℝ)..Real.exp l, Real.pi * Real.sinh r ^ 2 * t⁻¹ =
      Real.pi * l * Real.sinh r ^ 2 := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos one_pos (Real.exp_pos l),
      div_one, Real.log_exp]
    ring
  rw [← h2, intervalIntegral.integral_of_le hle, ← integral_Ico_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ico_of_le hle).1 hint
  · refine (ae_restrict_iff' measurableSet_Ico).2 (Filter.Eventually.of_forall fun t ht => ?_)
    have ht0 : 0 < t := lt_of_lt_of_le one_pos ht.1
    positivity

end UpperHalfSpace

end Hyperbolic
