import Canon.Lemmas.Manifold.IntervalMorse
import Canon.Lemmas.Manifold.MorsePostcomp
import Canon.Manifold.BordismMorse
import Canon.Other.Proofs.Manifold.Morse

/-!
# Morse functions on a bordism

`Manifold.IsBordismMorseFunction` is the notion of a Morse function on a bordism `X` between closed
manifolds, whose values lie between two regular values, taken exactly on the two ends.
`Canon.IsAdaptedMorseFunction` asks in addition that these two values are `0` and `1` and that
distinct critical points have distinct values.

## Main results

* `isAdaptedMorseFunction_iff`: the adapted Morse functions of a bordism are its
  Morse functions which take the values `0` and `1` exactly on the two ends, take all their values
  in `[0, 1]` and have distinct critical values.
* `isBordismMorseFunction_and_injOn_iff`: the Morse functions of a bordism with
  distinct critical values are exactly the affine rescalings of its adapted Morse functions.
* `exists_isBordismMorseFunction_not_injOn`: a Morse function on a bordism with two critical points
  of the same value, which therefore is not a rescaled adapted one.
-/

open Set
open scoped Manifold ContDiff

namespace Published3.Links.BordismMorse

section Hessian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x : M}

/-- At an interior point the two versions of the Hessian agree. -/
theorem chartHessianB_eq_chartHessian (hx : I.IsInteriorPoint x) :
    Manifold.chartHessianB I f x = Canon.chartHessian I f x := by
  have hr : range I ∈ nhds (extChartAt I x x) :=
    range_mem_nhds_isInteriorPoint hx
  rw [Manifold.chartHessianB, Canon.chartHessian, fderivWithin_of_mem_nhds hr]
  refine Filter.EventuallyEq.fderiv_eq ?_
  filter_upwards [eventually_mem_nhds_iff.2 hr] with y hy
  exact fderivWithin_of_mem_nhds hy

/-- For a function of class `C²` the two notions of a non-degenerate critical point agree. -/
theorem isNondegenerateCriticalPoint_iff [FiniteDimensional ℝ E] [IsManifold I 2 M]
    (hf : ContMDiffAt I 𝓘(ℝ, ℝ) 2 f x) :
    Canon.IsNondegenerateCriticalPoint I f x ↔ Manifold.IsNondegenerateCriticalPointB I f x := by
  constructor
  · rintro ⟨hi, -, hc, hn⟩
    refine ⟨hi, hc, fun u hu => ?_⟩
    rw [chartHessianB_eq_chartHessian hi]
    by_contra h
    exact hu (hn u (by simpa using h))
  · rintro ⟨hi, hc, hn⟩
    refine ⟨hi, hf, hc, fun u hu => ?_⟩
    rw [← chartHessianB_eq_chartHessian hi] at hu
    by_contra h
    obtain ⟨v, hv⟩ := hn u h
    exact hv (hu v)

end Hessian

/-- The two notions of a critical point are the same. -/
theorem isCriticalPoint_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ℝ} {x : M} :
    Canon.IsCriticalPoint I f x ↔ Manifold.IsCriticalPoint I f x :=
  Iff.rfl

variable {m n : ℕ} [NeZero n]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace n) X]
  [IsManifold (𝓡∂ n) ∞ X]
  {Y₀ : Type*} [TopologicalSpace Y₀] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₀]
  {Y₁ : Type*} [TopologicalSpace Y₁] [ChartedSpace (EuclideanSpace ℝ (Fin m)) Y₁]
  {θ₀ : Y₀ → X} {θ₁ : Y₁ → X} {f : X → ℝ}

/-- On a bordism the adapted Morse functions are the Morse functions with values in `[0, 1]`, with
value `0` exactly on the incoming end and `1` exactly on the outgoing end, and with distinct values
at distinct critical points. -/
theorem isAdaptedMorseFunction_iff (hB : Manifold.IsBordism m n θ₀ θ₁) :
    Canon.IsAdaptedMorseFunction (𝓡∂ n) f (range θ₀) (range θ₁) ↔
      Manifold.IsBordismMorseFunction m n θ₀ θ₁ f ∧ (∀ x, f x ∈ Icc (0 : ℝ) 1) ∧
        f ⁻¹' {0} = range θ₀ ∧ f ⁻¹' {1} = range θ₁ ∧
        InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ n) f x} := by
  constructor
  · rintro ⟨⟨hf, hnd⟩, hmem, h0, h1, -, hfin, hinj, hIoo⟩
    have hreg {t : ℝ} (ht : t ∉ Ioo (0 : ℝ) 1) :
        Manifold.IsRegularValue (𝓡∂ n) 𝓘(ℝ, ℝ) f t :=
      Manifold.isRegularValue_real_iff.2 fun p hp =>
        ⟨hf.mdifferentiableAt (by simp), fun hc => ht (hp ▸ hIoo hc)⟩
    exact ⟨⟨hB, hf, ⟨0, 1, one_pos, hreg (by simp), hreg (by simp), hmem, h0, h1⟩, hfin,
      fun x hx => (isNondegenerateCriticalPoint_iff ((hf x).of_le (by norm_cast))).1 (hnd x hx)⟩,
      hmem, h0, h1, hinj⟩
  · rintro ⟨⟨-, hf, ⟨t₀, t₁, -, hr₀, hr₁, -, e0, e1⟩, hfin, hnd⟩, hmem, h0, h1, hinj⟩
    refine ⟨⟨hf, fun x hx =>
      (isNondegenerateCriticalPoint_iff ((hf x).of_le (by norm_cast))).2 (hnd x hx)⟩, hmem, h0, h1,
      hB.2.2.2.2.2.2.2, hfin, hinj, fun {x} hx => ⟨lt_of_le_of_ne (hmem x).1 fun h => ?_,
        lt_of_le_of_ne (hmem x).2 fun h => ?_⟩⟩
    · have hx0 : x ∈ f ⁻¹' {t₀} := by rw [e0, ← h0]; exact h.symm
      exact (Manifold.isRegularValue_real_iff.1 hr₀ x hx0).2 hx
    · have hx1 : x ∈ f ⁻¹' {t₁} := by rw [e1, ← h1]; exact h
      exact (Manifold.isRegularValue_real_iff.1 hr₁ x hx1).2 hx

omit [IsManifold (𝓡∂ n) ∞ X] in
/-- An increasing affine change of the value keeps the critical points of a smooth function. -/
private theorem isCriticalPoint_affine_iff (hf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ f) {a b : ℝ}
    (ha : 0 < a) (x : X) :
    Manifold.IsCriticalPoint (𝓡∂ n) (fun x => a * f x + b) x ↔
      Manifold.IsCriticalPoint (𝓡∂ n) f x := by
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  exact Manifold.isCriticalPoint_postcomp_iff (g := fun s : ℝ => a * s + b)
    (hf.mdifferentiableAt (by simp)) (hd _).differentiableAt (by rw [(hd _).deriv]; exact ha.ne')

/-- An increasing affine change of the value carries a Morse function on a bordism to another. -/
private theorem isBordismMorseFunction_affine
    (h : Manifold.IsBordismMorseFunction m n θ₀ θ₁ f) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    Manifold.IsBordismMorseFunction m n θ₀ θ₁ fun x => a * f x + b := by
  obtain ⟨hB, hf, ⟨t₀, t₁, hlt, hr₀, hr₁, hmem, e0, e1⟩, hfin, hnd⟩ := h
  have hg : ContDiff ℝ ∞ fun s : ℝ => a * s + b := by fun_prop
  have hgf : ContMDiff (𝓡∂ n) 𝓘(ℝ, ℝ) ∞ fun x => a * f x + b := hg.contMDiff.comp hf
  have hcrit := isCriticalPoint_affine_iff (b := b) hf ha
  have hd (t : ℝ) : HasDerivAt (fun s : ℝ => a * s + b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).add_const b
  have hpre (t : ℝ) : (fun x => a * f x + b) ⁻¹' {a * t + b} = f ⁻¹' {t} := by
    ext x
    simp [ha.ne']
  have hreg {t : ℝ} (ht : Manifold.IsRegularValue (𝓡∂ n) 𝓘(ℝ, ℝ) f t) :
      Manifold.IsRegularValue (𝓡∂ n) 𝓘(ℝ, ℝ) (fun x => a * f x + b) (a * t + b) :=
    Manifold.isRegularValue_real_iff.2 fun p hp => ⟨hgf.mdifferentiableAt (by simp), fun hc =>
      (Manifold.isRegularValue_real_iff.1 ht p (by simpa [ha.ne'] using hp)).2 ((hcrit p).1 hc)⟩
  refine ⟨hB, hgf, ⟨a * t₀ + b, a * t₁ + b, by gcongr, hreg hr₀, hreg hr₁,
    fun x => ⟨add_le_add_left (mul_le_mul_of_nonneg_left (hmem x).1 ha.le) b,
      add_le_add_left (mul_le_mul_of_nonneg_left (hmem x).2 ha.le) b⟩, (hpre _).trans e0,
    (hpre _).trans e1⟩, ?_, fun x hx => ?_⟩
  · simpa only [hcrit] using hfin
  · exact (Manifold.isNondegenerateCriticalPointB_postcomp_iff (g := fun s : ℝ => a * s + b)
      ((hf x).of_le (by norm_cast)) (hg.of_le (by norm_cast)).contDiffAt
      (by rw [(hd _).deriv]; exact ha.ne')).2 (hnd x ((hcrit x).1 hx))

/-- The Morse functions of a bordism with distinct values at distinct critical points are exactly
the functions that an increasing affine change of the value carries to an adapted one. -/
theorem isBordismMorseFunction_and_injOn_iff (hB : Manifold.IsBordism m n θ₀ θ₁) :
    (Manifold.IsBordismMorseFunction m n θ₀ θ₁ f ∧
        InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ n) f x}) ↔
      ∃ a b : ℝ, 0 < a ∧
        Canon.IsAdaptedMorseFunction (𝓡∂ n) (fun x => a * f x + b) (range θ₀) (range θ₁) := by
  constructor
  · rintro ⟨h, hinj⟩
    obtain ⟨-, hf, ⟨t₀, t₁, hlt, -, -, hmem, e0, e1⟩, -⟩ := id h
    have hpos : 0 < t₁ - t₀ := sub_pos.2 hlt
    have ha : 0 < (t₁ - t₀)⁻¹ := inv_pos.2 hpos
    have hval (t : ℝ) : (t₁ - t₀)⁻¹ * t + -(t₀ * (t₁ - t₀)⁻¹) = (t - t₀) / (t₁ - t₀) := by ring
    refine ⟨(t₁ - t₀)⁻¹, -(t₀ * (t₁ - t₀)⁻¹), ha, (isAdaptedMorseFunction_iff hB).2
      ⟨isBordismMorseFunction_affine h ha _, fun x => ?_, ?_, ?_, fun x hx y hy hxy => ?_⟩⟩
    · rw [hval]
      exact ⟨div_nonneg (sub_nonneg.2 (hmem x).1) hpos.le,
        (div_le_one hpos).2 (sub_le_sub_right (hmem x).2 _)⟩
    · rw [← e0]
      ext x
      simp [hval, hpos.ne', sub_eq_zero]
    · rw [← e1]
      ext x
      simp [hval, div_eq_one_iff_eq hpos.ne']
    · exact hinj ((isCriticalPoint_affine_iff hf ha x).1 hx)
        ((isCriticalPoint_affine_iff hf ha y).1 hy) (by simpa [ha.ne', hpos.ne'] using hxy)
  · rintro ⟨a, b, ha, h⟩
    obtain ⟨h, -, -, -, hinj⟩ := (isAdaptedMorseFunction_iff hB).1 h
    have e : (fun x => a⁻¹ * (a * f x + b) + -(a⁻¹ * b)) = f := by
      funext x
      field_simp
      ring
    have hf := isBordismMorseFunction_affine h (inv_pos.2 ha) (-(a⁻¹ * b))
    rw [e] at hf
    refine ⟨hf, fun x hx y hy hxy => hinj ((isCriticalPoint_affine_iff hf.2.1 ha x).2 hx)
      ((isCriticalPoint_affine_iff hf.2.1 ha y).2 hy) (by simp [hxy])⟩

/-- The interval `[0, 1]` is a bordism from its end point `0` to its end point `1`. -/
private theorem isBordism_Icc :
    Manifold.IsBordism 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => (⊥ : Icc (0 : ℝ) 1))
      (fun _ : EuclideanSpace ℝ (Fin 0) => (⊤ : Icc (0 : ℝ) 1)) := by
  refine ⟨rfl, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨inferInstance, inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance, inferInstance⟩,
    ⟨contMDiff_const, fun a b _ => Subsingleton.elim a b,
      fun y => Manifold.injective_mfderiv_of_fin_zero _ _ y⟩,
    ⟨contMDiff_const, fun a b _ => Subsingleton.elim a b,
      fun y => Manifold.injective_mfderiv_of_fin_zero _ _ y⟩, ?_, ?_⟩
  · rw [range_const, range_const, disjoint_singleton]
    exact fun h => zero_ne_one (congrArg Subtype.val h)
  · rw [range_const, range_const]
    exact boundary_Icc

/-- On the interval `[0, 1]`, a bordism from a point to a point, the Morse function
`t ↦ ((4t - 1)(2t - 1))² (4t - 3)` takes the value `0` at the critical points `1/4` and `1/2`. So a
Morse function on a bordism need not have distinct critical values. -/
theorem exists_isBordismMorseFunction_not_injOn :
    ∃ f : Icc (0 : ℝ) 1 → ℝ,
      Manifold.IsBordismMorseFunction 0 1 (fun _ : EuclideanSpace ℝ (Fin 0) => ⊥)
        (fun _ : EuclideanSpace ℝ (Fin 0) => ⊤) f ∧
      ¬ InjOn f {x | Manifold.IsCriticalPoint (𝓡∂ 1) f x} := by
  let g : ℝ → ℝ := fun t => ((4 * t - 1) * (2 * t - 1)) ^ 2 * (4 * t - 3)
  have hsm : ContDiff ℝ ∞ g := by fun_prop
  have hdiff : Differentiable ℝ g := hsm.differentiable (by simp)
  have hl (a b t : ℝ) : HasDerivAt (fun t : ℝ => a * t - b) a t := by
    simpa using ((hasDerivAt_id t).const_mul a).sub_const b
  have hd (t : ℝ) : deriv g t =
      8 * ((4 * t - 1) * (2 * t - 1)) * (20 * t ^ 2 - 21 * t + 5) := by
    rw [((((hl 4 1 t).fun_mul (hl 2 1 t)).fun_pow 2).fun_mul (hl 4 3 t)).deriv]
    ring
  have hd2 (t : ℝ) : deriv (deriv g) t = 8 * ((16 * t - 6) * (20 * t ^ 2 - 21 * t + 5) +
      (4 * t - 1) * (2 * t - 1) * (40 * t - 21)) := by
    rw [funext hd, ((((hl 4 1 t).fun_mul (hl 2 1 t)).const_mul 8).fun_mul
      (((((hasDerivAt_id' t).fun_pow 2).const_mul 20).fun_sub
        ((hasDerivAt_id' t).const_mul 21)).add_const 5)).deriv]
    ring
  have hcrit {z : Icc (0 : ℝ) 1} :
      Manifold.IsCriticalPoint (𝓡∂ 1) (g ∘ Subtype.val) z ↔ deriv g z = 0 :=
    Manifold.isCriticalPoint_comp_subtypeVal_Icc_iff (hdiff _)
  have hzero {t : ℝ} (h : deriv g t = 0) :
      t = 1 / 4 ∨ t = 1 / 2 ∨ 20 * t ^ 2 - 21 * t + 5 = 0 := by
    rw [hd] at h
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left (by norm_num)) with h | h
      · exact Or.inl (by linarith)
      · exact Or.inr (Or.inl (by linarith))
    · exact Or.inr (Or.inr h)
  have hlow {t : ℝ} (h0 : 0 ≤ t) : -3 ≤ g t ∧ (g t = -3 → t = 0) := by
    have hpos : 0 < (16 * t ^ 2 - 18 * t + 5) ^ 2 + 12 * (t - 1) ^ 2 + 3 := by positivity
    have e : g t + 3 = t * ((16 * t ^ 2 - 18 * t + 5) ^ 2 + 12 * (t - 1) ^ 2 + 3) := by
      simp only [g]
      ring
    refine ⟨by linarith [mul_nonneg h0 hpos.le], fun h => ?_⟩
    exact (mul_eq_zero.1 (e.symm.trans (by linarith))).resolve_right hpos.ne'
  have hupp {t : ℝ} (h1 : t ≤ 1) : g t ≤ 9 ∧ (g t = 9 → t = 1) := by
    have hpos : 0 < (16 * t ^ 2 - 10 * t + 2) ^ 2 + 3 * (2 * t + 1) ^ 2 + 5 := by positivity
    have e : 9 - g t = (1 - t) * ((16 * t ^ 2 - 10 * t + 2) ^ 2 + 3 * (2 * t + 1) ^ 2 + 5) := by
      simp only [g]
      ring
    refine ⟨by linarith [mul_nonneg (sub_nonneg.2 h1) hpos.le], fun h => ?_⟩
    exact (sub_eq_zero.1 ((mul_eq_zero.1 (e.symm.trans (by linarith))).resolve_right hpos.ne')).symm
  have e0 : g 0 = -3 := by norm_num [g]
  have e1 : g 1 = 9 := by norm_num [g]
  refine ⟨g ∘ Subtype.val, ⟨isBordism_Icc, Manifold.contMDiff_comp_subtypeVal_Icc_of_contDiff hsm,
    ⟨-3, 9, by norm_num, ?_, ?_, fun z => ⟨(hlow z.2.1).1, (hupp z.2.2).1⟩, ?_, ?_⟩,
    ?_, fun z hz => ?_⟩, fun hinj => ?_⟩
  · refine (Manifold.isRegularValue_comp_subtypeVal_Icc_iff hdiff _).2 fun z hz => ?_
    rw [(hlow z.2.1).2 hz, hd]
    norm_num
  · refine (Manifold.isRegularValue_comp_subtypeVal_Icc_iff hdiff _).2 fun z hz => ?_
    rw [(hupp z.2.2).2 hz, hd]
    norm_num
  · rw [range_const]
    exact Subset.antisymm (fun z hz => Subtype.ext ((hlow z.2.1).2 hz))
      (singleton_subset_iff.2 e0)
  · rw [range_const]
    exact Subset.antisymm (fun z hz => Subtype.ext ((hupp z.2.2).2 hz))
      (singleton_subset_iff.2 e1)
  · have hroots : {t : ℝ | deriv g t = 0} ⊆
        {1 / 4, 1 / 2, (21 + √41) / 40, (21 - √41) / 40} := by
      intro t ht
      rcases hzero ht with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · have h41 : (40 * t - 21 - √41) * (40 * t - 21 + √41) = 0 := by
          linear_combination 80 * h - Real.sq_sqrt (show (0 : ℝ) ≤ 41 by norm_num)
        rcases mul_eq_zero.1 h41 with h | h
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by rw [mem_singleton_iff]; linarith)))
    refine Finite.subset (((toFinite _).subset hroots).preimage Subtype.val_injective.injOn) ?_
    exact fun z hz => hcrit.1 hz
  · have h0 := hcrit.1 hz
    have hz0 : (0 : ℝ) ≠ z := fun h => by rw [← h, hd] at h0; norm_num at h0
    have hz1 : (z : ℝ) ≠ 1 := fun h => by rw [h, hd] at h0; norm_num at h0
    refine (Manifold.isNondegenerateCriticalPoint_comp_subtypeVal_Icc_iff
      (Icc_isInteriorPoint_interior ⟨lt_of_le_of_ne z.2.1 hz0, lt_of_le_of_ne z.2.2 hz1⟩)
      (hsm.of_le (by norm_cast)).contDiffAt).2 ⟨h0, ?_⟩
    rw [hd2]
    rcases hzero h0 with h | h | h
    · rw [h]
      norm_num
    · rw [h]
      norm_num
    · rw [h, mul_zero, zero_add]
      refine mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) <;> intro h'
      · nlinarith
      · nlinarith
      · nlinarith
  · have h1 : Manifold.IsCriticalPoint (𝓡∂ 1) (g ∘ Subtype.val)
        (⟨1 / 4, by norm_num⟩ : Icc (0 : ℝ) 1) := hcrit.2 (by rw [hd]; norm_num)
    have h2 : Manifold.IsCriticalPoint (𝓡∂ 1) (g ∘ Subtype.val)
        (⟨1 / 2, by norm_num⟩ : Icc (0 : ℝ) 1) := hcrit.2 (by rw [hd]; norm_num)
    have := congrArg Subtype.val (hinj h1 h2 (by norm_num [g]))
    norm_num at this

end Published3.Links.BordismMorse
