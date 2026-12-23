/-
Averages of test functions over the group of a twist, and their covariant derivatives.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Average
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TwistedForms
import Canon.Lemmas.FurtherProofs.PropertyP.Linear.TwistedReducing

/-!
# Averages of test functions

The group of a twist acts by isometries on the values of functions and forms, and preserves those
with imaginary values.  Averaging a test function over the group commutes with the covariant
derivative of a connection.  So a twisted form is orthogonal to the covariant derivatives of all
test functions if it is orthogonal to those of the twisted ones with imaginary values.

## Main definitions

* `FurtherProofs.PropertyP.covForm e A φ`: the covariant derivative as a form.
* `FurtherProofs.PropertyP.IsTwistedTest I q φ`: twisted test functions with imaginary values.

## Main results

* `FurtherProofs.PropertyP.IsTwist.isIsometricAction_twistValue`,
  `FurtherProofs.PropertyP.IsTwist.isIsometricAction_twistForm`: the actions are isometric.
* `FurtherProofs.PropertyP.IsTwist.exists_isTwistedTest`: averages of test functions.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal RealInnerProductSpace
open Set Manifold MeasureTheory

noncomputable section

namespace FurtherProofs.PropertyP

/-- The inner product of square integrable functions is integrable. -/
theorem integrable_inner_of_memLp {X V : Type*} [MeasurableSpace X] {ν : Measure X}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] {f g : X → V} (hf : MemLp f 2 ν)
    (hg : MemLp g 2 ν) : Integrable (fun x => ⟪f x, g x⟫) ν :=
  (L2.integrable_inner (𝕜 := ℝ) (hf.toLp f) (hg.toLp g)).congr (by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x h1 h2
    rw [h1, h2])

theorem mem_orthogonal_one {v : ℍ[ℝ]} : v ∈ (ℝ ∙ (1 : ℍ[ℝ]))ᗮ ↔ v.re = 0 := by
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right, Quaternion.inner_def, one_mul,
    Quaternion.re_star]

/-- The orthogonal projection to the imaginary quaternions. -/
theorem starProjection_orthogonal_one (v : ℍ[ℝ]) :
    (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection v = v.im :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero (mem_orthogonal_one.2 (Quaternion.re_im v))
    fun w hw => by
      have h := mem_orthogonal_one.1 hw
      rw [Quaternion.sub_im_self, Quaternion.inner_def]
      simp [h]

/-- The orthogonal projection to the forms with imaginary values. -/
theorem starProjection_imaginaryForms (a : FormSpace) :
    imaginaryForms.starProjection a = WithLp.toLp 2 fun i => (a i).im :=
  Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (mem_imaginaryForms.2 fun i => Quaternion.re_im (a i)) fun w hw => by
      rw [PiLp.inner_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      have h : (w i).re = 0 := hw i
      show ⟪a i - (a i).im, w i⟫ = 0
      rw [Quaternion.sub_im_self, Quaternion.inner_def]
      simp [h]

variable {M G : Type*} [Group G] [MulAction G M] {q : G → ℍ[ℝ]}

section Action

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- Conjugation by the quaternions of a twist is an action. -/
theorem IsTwist.conj_mul (ht : IsTwist e q) (g h : G) (v : ℍ[ℝ]) :
    q (g * h) * v * (q (g * h))⁻¹ = q g * (q h * v * (q h)⁻¹) * (q g)⁻¹ := by
  rcases ht.mul g h with h1 | h1 <;>
  · rw [h1]
    simp only [mul_inv_rev, inv_neg, neg_mul, mul_neg, neg_neg, mul_assoc]

/-- **The action on values is isometric** and preserves the imaginary quaternions. -/
theorem IsTwist.isIsometricAction_twistValue (ht : IsTwist e q) :
    IsIsometricAction (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ where
  map_mul := ht.conj_mul
  norm_map g v := by simp [ht.norm_eq_one g]
  map_mem g v hv := by
    rw [mem_orthogonal_one] at hv ⊢
    rw [twistValue_apply, mul_assoc, re_mul_comm, mul_assoc, inv_mul_cancel₀ (ht.ne_zero g),
      mul_one, hv]

/-- **The action on the values of forms is isometric** and preserves those with imaginary values. -/
theorem IsTwist.isIsometricAction_twistForm {e : Fin 4 → (x : M) → TangentSpace I x}
    (ht : IsTwist e q) : IsIsometricAction (twistForm q) imaginaryForms where
  map_mul g h a := by
    ext i : 1
    exact ht.conj_mul g h (a i)
  norm_map := ht.norm_twistForm
  map_mem g a ha i := mem_orthogonal_one.1
    (ht.isIsometricAction_twistValue.map_mem g (a i) (mem_orthogonal_one.2 (ha i)))

end Action

section Average

variable [Fintype G] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] {r : G → V →L[ℝ] V} {V₀ : Submodule ℝ V}

omit [Fintype G] in
/-- An isometric action with the orthogonal projection. -/
theorem IsIsometricAction.isTwistedProjection (h : IsIsometricAction r V₀) :
    IsTwistedProjection r V₀.starProjection V₀ where
  one v := by
    have h1 := h.inv_apply_apply 1 v
    rwa [inv_one, ← h.map_mul, mul_one] at h1
  mul := h.map_mul
  mem := V₀.starProjection_apply_mem
  eq_self _ := V₀.starProjection_eq_self_iff.2
  smul_mem := h.map_mem

/-- The two forms of the average agree. -/
theorem average_starProjection (h : IsIsometricAction r V₀) (f : M → V) :
    average r V₀.starProjection f = twistAverage r V₀ f := by
  funext x
  simp only [average, twistAverage, h.starProjection_map]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {ι : Type*} {e : ι → (x : M) → TangentSpace I x}

/-- **Averages commute with covariant derivatives.** -/
theorem IsTwist.covDeriv_twistAverage (ht : IsTwist e q) {A : ι → M → ℍ[ℝ]}
    (hA : ∀ i, IsTwisted q (A i)) {ψ : M → ℍ[ℝ]} (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (i : ι) (x : M) :
    covDeriv e A (twistAverage (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ ψ) i x =
      twistAverage (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ (covDeriv e A ψ i) x := by
  have hr := ht.isIsometricAction_twistValue
  have h1 := ht.frameDeriv_average (r := twistValue q)
    (p := (ℝ ∙ (1 : ℍ[ℝ]))ᗮ.starProjection) hψ i x
  rw [average_starProjection hr, average_starProjection hr] at h1
  have h2 : ∀ a v : ℍ[ℝ], ⁅a, v.im⁆ = (⁅a, v⁆).im := fun a v => by
    ext <;> simp [Ring.lie_def] <;> ring
  have h3 : ∀ g : G, ⁅A i x, twistValue q g⁻¹ (ψ (g • x))⁆ =
      twistValue q g⁻¹ ⁅A i (g • x), ψ (g • x)⁆ := fun g => by
    have h4 := hA i g⁻¹ (g • x)
    rw [inv_smul_smul] at h4
    have h5 : ∀ X : ℍ[ℝ], (q g⁻¹)⁻¹ * (q g⁻¹ * X) = X := fun X => by
      rw [← mul_assoc, inv_mul_cancel₀ (ht.ne_zero _), one_mul]
    rw [h4]
    simp only [twistValue_apply, Ring.lie_def, mul_assoc, h5, mul_sub, sub_mul]
  rw [covDeriv, h1]
  simp only [twistAverage, covDeriv, starProjection_orthogonal_one, map_add,
    Finset.sum_add_distrib, smul_add, ← h3, ← h2]
  congr 1
  rw [Ring.lie_def, Finset.smul_sum, Finset.smul_sum, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Ring.lie_def, smul_sub, mul_smul_comm, smul_mul_assoc]

end Average

section Form

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {e : Fin 4 → (x : M) → TangentSpace I x}

variable (I) in
/-- A smooth twisted function with compact support and imaginary values. -/
structure IsTwistedTest (q : G → ℍ[ℝ]) (φ : M → ℍ[ℝ]) : Prop where
  contMDiff : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ
  hasCompactSupport : HasCompactSupport φ
  re_eq_zero (x : M) : (φ x).re = 0
  isTwisted : IsTwisted q φ

/-- The covariant derivative of a function as a form. -/
def covForm (e : Fin 4 → (x : M) → TangentSpace I x) (A : Fin 4 → M → ℍ[ℝ]) (φ : M → ℍ[ℝ])
    (x : M) : FormSpace :=
  WithLp.toLp 2 fun i => covDeriv e A φ i x

theorem covForm_apply (A : Fin 4 → M → ℍ[ℝ]) (φ : M → ℍ[ℝ]) (x : M) (i : Fin 4) :
    covForm e A φ x i = frameDeriv e i φ x + ⁅A i x, φ x⁆ := rfl

/-- Sums of test functions. -/
theorem IsTwistedTest.add {φ ψ : M → ℍ[ℝ]} (hφ : IsTwistedTest I q φ) (hψ : IsTwistedTest I q ψ) :
    IsTwistedTest I q (φ + ψ) where
  contMDiff := hφ.contMDiff.add hψ.contMDiff
  hasCompactSupport := hφ.hasCompactSupport.add hψ.hasCompactSupport
  re_eq_zero x := by
    rw [Pi.add_apply, Quaternion.re_add, hφ.re_eq_zero, hψ.re_eq_zero, add_zero]
  isTwisted := hφ.isTwisted.add hψ.isTwisted

/-- Multiples of test functions. -/
theorem IsTwistedTest.smul {φ : M → ℍ[ℝ]} (hφ : IsTwistedTest I q φ) (c : ℝ) :
    IsTwistedTest I q (c • φ) where
  contMDiff := (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contDiff.comp_contMDiff hφ.contMDiff
  hasCompactSupport := hφ.hasCompactSupport.smul_left (f := fun _ => c)
  re_eq_zero x := by rw [Pi.smul_apply, Quaternion.re_smul, hφ.re_eq_zero, smul_zero]
  isTwisted := hφ.isTwisted.smul (w := fun _ => c) fun _ _ => rfl

theorem covForm_add (A : Fin 4 → M → ℍ[ℝ]) {φ ψ : M → ℍ[ℝ]} (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) : covForm e A (φ + ψ) = covForm e A φ + covForm e A ψ := by
  funext x
  ext i : 1
  have h : frameDeriv e i (φ + ψ) x = frameDeriv e i φ x + frameDeriv e i ψ x :=
    frameDeriv_fun_add e i (hφ.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
  rw [Pi.add_apply, PiLp.add_apply, covForm_apply, covForm_apply, covForm_apply, h, Pi.add_apply,
    Ring.lie_def, Ring.lie_def, Ring.lie_def]
  noncomm_ring

theorem covForm_smul (A : Fin 4 → M → ℍ[ℝ]) {φ : M → ℍ[ℝ]} (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (c : ℝ) : covForm e A (c • φ) = c • covForm e A φ := by
  funext x
  ext i : 1
  have h : frameDeriv e i (c • φ) x = c • frameDeriv e i φ x :=
    frameDeriv_clm_apply e i (c • ContinuousLinearMap.id ℝ ℍ[ℝ]) (hφ.mdifferentiableAt (by simp))
  rw [Pi.smul_apply, PiLp.smul_apply, covForm_apply, covForm_apply, h, Pi.smul_apply, smul_add,
    Ring.lie_def, Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]

/-- The covariant derivative of a twisted test function is a twisted form. -/
theorem IsTwistedTest.isCarried_covForm {φ : M → ℍ[ℝ]} (hφ : IsTwistedTest I q φ)
    (ht : IsTwist e q) {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, IsTwisted q (A i)) :
    IsCarried (twistForm q) imaginaryForms (covForm e A φ) where
  mem x i := by
    have h1 : (frameDeriv e i φ x).re = 0 := by
      have h2 : (fun y => innerSL ℝ (1 : ℍ[ℝ]) (φ y)) = fun _ => (0 : ℝ) := funext fun y => by
        rw [innerSL_apply_apply]
        exact Submodule.mem_orthogonal_singleton_iff_inner_right.1
          (mem_orthogonal_one.2 (hφ.re_eq_zero y))
      have h3 := frameDeriv_clm_apply e i (innerSL ℝ (1 : ℍ[ℝ]))
        (hφ.contMDiff.mdifferentiableAt (x := x) (by simp))
      rw [h2, frameDeriv_fun_const, innerSL_apply_apply] at h3
      exact mem_orthogonal_one.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.2 h3.symm)
    rw [covForm_apply, Quaternion.re_add, h1, Ring.lie_def, Quaternion.re_sub, re_mul_comm,
      sub_self, add_zero]
  smul g x := by
    ext i : 1
    exact ((hφ.isTwisted.frameDeriv ht (hφ.contMDiff.mdifferentiable (by simp)) i).add
      ((hA i).lie ht.ne_zero hφ.isTwisted)) g x

theorem hasCompactSupport_covForm [T2Space M] (A : Fin 4 → M → ℍ[ℝ]) {φ : M → ℍ[ℝ]}
    (hφ : HasCompactSupport φ) : HasCompactSupport (covForm e A φ) :=
  HasCompactSupport.intro hφ fun x hx => by
    ext i : 1
    rw [covForm_apply, frameDeriv_eq_zero_of_notMem_tsupport e i hx,
      image_eq_zero_of_notMem_tsupport hx, Ring.lie_def, mul_zero, zero_mul, sub_zero, add_zero]
    rfl

variable [IsManifold I ∞ M]

theorem continuous_covForm (he : IsLocalFrameOn I E ∞ e univ)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : ∀ i, Continuous (A i)) {φ : M → ℍ[ℝ]}
    (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ) : Continuous (covForm e A φ) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => (continuous_frameDeriv
    (contMDiff_totalSpace_of_isLocalFrameOn he i).continuous hφ (by simp)).add
      (((hA i).mul hφ.continuous).sub (hφ.continuous.mul (hA i))))

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [SigmaCompactSpace M] [T2Space M]

omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem memLp_covForm (he : IsLocalFrameOn I E ∞ e univ) {A : Fin 4 → M → ℍ[ℝ]}
    (hA : ∀ i, Continuous (A i)) {φ : M → ℍ[ℝ]} (hφ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ φ)
    (hφc : HasCompactSupport φ) (p : ℝ≥0∞) : MemLp (covForm e A φ) p (frameVolume e) := by
  have := isLocallyFiniteMeasure_frameVolume he
  exact (continuous_covForm he hA hφ).memLp_of_hasCompactSupport (hasCompactSupport_covForm A hφc)

variable [Fintype G]

/-- **Twisted forms do not see the difference between a test function and its average.** -/
theorem IsTwist.exists_isTwistedTest (ht : IsTwist e q) (he : IsLocalFrameOn I E ∞ e univ)
    {A : Fin 4 → M → ℍ[ℝ]} (hA : IsConnection I q A) {ψ : M → ℍ[ℝ]}
    (hψ : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (hψc : HasCompactSupport ψ) :
    ∃ φ : M → ℍ[ℝ], IsTwistedTest I q φ ∧ ∀ b : M → FormSpace,
      IsCarried (twistForm q) imaginaryForms b → MemLp b 2 (frameVolume e) →
        ∫ x, ⟪b x, covForm e A φ x⟫ ∂frameVolume e =
          ∫ x, ⟪b x, covForm e A ψ x⟫ ∂frameVolume e := by
  have hr := ht.isIsometricAction_twistValue
  have hcar := isCarried_twistAverage (M := M) hr ψ
  have hav := average_starProjection hr ψ
  refine ⟨twistAverage (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ ψ, ⟨hav ▸ ht.contMDiff_average hψ,
    hav ▸ ht.hasCompactSupport_average hψc, fun x => mem_orthogonal_one.1 (hcar.mem x), hcar.smul⟩,
    fun b hb hb2 => ?_⟩
  have h1 : covForm e A (twistAverage (twistValue q) (ℝ ∙ (1 : ℍ[ℝ]))ᗮ ψ) =
      twistAverage (twistForm q) imaginaryForms (covForm e A ψ) := by
    funext x
    ext i : 1
    refine (ht.covDeriv_twistAverage (fun i => (hA i).2.2) hψ i x).trans ?_
    exact (twistAverage_map (L := PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 4 => ℍ[ℝ]) i)
      (s := twistValue q) (W₀ := (ℝ ∙ (1 : ℍ[ℝ]))ᗮ) (fun g v => rfl) (fun v => by
        rw [starProjection_imaginaryForms, starProjection_orthogonal_one]
        rfl) (covForm e A ψ) x).symm
  have h2 := ht.integral_inner_twistAverage ht.isIsometricAction_twistForm hb
    (integrable_inner_of_memLp (memLp_covForm he (fun i => (hA i).1.continuous) hψ hψc 2) hb2)
  rw [h1]
  simpa only [real_inner_comm] using h2

end Form

end FurtherProofs.PropertyP
