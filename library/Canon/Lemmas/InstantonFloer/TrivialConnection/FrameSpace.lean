import Canon.Lemmas.InstantonFloer.Divergence
import Canon.Lemmas.InstantonFloer.Gauge
import Canon.Lemmas.InstantonFloer.GreatHopf
import Canon.Lemmas.InstantonFloer.NonRegular
import Canon.Lemmas.InstantonFloer.TrivialConnection.FrameAlgebra
import Canon.Lemmas.InstantonFloer.TrivialConnection.TestSpace
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Spaces of functions on the 3-sphere that the frame preserves

The restrictions to the sphere of the polynomials of a given degree form a space of finite dimension
that the derivatives along the left-invariant frame preserve.  On pairs of a function and a 1-form
in such a space the operator `K₀ + Z` is symmetric, so that each pair is a sum of eigenvectors.

## Main definitions

* `SingularInstanton.TrivialConnection.IsFrameSpace`: the spaces with these properties.

## Main results

* `SingularInstanton.TrivialConnection.IsFrameSpace.symbol_induction`: what holds for the
  eigenvectors of `K₀ + Z` holds for all pairs.
* `SingularInstanton.TrivialConnection.IsFrameSpace.mul`: products of functions in such spaces.
-/

open scoped Quaternion ContDiff RealInnerProductSpace
open MeasureTheory Metric

noncomputable section

namespace SingularInstanton.TrivialConnection

/-- A property that is additive and holds for the eigenvectors of a symmetric operator of a finite
dimensional space holds for all vectors. -/
theorem eigenvector_induction {M : Type*} [AddCommGroup M] [Module ℝ M]
    [Module.Finite ℝ M] (c : InnerProductSpace.Core ℝ M) {T : M →ₗ[ℝ] M}
    (hT : ∀ x y, c.inner (T x) y = c.inner x (T y)) {P : M → Prop} (h0 : P 0)
    (hadd : ∀ x y, P x → P y → P (x + y)) (heig : ∀ (μ : ℝ) (x : M), T x = μ • x → P x) (x : M) :
    P x := by
  let i1 : NormedAddCommGroup M := @InnerProductSpace.Core.toNormedAddCommGroup ℝ M _ _ _ c
  let i2 : InnerProductSpace ℝ M := InnerProductSpace.ofCore c.toCore
  have hs : T.IsSymmetric := hT
  have hx := (hs.eigenvectorBasis rfl).sum_repr x
  rw [← hx]
  refine Finset.sum_induction _ P hadd h0 fun i _ => heig (hs.eigenvalues rfl i) _ ?_
  rw [map_smul, hs.apply_eigenvectorBasis, smul_comm]
  rfl

/-- A space of finite dimension of functions on the sphere, smooth there, that the derivatives along
the left-invariant frame preserve. -/
structure IsFrameSpace (W : Submodule ℝ (ℍ[ℝ] → ℝ)) : Prop where
  finite : Module.Finite ℝ W
  smoothOn : ∀ f ∈ W, SmoothOn f (sphere 0 1)
  eq_zero : ∀ f ∈ W, ∀ x : ℍ[ℝ], ‖x‖ ≠ 1 → f x = 0
  frameDeriv_mem : ∀ a, ∀ f ∈ W, frameDeriv a f ∈ W

namespace IsFrameSpace

variable {W : Submodule ℝ (ℍ[ℝ] → ℝ)} (h : IsFrameSpace W)

/-- The inner product of `L²` on the sphere. -/
@[instance_reducible]
def core : InnerProductSpace.Core ℝ W where
  inner f g := sphereIntegral fun x => f.1 x * g.1 x
  conj_inner_symm f g := by
    simp only [mul_comm, conj_trivial]
  re_inner_nonneg f := integral_nonneg fun p => mul_self_nonneg _
  add_left f g k := by
    have hi := fun f g : W => integrable_comp_toQuaternion
      (((h.smoothOn f f.2).continuousOn subset_rfl).mul
        ((h.smoothOn g g.2).continuousOn subset_rfl))
    refine Eq.trans ?_ (integral_add (hi f k) (hi g k))
    simp only [sphereIntegral, Submodule.coe_add, Pi.add_apply, add_mul]
  smul_left f g c := by
    simp only [sphereIntegral, conj_trivial, ← integral_const_mul, Submodule.coe_smul,
      Pi.smul_apply, smul_eq_mul, mul_assoc]
  definite f hf := by
    have hc := (h.smoothOn f f.2).continuousOn subset_rfl
    refine Subtype.ext (funext fun x => ?_)
    by_cases hx : ‖x‖ = 1
    · exact mul_self_eq_zero.1 (eq_zero_of_sphere_integral_eq_zero (hc.mul hc)
        (fun x _ => mul_self_nonneg _) hf hx)
    · exact h.eq_zero f f.2 x hx

/-- The derivative along the frame. -/
def deriv (a : Fin 3) : W →ₗ[ℝ] W where
  toFun f := ⟨frameDeriv a f.1, h.frameDeriv_mem a f f.2⟩
  map_add' f g := Subtype.ext <| funext fun x => by
    by_cases hx : ‖x‖ = 1
    · have h1 := hasDerivAt_comp_frameCurve_of_smoothOn (h.smoothOn f f.2) a hx 0
      have h2 := hasDerivAt_comp_frameCurve_of_smoothOn (h.smoothOn g g.2) a hx 0
      have h3 := (h1.add h2).deriv
      rwa [frameCurve_zero] at h3
    · rw [h.eq_zero _ (Subtype.prop _) x hx, h.eq_zero _ (Subtype.prop _) x hx]
  map_smul' c f := Subtype.ext <| funext fun x => by
    by_cases hx : ‖x‖ = 1
    · have h1 := hasDerivAt_comp_frameCurve_of_smoothOn (h.smoothOn f f.2) a hx 0
      have h3 := (h1.const_smul c).deriv
      rwa [frameCurve_zero] at h3
    · rw [h.eq_zero _ (Subtype.prop _) x hx, h.eq_zero _ (Subtype.prop _) x hx]

/-- The derivatives are antisymmetric in `L²` and have the commutators of the frame. -/
theorem isFrameAction : IsFrameAction h.core.toCore h.deriv where
  antisymm a f g := by
    have hf := h.smoothOn f f.2
    have hg := h.smoothOn g g.2
    have hs : SmoothOn (fun x => f.1 x * g.1 x) (sphere 0 1) := ContDiffOn.mul hf hg
    have h1 := sphereIntegral_frameDeriv hs a
    have i1 := integrable_comp_toQuaternion (((h.smoothOn _ (h.deriv a f).2).continuousOn
      subset_rfl).mul (hg.continuousOn subset_rfl))
    have i2 := integrable_comp_toQuaternion ((hf.continuousOn subset_rfl).mul
      ((h.smoothOn _ (h.deriv a g).2).continuousOn subset_rfl))
    refine eq_neg_of_add_eq_zero_left ((integral_add i1 i2).symm.trans (Eq.trans ?_ h1))
    refine integral_congr_ae (.of_forall fun p => ?_)
    have hp := mem_sphere_zero_iff_norm.1 (toQuaternion_mem_sphere p)
    have h3 := ((hasDerivAt_comp_frameCurve_of_smoothOn hf a hp 0).mul
      (hasDerivAt_comp_frameCurve_of_smoothOn hg a hp 0)).deriv
    rw [frameCurve_zero] at h3
    exact h3.symm
  comm a f := Subtype.ext <| funext fun x => by
    by_cases hx : ‖x‖ = 1
    · exact frameDeriv_comm_of_smoothOn (h.smoothOn f f.2) a hx
    · rw [h.eq_zero _ (Subtype.prop _) x hx, h.eq_zero _ (Subtype.prop _) x hx]

/-- An additive property holds for all pairs of a function and a 1-form if it holds for the
eigenvectors of `K₀ + Z` with an eigenvalue that is not zero. -/
theorem symbol_induction {δ z₀ : ℝ} {z : Fin 3 → ℝ} (h0 : 0 < δ) (h3 : δ < 3 / 2)
    (hz₀ : |3 / 2 + z₀| ≤ 3 / 2 - δ) (hz : ∀ a, |3 / 2 + z a| ≤ 3 / 2 - δ)
    {P : W × (Fin 3 → W) → Prop} (hP : P 0) (hadd : ∀ p q, P p → P q → P (p + q))
    (heig : ∀ (μ : ℝ) p, μ ≠ 0 → frameSymbol h.deriv z₀ z p = μ • p → P p) (p : W × (Fin 3 → W)) :
    P p := by
  have := h.finite
  have hd : ∀ p, (pairCore h.core.toCore).inner p p = 0 → p = 0 := fun p hp => by
    have h1 := h.core.re_inner_nonneg p.1
    have h2 := fun a => h.core.re_inner_nonneg (p.2 a)
    obtain ⟨h3, h4⟩ := (add_eq_zero_iff_of_nonneg h1 (Finset.sum_nonneg fun a _ => h2 a)).1 hp
    exact Prod.ext (h.core.definite _ h3) (funext fun a => h.core.definite _
      ((Finset.sum_eq_zero_iff_of_nonneg fun a _ => h2 a).1 h4 a (Finset.mem_univ a)))
  refine eigenvector_induction { pairCore h.core.toCore with definite := hd }
    (h.isFrameAction.inner_frameSymbol z₀ z) hP hadd (fun μ p hp => ?_) p
  rcases eq_or_ne μ 0 with rfl | hμ
  · have hl : ∀ f, h.core.inner 0 f = 0 := fun f => by simpa using h.core.smul_left 0 f 0
    have hr : ∀ f, h.core.inner f 0 = 0 := fun f => by
      simpa [hl] using (h.core.conj_inner_symm f 0).symm
    have h1 := h.isFrameAction.le_inner (τ := 0)
      (fun f g => (hl g).trans (neg_eq_zero.2 (hr f)).symm) (fun a f => (map_zero _).symm) h0.le h3
      hz₀ hz (p := p) (q := 0) (by rw [hp, zero_smul, add_zero]; rfl)
    have h2 : (pairCore h.core.toCore).inner (0 : W × (Fin 3 → W)) 0 = 0 := by
      simpa using (pairCore h.core.toCore).smul_left 0 0 0
    rw [h2] at h1
    exact hd p (le_antisymm (nonpos_of_mul_nonpos_right h1 (by positivity))
      ((pairCore h.core.toCore).re_inner_nonneg p)) ▸ hP
  · exact heig μ p hμ hp

end IsFrameSpace

/-- The derivatives of a function that vanishes off the sphere vanish off the sphere. -/
theorem frameDeriv_eq_zero {f : ℍ[ℝ] → ℝ} (hf : ∀ x, ‖x‖ ≠ 1 → f x = 0) (a : Fin 3) {x : ℍ[ℝ]}
    (hx : ‖x‖ ≠ 1) : frameDeriv a f x = 0 := by
  have h := fun s => hf _ ((norm_frameCurve a x s).trans_ne hx)
  simp only [frameDeriv, h, deriv_const]

/-- The derivative of a sum at points of the sphere. -/
theorem frameDeriv_add_of_smoothOn {f g : ℍ[ℝ] → ℝ} (hf : SmoothOn f (sphere 0 1))
    (hg : SmoothOn g (sphere 0 1)) (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv a (f + g) x = frameDeriv a f x + frameDeriv a g x := by
  have h := ((hasDerivAt_comp_frameCurve_of_smoothOn hf a hx 0).add
    (hasDerivAt_comp_frameCurve_of_smoothOn hg a hx 0)).deriv
  rwa [frameCurve_zero] at h

/-- The derivative of a product at points of the sphere. -/
theorem frameDeriv_mul_of_smoothOn {f g : ℍ[ℝ] → ℝ} (hf : SmoothOn f (sphere 0 1))
    (hg : SmoothOn g (sphere 0 1)) (a : Fin 3) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    frameDeriv a (f * g) x = frameDeriv a f x * g x + f x * frameDeriv a g x := by
  have h := ((hasDerivAt_comp_frameCurve_of_smoothOn hf a hx 0).mul
    (hasDerivAt_comp_frameCurve_of_smoothOn hg a hx 0)).deriv
  rwa [frameCurve_zero] at h

/-- The products of the functions of two such spaces span such a space. -/
theorem IsFrameSpace.mul {W W' : Submodule ℝ (ℍ[ℝ] → ℝ)} (h : IsFrameSpace W)
    (h' : IsFrameSpace W') : IsFrameSpace (W * W') := by
  have key : ∀ f ∈ W * W', SmoothOn f (sphere 0 1) ∧ (∀ x : ℍ[ℝ], ‖x‖ ≠ 1 → f x = 0) ∧
      ∀ a, frameDeriv a f ∈ W * W' := fun f hf => by
    refine Submodule.mul_induction_on hf (fun f hf g hg => ?_) fun f g hf hg => ?_
    · refine ⟨ContDiffOn.mul (h.smoothOn f hf) (h'.smoothOn g hg), fun x hx => ?_, fun a => ?_⟩
      · rw [Pi.mul_apply, h.eq_zero f hf x hx, zero_mul]
      · have e : frameDeriv a (f * g) = frameDeriv a f * g + f * frameDeriv a g := by
          funext x
          by_cases hx : ‖x‖ = 1
          · exact frameDeriv_mul_of_smoothOn (h.smoothOn f hf) (h'.smoothOn g hg) a hx
          · rw [frameDeriv_eq_zero (fun x hx => by rw [Pi.mul_apply, h.eq_zero f hf x hx, zero_mul])
              a hx, Pi.add_apply, Pi.mul_apply, Pi.mul_apply, h.eq_zero f hf x hx,
              h'.eq_zero g hg x hx, zero_mul, mul_zero, add_zero]
        exact e ▸ add_mem (Submodule.mul_mem_mul (h.frameDeriv_mem a f hf) hg)
          (Submodule.mul_mem_mul hf (h'.frameDeriv_mem a g hg))
    · have h0 : ∀ x : ℍ[ℝ], ‖x‖ ≠ 1 → (f + g) x = 0 := fun x hx => by
        rw [Pi.add_apply, hf.2.1 x hx, hg.2.1 x hx, add_zero]
      refine ⟨ContDiffOn.add hf.1 hg.1, h0, fun a => ?_⟩
      have e : frameDeriv a (f + g) = frameDeriv a f + frameDeriv a g := funext fun x => by
        by_cases hx : ‖x‖ = 1
        · exact frameDeriv_add_of_smoothOn hf.1 hg.1 a hx
        · rw [frameDeriv_eq_zero h0 a hx, Pi.add_apply, frameDeriv_eq_zero hf.2.1 a hx,
            frameDeriv_eq_zero hg.2.1 a hx, add_zero]
      exact e ▸ add_mem (hf.2.2 a) (hg.2.2 a)
  exact ⟨Module.Finite.iff_fg.2 ((Module.Finite.iff_fg.1 h.finite).mul
    (Module.Finite.iff_fg.1 h'.finite)), fun f hf => (key f hf).1, fun f hf => (key f hf).2.1,
    fun a f hf => (key f hf).2.2 a⟩

open Classical in
/-- The restrictions to the sphere of the functions `x ↦ c + ⟪v, x⟫`. -/
def affineOnSphere : ℝ × ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] → ℝ where
  toFun c x := if ‖x‖ = 1 then c.1 + ⟪c.2, x⟫ else 0
  map_add' c d := funext fun x => by
    by_cases hx : ‖x‖ = 1 <;> simp [hx, inner_add_left]
    ring
  map_smul' r c := funext fun x => by
    by_cases hx : ‖x‖ = 1 <;> simp [hx, inner_smul_left, mul_add]

/-- The values on the sphere. -/
theorem affineOnSphere_apply (c : ℝ × ℍ[ℝ]) {x : ℍ[ℝ]} (hx : ‖x‖ = 1) :
    affineOnSphere c x = c.1 + ⟪c.2, x⟫ := if_pos hx

/-- The derivatives along the frame preserve the space of these functions. -/
theorem isFrameSpace_affineOnSphere : IsFrameSpace (LinearMap.range affineOnSphere) where
  finite := inferInstance
  smoothOn := by
    rintro f ⟨c, rfl⟩
    exact (SmoothOn.of_contDiff (f := fun x => c.1 + ⟪c.2, x⟫)
      (contDiff_const.add (contDiff_const.inner ℝ contDiff_id)) subset_rfl).congr fun x hx =>
        affineOnSphere_apply c (mem_sphere_zero_iff_norm.1 hx)
  eq_zero := by
    rintro f ⟨c, rfl⟩ x hx
    exact if_neg hx
  frameDeriv_mem a := by
    rintro f ⟨c, rfl⟩
    refine ⟨(0, -(c.2 * imUnit a)), funext fun x => ?_⟩
    by_cases hx : ‖x‖ = 1
    · rw [frameDeriv_congr_sphere a (g := fun x => c.1 + ⟪c.2, x⟫)
        (fun y hy => affineOnSphere_apply c hy) hx, affineOnSphere_apply _ hx, zero_add]
      refine Eq.trans ?_ (frameDeriv_eq_of_hasFDerivAt a
        ((innerSL ℝ c.2).hasFDerivAt.const_add c.1)).symm
      rw [innerSL_apply_apply, Quaternion.inner_def, Quaternion.inner_def, star_mul, star_imUnit,
        neg_mul, neg_mul, mul_neg, mul_assoc]
    · exact (if_neg hx).trans (frameDeriv_eq_zero (fun x hx => if_neg hx) a hx).symm

end SingularInstanton.TrivialConnection
