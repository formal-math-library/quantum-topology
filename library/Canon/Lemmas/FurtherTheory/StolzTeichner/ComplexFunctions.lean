import Canon.FurtherTheory.StolzTeichner.CSManifold
import Canon.Lemmas.Analysis.Hadamard

/-!
# Complex valued smooth functions on an open set

The complex valued smooth functions on an open set `V` of `ℝ^p` are an algebra over `ℂ` with partial
derivatives, in which Hadamard's lemma holds at every point of `V`.

## Main definitions

* `FurtherTheory.smoothFunctions V`: the algebra.
* `FurtherTheory.partialDeriv i`: the partial derivatives.

## Main results

* `FurtherTheory.exists_eq_add_sum`: Hadamard's lemma.
-/

open TopologicalSpace Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory

variable {p : ℕ} {V : Opens (EuclideanSpace ℝ (Fin p))}

variable (V) in
/-- The complex valued smooth functions on an open set of `ℝ^p`. -/
def smoothFunctions : Subalgebra ℂ (V → ℂ) where
  carrier := {f | ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin p)) 𝓘(ℝ, ℂ) ∞ f}
  mul_mem' := contMDiff_mul_complex
  add_mem' hf hg := hf.add hg
  algebraMap_mem' _ := contMDiff_const

open Classical in
/-- The extension of a function on an open set by zero. -/
def extendZero (f : V → ℂ) (x : EuclideanSpace ℝ (Fin p)) : ℂ :=
  if h : x ∈ V then f ⟨x, h⟩ else 0

theorem extendZero_apply (f : V → ℂ) (x : V) : extendZero f x = f x :=
  dif_pos x.2

theorem extendZero_add (f g : V → ℂ) : extendZero (f + g) = extendZero f + extendZero g := by
  funext x
  by_cases h : x ∈ V <;> simp [extendZero, h]

theorem extendZero_mul (f g : V → ℂ) : extendZero (f * g) = extendZero f * extendZero g := by
  funext x
  by_cases h : x ∈ V <;> simp [extendZero, h]

theorem extendZero_smul (c : ℂ) (f : V → ℂ) : extendZero (c • f) = c • extendZero f := by
  funext x
  by_cases h : x ∈ V <;> simp [extendZero, h]

theorem mem_smoothFunctions {F : EuclideanSpace ℝ (Fin p) → ℂ}
    (hF : ∀ x ∈ V, ContDiffAt ℝ ∞ F x) : (fun x : V => F x) ∈ smoothFunctions V := fun x =>
  contMDiffAt_subtype_iff.2 (hF x x.2).contMDiffAt

theorem extendZero_eventuallyEq (F : EuclideanSpace ℝ (Fin p) → ℂ) (x : V) :
    extendZero (fun y : V => F y) =ᶠ[𝓝 x.1] F := by
  filter_upwards [V.2.mem_nhds x.2] with y hy
  exact extendZero_apply (fun y : V => F y) ⟨y, hy⟩

theorem contDiffAt_extendZero (f : smoothFunctions V) (x : V) :
    ContDiffAt ℝ ∞ (extendZero f.1) x := by
  have h := f.2 x
  rw [show f.1 = fun y : V => extendZero f.1 y from
    funext fun y => (extendZero_apply _ y).symm] at h
  exact (contMDiffAt_subtype_iff.1 h).contDiffAt

theorem differentiableAt_extendZero (f : smoothFunctions V) (x : V) :
    DifferentiableAt ℝ (extendZero f.1) x :=
  (contDiffAt_extendZero f x).differentiableAt (by simp)

/-- The coordinates. -/
def coordinate (i : Fin p) : smoothFunctions V :=
  ⟨fun x => ((x.1 i : ℝ) : ℂ), mem_smoothFunctions (F := fun x => ((x i : ℝ) : ℂ)) fun _ _ =>
    (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff).contDiffAt⟩

/-- The partial derivatives. -/
def partialDeriv (i : Fin p) : smoothFunctions V →ₗ[ℂ] smoothFunctions V where
  toFun f := ⟨fun x => fderiv ℝ (extendZero f.1) x (EuclideanSpace.single i 1),
    mem_smoothFunctions (F := fun x => fderiv ℝ (extendZero f.1) x (EuclideanSpace.single i 1))
      fun x hx => ((contDiffAt_extendZero f ⟨x, hx⟩).fderiv_right (by simp)).clm_apply
        contDiffAt_const⟩
  map_add' f g := Subtype.ext (funext fun x => by
    change fderiv ℝ (extendZero (f.1 + g.1)) x _ = _
    rw [extendZero_add, fderiv_add (differentiableAt_extendZero f x)
      (differentiableAt_extendZero g x)]
    rfl)
  map_smul' c f := Subtype.ext (funext fun x => by
    change fderiv ℝ (extendZero (c • f.1)) x _ = _
    rw [extendZero_smul, fderiv_const_smul (differentiableAt_extendZero f x)]
    rfl)

theorem partialDeriv_mul (i : Fin p) (f g : smoothFunctions V) :
    partialDeriv i (f * g) = partialDeriv i f * g + f * partialDeriv i g :=
  Subtype.ext (funext fun x => by
    change fderiv ℝ (extendZero (f.1 * g.1)) x _ = _
    rw [extendZero_mul, fderiv_mul (differentiableAt_extendZero f x)
      (differentiableAt_extendZero g x), extendZero_apply, extendZero_apply]
    exact (add_comm _ _).trans (congrArg (· + _) (mul_comm _ _)))

theorem partialDeriv_one (i : Fin p) : partialDeriv i (1 : smoothFunctions V) = 0 := by
  have := partialDeriv_mul i (1 : smoothFunctions V) 1
  rwa [mul_one, mul_one, one_mul, left_eq_add] at this

theorem partialDeriv_coordinate (i j : Fin p) :
    partialDeriv i (coordinate j : smoothFunctions V) = if i = j then 1 else 0 :=
  Subtype.ext (funext fun x => by
    change fderiv ℝ (extendZero fun y : V => ((y.1 j : ℝ) : ℂ)) x _ = _
    rw [(extendZero_eventuallyEq (fun y => ((y j : ℝ) : ℂ)) x).fderiv_eq, show
      (fun y : EuclideanSpace ℝ (Fin p) => ((y j : ℝ) : ℂ)) = Complex.ofRealCLM.comp
        (EuclideanSpace.proj j : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ) from rfl,
      ContinuousLinearMap.fderiv]
    rcases eq_or_ne i j with rfl | h
    · simp
    · simp [h, h.symm])

theorem sum_sub_mul_self (c x : EuclideanSpace ℝ (Fin p)) :
    ∑ i, (((x i : ℝ) : ℂ) - ((c i : ℝ) : ℂ)) * (((x i : ℝ) : ℂ) - ((c i : ℝ) : ℂ)) =
      ((‖x - c‖ ^ 2 : ℝ) : ℂ) := by
  rw [EuclideanSpace.norm_sq_eq, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.norm_eq_abs, sq_abs, PiLp.sub_apply, pow_two]
  push_cast
  rfl

/-- Hadamard's lemma for the complex valued functions on an open set. -/
theorem exists_eq_add_sum (f : smoothFunctions V) (c : V) :
    ∃ g : Fin p → smoothFunctions V, f = algebraMap ℂ _ (f.1 c) +
      ∑ i, (coordinate i - algebraMap ℂ _ ((c.1 i : ℝ) : ℂ)) * g i := by
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (V.2.mem_nhds c.2)
  let χ : ContDiffBump c.1 := ⟨δ / 2, δ, half_pos hδ, half_lt_self hδ⟩
  let F : EuclideanSpace ℝ (Fin p) → ℂ := fun x => χ x • extendZero f.1 x
  have hF : ContDiff ℝ ∞ F := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ V
    · exact χ.contDiff.contDiffAt.smul (contDiffAt_extendZero f ⟨x, hx⟩)
    · have hx' : x ∉ tsupport χ := fun h => hx (hball (χ.tsupport_eq ▸ h))
      refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx'] with y hy
      exact (congrArg (· • extendZero f.1 y) hy).trans (zero_smul ℝ _)
  have hF' : ContDiff ℝ ∞ fun t => F (t + c.1) := hF.comp (contDiff_id.add contDiff_const)
  let G : Fin p → EuclideanSpace ℝ (Fin p) → ℂ := fun i x =>
    Hadamard.meanFDeriv (fun t => F (t + c.1)) (x - c.1) (EuclideanSpace.single i 1)
  have hG : ∀ i, ContDiff ℝ ∞ (G i) := fun i =>
    ((Hadamard.contDiff_meanFDeriv hF').comp (contDiff_id.sub contDiff_const)).clm_apply
      contDiff_const
  let h : EuclideanSpace ℝ (Fin p) → ℂ := fun x =>
    ((‖x - c.1‖ ^ 2)⁻¹ * (1 - χ x)) • extendZero f.1 x
  have hh : ∀ x ∈ V, ContDiffAt ℝ ∞ h x := fun x hx => by
    by_cases hxc : x = c.1
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      rw [hxc]
      filter_upwards [χ.eventuallyEq_one] with y hy
      simp only [h, hy, Pi.one_apply, sub_self, mul_zero, zero_smul]
    · have hn : ContDiffAt ℝ ∞ (fun y => ‖y - c.1‖ ^ 2) x :=
        ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const)).contDiffAt
      exact ((hn.inv (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc)))).mul
        (contDiffAt_const.sub χ.contDiff.contDiffAt)).smul (contDiffAt_extendZero f ⟨x, hx⟩)
  have hi : ∀ i, ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin p) =>
      ((x i : ℝ) : ℂ) - ((c.1 i : ℝ) : ℂ) := fun i =>
    (Complex.ofRealCLM.contDiff.comp
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin p) →L[ℝ] ℝ).contDiff).sub contDiff_const
  have hFc : F c = f.1 c := by
    simp only [F, extendZero_apply, χ.eventuallyEq_one.eq_of_nhds, Pi.one_apply, one_smul]
  have hsum : ∀ x, ∑ i, (((x i : ℝ) : ℂ) - ((c.1 i : ℝ) : ℂ)) * G i x = F x - F c := fun x => by
    have hb : x - c.1 = ∑ i, (x i - c.1 i) • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    have := Hadamard.meanFDeriv_apply hF' (x - c.1)
    rw [sub_add_cancel, zero_add] at this
    rw [← this]
    conv_rhs => rw [hb]
    rw [map_sum, ← hb]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, Complex.real_smul, Complex.ofReal_sub]
  refine ⟨fun i => ⟨fun x => G i x + (((x.1 i : ℝ) : ℂ) - ((c.1 i : ℝ) : ℂ)) * h x,
    mem_smoothFunctions (F := fun x => G i x + (((x i : ℝ) : ℂ) - ((c.1 i : ℝ) : ℂ)) * h x)
      fun x hx => (hG i).contDiffAt.add ((hi i).contDiffAt.mul (hh x hx))⟩,
    Subtype.ext (funext fun x => ?_)⟩
  have hx : f.1 x = f.1 c + ∑ i, (((x.1 i : ℝ) : ℂ) - ((c.1 i : ℝ) : ℂ)) *
      (G i x + (((x.1 i : ℝ) : ℂ) - ((c.1 i : ℝ) : ℂ)) * h x) := by
    simp only [mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul, hsum,
      sum_sub_mul_self, hFc]
    have : ((‖x.1 - c.1‖ ^ 2 : ℝ) : ℂ) * h x = f.1 x - F x := by
      simp only [h, F, extendZero_apply]
      rw [← Complex.real_smul, smul_smul]
      by_cases hxc : x.1 = c.1
      · rw [hxc, χ.eventuallyEq_one.eq_of_nhds, Pi.one_apply, one_smul]
        simp
      · rw [mul_inv_cancel_left₀ (pow_ne_zero 2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hxc))),
          sub_smul, one_smul]
    rw [this]
    ring
  refine hx.trans ?_
  simp [coordinate]

end FurtherTheory
