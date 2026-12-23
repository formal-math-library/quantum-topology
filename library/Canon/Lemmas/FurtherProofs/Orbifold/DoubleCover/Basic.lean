/-
The double cover of the 3-sphere which is branched along the zeros of a function.
-/
import Canon.InstantonFloer.Orbifold
import Canon.Lemmas.InstantonFloer.LeftInvariant
import Canon.Lemmas.InstantonFloer.TangentField
import Canon.Lemmas.Manifold.SubmersiveLevelSetMaps

/-!
# Branched double covers of the 3-sphere

A smooth complex function `ζ` on the 3-sphere of unit quaternions with simple zeros has a square
root on the double cover of the sphere which is branched along the zeros.  The double cover consists
of the pairs of a point `x` and a number `w` with `w ^ 2 = ζ x`, and it is a closed manifold.

## Main definitions

* `FurtherProofs.Orbifold.SimpleFunction`: the functions `ζ`.
* `FurtherProofs.Orbifold.DoubleCover ζ`: the double cover.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace ComplexConjugate Topology
open Set Metric Module SingularInstanton

noncomputable section

namespace FurtherProofs.Orbifold

/-- A smooth complex function on the 3-sphere of unit quaternions with simple zeros: at each zero
two of its derivatives along the left-invariant frame are linearly independent over the reals. -/
structure SimpleFunction where
  /-- The function. -/
  toFun : ℍ[ℝ] → ℂ
  smoothOn : SmoothOn toFun (sphere 0 1)
  exists_im_ne_zero {x : ℍ[ℝ]} : ‖x‖ = 1 → toFun x = 0 →
    ∃ a b, (frameDeriv a toFun x * conj (frameDeriv b toFun x)).im ≠ 0

/-- A defining function of a link has simple zeros. -/
def _root_.SingularInstanton.IsDefiningFunction.simpleFunction {n : ℕ}
    {Γ : ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} {ζ : ℍ[ℝ] → ℂ}
    (h : IsDefiningFunction Γ ζ) : SimpleFunction where
  toFun := ζ
  smoothOn := h.1
  exists_im_ne_zero hx h0 := by
    obtain ⟨i, t, rfl⟩ := (h.2.1 _ hx).1 h0
    exact h.2.2 i t

/-- A complex number as a combination of two others. -/
theorem im_smul_sub (p q z : ℂ) :
    (z * conj q).im • p - (z * conj p).im • q = (p * conj q).im • z := by
  refine Complex.ext ?_ ?_ <;> simp <;> ring

namespace SimpleFunction

variable (ζ : SimpleFunction)

/-- A smooth function on the quaternions which agrees with `ζ` on the sphere. -/
def extension (x : ℍ[ℝ]) : ℂ :=
  Real.smoothTransition (4 * ‖x‖ ^ 2 - 1) • ζ.toFun (‖x‖⁻¹ • x)

theorem extension_apply {x : ℍ[ℝ]} (hx : ‖x‖ = 1) : ζ.extension x = ζ.toFun x := by
  rw [extension, hx, Real.smoothTransition.one_of_one_le (by norm_num), inv_one, one_smul, one_smul]

theorem contDiff_extension : ContDiff ℝ ∞ ζ.extension := by
  refine contDiff_iff_contDiffAt.2 fun x => ?_
  by_cases hx : x = 0
  · subst hx
    refine contDiffAt_const (c := (0 : ℂ)) |>.congr_of_eventuallyEq ?_
    filter_upwards [ball_mem_nhds (0 : ℍ[ℝ]) (show (0 : ℝ) < 1 / 2 by norm_num)] with y hy
    have h := mem_ball_zero_iff.1 hy
    rw [extension, Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg y]), zero_smul]
  · have h1 : ContDiffAt ℝ ∞ (fun y : ℍ[ℝ] => ζ.toFun (‖y‖⁻¹ • y)) x := by
      refine (ContDiffOn.contDiffAt ζ.smoothOn ?_)
      filter_upwards [isOpen_ne.mem_nhds hx] with y hy
      exact mem_sphere_zero_iff_norm.2 (norm_inv_norm_smul hy)
    exact ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub
      contDiff_const)).contDiffAt).smul h1

theorem fderiv_extension {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (a : Fin 3) :
    fderiv ℝ ζ.extension x (x * imUnit a) = frameDeriv a ζ.toFun x := by
  rw [← frameDeriv_eq_of_hasFDerivAt a
    (ζ.contDiff_extension.differentiable (by simp) x).hasFDerivAt]
  exact frameDeriv_congr_sphere a (fun y hy => ζ.extension_apply hy) hx

/-- At a zero the derivatives along the frame span the complex numbers. -/
theorem exists_sum_frameDeriv_eq {x : ℍ[ℝ]} (hx : ‖x‖ = 1) (h0 : ζ.toFun x = 0) (z : ℂ) :
    ∃ c : Fin 3 → ℝ, ∑ a, c a • frameDeriv a ζ.toFun x = z := by
  obtain ⟨a, b, hab⟩ := ζ.exists_im_ne_zero hx h0
  have h := im_smul_sub (frameDeriv a ζ.toFun x) (frameDeriv b ζ.toFun x) z
  set r := (frameDeriv a ζ.toFun x * conj (frameDeriv b ζ.toFun x)).im
  refine ⟨Pi.single a (r⁻¹ * (z * conj (frameDeriv b ζ.toFun x)).im) -
    Pi.single b (r⁻¹ * (z * conj (frameDeriv a ζ.toFun x)).im), ?_⟩
  simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, Pi.single_apply, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [mul_smul, mul_smul, ← smul_sub, h, smul_smul, inv_mul_cancel₀ hab, one_smul]

/-- The equations of the double cover. -/
def equation (p : ℍ[ℝ] × ℂ) : ℝ × ℂ := (‖p.1‖ ^ 2 - 1, p.2 ^ 2 - ζ.extension p.1)

/-- The points of the double cover. -/
def rootSet : Set (ℍ[ℝ] × ℂ) := {p | ‖p.1‖ = 1 ∧ p.2 ^ 2 = ζ.toFun p.1}

theorem finrank_equation : finrank ℝ (ℍ[ℝ] × ℂ) = 3 + finrank ℝ (ℝ × ℂ) := by
  simp [Complex.finrank_real_complex, Quaternion.finrank_eq_four]

theorem hasFDerivAt_equation (p : ℍ[ℝ] × ℂ) : HasFDerivAt ζ.equation
    (((2 • innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℂ)).prod
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ -
        (fderiv ℝ ζ.extension p.1).comp (ContinuousLinearMap.fst ℝ ℍ[ℝ] ℂ))) p := by
  have h1 : HasFDerivAt (fun q : ℍ[ℝ] × ℂ => q.2 ^ 2)
      ((2 * p.2) • ContinuousLinearMap.snd ℝ ℍ[ℝ] ℂ) p :=
    (((hasDerivAt_pow 2 p.2).hasFDerivAt.restrictScalars ℝ).comp p
      (hasFDerivAt_snd (p := p))).congr_fderiv (by ext v <;> simp [mul_comm])
  exact ((hasFDerivAt_fst (p := p)).norm_sq.sub_const 1).prodMk
    (h1.sub ((ζ.contDiff_extension.differentiable (by simp) p.1).hasFDerivAt.comp p
      (hasFDerivAt_fst (p := p))))

/-- **The double cover is cut out transversally.** -/
theorem isSubmersiveLevelSet : Manifold.IsSubmersiveLevelSet ζ.rootSet ζ.equation where
  mem_iff p := by
    rw [equation, Prod.mk_eq_zero, sub_eq_zero, sub_eq_zero,
      pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero]
    exact and_congr_right fun h => by rw [ζ.extension_apply h]
  contDiff := ((contDiff_fst.norm_sq ℝ).sub contDiff_const).prodMk
    ((contDiff_snd.pow 2).sub (ζ.contDiff_extension.comp contDiff_fst))
  surjective_fderiv := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩ ⟨r, z⟩
    simp only at hx hw
    rw [(ζ.hasFDerivAt_equation _).fderiv]
    by_cases hw0 : w = 0
    · obtain ⟨c, hc⟩ := ζ.exists_sum_frameDeriv_eq hx (by rw [← hw, hw0, zero_pow two_ne_zero])
        (-(z + fderiv ℝ ζ.extension x ((r / 2) • x)))
      refine ⟨((r / 2) • x + ∑ a, c a • (x * imUnit a), 0), Prod.ext ?_ ?_⟩
      · simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.coe_fst', smul_apply, innerSL_apply_apply, inner_add_right,
          inner_self_sum_smul_mul_imUnit, add_zero, inner_smul_right, real_inner_self_eq_norm_sq,
          hx]
        simp
        ring
      · have h1 : fderiv ℝ ζ.extension x (∑ a, c a • (x * imUnit a)) =
            ∑ a, c a • frameDeriv a ζ.toFun x := by
          rw [map_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [map_smul, ζ.fderiv_extension hx]
        show (2 * w) • (0 : ℂ) -
          fderiv ℝ ζ.extension x ((r / 2) • x + ∑ a, c a • (x * imUnit a)) = z
        rw [map_add, h1, hc]
        simp
    · refine ⟨((r / 2) • x, (z + fderiv ℝ ζ.extension x ((r / 2) • x)) / (2 * w)),
        Prod.ext ?_ ?_⟩
      · simp [hx]
        ring
      · simp [mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hw0)]

end SimpleFunction

/-- The double cover of the 3-sphere, branched along the zeros of `ζ`: the points of the sphere with
a square root of `ζ`. -/
def DoubleCover (ζ : SimpleFunction) : Type := ζ.rootSet

namespace DoubleCover

variable (ζ : SimpleFunction)

instance : TopologicalSpace (DoubleCover ζ) := inferInstanceAs (TopologicalSpace ζ.rootSet)

instance : T2Space (DoubleCover ζ) := inferInstanceAs (T2Space ζ.rootSet)

instance : SecondCountableTopology (DoubleCover ζ) :=
  inferInstanceAs (SecondCountableTopology ζ.rootSet)

instance : CompactSpace (DoubleCover ζ) := by
  refine (isCompact_iff_compactSpace (s := ζ.rootSet)).1 ?_
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℍ[ℝ]) 1).exists_bound_of_continuousOn
    ζ.contDiff_extension.continuous.continuousOn
  refine ((isCompact_sphere 0 1).prod (isCompact_closedBall (0 : ℂ) (max 1 B))).of_isClosed_subset
    ?_ fun p hp => ⟨mem_sphere_zero_iff_norm.2 hp.1, mem_closedBall_zero_iff.2 ?_⟩
  · have h : ζ.rootSet = ζ.equation ⁻¹' {0} := ext fun p => ζ.isSubmersiveLevelSet.mem_iff p
    rw [h]
    exact isClosed_singleton.preimage ζ.isSubmersiveLevelSet.contDiff.continuous
  · rcases le_total ‖p.2‖ 1 with h | h
    · exact h.trans (le_max_left _ _)
    · refine (le_self_pow₀ h two_ne_zero).trans (le_trans ?_ (le_max_right _ _))
      rw [← norm_pow, hp.2, ← ζ.extension_apply hp.1]
      exact hB _ (mem_sphere_zero_iff_norm.2 hp.1)

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) (DoubleCover ζ) :=
  ζ.isSubmersiveLevelSet.chartedSpace SimpleFunction.finrank_equation

instance : IsManifold (𝓡 3) ∞ (DoubleCover ζ) :=
  ζ.isSubmersiveLevelSet.isManifold SimpleFunction.finrank_equation

instance : MeasurableSpace (DoubleCover ζ) := borel _

instance : BorelSpace (DoubleCover ζ) := ⟨rfl⟩

variable {ζ}

/-- The point of the sphere together with the square root of `ζ`. -/
def pair (y : DoubleCover ζ) : ℍ[ℝ] × ℂ := y.1

/-- The point of the sphere. -/
def point (y : DoubleCover ζ) : ℍ[ℝ] := y.1.1

/-- The square root of `ζ`. -/
def root (y : DoubleCover ζ) : ℂ := y.1.2

theorem norm_point (y : DoubleCover ζ) : ‖y.point‖ = 1 := y.2.1

theorem root_sq (y : DoubleCover ζ) : y.root ^ 2 = ζ.toFun y.point := y.2.2

theorem contMDiff_pair : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ] × ℂ) ∞ (pair (ζ := ζ)) :=
  ζ.isSubmersiveLevelSet.contMDiff_val SimpleFunction.finrank_equation

theorem contMDiff_point : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (point (ζ := ζ)) :=
  contDiff_fst.contMDiff.comp contMDiff_pair

theorem contMDiff_root : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (root (ζ := ζ)) :=
  contDiff_snd.contMDiff.comp contMDiff_pair

/-- The two sheets are exchanged. -/
instance : MulAction ℤˣ (DoubleCover ζ) where
  smul u y := ⟨(y.point, (u : ℤ) • y.root), y.norm_point, by
    rcases Int.units_eq_one_or u with rfl | rfl <;> simp [y.root_sq]⟩
  one_smul y := Subtype.ext (Prod.ext rfl (one_smul ℤ y.root))
  mul_smul u v y := Subtype.ext (Prod.ext rfl (by
    show ((u * v : ℤˣ) : ℤ) • y.root = (u : ℤ) • (v : ℤ) • y.root
    rw [Units.val_mul, mul_smul]))

theorem point_smul (u : ℤˣ) (y : DoubleCover ζ) : (u • y).point = y.point := rfl

theorem root_smul (u : ℤˣ) (y : DoubleCover ζ) : (u • y).root = (u : ℤ) • y.root := rfl

end DoubleCover

end FurtherProofs.Orbifold
