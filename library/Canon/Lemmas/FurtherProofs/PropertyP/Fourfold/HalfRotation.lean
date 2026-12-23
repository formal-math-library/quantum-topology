/-
Half a turn of the circles on the slices of a neck over a surface.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.PlaneTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Index.HalfTurn
import Canon.Lemmas.FurtherProofs.PropertyP.Number.CoverRotation
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.Half
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.NeckSheets

/-!
# Half a turn of the circles

The slices of a neck over a surface cover the product of the circle and the surface.  Half a turn of
the circle lifts to them.  It is half a turn in the sense of `FurtherProofs.PropertyP.IsHalfTurn`,
with the normal of the surface as the parallel function.

## Main definitions

* `FurtherProofs.PropertyP.angleTurn s d z q`: the product of `q` and two square roots of `z`.
* `FurtherProofs.PropertyP.halfRotation α l`: half a turn of the circles.

## Main results

* `FurtherProofs.PropertyP.isTwist_halfRotation`
* `FurtherProofs.PropertyP.isHalfTurn_halfRotation`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Real
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Square roots on both sides -/

/-- The product `a * q * star b`, where `a` and `b` are the same square root of the complex number
`z` in the planes of the imaginary units `s` and `d`. -/
def angleTurn (s d : ℍ[ℝ]) (z : ℂ) (q : ℍ[ℝ]) : ℍ[ℝ] :=
  (2⁻¹ : ℝ) • ((1 + z.re) • q + z.im • (s * q - q * d) - (1 - z.re) • (s * q * d))

section AngleTurn

variable {s d q : ℍ[ℝ]} {z w : ℂ}

theorem star_unitQuaternion (hd : d * d = -1) (w : ℂ) :
    star (unitQuaternion d w) = unitQuaternion (-d) w := by
  have h : star d = -d := Quaternion.star_eq_neg.2 (im_of_mul_self hd).1
  rw [unitQuaternion, unitQuaternion, star_add, Quaternion.star_smul, Quaternion.star_smul,
    star_one, h]

theorem angleTurn_mul_self (hd : d * d = -1) (hw : ‖w‖ = 1) :
    angleTurn s d (w * w) q = unitQuaternion s w * q * star (unitQuaternion d w) := by
  have h1 := Complex.normSq_eq_norm_sq w
  rw [hw, one_pow, Complex.normSq_apply] at h1
  have h2 : 1 + (w * w).re = 2 * (w.re * w.re) := by
    rw [Complex.mul_re]
    linarith
  have h3 : 1 - (w * w).re = 2 * (w.im * w.im) := by
    rw [Complex.mul_re]
    linarith
  have h4 : (w * w).im = 2 * (w.re * w.im) := by
    rw [Complex.mul_im]
    ring
  rw [star_unitQuaternion hd]
  simp only [angleTurn, h2, h3, h4, unitQuaternion, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one, mul_neg]
  module

theorem norm_angleTurn (hs : s * s = -1) (hd : d * d = -1) (hz : ‖z‖ = 1) (q : ℍ[ℝ]) :
    ‖angleTurn s d z q‖ = ‖q‖ := by
  obtain ⟨w, hw, rfl⟩ := exists_sq_eq hz
  rw [angleTurn_mul_self hd hw, norm_mul, norm_mul, norm_star, norm_unitQuaternion hs hw,
    norm_unitQuaternion hd hw, one_mul, mul_one]

/-- Half a turn changes the product by the two units. -/
theorem mul_angleTurn_neg (hs : s * s = -1) (hd : d * d = -1) (z : ℂ) (q : ℍ[ℝ]) :
    s * angleTurn s d (-z) q = angleTurn s d z q * d := by
  have h1 : s * (s * q) = -q := by rw [← mul_assoc, hs, neg_one_mul]
  have h2 : s * (s * q * d) = -(q * d) := by rw [← mul_assoc, h1, neg_mul]
  have h3 : s * (q * d) = s * q * d := (mul_assoc _ _ _).symm
  have h4 : q * d * d = -q := by rw [mul_assoc, hd, mul_neg_one]
  have h5 : s * q * d * d = -(s * q) := by rw [mul_assoc (s * q), hd, mul_neg_one]
  simp only [angleTurn, Complex.neg_re, Complex.neg_im, mul_smul_comm, smul_mul_assoc, mul_add,
    mul_sub, add_mul, sub_mul, h1, h2, h3, h4, h5]
  module

/-- The conjugates of `d` by the products. -/
theorem angleTurn_conj (hd : d * d = -1) (hs : s * s = -1) (hz : ‖z‖ = 1) (q : ℍ[ℝ]) :
    angleTurn s d z q * d * star (angleTurn s d z q) = angleTurn s s z (q * d * star q) := by
  obtain ⟨w, hw, rfl⟩ := exists_sq_eq hz
  have h1 : star (unitQuaternion d w) * d * unitQuaternion d w = d := by
    have h2 : d * unitQuaternion d w = unitQuaternion d w * d := by
      simp [unitQuaternion, mul_add, add_mul]
    rw [mul_assoc, h2, ← mul_assoc, star_mul_self_of_norm_eq_one (norm_unitQuaternion hd hw),
      one_mul]
  rw [angleTurn_mul_self hd hw, angleTurn_mul_self hs hw, star_mul, star_mul, star_star]
  calc unitQuaternion s w * q * star (unitQuaternion d w) * d *
        (unitQuaternion d w * (star q * star (unitQuaternion s w)))
      = unitQuaternion s w * q * (star (unitQuaternion d w) * d * unitQuaternion d w) *
          (star q * star (unitQuaternion s w)) := by simp only [mul_assoc]
    _ = unitQuaternion s w * (q * d * star q) * star (unitQuaternion s w) := by
      rw [h1]
      simp only [mul_assoc]

theorem contMDiff_angleTurn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {s d q : M → ℍ[ℝ]} {z : M → ℂ}
    (hs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hd : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ d)
    (hz : ContMDiff I 𝓘(ℝ, ℂ) ∞ z) (hq : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ q) :
    ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => angleTurn (s x) (d x) (z x) (q x) := by
  have h1 := Complex.reCLM.contDiff.contMDiff.comp hz
  have h2 := Complex.imCLM.contDiff.contMDiff.comp hz
  have h3 : ∀ {a b : M → ℍ[ℝ]}, ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ a → ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ b →
      ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => a x * b x := fun ha hb =>
    contDiff_mul.comp_contMDiff (ha.prodMk_space hb)
  exact (contDiff_const_smul (2⁻¹ : ℝ)).comp_contMDiff ((((contMDiff_const.add h1).smul hq).add
    (h2.smul ((h3 hs hq).sub (h3 hq hd)))).sub
      ((contMDiff_const.sub h1).smul (h3 (h3 hs hq) hd)))

end AngleTurn

/-! ### The operator on the slices of a cylinder -/

section Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N]
  {f : Fin 3 → (y : N) → TangentSpace J y} {c : N → ℍ[ℝ]}

/-- The commutator of left multiplication and the operator on a cylinder, on the slices. -/
theorem leftCommutator_cylinderFrame (hf : IsLocalFrameOn J E ∞ f univ)
    (hc : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ c) (y : N) (v : FormSpace) :
    leftCommutator (isLocalFrameOn_cylinderFrame hf) (fun p : ℝ × N => c p.2) (0, y) v =
      ∑ l, sliceSymbol l (formLeft (frameDeriv f l c y) v) +
        (sliceField hf y (formLeft (c y) v) - formLeft (c y) (sliceField hf y v)) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℍ[ℝ]) (fun p : ℝ × N => c p.2) (0, y) :=
    (hc.comp contMDiff_snd).mdifferentiableAt (by simp)
  have h2 : ∀ k w, sliceSymbol k (formLeft (c y) w) = formLeft (c y) (sliceSymbol k w) :=
    fun k w => deformationSymbol_formLeft (c y) k.succ w
  have h3 : halfField hf sliceSymbol y (formLeft (c y) v) =
      formLeft (c y) (halfField hf sliceSymbol y v) := by
    simp [halfField, h2]
  simp only [leftCommutator, add_apply, FunLike.coe_sum, Finset.sum_apply, sub_apply,
    ContinuousLinearMap.comp_apply, sliceField, map_sub, h3]
  rw [Fin.sum_univ_succ, frameDeriv_cylinderFrame_zero h1]
  simp only [frameDeriv_cylinderFrame_succ h1, deriv_const,
    isBoundedLinearMap_formLeft.map_zero, zero_apply, map_zero, zero_add, sliceSymbol]
  abel

end Cylinder

/-! ### The group of half turns -/

variable {R : Type} [TopologicalSpace R] {α : Fin 2 → C(R, Circle)} {l : Fin 3}

theorem coverRotation_coverRotation (s t : ℝ) (y : (circleProductRoots α l).Cover) :
    coverRotation α l s (coverRotation α l t y) = coverRotation α l (t + s) y := by
  obtain ⟨⟨r, p⟩, rfl⟩ := surjective_lineCover y
  simp only [coverRotation_lineCover, add_assoc]

theorem coverRotation_zero (y : (circleProductRoots α l).Cover) : coverRotation α l 0 y = y := by
  obtain ⟨⟨r, p⟩, rfl⟩ := surjective_lineCover y
  rw [coverRotation_lineCover, add_zero]

variable (α l) in
/-- Half a turn of the circles. -/
def halfRotation : Equiv.Perm (circleProductRoots α l).Cover where
  toFun := coverRotation α l (1 / 2)
  invFun := coverRotation α l (-(1 / 2))
  left_inv y := by rw [coverRotation_coverRotation, add_neg_cancel, coverRotation_zero]
  right_inv y := by rw [coverRotation_coverRotation, neg_add_cancel, coverRotation_zero]

theorem halfRotation_zpow_apply (k : ℤ) (y : (circleProductRoots α l).Cover) :
    (halfRotation α l ^ k) y = coverRotation α l (k / 2) y := by
  induction k generalizing y with
  | zero => simp [coverRotation_zero]
  | succ k h =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, h]
    refine (coverRotation_coverRotation _ _ y).trans (congrArg (coverRotation α l · y) ?_)
    push_cast
    ring
  | pred k h =>
    rw [zpow_sub_one, Equiv.Perm.mul_apply, h]
    refine (coverRotation_coverRotation _ _ y).trans (congrArg (coverRotation α l · y) ?_)
    push_cast
    ring

variable (α l) in
/-- The square of half a turn is the action of an element of the group. -/
theorem halfRotation_mul_self : halfRotation α l * halfRotation α l =
    MulAction.toPermHom (Fin 2 → ℤˣ) _ fun i => (-1) ^ endDegree l i := by
  ext1 y
  refine (coverRotation_coverRotation _ _ y).trans ?_
  rw [add_halves]
  exact coverRotation_one y

/-- A turn of the circles which fixes a point is the identity. -/
theorem halfRotation_zpow_eq_one {k : ℤ} {y : (circleProductRoots α l).Cover}
    (h : (halfRotation α l ^ k) y = y) : halfRotation α l ^ k = 1 := by
  have h1 : Circle.exp (2 * π * (k / 2)) = 1 := by
    rw [halfRotation_zpow_apply] at h
    exact mul_eq_right.1 (congrArg (fun y => ((circleProductRoots α l).proj y).1) h)
  obtain ⟨m, hm⟩ := Circle.exp_eq_one.1 h1
  obtain rfl : k = 2 * m := by
    have h2 : (k : ℝ) = 2 * m := mul_right_cancel₀ Real.pi_ne_zero (by linarith)
    exact_mod_cast h2
  rw [zpow_mul, zpow_two, halfRotation_mul_self, ← map_zpow] at h ⊢
  rw [RootData.eq_one_of_smul_eq h, map_one]

variable [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r}

/-- **The turns of the circles preserve the frame** of the slices. -/
theorem isTwist_halfRotation (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) :
    IsTwist ((circleProductRoots α l).liftFrame (circleProductFrame n u))
      fun _ : Subgroup.zpowers (halfRotation α l) => (1 : ℍ[ℝ]) where
  contMDiff_smul := by
    rintro ⟨_, k, rfl⟩
    exact ((isFrameCircle_coverRotation hn).contMDiff_apply (k / 2)).congr
      (halfRotation_zpow_apply k)
  eq_one_of_smul_eq := by
    rintro ⟨_, k, rfl⟩ y h
    exact Subtype.ext (halfRotation_zpow_eq_one h)
  mfderiv_smul := by
    rintro ⟨_, k, rfl⟩ i y
    rw [show (fun y : (circleProductRoots α l).Cover =>
      (⟨halfRotation α l ^ k, k, rfl⟩ : Subgroup.zpowers (halfRotation α l)) • y) =
        coverRotation α l (k / 2) from funext (halfRotation_zpow_apply k)]
    exact ((isFrameCircle_coverRotation hn).mfderiv_frame i (k / 2) y).trans (congrArg
      (fun y => ((circleProductRoots α l).liftFrame (circleProductFrame n u) i y :
        EuclideanSpace ℝ (Fin 3))) (halfRotation_zpow_apply k y).symm)
  norm_eq_one _ := norm_one
  mul _ _ := .inl (one_mul 1).symm

theorem contMDiff_proj_snd : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞
    fun y : (circleProductRoots α l).Cover => ((circleProductRoots α l).proj y).2 :=
  ((CircleProduct.toProd R).contMDiff.comp RootData.contMDiff_proj).snd

variable [T2Space R] [CompactSpace R]

/-- **The normal is parallel** on the slices. -/
theorem IsStableFrame.sliceCommutator_normalField (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      ((circleProductRoots α l).liftFrame (circleProductFrame n u)) univ)
    (y : (circleProductRoots α l).Cover) (v : FormSpace) :
    ∑ k, sliceSymbol k (formLeft (frameDeriv ((circleProductRoots α l).liftFrame
        (circleProductFrame n u)) k (fun y => normalField n ((circleProductRoots α l).proj y).2) y)
          v) + (sliceField hf y (formLeft (normalField n ((circleProductRoots α l).proj y).2) v) -
        formLeft (normalField n ((circleProductRoots α l).proj y).2) (sliceField hf y v)) = 0 := by
  have hc : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun y => normalField n ((circleProductRoots α l).proj y).2 :=
    hn.contMDiff_normalField.comp contMDiff_proj_snd
  rw [← leftCommutator_cylinderFrame hf hc]
  have h0 : ∀ i x, (α i x : ℂ) = (fun _ _ => 1 : Fin 2 → R → ℂ) i x ^ 2 *
    (circleRoots α).toFun i x := fun i x => by rw [one_pow, one_mul]; rfl
  obtain ⟨z, -, hz⟩ := exists_cylinderCover_eq h0 l (0, y)
  obtain ⟨m, ψ, hψ, -, hψ'⟩ := exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ))
    (M := (circleRoots α).Cover)
  have hn' := hn.liftFrame (circleRoots α)
  have h1 := leftCommutator_eq_of_mfderiv (isLocalFrameOn_cylinderFrame hf)
    (isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hn')
    (contMDiff_cylinderCover h0 l fun _ => continuous_const)
    (fun i z => mfderiv_cylinderCover h0 l (fun _ => continuous_const) z i)
    (hc.comp contMDiff_snd) z
  rw [hz] at h1
  have h2 := congrFun (leftCommutator_normalField isLocalFrameOn_planeFrame hn' (φ := (id : ℂ → ℂ))
    contMDiff_id (fun z => by rw [mfderiv_id]; exact Function.injective_id) hψ hψ') z
  exact congrArg (fun T : FormSpace →L[ℝ] FormSpace => T v) (h1.symm.trans h2)

/-- **Half a turn of the circles** on the slices, for functions which turn about the normal by the
`k`-th power of the circle, where `k` is odd. -/
theorem isHalfTurn_halfRotation (hn : IsStableFrame 𝓘(ℝ, ℂ) n u)
    {o : Manifold.Orientation (𝓡 3) (circleProductRoots α l).Cover}
    {f : InstantonFloer.Closed.OrientedFrame o}
    (hf : f.toFun = (circleProductRoots α l).liftFrame (circleProductFrame n u)) {v : R → ℍ[ℝ]}
    (hv : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) ∞ v) (hv1 : ∀ x, ‖v x‖ = 1) {d : ℍ[ℝ]} (hd : d * d = -1)
    {k : ℤ} (hk : Odd k) : IsHalfTurn f (fun i => (-1) ^ endDegree l i : Fin 2 → ℤˣ)
      (⟨halfRotation α l, Subgroup.mem_zpowers _⟩ : Subgroup.zpowers (halfRotation α l))
      (fun y => normalField n ((circleProductRoots α l).proj y).2)
      (fun y => angleTurn (normalField n ((circleProductRoots α l).proj y).2) d
        (((circleProductRoots α l).proj y).1 ^ k : Circle) (v ((circleProductRoots α l).proj y).2))
      d where
  smul_smul y := DFunLike.congr_fun (halfRotation_mul_self α l) y
  comm g y := (RootData.coverMap_smul _ _ _).symm
  mul_self := hd
  left_mem := ⟨hn.contMDiff_normalField.comp contMDiff_proj_snd, fun y => by
    simpa [unitQuaternion] using norm_unitQuaternion (hn.normalField_mul_self
      ((circleProductRoots α l).proj y).2) (c := Complex.I) (by simp)⟩
  mem := by
    have := Fact.mk Complex.finrank_real_complex
    refine ⟨contMDiff_angleTurn (hn.contMDiff_normalField.comp contMDiff_proj_snd)
      contMDiff_const ?_ (hv.comp contMDiff_proj_snd), fun y => ?_⟩
    · exact contMDiff_coe_sphere.comp (contMDiff_zpow (((CircleProduct.toProd R).contMDiff.comp
        RootData.contMDiff_proj).fst) k)
    · rw [norm_angleTurn (hn.normalField_mul_self _) hd (Circle.norm_coe _), hv1]
  smul g y := rfl
  mul_smul y := by
    have h1 : (((Circle.exp (2 * π * (1 / 2)) * ((circleProductRoots α l).proj y).1) ^ k : Circle) :
        ℂ) = -(((circleProductRoots α l).proj y).1 ^ k : Circle) := by
      have h2 : (Circle.exp (2 * π * (1 / 2)) : ℂ) = -1 := by
        rw [show 2 * π * (1 / 2) = π by ring, Circle.coe_exp, Complex.exp_pi_mul_I]
      rw [mul_zpow, Circle.coe_mul, Circle.coe_zpow, h2, hk.neg_one_zpow, neg_one_mul]
    exact (congrArg (fun z => normalField n ((circleProductRoots α l).proj y).2 *
      angleTurn (normalField n ((circleProductRoots α l).proj y).2) d z
        (v ((circleProductRoots α l).proj y).2)) h1).trans
          (mul_angleTurn_neg (hn.normalField_mul_self _) hd _ _)
  parallel y v := by
    obtain ⟨e, he, he'⟩ := f
    obtain rfl : e = _ := hf
    exact hn.sliceCommutator_normalField he y v

end FurtherProofs.PropertyP
