/-
The orientation of the projective plane in the coordinates of the solid tori.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.OrientedCylinder
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Circuit
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# The projective plane and the orientation of the solid tori

The projective plane less a torus is a family of solid tori over the circle.  The product of the
standard orientations of the circle and of the solid torus is the opposite of the complex
orientation.  It is enough to see this at one point, where two coordinates have equal length and the
third one is zero.

## Main definitions

* `FurtherProofs.InstantonKnot.torusWind`: the universal cover of an open solid torus.
* `FurtherProofs.InstantonKnot.Circuit.wrap`: the plane in the coordinates of the solid tori.

## Main results

* `FurtherProofs.InstantonKnot.Circuit.preservesAt_wrap`: the orientations.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Module Manifold Filter
open Kirby (ProjectivePlane toR4)
open Kirby.ProjectivePlane (affine chartFun chartInv chartFun_chartInv chartInv_chartFun
  chartInv_mem_affine contMDiff_chartInv contMDiffAt_chartFun preservesAt_chartInv)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The universal cover of an open solid torus. -/
def torusWind (q : ℝ × ℂ) : Circle × ℂ := (Circle.exp q.1, q.2)

theorem isLocalDiffeomorph_torusWind :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) ∞ torusWind := by
  rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  exact isLocalDiffeomorph_circleExp.prodMap (Diffeomorph.refl 𝓘(ℝ, ℂ) ℂ ∞).isLocalDiffeomorph

/-- The orientation of the universal cover of an open solid torus: the direction of the core comes
first. -/
abbrev windOrientation : Manifold.Orientation 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ) :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex

/-- A derivative is in a closed set if the difference quotients are. -/
theorem apply_mem_of_hasFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {D : E →L[ℝ] F} {x v : E}
    (h : HasFDerivAt f D x) {S : Set F} (hS : IsClosed S)
    (hv : ∀ t ∈ Ioo (0 : ℝ) 1, t⁻¹ • (f (x + t • v) - f x) ∈ S) : D v ∈ S := by
  refine hS.mem_of_tendsto (h.lim_real v) ?_
  filter_upwards [eventually_gt_atTop 1] with c hc
  have h1 := hv c⁻¹ ⟨by positivity, inv_lt_one_of_one_lt₀ hc⟩
  rwa [inv_inv] at h1

/-- The matrix of a positive basis of `ℝⁿ` has positive determinant. -/
theorem det_pos_of_frameSign {n : ℕ} {v : Fin n → EuclideanSpace ℝ (Fin n)}
    (h : frameSign (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin n))
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n)).symm)
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation)
      (fun i => v (Fin.cast finrank_euclideanSpace_fin i)) = 1) :
    0 < (Matrix.of fun i j => v j i).det := by
  obtain ⟨b, hb, hbo⟩ := exists_basis_of_frameSign_eq_one h
  rw [← Basis.orientation_reindex, eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_reindex,
    Basis.det_apply] at hbo
  refine hbo.trans_eq (congrArg Matrix.det ?_)
  ext i j
  rw [Basis.toMatrix_apply, hb]
  rfl

theorem preservesAt_chartFun {i : Fin 3} {p : ProjectivePlane} (hp : p ∈ affine i) :
    Kirby.ProjectivePlane.orientation.PreservesAt (Manifold.Orientation.euclidean 4) (chartFun i)
      p := by
  have h := (preservesAt_chartInv i (chartFun i p)).of_comp_right (ψ := chartFun i)
    (o'' := Manifold.Orientation.euclidean 4)
    ((Manifold.Orientation.preservesAt_id _ _).congr_of_eventuallyEq
      (Eventually.of_forall fun x => (chartFun_chartInv i x).symm))
    ((contMDiffAt_chartFun (chartInv_mem_affine i _)).mdifferentiableAt (by simp))
    ((contMDiff_chartInv i _).mdifferentiableAt (by simp))
  rwa [chartInv_chartFun hp] at h

namespace Circuit

theorem chart_symm_eq {k : Fin 3} {x : Circle × (Circle × ℂ)} (hx : x ∈ (chart k).target) :
    (chart k).symm x = back k (x.1, x.2.1, x.2.2) := by
  have h1 := (chart k).map_target hx
  obtain ⟨h2, h3⟩ := Prod.mk.inj ((chart_apply k _).symm.trans ((chart k).right_inv hx))
  rw [chart_source] at h1
  refine (back_angle h1.2.2 h1.1 h1.2.1).symm.trans (congrArg (back k) ?_)
  exact Prod.ext (congrArg (fun z : Circle => (z : ℂ)) h2)
    (congrArg (fun q : Circle × ℂ => ((q.1 : ℂ), q.2)) h3)

/-! ### The lengths of two coordinates -/

/-- The quotient of the lengths of the last two coordinates. -/
def slant (z : Circle) (w : ℂ) : ℝ := √(part 1 z w) / √(part 2 z w)

theorem coe_exp_add_pi (s : ℝ) : (Circle.exp (s + Real.pi) : ℂ) = ⟨-Real.cos s, -Real.sin s⟩ := by
  rw [Circle.coe_exp, ← Real.cos_add_pi, ← Real.sin_add_pi]
  exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)

theorem exp_add_pi_mem_arc {s : ℝ} (hs : s ∈ Ico 0 1) : Circle.exp (s + Real.pi) ∈ arc 0 := by
  have h1 := Real.one_sub_sq_div_two_le_cos (x := s)
  have h2 : ((Circle.exp (s + Real.pi) : ℂ) * conj (root 0 : ℂ)).re = -Real.cos s := by
    rw [coe_exp_add_pi]
    simp [coe_root]
  show _ < (-1 / 2 : ℝ)
  rw [h2]
  nlinarith [hs.1, hs.2]

theorem exp_pi_mem_arc : Circle.exp Real.pi ∈ arc 0 :=
  zero_add Real.pi ▸ exp_add_pi_mem_arc ⟨le_rfl, one_pos⟩

theorem slant_exp_pi (w : ℂ) : slant (Circle.exp Real.pi) w = 1 := by
  have h : part 1 (Circle.exp Real.pi) w = part 2 (Circle.exp Real.pi) w := by
    simp [part, gap, coe_root]
  exact (congrArg (fun x => √x / _) h).trans
    (div_self (Real.sqrt_pos.2 (part_pos (k := 0) (Or.inr exp_pi_mem_arc)).2).ne')

theorem slant_le_one {s : ℝ} (hs : s ∈ Icc 0 Real.pi) :
    slant (Circle.exp (s + Real.pi)) 0 ≤ 1 := by
  refine div_le_one_of_le₀ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
  refine sub_le_sub_left (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt ?_) zero_le_two) (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)) 1
  have h := Real.sin_nonneg_of_nonneg_of_le_pi hs.1 hs.2
  simp only [gap, coe_exp_add_pi, coe_root]
  simp
  nlinarith [Real.sqrt_nonneg 3]

/-! ### The plane in the coordinates of the solid tori -/

/-- The projective plane in the coordinates of the solid tori about the first line. -/
def wrap (q : ℝ × (ℝ × ℂ)) : ProjectivePlane := (chart 0).symm (Prod.map Circle.exp torusWind q)

theorem isLocalDiffeomorphAt_wrap {q : ℝ × (ℝ × ℂ)} (hq : q.2.2 ≠ 0 ∨ Circle.exp q.1 ∈ arc 0) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) (𝓡 4) ∞ wrap q :=
  ((isLocalDiffeomorph_circleExp.prodMap isLocalDiffeomorph_torusWind) q).comp _ _
    ((chart 0).symm.isLocalDiffeomorphAt _ _ _ ((chart_target 0).ge hq))

theorem exists_chartFun_wrap {s t : ℝ} {w : ℂ} (hq : w ≠ 0 ∨ Circle.exp s ∈ arc 0) :
    ∃ c : ℝ, 0 ≤ c ∧ (chartFun 2 ∘ wrap) (s, t, w) =
      toR4 (c * w, slant (Circle.exp s) w * Circle.exp t) := by
  refine ⟨6 / (total (Circle.exp s) w ^ 2 * (√(part (0 + 1) (Circle.exp s) w) *
    √(part (0 + 2) (Circle.exp s) w))) / √(part (0 + 2) (Circle.exp s) w), by positivity, ?_⟩
  rw [Function.comp_apply, wrap, chart_symm_eq ((chart_target 0).ge hq)]
  refine (chartFun_chartInv _ _).trans (congrArg toR4 (Prod.ext ?_ ?_))
  · show coords 0 (Circle.exp s, Circle.exp t, w) 0 /
      coords 0 (Circle.exp s, Circle.exp t, w) (0 + 2) = _
    rw [coords_zero, coords_two]
    push_cast
    ring
  · show coords 0 (Circle.exp s, Circle.exp t, w) (0 + 1) /
      coords 0 (Circle.exp s, Circle.exp t, w) (0 + 2) = _
    rw [coords_one, coords_two, slant]
    push_cast
    ring

/-- The signs of the partial derivatives at one point. -/
theorem det_nonpos {D : ℝ × (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
    (h : HasFDerivAt (chartFun 2 ∘ wrap) D (Real.pi, (0, 0))) : (Matrix.of fun i j => D
      (![(1, 0), (0, (1, 0)), (0, (0, 1)), (0, (0, Complex.I))] j) i).det ≤ 0 := by
  have key (v : ℝ × (ℝ × ℂ)) (A : Fin 4 → Set ℝ) (hA : ∀ i, IsClosed (A i))
      (hv : ∀ t ∈ Ioo (0 : ℝ) 1, ∃ x : ℂ × ℂ, (chartFun 2 ∘ wrap) ((Real.pi, (0, 0)) + t • v) =
        toR4 x ∧ ∀ i, (t⁻¹ • (toR4 x - toR4 (0, 1))) i ∈ A i) (i : Fin 4) : D v i ∈ A i := by
    have h0 : (chartFun 2 ∘ wrap) (Real.pi, (0, 0)) = toR4 (0, 1) := by
      obtain ⟨c, -, hc⟩ := exists_chartFun_wrap (t := 0) (w := 0) (Or.inr exp_pi_mem_arc)
      rw [hc, slant_exp_pi]
      simp
    refine apply_mem_of_hasFDerivAt h (S := {x | x i ∈ A i}) ((hA i).preimage (by fun_prop))
      fun t ht => ?_
    obtain ⟨x, h1, h2⟩ := hv t ht
    rw [h1, h0]
    exact h2 i
  have h0 := key (1, 0) ![{0}, {0}, Iic 0, {0}] (by simp [Fin.forall_fin_succ, isClosed_Iic])
    fun t ht => by
      obtain ⟨c, -, hc⟩ := exists_chartFun_wrap (t := 0) (w := 0)
        (Or.inr (exp_add_pi_mem_arc ⟨ht.1.le, ht.2⟩))
      have h1 := slant_le_one (s := t) ⟨ht.1.le, ht.2.le.trans (by linarith [Real.two_le_pi])⟩
      refine ⟨_, (congrArg _ (by simp [add_comm])).trans hc, ?_⟩
      generalize slant (Circle.exp (t + Real.pi)) 0 = r at h1
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply] using
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 ht.1.le) (sub_nonpos.2 h1)
  have h1 := key (0, (1, 0)) ![{0}, {0}, univ, Ici 0] (by simp [Fin.forall_fin_succ, isClosed_Ici])
    fun t ht => by
      obtain ⟨c, -, hc⟩ := exists_chartFun_wrap (t := t) (w := 0) (Or.inr exp_pi_mem_arc)
      have h1 := Real.sin_nonneg_of_nonneg_of_le_pi ht.1.le
        (ht.2.le.trans (by linarith [Real.two_le_pi]))
      refine ⟨_, (congrArg _ (by simp)).trans hc, ?_⟩
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply, slant_exp_pi, Complex.exp_ofReal_mul_I_im] using
        mul_nonneg (inv_nonneg.2 ht.1.le) h1
  have h2 := key (0, (0, 1)) ![Ici 0, {0}, {0}, {0}] (by simp [Fin.forall_fin_succ, isClosed_Ici])
    fun t ht => by
      obtain ⟨c, h1, hc⟩ := exists_chartFun_wrap (t := 0) (w := t) (Or.inr exp_pi_mem_arc)
      refine ⟨_, (congrArg _ (by simp)).trans hc, ?_⟩
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply, slant_exp_pi] using
        mul_nonneg (inv_nonneg.2 ht.1.le) (mul_nonneg h1 ht.1.le)
  have h3 := key (0, (0, Complex.I)) ![{0}, Ici 0, {0}, {0}]
    (by simp [Fin.forall_fin_succ, isClosed_Ici]) fun t ht => by
      obtain ⟨c, h1, hc⟩ := exists_chartFun_wrap (t := 0) (w := t * Complex.I)
        (Or.inr exp_pi_mem_arc)
      refine ⟨_, (congrArg _ (by simp)).trans hc, ?_⟩
      simpa [Fin.forall_fin_succ, Kirby.toR4_apply, slant_exp_pi] using
        mul_nonneg (inv_nonneg.2 ht.1.le) (mul_nonneg h1 ht.1.le)
  have h4 : (Fin.succAbove 2 2 : Fin 4) = 3 := rfl
  simp only [Fin.forall_fin_succ, Fin.forall_fin_zero] at h0 h1 h2 h3
  simp at h0 h1 h2 h3
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, h0, h1, h2, h3, h4]
  exact mul_nonpos_of_nonneg_of_nonpos h2.1 (mul_nonpos_of_nonneg_of_nonpos h3.2.1
    (mul_nonpos_of_nonpos_of_nonneg h0.2.2.1 h1.2.2))

/-- The orientation of the line times the universal cover of an open solid torus. -/
abbrev wrapOrientation : Manifold.Orientation (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) (ℝ × (ℝ × ℂ)) :=
  Manifold3.realLine.prod windOrientation

theorem preservesAt_wrap_pi : wrapOrientation.PreservesAt
    (-Kirby.ProjectivePlane.orientation) wrap (Real.pi, (0, 0)) := by
  have hl := isLocalDiffeomorphAt_wrap (q := (Real.pi, ((0 : ℝ), (0 : ℂ)))) (Or.inr exp_pi_mem_arc)
  refine (Orientation.preservesAt_or_neg wrapOrientation Kirby.ProjectivePlane.orientation
    (hl.mfderivToContinuousLinearEquiv (by simp)).bijective).resolve_left fun h1 => ?_
  have h2 : wrap (Real.pi, (0, 0)) ∈ affine 2 := by
    rw [wrap, chart_symm_eq ((chart_target 0).ge (Or.inr exp_pi_mem_arc))]
    exact chartInv_mem_affine _ _
  have h3 := (contMDiffAt_chartFun h2).mdifferentiableAt (by simp)
  have h4 := hl.contMDiffAt.mdifferentiableAt (by simp)
  have h5 := Orientation.PreservesAt.comp (preservesAt_chartFun h2) h1 h3 h4
  have h6 := h3.comp _ h4
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h6
  have h7 := det_nonpos h6.differentiableAt.hasFDerivAt
  set D : ℝ × (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 4) :=
    fderiv ℝ (chartFun 2 ∘ wrap) (Real.pi, (0, 0))
  have hD : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ × ℂ)) (𝓡 4) (chartFun 2 ∘ wrap)
      (Real.pi, (0, 0)) = D := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact mfderiv_eq_fderiv
  have hn : finrank ℝ (ℝ × (ℝ × ℂ)) = finrank ℝ (ℝ × ℂ) + 1 := by
    rw [finrank_prod, finrank_self, add_comm]
  have h8 := frameSign_cons (frameSign_basis_of_eq Manifold3.stdOrientationRealComplex_eq.symm) hn
  have h9 := (frameSign_mfderiv_of_preservesAt h5 (finrank_euclideanSpace_fin.trans
    (hn.trans (congrArg (· + 1) Manifold3.finrank_real_prod_complex)).symm) _).trans h8
  refine (det_pos_of_frameSign (Eq.trans ?_ h9)).not_ge h7
  refine congrArg (frameSign _) (funext fun i => ?_)
  rw [hD]
  refine congrArg D ?_
  obtain ⟨k, rfl⟩ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4)).symm).surjective i
  fin_cases k
  · rfl
  · exact congrArg (Prod.mk (0 : ℝ)) ((Basis.reindex_apply _ _ _).trans
      Manifold3.realComplexBasis_zero).symm
  · exact congrArg (Prod.mk (0 : ℝ)) ((Basis.reindex_apply _ _ _).trans
      Manifold3.realComplexBasis_one).symm
  · exact congrArg (Prod.mk (0 : ℝ)) ((Basis.reindex_apply _ _ _).trans
      Manifold3.realComplexBasis_two).symm

/-- **The coordinates in the solid tori reverse the complex orientation.** -/
theorem preservesAt_wrap {q : ℝ × (ℝ × ℂ)} (hq : q.2.2 ≠ 0 ∨ Circle.exp q.1 ∈ arc 0) :
    wrapOrientation.PreservesAt (-Kirby.ProjectivePlane.orientation) wrap q := by
  have h1 : (univ ×ˢ (univ ×ˢ {0}ᶜ) : Set (ℝ × (ℝ × ℂ))) = (fun q => q.2.2) ⁻¹' {0}ᶜ := by
    ext
    simp
  have h2 : IsPreconnected {q : ℝ × (ℝ × ℂ) | q.2.2 ≠ 0 ∨ Circle.exp q.1 ∈ arc 0} :=
    (h1 ▸ isPreconnected_univ.prod (isPreconnected_univ.prod
      (isConnected_compl_singleton_of_one_lt_rank (by simp) (0 : ℂ)).isPreconnected)).subset_closure
        (fun q => Or.inl) fun q _ => (dense_compl_singleton (0 : ℂ)).preimage
          (isOpenMap_snd.comp isOpenMap_snd) q
  exact preservesAt_wrap_pi.of_isPreconnected_of_isLocalDiffeomorphAt (n := ∞) (by simp) h2
    (fun q hq => isLocalDiffeomorphAt_wrap hq) (Or.inr exp_pi_mem_arc) hq

end Circuit

end FurtherProofs.InstantonKnot
