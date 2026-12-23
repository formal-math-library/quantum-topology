/-
Two circles of the standard surface which meet once span an immersed torus with one puncture.
-/
import Canon.Lemmas.FloerLinks.Greene.Fibre.CrossInjective
import Canon.Lemmas.FloerLinks.Greene.Fibre.Curves
import Canon.Lemmas.FloerLinks.Greene.Fibre.Retraction

/-!
# Plumbing

Two simple circles `a`, `b` of the standard surface which meet transversally in one point extend to
a periodic immersion of the plane without the punctures `(π, π) + 2πℤ²` into the surface which is
injective modulo the lattice, restricts to `a` and `b` on the two coordinate lines and avoids a
given closed set missing both circles.  Near the lines the map is the foot of `a u + b v - a 0`,
bent sideways along each circle by a normal in the surface so that it is an immersion; the
punctured torus is then pushed into that neighbourhood.

## Main results

* `FloerLinks.Greene.Fibre.exists_plumbing`: the general statement.
* `FloerLinks.Greene.Fibre.exists_fibre_plumbing`: the fibres of genus one spanned by the arms.
-/

open Set Function Filter
open scoped ContDiff Gradient RealInnerProductSpace Topology Real

noncomputable section

namespace FloerLinks.Greene.Fibre

variable {g : ℕ} {a b : ℝ → EuclideanSpace ℝ (Fin 3)}

/-- A smooth simple circle of the standard surface of genus `g`, of period `2π`. -/
structure IsSimpleCircle (g : ℕ) (a : ℝ → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ ∞ a
  periodic : Periodic a (2 * π)
  mem : ∀ t, a t ∈ Surface.standard g
  deriv_ne_zero : ∀ t, deriv a t ≠ 0
  injective : ∀ t u, a t = a u → ∃ n : ℤ, t - u = n * (2 * π)

/-- The normal of a circle in the surface. -/
def sideways (g : ℕ) (a : ℝ → EuclideanSpace ℝ (Fin 3)) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  normalIn (∇ (Surface.StandardModel.defect g) (a t)) (deriv a t)

/-- The velocity of a simple circle is smooth. -/
theorem IsSimpleCircle.contDiff_deriv (ha : IsSimpleCircle g a) : ContDiff ℝ ∞ (deriv a) :=
  (contDiff_infty_iff_deriv.1 ha.contDiff).2

/-- The velocity of a simple circle has period `2π`. -/
theorem IsSimpleCircle.periodic_deriv (ha : IsSimpleCircle g a) :
    Periodic (deriv a) (2 * π) := fun t => by
  rw [← deriv_comp_add_const, ha.periodic.funext]

/-- The normal of a simple circle has period `2π`. -/
theorem IsSimpleCircle.periodic_sideways (ha : IsSimpleCircle g a) :
    Periodic (sideways g a) (2 * π) := fun t => by
  rw [sideways, sideways, ha.periodic, ha.periodic_deriv]

/-- The normal of a simple circle is smooth. -/
theorem IsSimpleCircle.contDiff_sideways (ha : IsSimpleCircle g a) :
    ContDiff ℝ ∞ (sideways g a) :=
  contDiff_normalIn
    ((Manifold.contDiff_gradient (Surface.contDiff_defect g) (m := ∞) le_rfl).comp ha.contDiff)
    ha.contDiff_deriv

/-- The velocity of a simple circle is tangent to the surface. -/
theorem IsSimpleCircle.inner_gradient_deriv (ha : IsSimpleCircle g a) (t : ℝ) :
    ⟪∇ (Surface.StandardModel.defect g) (a t), deriv a t⟫ = 0 := by
  rw [Manifold.inner_gradient_left]
  have hreg := Surface.isRegularLevelSet_standard g
  have h : HasDerivAt (fun x => Surface.StandardModel.defect g (a x))
      (fderiv ℝ (Surface.StandardModel.defect g) (a t) (deriv a t)) t :=
    ((hreg.contDiff.differentiable (by simp)) (a t)).hasFDerivAt.comp_hasDerivAt t
      ((ha.contDiff.differentiable (by simp)) t).hasDerivAt
  rw [show (fun x => Surface.StandardModel.defect g (a x)) = fun _ => (0 : ℝ) from
    funext fun x => (hreg.mem_iff _).1 (ha.mem x)] at h
  exact h.unique (hasDerivAt_const t 0)

/-- The gradient of the defect vanishes at no point of the standard surface. -/
theorem gradient_defect_ne_zero {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ Surface.standard g) :
    ∇ (Surface.StandardModel.defect g) x ≠ 0 := fun h => by
  refine Surface.StandardModel.fderiv_defect_ne_zero hx (ContinuousLinearMap.ext fun w => ?_)
  rw [← Manifold.inner_gradient_left, h, inner_zero_left, zero_apply]

/-- The normal of a simple circle never vanishes. -/
theorem IsSimpleCircle.sideways_ne_zero (ha : IsSimpleCircle g a) (t : ℝ) : sideways g a t ≠ 0 :=
  normalIn_ne_zero (gradient_defect_ne_zero (ha.mem t)) (ha.deriv_ne_zero t)
    (ha.inner_gradient_deriv t)

/-- A transversal of the circle is not orthogonal to its normal in the surface. -/
theorem IsSimpleCircle.inner_sideways_ne_zero (ha : IsSimpleCircle g a) (hb : IsSimpleCircle g b)
    (h0 : a 0 = b 0) (hind : ∀ c : ℝ, c • deriv a 0 ≠ deriv b 0) :
    ⟪deriv b 0, sideways g a 0⟫ ≠ 0 := fun h => by
  have hN : ⟪deriv b 0, ∇ (Surface.StandardModel.defect g) (a 0)⟫ = 0 := by
    rw [real_inner_comm, h0, hb.inner_gradient_deriv]
  have key := sq_norm_smul_eq (∇ (Surface.StandardModel.defect g) (a 0)) (deriv a 0) (deriv b 0)
  rw [ha.inner_gradient_deriv, hN] at key
  rw [← show sideways g a 0 =
    normalIn (∇ (Surface.StandardModel.defect g) (a 0)) (deriv a 0) from rfl] at key
  simp only [h, zero_mul, mul_zero, sub_zero, zero_smul, zero_add] at key
  set c : ℝ := ⟪sideways g a 0, sideways g a 0⟫
  have hc : c ≠ 0 := inner_self_ne_zero.2 (ha.sideways_ne_zero 0)
  refine hind (c⁻¹ * (⟪deriv b 0, deriv a 0⟫ *
    ⟪∇ (Surface.StandardModel.defect g) (a 0), ∇ (Surface.StandardModel.defect g) (a 0)⟫)) ?_
  rw [mul_smul, ← key, inv_smul_smul₀ hc]

/-- A periodic function may be made free of zeros by a multiple of `(1 - cos u) h u`, for `h`
positive, if it has none at `0`. -/
theorem exists_offset {f h : ℝ → ℝ} (hf : Continuous f) (hh : Continuous h)
    (hfp : Periodic f (2 * π)) (hhp : Periodic h (2 * π)) (hpos : ∀ u, 0 < h u) (h0 : f 0 ≠ 0) :
    ∃ K : ℝ, ∀ u, f u + K * (1 - Real.cos u) * h u ≠ 0 := by
  have hw : ∀ u, 0 ≤ (1 - Real.cos u) * h u := fun u =>
    mul_nonneg (sub_nonneg.2 (Real.cos_le_one u)) (hpos u).le
  have hcov : Icc (-π) π ⊆ ⋃ k : ℕ, {u | 0 < f 0 * f u + k * ((1 - Real.cos u) * h u)} := by
    intro u hu
    rcases eq_or_ne (Real.cos u) 1 with hc | hc
    · have hu0 : u = 0 := (Real.cos_eq_one_iff_of_lt_of_lt
        (by linarith [hu.1, Real.pi_pos]) (by linarith [hu.2, Real.pi_pos])).1 hc
      exact mem_iUnion.2 ⟨0, by simp [hu0, ← sq, sq_pos_of_ne_zero h0]⟩
    · have hp : 0 < (1 - Real.cos u) * h u :=
        mul_pos (sub_pos.2 (lt_of_le_of_ne (Real.cos_le_one u) hc)) (hpos u)
      obtain ⟨k, hk⟩ := exists_nat_gt (-(f 0 * f u) / ((1 - Real.cos u) * h u))
      rw [div_lt_iff₀ hp] at hk
      refine mem_iUnion.2 ⟨k, ?_⟩
      show 0 < f 0 * f u + k * ((1 - Real.cos u) * h u)
      linarith
  have hmono : ∀ i j : ℕ, i ≤ j → {u | 0 < f 0 * f u + i * ((1 - Real.cos u) * h u)} ⊆
      {u | 0 < f 0 * f u + j * ((1 - Real.cos u) * h u)} := fun i j hij u hu => by
    have : (i : ℝ) * ((1 - Real.cos u) * h u) ≤ j * ((1 - Real.cos u) * h u) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hij) (hw u)
    show 0 < f 0 * f u + j * ((1 - Real.cos u) * h u)
    linarith [show 0 < f 0 * f u + i * ((1 - Real.cos u) * h u) from hu]
  obtain ⟨k, hk⟩ := isCompact_Icc.elim_directed_cover _
    (fun k => isOpen_lt continuous_const (by fun_prop)) hcov
    (Monotone.directed_le fun i j hij => hmono i j hij)
  refine ⟨k / f 0, fun u hu => ?_⟩
  obtain ⟨v, hv, hvu⟩ : ∃ v ∈ Ico (-π) (-π + 2 * π), ∃ n : ℤ, v = u + n * (2 * π) :=
    ⟨toIcoMod Real.two_pi_pos (-π) u, toIcoMod_mem_Ico _ _ u, -toIcoDiv Real.two_pi_pos (-π) u, by
      rw [toIcoMod, zsmul_eq_mul]; push_cast; ring⟩
  obtain ⟨n, rfl⟩ := hvu
  have := hk (show u + n * (2 * π) ∈ Icc (-π) π from ⟨hv.1, by linarith [hv.2]⟩)
  simp only [mem_ofPred_eq, hfp.int_mul n u, hhp.int_mul n u,
    Real.cos_add_int_mul_two_pi] at this
  have hprod : f 0 * f u + k * ((1 - Real.cos u) * h u) = 0 := by
    have := congrArg (f 0 * ·) hu
    simp only [mul_zero] at this
    linear_combination this - (1 - Real.cos u) * h u * mul_div_cancel₀ (k : ℝ) h0
  linarith

/-- The two circles, bent sideways. -/
def blend (g : ℕ) (a b : ℝ → EuclideanSpace ℝ (Fin 3)) (Ka Kb : ℝ) (p : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  a p.1 + b p.2 - a 0 + (Ka * (Real.sin p.2 * (1 - Real.cos p.1))) • sideways g a p.1 +
    (Kb * (Real.sin p.1 * (1 - Real.cos p.2))) • sideways g b p.2

/-- Exchanging the two circles exchanges the coordinates of the blend. -/
theorem blend_swap (h0 : a 0 = b 0) (Ka Kb u v : ℝ) :
    blend g a b Ka Kb (u, v) = blend g b a Kb Ka (v, u) := by
  simp only [blend, h0]
  abel

/-- The blend of two simple circles is smooth. -/
theorem contDiff_blend (ha : IsSimpleCircle g a) (hb : IsSimpleCircle g b) (Ka Kb : ℝ) :
    ContDiff ℝ ∞ (blend g a b Ka Kb) :=
  ((((ha.contDiff.comp contDiff_fst).add (hb.contDiff.comp contDiff_snd)).sub contDiff_const).add
    ((contDiff_const.mul ((Real.contDiff_sin.comp contDiff_snd).mul
      (contDiff_const.sub (Real.contDiff_cos.comp contDiff_fst)))).smul
        (ha.contDiff_sideways.comp contDiff_fst))).add
    ((contDiff_const.mul ((Real.contDiff_sin.comp contDiff_fst).mul
      (contDiff_const.sub (Real.contDiff_cos.comp contDiff_snd)))).smul
        (hb.contDiff_sideways.comp contDiff_snd))

/-- The blend of two simple circles is periodic in both coordinates. -/
theorem blend_periodic (ha : IsSimpleCircle g a) (hb : IsSimpleCircle g b) (Ka Kb : ℝ) (m n : ℤ)
    (p : ℝ × ℝ) : blend g a b Ka Kb (latticeShift m n p) = blend g a b Ka Kb p := by
  simp only [blend, latticeShift, ha.periodic.int_mul m _, hb.periodic.int_mul n _,
    ha.periodic_sideways.int_mul m _, hb.periodic_sideways.int_mul n _,
    Real.sin_add_int_mul_two_pi, Real.cos_add_int_mul_two_pi]

/-- On the first axis the blend is the first circle. -/
theorem blend_axis (h0 : a 0 = b 0) (Ka Kb u : ℝ) : blend g a b Ka Kb (u, 0) = a u := by
  simp [blend, h0]

/-- On the first line the bent map is an immersion into the surface after projecting. -/
theorem injective_fderiv_blend (ha : IsSimpleCircle g a) (hb : IsSimpleCircle g b)
    (h0 : a 0 = b 0) {V : Set (EuclideanSpace ℝ (Fin 3))}
    {R : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hV : IsOpen V)
    (hSV : Surface.standard g ⊆ V) (hR : ContDiffOn ℝ ∞ R V)
    (hRd : ∀ x ∈ Surface.standard g, ∀ w,
      fderiv ℝ (Surface.StandardModel.defect g) x w = 0 → fderiv ℝ R x w = w) {Ka Kb u : ℝ}
    (hK : ⟪fderiv ℝ R (a u) (deriv b 0), sideways g a u⟫ +
      Ka * (1 - Real.cos u) * ⟪sideways g a u, sideways g a u⟫ ≠ 0) :
    Injective (fderiv ℝ (R ∘ blend g a b Ka Kb) (u, 0)) := by
  have hbd : DifferentiableAt ℝ (blend g a b Ka Kb) (u, 0) :=
    (contDiff_blend ha hb Ka Kb).differentiable (by simp) _
  have hx : fderiv ℝ (blend g a b Ka Kb) (u, 0) (1, 0) = deriv a u := by
    have h := hbd.hasFDerivAt.comp_hasDerivAt u
      ((hasDerivAt_id u).prodMk (hasDerivAt_const u (0 : ℝ)))
    have e : blend g a b Ka Kb ∘ (fun x => (id x, (0 : ℝ))) = a :=
      funext fun x => blend_axis h0 Ka Kb x
    rw [e] at h
    exact h.deriv.symm
  have hy : fderiv ℝ (blend g a b Ka Kb) (u, 0) (0, 1) =
      deriv b 0 + (Ka * (1 - Real.cos u)) • sideways g a u := by
    have h := hbd.hasFDerivAt.comp_hasDerivAt (0 : ℝ)
      ((hasDerivAt_const (0 : ℝ) u).prodMk (hasDerivAt_id (0 : ℝ)))
    refine h.unique ?_
    have h1 : HasDerivAt (fun y : ℝ => a u + b y - a 0) (deriv b 0) 0 :=
      (((hb.contDiff.differentiable (by simp)) 0).hasDerivAt.const_add (a u)).sub_const (a 0)
    have h2 : HasDerivAt (fun y : ℝ => (Ka * (Real.sin y * (1 - Real.cos u))) • sideways g a u)
        ((Ka * (1 - Real.cos u)) • sideways g a u) 0 := by
      refine ((((Real.hasDerivAt_sin 0).mul_const (1 - Real.cos u)).const_mul Ka).smul_const
        (sideways g a u)).congr_deriv ?_
      simp
    have h3 : HasDerivAt (fun y : ℝ => (Kb * (Real.sin u * (1 - Real.cos y))) • sideways g b y)
        (0 : EuclideanSpace ℝ (Fin 3)) 0 := by
      refine (((((Real.hasDerivAt_cos 0).const_sub 1).const_mul (Real.sin u)).const_mul Kb).smul
        ((hb.contDiff_sideways.differentiable (by simp)) 0).hasDerivAt).congr_deriv ?_
      simp
    exact ((h1.add h2).add h3).congr_deriv (by rw [add_zero])
  have hRu : DifferentiableAt ℝ R (blend g a b Ka Kb (u, 0)) := by
    rw [blend_axis h0]
    exact (hR.contDiffAt (hV.mem_nhds (hSV (ha.mem u)))).differentiableAt (by simp)
  rw [fderiv_comp _ hRu hbd, injective_iff_map_eq_zero]
  rintro ⟨x, y⟩ hxy
  have hsplit : ((x, y) : ℝ × ℝ) = x • ((1, 0) : ℝ × ℝ) + y • ((0, 1) : ℝ × ℝ) := by simp
  rw [hsplit, ContinuousLinearMap.comp_apply, map_add, map_smul, map_smul, hx, hy, blend_axis h0,
    map_add, map_smul, map_smul, map_add, map_smul] at hxy
  rw [hRd _ (ha.mem u) (deriv a u) (by
      rw [← Manifold.inner_gradient_left, ha.inner_gradient_deriv]),
    hRd _ (ha.mem u) (sideways g a u) (by
      rw [← Manifold.inner_gradient_left]; exact (inner_normalIn _ _).1)] at hxy
  have h := congrArg (fun w => ⟪w, sideways g a u⟫) hxy
  have hperp : ⟪deriv a u, sideways g a u⟫ = 0 := (inner_normalIn _ _).2
  simp only [inner_add_left, real_inner_smul_left, inner_zero_left, hperp, mul_zero,
    zero_add] at h
  obtain rfl : y = 0 := (mul_eq_zero.1 h).resolve_right hK
  rw [zero_smul, add_zero, smul_eq_zero] at hxy
  obtain rfl : x = 0 := hxy.resolve_right (ha.deriv_ne_zero u)
  rfl

/-- Two simple circles which cross once span a torus with one puncture in the surface. -/
theorem exists_plumbing (ha : IsSimpleCircle g a) (hb : IsSimpleCircle g b) (h0 : a 0 = b 0)
    (hmeet : ∀ t u, a t = b u → (∃ m : ℤ, t = m * (2 * π)) ∧ ∃ n : ℤ, u = n * (2 * π))
    (hab : ∀ c : ℝ, c • deriv a 0 ≠ deriv b 0) (hba : ∀ c : ℝ, c • deriv b 0 ≠ deriv a 0)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsClosed C) (haC : ∀ t, a t ∉ C)
    (hbC : ∀ t, b t ∉ C) :
    ∃ Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiffOn ℝ ∞ Q puncturedPlane ∧
      (∀ m n p, Q (latticeShift m n p) = Q p) ∧
      (∀ p ∈ puncturedPlane, Q p ∈ Surface.standard g ∧ Q p ∉ C) ∧
      (∀ p ∈ puncturedPlane, Injective (fderiv ℝ Q p)) ∧
      (∀ p ∈ puncturedPlane, ∀ q ∈ puncturedPlane, Q p = Q q →
        ∃ m n, p = latticeShift m n q) ∧
      ∀ t, Q (t, 0) = a t ∧ Q (0, t) = b t := by
  obtain ⟨V, R, hV, hSV, hR, hRS, hRfix, hRd⟩ := exists_retraction g
  have hoff : ∀ {c d : ℝ → EuclideanSpace ℝ (Fin 3)}, IsSimpleCircle g c → IsSimpleCircle g d →
      c 0 = d 0 → (∀ r : ℝ, r • deriv c 0 ≠ deriv d 0) →
      ∃ K : ℝ, ∀ u, ⟪fderiv ℝ R (c u) (deriv d 0), sideways g c u⟫ +
        K * (1 - Real.cos u) * ⟪sideways g c u, sideways g c u⟫ ≠ 0 := by
    intro c d hc hd hcd hind
    refine exists_offset (Continuous.inner ?_ hc.contDiff_sideways.continuous)
      (hc.contDiff_sideways.continuous.inner hc.contDiff_sideways.continuous)
      (fun u => by rw [hc.periodic, hc.periodic_sideways])
      (fun u => by rw [hc.periodic_sideways])
      (fun u => real_inner_self_pos.2 (hc.sideways_ne_zero u)) ?_
    · exact (((hR.continuousOn_fderiv_of_isOpen hV (by simp)).comp_continuous hc.contDiff.continuous
        fun u => hSV (hc.mem u)).clm_apply continuous_const)
    · rw [hRd _ (hc.mem 0) _ (by
        rw [← Manifold.inner_gradient_left, hcd, hd.inner_gradient_deriv])]
      exact hc.inner_sideways_ne_zero hd hcd hind
  obtain ⟨Ka, hKa⟩ := hoff ha hb h0 hab
  obtain ⟨Kb, hKb⟩ := hoff hb ha h0.symm hba
  set f := R ∘ blend g a b Ka Kb with hf
  have hfa : ∀ t, f (t, 0) = a t := fun t => by
    rw [hf, comp_apply, blend_axis h0, hRfix _ (ha.mem t)]
  have hfb : ∀ t, f (0, t) = b t := fun t => by
    rw [hf, comp_apply, blend_swap h0, blend_axis h0.symm, hRfix _ (hb.mem t)]
  have hfp : ∀ m n p, f (latticeShift m n p) = f p := fun m n p => by
    rw [hf, comp_apply, comp_apply, blend_periodic ha hb]
  have hbl := contDiff_blend ha hb Ka Kb
  have hW₀ : IsOpen (blend g a b Ka Kb ⁻¹' V) := hV.preimage hbl.continuous
  have hfs₀ : ContDiffOn ℝ ∞ f (blend g a b Ka Kb ⁻¹' V) :=
    hR.comp hbl.contDiffOn fun _ h => h
  set W := blend g a b Ka Kb ⁻¹' V ∩ f ⁻¹' Cᶜ
  have hW : IsOpen W := hfs₀.continuousOn.isOpen_inter_preimage hW₀ hC.isOpen_compl
  have hl : ∀ m n p, p ∈ W → latticeShift m n p ∈ W := fun m n p h =>
    ⟨show blend g a b Ka Kb _ ∈ V by rw [blend_periodic ha hb]; exact h.1,
      show f _ ∉ C by rw [hfp]; exact h.2⟩
  have haxes : axes ⊆ W := by
    intro p hp
    obtain ⟨m, n, t, rfl | rfl⟩ := mem_axes_exists hp <;> refine hl m n _ ⟨?_, ?_⟩
    · show blend g a b Ka Kb (t, 0) ∈ V
      rw [blend_axis h0]
      exact hSV (ha.mem t)
    · show f (t, 0) ∉ C
      rw [hfa]
      exact haC t
    · show blend g a b Ka Kb (0, t) ∈ V
      rw [blend_swap h0, blend_axis h0.symm]
      exact hSV (hb.mem t)
    · show f (0, t) ∉ C
      rw [hfb]
      exact hbC t
  have hfd : ∀ p ∈ axes, Injective (fderiv ℝ f p) := by
    intro p hp
    obtain ⟨m, n, t, rfl | rfl⟩ := mem_axes_exists hp <;> rw [fderiv_latticeShift hfp]
    · exact injective_fderiv_blend ha hb h0 hV hSV hR hRd (hKa t)
    · have e : f = (R ∘ blend g b a Kb Ka) ∘ Prod.swap := funext fun q => by
        rw [hf, comp_apply, blend_swap h0]
        rfl
      have hd : DifferentiableAt ℝ (R ∘ blend g b a Kb Ka) (t, 0) :=
        DifferentiableAt.comp (t, 0) (by
          rw [blend_axis h0.symm]
          exact (hR.contDiffAt (hV.mem_nhds (hSV (hb.mem t)))).differentiableAt (by simp))
          ((contDiff_blend hb ha Kb Ka).differentiable (by simp) _)
      have hsw : HasFDerivAt (Prod.swap : ℝ × ℝ → ℝ × ℝ)
          (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ)) (0, t) :=
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).hasFDerivAt
      rw [e, (hd.hasFDerivAt.comp (x := ((0, t) : ℝ × ℝ)) hsw).fderiv]
      exact (injective_fderiv_blend hb ha h0.symm hV hSV hR hRd (hKb t)).comp
        (ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).injective
  have hfi : ∀ p ∈ axes, ∀ q ∈ axes, f p = f q → ∃ m n, p = latticeShift m n q := by
    intro p hp q hq h
    obtain ⟨m, n, t, hpe⟩ := mem_axes_exists hp
    obtain ⟨m', n', u, hqe⟩ := mem_axes_exists hq
    suffices ∀ x y : ℝ × ℝ, p = latticeShift m n x → q = latticeShift m' n' y →
        (∃ i j : ℤ, x = latticeShift i j y) → ∃ i j, p = latticeShift i j q by
      rcases hpe with hpe | hpe <;> rcases hqe with hqe | hqe <;>
        refine this _ _ hpe hqe ?_ <;>
        simp only [hpe, hqe, hfp, hfa, hfb] at h
      · obtain ⟨i, hi⟩ := ha.injective _ _ h
        exact ⟨i, 0, by simp [latticeShift, ← hi]⟩
      · obtain ⟨⟨i, hi⟩, j, hj⟩ := hmeet _ _ h
        exact ⟨i, -j, by simp [latticeShift, hi, hj]⟩
      · obtain ⟨⟨i, hi⟩, j, hj⟩ := hmeet _ _ h.symm
        exact ⟨-i, j, by simp [latticeShift, hi, hj]⟩
      · obtain ⟨i, hi⟩ := hb.injective _ _ h
        exact ⟨0, i, by simp [latticeShift, ← hi]⟩
    rintro x y rfl rfl ⟨i, j, rfl⟩
    exact ⟨m + i - m', n + j - n', by
      rw [latticeShift_latticeShift, latticeShift_latticeShift, sub_add_cancel, sub_add_cancel]⟩
  obtain ⟨ε, hε, hεW, hεd, hεi⟩ :=
    exists_crossNhd_injOn hW haxes hl (hfs₀.mono inter_subset_left) hfp hfd hfi
  obtain ⟨P, hP, hPl, hPd, hPi, hPfix, hPε⟩ := exists_push hε
  refine ⟨f ∘ P, (hfs₀.mono inter_subset_left).comp hP fun p hp => hεW (hPε p hp),
    fun m n p => by rw [comp_apply, comp_apply, hPl, hfp],
    fun p hp => ⟨hRS (hεW (hPε p hp)).1, (hεW (hPε p hp)).2⟩, fun p hp => ?_,
    fun p hp q hq h => ?_,
    fun t => by rw [comp_apply, comp_apply, (hPfix t).1, (hPfix t).2, hfa, hfb]; exact ⟨rfl, rfl⟩⟩
  · rw [fderiv_comp p
      ((hfs₀.contDiffAt (hW₀.mem_nhds (hεW (hPε p hp)).1)).differentiableAt (by simp))
      ((hP.contDiffAt (isOpen_puncturedPlane.mem_nhds hp)).differentiableAt (by simp))]
    exact (hεd _ (hPε p hp)).comp (hPd p hp)
  · obtain ⟨m, n, hmn⟩ := hεi _ (hPε p hp) _ (hPε q hq) h
    exact ⟨m, n, hPi p hp q hq m n hmn⟩

/-- The fibres of genus one: the arms with signs `sa`, `sb` span a torus with one puncture which
misses the two side circles of opposite signs. -/
theorem exists_fibre_plumbing {sa sb : ℝ} (hsa : sa ^ 2 = 1) (hsb : sb ^ 2 = 1) :
    ∃ Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3), ContDiffOn ℝ ∞ Q puncturedPlane ∧
      (∀ m n p, Q (latticeShift m n p) = Q p) ∧
      (∀ p ∈ puncturedPlane, Q p ∈ Surface.standard 2 ∧
        Q p ∉ range (sideA (-sa)) ∪ range (sideB (-sb))) ∧
      (∀ p ∈ puncturedPlane, Injective (fderiv ℝ Q p)) ∧
      (∀ p ∈ puncturedPlane, ∀ q ∈ puncturedPlane, Q p = Q q →
        ∃ m n, p = latticeShift m n q) ∧
      ∀ t, Q (t, 0) = armA sa t ∧ Q (0, t) = armB sb t := by
  have hA : IsSimpleCircle 2 (armA sa) :=
    ⟨contDiff_liftedCircle _ _ _ _ (by norm_num), periodic_liftedCircle _ _ _ _ _ _, armA_mem hsa,
      deriv_liftedCircle_ne_zero (by norm_num) (by norm_num),
      fun t u h => liftedCircle_injective (by norm_num) h⟩
  have hB : IsSimpleCircle 2 (armB sb) :=
    ⟨contDiff_liftedCircle _ _ _ _ (by norm_num), periodic_liftedCircle _ _ _ _ _ _, armB_mem hsb,
      deriv_liftedCircle_ne_zero (by norm_num) (by norm_num),
      fun t u h => liftedCircle_injective (by norm_num) h⟩
  refine exists_plumbing hA hB ((arm_zero sa sb).1.trans (arm_zero sa sb).2.symm)
    (fun t u h => armA_eq_armB h) (fun c h => ?_) (fun c h => ?_)
    (((periodic_liftedCircle _ _ _ _ _ _).compact_of_continuous Real.two_pi_pos.ne'
      (contDiff_liftedCircle _ _ _ _ (by norm_num)).continuous).isClosed.union
      ((periodic_liftedCircle _ _ _ _ _ _).compact_of_continuous Real.two_pi_pos.ne'
        (contDiff_liftedCircle _ _ _ _ (by norm_num)).continuous).isClosed)
    (fun t => ?_) (fun t => ?_)
  · apply arms_transversal hsa hsb
    rw [← h]
    simp
    ring
  · apply arms_transversal hsa hsb
    rw [← h]
    simp
    ring
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    exacts [armA_ne_sideA hsa t u hu.symm, armA_ne_sideB sa (-sb) t u hu.symm]
  · rintro (⟨u, hu⟩ | ⟨u, hu⟩)
    exacts [armB_ne_sideA sb (-sa) t u hu.symm, armB_ne_sideB hsb t u hu.symm]

end FloerLinks.Greene.Fibre

end
