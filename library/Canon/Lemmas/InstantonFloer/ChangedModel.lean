/-
Model connections of singular bundle data that are changed near the surface and the sheet.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.ChangedForms

/-!
# Changes of a model connection near the surface and the sheet

A model connection of singular bundle data over `ℝ × S³` that is reducible near a point of the
surface or the sheet may be changed there by a gauge transformation or by a real one-form that is
smooth across the surface and the sheet.

## Main definitions

* `SingularInstanton.IsReducedOn`: connections that are reducible near the surface and the sheet.
* `SingularInstanton.IsTransformOn`, `SingularInstanton.IsSumOn`: the two changes.

## Main results

* `SingularInstanton.IsTransformOn.exists_isReducedOn`, `SingularInstanton.IsReducedOn.of_isSumOn`:
  the changed connection is reducible.
* `SingularInstanton.IsSingularModelAlong.of_forall_exists`: it is a model connection.
-/

open scoped Quaternion ContDiff Topology Real
open Set Filter FurtherProofs FurtherProofs.InstantonKnot
open FurtherProofs.PropertyP.Local (formCurvature gaugeForm formCurvature_gaugeForm)

noncomputable section

namespace SingularInstanton

variable {S R U : Set (ℝ × ℍ[ℝ])} {A A' : PairPath} {n : ℝ → ℍ[ℝ] → ℍ[ℝ]} {t : ℝ} {x : ℍ[ℝ]}

/-- Over the part of the complement of `S` and `R` in `U` the field `n` of imaginary unit
quaternions is parallel for the connection `A`, and the curvature of `A` is `β n` for a real
two-form `β` that is smooth across `S` and `R`. -/
def IsReducedOn (S R U : Set (ℝ × ℍ[ℝ])) (A : PairPath) (n : ℝ → ℍ[ℝ] → ℍ[ℝ]) : Prop :=
  ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => n q.1 (‖q.2‖⁻¹ • q.2))
      {q | (q.1, ‖q.2‖⁻¹ • q.2) ∈ U ∧ ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S R q.1} ∧
    ∃ E β : Fin 3 → ℝ → ℍ[ℝ] → ℝ,
      (∀ k, ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => E k q.1 (‖q.2‖⁻¹ • q.2))
          {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U} ∧
        ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => β k q.1 (‖q.2‖⁻¹ • q.2))
          {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U}) ∧
      ∀ t, ∀ x ∈ sliceComplement S R t, (t, x) ∈ U → (n t x).re = 0 ∧ ‖n t x‖ = 1 ∧
        (∀ k, curvatureElectric A t k x = E k t x • n t x ∧
          curvatureForm (A t).2 k x = β k t x • n t x) ∧
        deriv (fun s => n s x) t + ⁅(A t).1 x, n t x⁆ = 0 ∧ ∀ k, covDeriv (A t).2 (n t) k x = 0

/-- Over the part of the complement of `S` and `R` in `U` the connection `A'` is the gauge transform
of `A` by a smooth function. -/
def IsTransformOn (S R U : Set (ℝ × ℍ[ℝ])) (A A' : PairPath) : Prop :=
  ∃ g : ℝ → ℍ[ℝ] → ℍ[ℝ], ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => g q.1 (‖q.2‖⁻¹ • q.2))
      {q | (q.1, ‖q.2‖⁻¹ • q.2) ∈ U ∧ ‖q.2‖⁻¹ • q.2 ∈ sliceComplement S R q.1} ∧
    ∀ t, ∀ x ∈ sliceComplement S R t, (t, x) ∈ U → ‖g t x‖ = 1 ∧
      (A' t).1 x = (g t x)⁻¹ * (A t).1 x * g t x + (g t x)⁻¹ * deriv (fun s => g s x) t ∧
      ∀ k, (A' t).2 k x = gaugeTransform (g t) (A t).2 k x

/-- Over the part of the complement of `S` and `R` in `U` the connection `A'` is `A + b n` for a
real one-form `b` that is smooth across `S` and `R`. -/
def IsSumOn (S R U : Set (ℝ × ℍ[ℝ])) (n : ℝ → ℍ[ℝ] → ℍ[ℝ]) (A A' : PairPath) : Prop :=
  ∃ b : Fin 4 → ℝ → ℍ[ℝ] → ℝ,
    (∀ μ, ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => b μ q.1 (‖q.2‖⁻¹ • q.2))
      {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U}) ∧
    ∀ t, ∀ x ∈ sliceComplement S R t, (t, x) ∈ U → (A' t).1 x = (A t).1 x + b 0 t x • n t x ∧
      ∀ k, (A' t).2 k x = (A t).2 k x + b k.succ t x • n t x

/-! ### The part of the complement in an open set -/

/-- The part of the complement of `S` and `R` in `U`, at the time `t`. -/
private def part (S R U : Set (ℝ × ℍ[ℝ])) (t : ℝ) : Set ℍ[ℝ] :=
  {x | (t, x) ∈ U ∧ x ∈ sliceComplement S R t}

/-- The rays over the part of the complement of `S` and `R` in `U`. -/
private def cone (S R U : Set (ℝ × ℍ[ℝ])) : Set (ℝ × ℍ[ℝ]) :=
  {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U ∩ (S ∪ R)ᶜ}

private theorem mem_part : ∀ q ∈ cone S R U, q.2 ≠ 0 ∧ ‖q.2‖⁻¹ • q.2 ∈ part S R U q.1 :=
  fun _ hq => ⟨hq.1, hq.2.1, norm_smul_inv_norm hq.1, fun h => hq.2.2 (.inl h),
    fun h => hq.2.2 (.inr h)⟩

private theorem mem_cone (hx : x ∈ sliceComplement S R t) (hxU : (t, x) ∈ U) :
    (t, x) ∈ cone S R U := by
  refine ⟨norm_ne_zero_iff.1 (hx.1.trans_ne one_ne_zero), ?_⟩
  simp only [hx.1, inv_one, one_smul]
  exact ⟨hxU, fun h => h.elim hx.2.1 hx.2.2⟩

private theorem isSmoothOver_part
    (hA : IsSmoothSection (sliceComplement S R) fun t => restrict (sliceComplement S R t) (A t))
    (μ : Fin 4) : IsSmoothOver (part S R U) (component A μ) :=
  (Orbifold.isSmoothOver_component hA μ).mono fun _ hq => hq.2

/-! ### Small circles -/

/-- The circle of radius `p.1` in the disc `δ`, at the time `p.2`. -/
private def circle (δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]) (p : ℝ × ℝ) : ℝ × ℍ[ℝ] :=
  δ (p.1 • !₂[Real.cos p.2, Real.sin p.2])

section Circle

variable {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]} (hδ : ContDiff ℝ ∞ δ)
include hδ

private theorem contDiff_circle : ContDiff ℝ ∞ (circle δ) := by
  refine hδ.comp (contDiff_fst.smul (contDiff_euclidean.2 fun i => ?_))
  fin_cases i
  exacts [Real.contDiff_cos.comp contDiff_snd, Real.contDiff_sin.comp contDiff_snd]

/-- The values of a one-form on the velocities of small circles are small. -/
private theorem eventually_apply_deriv_lt {B : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ] →L[ℝ] ℝ}
    (hB : ContinuousAt B (δ 0)) {ε : ℝ} (hε : 0 < ε) : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ τ ∈ Icc 0 (2 * π),
      |B (circle δ (r, τ)) (deriv (fun s => circle δ (r, s)) τ)| < ε := by
  have hc := contDiff_circle hδ
  have hd (r τ : ℝ) : deriv (fun s => circle δ (r, s)) τ = fderiv ℝ (circle δ) (r, τ) (0, 1) :=
    ((hc.differentiable (by simp) (r, τ)).hasFDerivAt.comp_hasDerivAt τ
      ((hasDerivAt_const τ r).prodMk (hasDerivAt_id τ))).deriv
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun τ _ => ?_
  have h0 : circle δ (0, τ) = δ 0 := by simp [circle]
  have h1 : fderiv ℝ (circle δ) (0, τ) (0, 1) = 0 := by
    rw [← hd]
    simp [circle]
  have h2 : ContinuousAt (fun p => |B (circle δ p) (fderiv ℝ (circle δ) p (0, 1))|) (0, τ) :=
    ((ContinuousAt.comp (g := B) (h0.symm ▸ hB) hc.continuous.continuousAt).clm_apply
      ((hc.continuous_fderiv (by simp)).clm_apply continuous_const).continuousAt).abs
  simp only [hd]
  exact h2.eventually_lt continuousAt_const (by simpa [h1] using hε)

/-- Small circles lie in the complement and near the centre. -/
private theorem eventually_circle_mem
    (h1 : ∀ y, ‖y‖ ≤ 1 → ‖(δ y).2‖ = 1 ∧ (y ≠ 0 → δ y ∉ S ∪ R)) (hU : IsOpen U) (h0 : δ 0 ∈ U) :
    ∀ᶠ r in 𝓝[>] 0, ∀ τ, ‖(circle δ (r, τ)).2‖ = 1 ∧ circle δ (r, τ) ∈ cone S R U := by
  obtain ⟨ε, hε, hb⟩ := Metric.mem_nhds_iff.1
    (hδ.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds h0))
  filter_upwards [Ioo_mem_nhdsGT (lt_min hε one_pos)] with r hr τ
  have hr' : ‖r • !₂[Real.cos τ, Real.sin τ]‖ = r := by
    rw [norm_smul, EuclideanSpace.norm_eq]
    simp [abs_of_pos hr.1]
  have h2 := h1 _ (hr'.trans_le (hr.2.le.trans (min_le_right _ _)))
  refine ⟨h2.1, norm_ne_zero_iff.1 (h2.1.trans_ne one_ne_zero), ?_⟩
  rw [circle, h2.1, inv_one, one_smul]
  exact ⟨hb (mem_ball_zero_iff.2 (hr'.trans_lt (hr.2.trans_le (min_le_left _ _)))),
    h2.2 (norm_ne_zero_iff.1 (hr'.trans_ne hr.1.ne'))⟩

end Circle

section Changes

variable (hS : IsClosed S) (hR : IsClosed R)
include hS hR

private theorem isOpen_cone (hU : IsOpen U) : IsOpen (cone S R U) :=
  isOpen_normalize_preimage (hU.inter (hS.union hR).isOpen_compl)

variable
  (hA : IsSmoothSection (sliceComplement S R) fun t => restrict (sliceComplement S R t) (A t))
  (hA' : IsSmoothSection (sliceComplement S R) fun t => restrict (sliceComplement S R t) (A' t))
include hA hA'

/-! ### Reducible connections -/

section Reduced

variable (hU : IsOpen U) (hn : IsReducedOn S R U A n)
include hU hn

/-- **A gauge transform of a reducible connection** is reducible. -/
theorem IsTransformOn.exists_isReducedOn (hg : IsTransformOn S R U A A') :
    ∃ n', IsReducedOn S R U A' n' := by
  obtain ⟨hn, E, β, hEβ, h⟩ := hn
  obtain ⟨g, hg, h'⟩ := hg
  have hO := isOpen_cone hS hR hU
  have hg' : IsSmoothOver (part S R U) g := hg
  have hn' : IsSmoothOver (part S R U) n := hn
  let m : ℝ → ℍ[ℝ] → ℍ[ℝ] := fun t x => star (g t x) * n t x * g t x
  have hm : IsSmoothOver (part S R U) m :=
    ((PropertyP.conjugation.contDiff.comp_contDiffOn hg).mul hn).mul hg
  have hmg {t x} (hx : x ∈ part S R U t) : g t x * m t x = n t x * g t x := by
    have h1 : g t x * star (g t x) = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, (h' t x hx.2 hx.1).1]
      simp
    rw [← mul_assoc, ← mul_assoc, h1, one_mul]
  refine ⟨m, hm, E, β, hEβ, fun t x hx hxU => ?_⟩
  obtain ⟨hre, hn1, hF, hp0, hp⟩ := h t x hx hxU
  have hg1 := (h' t x hx hxU).1
  have hq := mem_cone hx hxU
  have hx1 : ‖x‖⁻¹ • x = x := by rw [hx.1, inv_one, one_smul]
  set u : ℝ × ℍ[ℝ] → ℍ[ℝ] := fun z => g z.1 (‖z.2‖⁻¹ • z.2)
  have hu : u (t, x) = g t x := congrArg (g t) hx1
  have hu0 : u (t, x) ≠ 0 := hu ▸ norm_ne_zero_iff.1 (hg1.trans_ne one_ne_zero)
  have hu' : ContDiffAt ℝ ∞ u (t, x) := hg'.contDiffAt_radial mem_part hO hq
  have he : cylinderForm A' =ᶠ[𝓝 (t, x)] gaugeForm u (cylinderForm A) := by
    filter_upwards [hO.mem_nhds hq] with z hz
    exact cylinderForm_eq_gaugeForm hO mem_part hg' (fun t x hx => (h' t x hx.2 hx.1).2) hz
  have hF' (r : ℝ) (v w : ℝ × ℍ[ℝ]) (h0 : formCurvature (cylinderForm A) (t, x) v w = r • n t x) :
      formCurvature (cylinderForm A') (t, x) v w = r • m t x := by
    rw [formCurvature, he.fderiv_eq, he.eq_of_nhds, ← formCurvature,
      formCurvature_gaugeForm (hu'.of_le ENat.LEInfty.out) hu0 ((contDiffAt_cylinderForm
        (isSmoothOver_part hA) hO mem_part hq).of_le ENat.LEInfty.out), h0, mul_smul_comm,
      smul_mul_assoc, mul_assoc, hu, ← hmg ⟨hxU, hx⟩, ← hu, inv_mul_cancel_left₀ hu0]
  have e := formCurvature_cylinderForm_frame hO mem_part (isSmoothOver_part hA) hq hx.1
  have e' := formCurvature_cylinderForm_frame hO mem_part (isSmoothOver_part hA') hq hx.1
  have d := fderiv_add_lie_cylinderForm_frame (A := A) hO mem_part hn' hq hx.1
  have d' := fderiv_add_lie_cylinderForm_frame (A := A') hO mem_part hm hq hx.1
  have key (v : ℝ × ℍ[ℝ]) (h0 : fderiv ℝ (fun z : ℝ × ℍ[ℝ] => n z.1 (‖z.2‖⁻¹ • z.2)) (t, x) v +
      ⁅cylinderForm A (t, x) v, n t x⁆ = 0) :
      fderiv ℝ (fun z : ℝ × ℍ[ℝ] => m z.1 (‖z.2‖⁻¹ • z.2)) (t, x) v +
        ⁅cylinderForm A' (t, x) v, m t x⁆ = 0 := by
    have h1 := mul_fderiv_add_lie_gaugeForm (α := cylinderForm A) (hu'.differentiableAt (by simp))
      ((hn'.contDiffAt_radial mem_part hO hq).differentiableAt (by simp))
      ((hm.contDiffAt_radial mem_part hO hq).differentiableAt (by simp)) hu0
      (by filter_upwards [hO.mem_nhds hq] with z hz using hmg (mem_part z hz).2) v
    simp only [hx1] at h1
    rw [h0, zero_mul, ← he.eq_of_nhds] at h1
    exact (mul_eq_zero.1 h1).resolve_left hu0
  refine ⟨?_, by simp [m, hg1, hn1], fun k => ⟨?_, ?_⟩, d'.1.symm.trans (key _ (d.1.trans hp0)),
    fun k => (d'.2 k).symm.trans (key _ ((d.2 k).trans (hp k)))⟩
  · rw [← Quaternion.star_eq_neg]
    simp [m, Quaternion.star_eq_neg.2 hre, mul_assoc]
  · rw [← (e' k).1, hF' _ _ _ ((e k).1.trans (hF k).1)]
  · rw [← (e' k).2, hF' _ _ _ ((e k).2.trans (hF k).2)]

/-- **The sum of a reducible connection and a multiple of its parallel field** is reducible. -/
theorem IsReducedOn.of_isSumOn (hb : IsSumOn S R U n A A') : IsReducedOn S R U A' n := by
  obtain ⟨hn, E, β, hEβ, h⟩ := hn
  obtain ⟨b, hb, h'⟩ := hb
  have hO := isOpen_cone hS hR hU
  have hn' : IsSmoothOver (part S R U) n := hn
  have hB := contDiffOn_realCylinderForm hb
  have hO' := isOpen_normalize_preimage hU
  set O' : Set (ℝ × ℍ[ℝ]) := {q | q.2 ≠ 0 ∧ (q.1, ‖q.2‖⁻¹ • q.2) ∈ U}
  set B := realCylinderForm b
  set D : (v w q : ℝ × ℍ[ℝ]) → ℝ := fun v w q => fderiv ℝ B q v w - fderiv ℝ B q w v
  refine ⟨hn, fun k t x => E k t x + D (1, 0) (0, x * imUnit k) (t, x),
    fun k t x => β k t x + D (0, x * imUnit (k + 1)) (0, x * imUnit (k + 2)) (t, x), ?_,
    fun t x hx hxU => ?_⟩
  · have hρ : ContDiffOn ℝ ∞ (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) O' := fun q hq =>
      (contDiffAt_fst.prodMk (((contDiffAt_snd.norm ℝ hq.1).inv (norm_ne_zero_iff.2 hq.1)).smul
        contDiffAt_snd)).contDiffWithinAt
    have hρ' : MapsTo (fun q : ℝ × ℍ[ℝ] => (q.1, ‖q.2‖⁻¹ • q.2)) O' O' := fun q hq => by
      have h1 : ‖‖q.2‖⁻¹ • q.2‖ = 1 := norm_smul_inv_norm hq.1
      refine ⟨norm_ne_zero_iff.1 (h1.trans_ne one_ne_zero), ?_⟩
      simpa only [h1, inv_one, one_smul] using hq.2
    have hD {V W : ℝ × ℍ[ℝ] → ℝ × ℍ[ℝ]} (hV : ContDiffOn ℝ ∞ V O') (hW : ContDiffOn ℝ ∞ W O') :
        ContDiffOn ℝ ∞ (fun q => D (V q) (W q) (q.1, ‖q.2‖⁻¹ • q.2)) O' := by
      have h1 := (hB.fderiv_of_isOpen (m := ∞) hO' (by simp)).comp hρ hρ'
      exact ((h1.clm_apply hV).clm_apply hW).sub ((h1.clm_apply hW).clm_apply hV)
    have hu (k : Fin 3) : ContDiffOn ℝ ∞
        (fun q : ℝ × ℍ[ℝ] => ((0 : ℝ), (‖q.2‖⁻¹ • q.2) * imUnit k)) O' :=
      contDiffOn_const.prodMk ((contDiffOn_snd.comp hρ (mapsTo_univ _ _)).mul contDiffOn_const)
    exact fun k => ⟨(hEβ k).1.add (hD contDiffOn_const (hu _)), (hEβ k).2.add (hD (hu _) (hu _))⟩
  obtain ⟨hre, hn1, hF, hp0, hp⟩ := h t x hx hxU
  have hq := mem_cone hx hxU
  have hx1 : ‖x‖⁻¹ • x = x := by rw [hx.1, inv_one, one_smul]
  have e := formCurvature_cylinderForm_frame hO mem_part (isSmoothOver_part hA) hq hx.1
  have e' := formCurvature_cylinderForm_frame hO mem_part (isSmoothOver_part hA') hq hx.1
  have hF' (v w : ℝ × ℍ[ℝ]) : formCurvature (cylinderForm A') (t, x) v w =
      formCurvature (cylinderForm A) (t, x) v w + D v w (t, x) • n t x := by
    have h1 := formCurvature_eq_add_smul (m := fun z : ℝ × ℍ[ℝ] => n z.1 (‖z.2‖⁻¹ • z.2))
      ((contDiffAt_cylinderForm (isSmoothOver_part hA) hO mem_part hq).differentiableAt (by simp))
      ((contDiffAt_cylinderForm (isSmoothOver_part hA') hO mem_part hq).differentiableAt (by simp))
      ((hB.contDiffAt (hO'.mem_nhds ⟨hq.1, hq.2.1⟩)).differentiableAt (by simp))
      ((hn'.contDiffAt_radial mem_part hO hq).differentiableAt (by simp))
      (by
        filter_upwards [hO.mem_nhds hq] with z hz v
        exact cylinderForm_eq_add_smul (fun t x hx => h' t x hx.2 hx.1) (mem_part z hz).2 v)
      (fun v => by
        rw [fderiv_add_lie_cylinderForm hn' mem_part hO hq]
        simp [hx1, hp0, hp]) v w
    simpa only [hx1] using h1
  refine ⟨hre, hn1, fun k => ⟨?_, ?_⟩, ?_, fun k => ?_⟩
  · rw [← (e' k).1, hF', (e k).1, (hF k).1, add_smul]
  · rw [← (e' k).2, hF', (e k).2, (hF k).2, add_smul]
  · rw [(h' t x hx hxU).1, Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
      add_sub_add_right_eq_sub, ← Ring.lie_def, hp0]
  · rw [← hp k, covDeriv, covDeriv, (h' t x hx hxU).2, Ring.lie_def, add_mul, mul_add,
      smul_mul_assoc, mul_smul_comm, add_sub_add_right_eq_sub, ← Ring.lie_def]

end Reduced

/-! ### Holonomies -/

/-- Around small circles the holonomies of the two connections are conjugate, up to a small
error. -/
private theorem exists_tendsto_holonomyCylinder {δ : EuclideanSpace ℝ (Fin 2) → ℝ × ℍ[ℝ]}
    (hδ : ContDiff ℝ ∞ δ) (h1 : ∀ y, ‖y‖ ≤ 1 → ‖(δ y).2‖ = 1 ∧ (y ≠ 0 → δ y ∉ S ∪ R))
    (hU : IsOpen U) (h0 : δ 0 ∈ U) (h : IsTransformOn S R U A A' ∨
      ∃ n, (∀ t, ∀ x ∈ sliceComplement S R t, (t, x) ∈ U → ‖n t x‖ = 1) ∧ IsSumOn S R U n A A') :
    ∃ v : ℝ → ℍ[ℝ], (∀ᶠ r in 𝓝[>] 0, v r ≠ 0) ∧ Tendsto (fun r => holonomyCylinder A' (fun τ =>
      circle δ (r, τ)) - (v r)⁻¹ * holonomyCylinder A (fun τ => circle δ (r, τ)) * v r)
        (𝓝[>] 0) (𝓝 0) := by
  have hO := isOpen_cone hS hR hU
  have hre (μ t) (x : ℍ[ℝ]) (hx : x ∈ part S R U t) := Orbifold.re_component hA μ hx.2
  have hre' (μ t) (x : ℍ[ℝ]) (hx : x ∈ part S R U t) := Orbifold.re_component hA' μ hx.2
  have hc (r : ℝ) : ContDiff ℝ ∞ fun τ => circle δ (r, τ) :=
    (contDiff_circle hδ).comp (contDiff_const.prodMk contDiff_id)
  have hmem := eventually_circle_mem hδ h1 hU h0
  obtain ⟨g, hg, h'⟩ | ⟨n, hn, b, hb, h'⟩ := h
  · have hg0 (t) (x : ℍ[ℝ]) (hx : x ∈ part S R U t) : g t x ≠ 0 :=
      norm_ne_zero_iff.1 ((h' t x hx.2 hx.1).1.trans_ne one_ne_zero)
    refine ⟨fun r => g (circle δ (r, 0)).1 (circle δ (r, 0)).2, hmem.mono fun r hr => ?_,
      tendsto_const_nhds.congr' (hmem.mono fun r hr => ?_)⟩
    · have h2 := hg0 _ _ (mem_part _ (hr 0).2).2
      rwa [(hr 0).1, inv_one, one_smul] at h2
    · exact (sub_eq_zero.2 (holonomyCylinder_gaugeTransform hO mem_part (isSmoothOver_part hA) hre
        (hc r) (fun τ => (hr τ).2) (isSmoothOver_part hA') hre' (fun τ => (hr τ).1)
        (by simp [circle]) hg hg0 fun t x hx => (h' t x hx.2 hx.1).2)).symm
  · refine ⟨1, .of_forall fun _ => one_ne_zero, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
    have h2 := (h1 0 (by simp)).1
    have hB : ContinuousAt (realCylinderForm b) (δ 0) :=
      ((contDiffOn_realCylinderForm hb).contDiffAt ((isOpen_normalize_preimage hU).mem_nhds
        ⟨norm_ne_zero_iff.1 (h2.trans_ne one_ne_zero), by
          simpa only [h2, inv_one, one_smul] using h0⟩)).continuousAt
    filter_upwards [hmem, nhdsWithin_le_nhds (eventually_apply_deriv_lt hδ hB
      (div_pos hε (mul_pos four_pos Real.pi_pos)))] with r hr hr'
    rw [dist_zero_right, Pi.one_apply, inv_one, one_mul, mul_one]
    refine (norm_holonomyCylinder_sub_le hO mem_part (isSmoothOver_part hA) hre (hc r)
      (fun τ => (hr τ).2) (isSmoothOver_part hA') hre' (fun τ => (hr τ).1) (C := ε / (4 * π))
      fun τ hτ => ?_).trans_lt ?_
    · have h3 := (mem_part _ (hr τ).2).2
      rw [cylinderForm_eq_add_smul (fun t x hx => h' t x hx.2 hx.1) h3, add_sub_cancel_left,
        norm_smul, hn _ _ h3.2 h3.1, mul_one]
      exact (hr' τ hτ).le
    · field_simp
      linarith

end Changes

/-- **Changes of a model connection** near the surface and the sheet.  A smooth connection `A'` is a
model connection if near every point of the surface and the sheet it agrees with the model
connection `A`, or `A` is reducible there and `A'` is a gauge transform of `A` or the sum of `A` and
of the parallel field times a real one-form that is smooth across the surface and the sheet. -/
theorem IsSingularModelAlong.of_forall_exists (hS : IsClosed S) (hR : IsClosed R)
    (hA : IsSingularModelAlong S R A)
    (hA' : IsSmoothSection (sliceComplement S R) fun t => restrict (sliceComplement S R t) (A' t))
    (h : ∀ p ∈ S ∪ R, ∃ U, IsOpen U ∧ p ∈ U ∧ ((∀ t, ∀ x ∈ sliceComplement S R t, (t, x) ∈ U →
        (A' t).1 x = (A t).1 x ∧ ∀ k, (A' t).2 k x = (A t).2 k x) ∨
      ∃ n, IsReducedOn S R U A n ∧ (IsTransformOn S R U A A' ∨ IsSumOn S R U n A A'))) :
    IsSingularModelAlong S R A' := by
  refine ⟨hA', fun p hp => ?_, fun δ hδ h1 => ?_⟩
  · obtain ⟨U, hU, hpU, h⟩ := h p hp
    obtain h | ⟨n, hn, h⟩ := h
    · obtain ⟨V, n, E, β, hV, hpV, hn, hEβ, hF⟩ := hA.2.1 p hp
      refine ⟨U ∩ V, n, E, β, hU.inter hV, ⟨hpU, hpV⟩, hn.mono fun q hq => ⟨hq.1.2, hq.2⟩,
        fun k => ⟨(hEβ k).1.mono fun q hq => ⟨hq.1, hq.2.2⟩,
          (hEβ k).2.mono fun q hq => ⟨hq.1, hq.2.2⟩⟩, fun t x hx hxU => ?_⟩
      obtain ⟨hre, hn1, hF, hp⟩ := hF t x hx hxU.2
      have hO := isOpen_cone hS hR hU
      have hq := mem_cone hx hxU.1
      have he : cylinderForm A' =ᶠ[𝓝 (t, x)] cylinderForm A := by
        filter_upwards [hO.mem_nhds hq] with z hz
        refine ContinuousLinearMap.ext fun v => ?_
        have h1 := h _ _ (mem_part z hz).2.2 (mem_part z hz).2.1
        simp only [cylinderForm_apply, GaugeAnalysis.HopfFlat.radialForm_apply, h1.1, h1.2]
      have e := formCurvature_cylinderForm_frame hO mem_part (isSmoothOver_part hA.1) hq hx.1
      have e' := formCurvature_cylinderForm_frame hO mem_part (isSmoothOver_part hA') hq hx.1
      simp only [formCurvature, he.fderiv_eq, he.eq_of_nhds] at e e'
      refine ⟨hre, hn1, fun k => ?_, ?_⟩
      · rw [← (e' k).1, ← (e' k).2, (e k).1, (e k).2]
        exact hF k
      · simpa only [covDeriv, (h t x hx hxU.1).1, (h t x hx hxU.1).2] using hp
    · obtain ⟨n', hn', E, β, hEβ, h⟩ : ∃ n', IsReducedOn S R U A' n' := h.elim
        (fun h => h.exists_isReducedOn hS hR hA.1 hA' hU hn)
        fun h => ⟨n, hn.of_isSumOn hS hR hA.1 hA' hU h⟩
      refine ⟨U, n', E, β, hU, hpU, hn', hEβ, fun t x hx hxU => ?_⟩
      obtain ⟨h2, h3, h4, h5⟩ := h t x hx hxU
      exact ⟨h2, h3, h4, fun _ => h5⟩
  · have key (h0 : δ 0 ∈ S ∪ R) := (h _ h0).elim fun U hU =>
      exists_tendsto_holonomyCylinder hS hR hA.1 hA' hδ h1 hU.1 hU.2.1 <| by
        obtain h | ⟨n, ⟨-, E, β, -, hn⟩, h | h⟩ := hU.2.2
        · exact .inr ⟨fun _ _ => 1, fun _ _ _ _ => norm_one, 0, fun μ => contDiffOn_const,
            fun t x hx hxU => by simpa using h t x hx hxU⟩
        · exact .inl h
        · exact .inr ⟨n, fun t x hx hxU => (hn t x hx hxU).2.1, h⟩
    refine ⟨fun h0 htr => ?_, fun h0 h0' htr => ?_⟩
    · obtain ⟨v, hv, hvt⟩ := key (.inl h0)
      have h2 := ((Quaternion.continuous_re.tendsto _).comp hvt).add ((hA.2.2 δ hδ h1).1 h0 htr)
      rw [Quaternion.re_zero, add_zero] at h2
      refine h2.congr' (hv.mono fun r hr => ?_)
      rw [Function.comp_apply, Quaternion.re_sub, mul_assoc, PropertyP.re_mul_comm, mul_assoc,
        mul_inv_cancel₀ hr, mul_one]
      exact sub_add_cancel _ _
    · obtain ⟨v, hv, hvt⟩ := key (.inr h0)
      have h2 := tendsto_iff_norm_sub_tendsto_zero.1 ((hA.2.2 δ hδ h1).2 h0 h0' htr)
      have h3 : Tendsto (fun r => (v r)⁻¹ * holonomyCylinder A (fun τ => circle δ (r, τ)) * v r)
          (𝓝[>] 0) (𝓝 (-1)) := by
        refine tendsto_iff_norm_sub_tendsto_zero.2 (h2.congr' (hv.mono fun r hr => ?_))
        have h4 (h : ℍ[ℝ]) : (v r)⁻¹ * h * v r - -1 = (v r)⁻¹ * (h - -1) * v r := by
          simp [mul_add, add_mul, hr]
        beta_reduce
        rw [h4, norm_mul, norm_mul, norm_inv, mul_comm,
          mul_inv_cancel_left₀ (norm_ne_zero_iff.2 hr)]
        rfl
      have h4 := hvt.add h3
      simp only [sub_add_cancel, zero_add] at h4
      exact h4

end SingularInstanton
