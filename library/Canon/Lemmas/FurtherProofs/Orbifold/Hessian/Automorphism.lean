/-
Automorphisms of a bundle over a closed three-orbifold and the extended Hessian.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CurvatureForm
import Canon.Lemmas.FurtherProofs.Orbifold.Hessian.Extended

/-!
# Automorphisms and the extended Hessian

An automorphism of a bundle of quaternion algebras over a closed three-orbifold carries the
reference connection to another one.  On the pairs of sections and one-forms it is an isometry which
carries the extended Hessian at the one of them to that at the other one.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.exists_isometry`: the isometry.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (formMap)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

section Forms

variable {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b a : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {f : X → ℍ[ℝ]} {x : X}

/-- The values of a one-form are mapped. -/
private theorem formMap_one (U : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    formMap 1 U a = WithLp.toLp 2 fun i => U (a i) :=
  PiLp.ext fun i => by simp [InstantonKnot.formMap_apply, Matrix.one_apply]

variable (h : F.IsBundleMap F (.refl X) V (fun _ => 1) b)
include h

/-- The orientation is kept. -/
private theorem isPositive : T.IsPositive T (.refl X) := MetricFrame.isPositive_of_det_pos
  fun _ hx => by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hx
    exact ⟨e, he.toIsLift, by rw [he.derivMatrix_eq, Matrix.det_one]; exact one_pos⟩

/-- The inverse keeps products. -/
private theorem symm_mul (x : X) (p q : ℍ[ℝ]) :
    (V x).symm (p * q) = (V x).symm p * (V x).symm q :=
  (V x).injective (by simp [h.map_mul])

variable [I.Boundaryless]

/-- One-forms are carried to one-forms. -/
private theorem isSmooth_form (ha : F.forms.IsSmooth a) :
    F.forms.IsSmooth fun y => WithLp.toLp 2 fun i => (V y).symm (a y i) :=
  MetricBundle.isSmooth_iff.2 fun x => by
    have h1 := h.isSmoothAt_form (mem_univ x) (ha.isSmoothAt x)
    simp only [formMap_one] at h1
    exact h1

/-- The covariant derivatives of a section. -/
private theorem covForm_eq (hf : F.IsDiffAt f x) (i : Fin n) :
    F.covForm b (fun y => (V y).symm (f y)) x i = (V x).symm (F.covForm 0 f x i) := by
  have h1 := h.deriv_comp i (mem_univ x) hf
  simp only [Matrix.one_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true] at h1
  refine (congrArg (· + _) h1).trans ?_
  simp [covForm_apply, Ring.lie_def]

/-- The covariant divergence of a one-form. -/
private theorem divergence_add (ha : F.forms.IsDiffAt a x) :
    F.divergence (fun y => WithLp.toLp 2 fun i => (V y).symm (a y i)) x +
      ∑ i, ⁅b x i, (V x).symm (a x i)⁆ = (V x).symm (F.divergence a x) := by
  have h1 := h.divergence_eq (fun _ _ => one_mem _) (mem_univ x) ha
  simp only [formMap_one] at h1
  exact eq_sub_iff_add_eq.1 h1

/-- The covariant exterior derivative of a one-form. -/
private theorem covExtDeriv_eq (ha : F.forms.IsSmooth a) (i j : Fin n) :
    F.covExtDeriv b (fun y => WithLp.toLp 2 fun i => (V y).symm (a y i)) i j x =
      (V x).symm (F.covExtDeriv 0 a i j x) := by
  have h0 : F.forms.IsDiffAt 0 x := isConnection_zero.1.isDiffAt x
  have h1 {A : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsDiffAt A x) :
      F.curvature (fun y => WithLp.toLp 2 (fun i => (V y).symm (A y i)) + b y) i j x =
        (V x).symm (F.curvature A i j x) := by
    have h2 := h.curvature_eq (fun _ _ => one_mem _) (mem_univ x) hA i j
    simp only [formMap_one] at h2
    refine h2.trans ?_
    simp [Matrix.one_apply]
  have h2 : F.curvature b i j x = (V x).symm (F.curvature 0 i j x) := by
    rw [← h1 h0]
    exact congrArg (F.curvature · i j x) (funext fun y => PiLp.ext fun i => by simp)
  have h3 := curvature_add h0 (ha.isDiffAt x) i j
  have h4 := curvature_add (h.isSmoothAt_shift (mem_univ x)).isDiffAt
    ((h.isSmooth_form ha).isDiffAt x) i j
  have h5 : (V x).symm ⁅a x i, a x j⁆ = ⁅(V x).symm (a x i), (V x).symm (a x j)⁆ := by
    rw [Ring.lie_def, Ring.lie_def, map_sub, h.symm_mul, h.symm_mul]
  simp only [Pi.zero_apply, zero_add] at h3
  simp only [add_comm (b _), h1 (ha.isDiffAt x), h3, map_add, h2, h5] at h4
  exact (add_left_cancel (add_right_cancel h4)).symm

end Forms

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [CompactSpace X]
  {T : MetricFrame I X 3} {F : QuaternionBundle T} {V : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (h : F.IsBundleMap F (.refl X) V (fun _ => 1) b)
include h

/-- The image of a pair. -/
private def pair (u : SmoothSection F.imaginaryPairs) : SmoothSection F.imaginaryPairs :=
  .mk F.imaginaryPairs (fun x => ⟨WithLp.toLp 2 ((V x).symm (u x).1.fst,
    WithLp.toLp 2 fun i => (V x).symm ((u x).1.snd i)), by
      have h1 (q : ℍ[ℝ]) (hq : q.re = 0) : ((V x).symm q).re = 0 :=
        (InstantonKnot.re_apply_of_map_mul (h.symm_mul x) q).trans hq
      exact ⟨h1 _ (u x).2.1, fun i => h1 _ ((u x).2.2 i)⟩⟩) <| by
    have h1 := isSmooth_imaginaryPairs.1 u.isSmooth
    exact isSmooth_imaginaryPairs.2 ⟨MetricBundle.isSmooth_iff.2 fun x =>
      h.isSmoothAt_comp (mem_univ x) (h1.1.isSmoothAt x), h.isSmooth_form h1.2⟩

/-- The extended Hessians. -/
private theorem hessian_pair (hb : F.IsConnection b) (u : SmoothSection F.imaginaryPairs) :
    h.pair (F.hessian isConnection_zero.1 u) = F.hessian hb.1 (h.pair u) := by
  have h1 := isSmooth_imaginaryPairs.1 u.isSmooth
  refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · refine (congrArg (V x).symm (hessian_fst _ u x)).trans (Eq.trans ?_ (hessian_fst _ _ x).symm)
    simp only [Pi.zero_apply, PiLp.zero_apply, Ring.lie_def, zero_mul, mul_zero, sub_zero,
      Finset.sum_const_zero, add_zero]
    exact (h.divergence_add (h1.2.isDiffAt x)).symm
  · refine PiLp.ext fun i => (congrArg (V x).symm (hessian_snd _ u x i)).trans
      (Eq.trans ?_ (hessian_snd _ _ x i).symm)
    rw [map_sub]
    exact congrArg₂ (· - ·) (h.covExtDeriv_eq h1.2 _ _).symm (h.covForm_eq (h1.1.isDiffAt x) i).symm

/-- **The isometry of an automorphism** carries the extended Hessian at the reference connection to
that at the image of this connection. -/
theorem exists_isometry [MeasurableSpace X] [BorelSpace X] :
    ∃ Φ : SmoothSection F.imaginaryPairs ≃ₗᵢ[ℝ] SmoothSection F.imaginaryPairs,
      (∀ u x, (Φ u x).1.fst = (V x).symm (u x).1.fst ∧
        ∀ i, (Φ u x).1.snd i = (V x).symm ((u x).1.snd i)) ∧
      ∀ (hb : F.IsConnection b) u,
        Φ (F.hessian isConnection_zero.1 u) = F.hessian hb.1 (Φ u) := by
  have h1 := h.symm h.isPositive
  simp only [inv_one] at h1
  have h2 (u v : SmoothSection F.imaginaryPairs) (hf : ∀ x, (u x).1.fst = (v x).1.fst)
      (ha : ∀ x i, (u x).1.snd i = (v x).1.snd i) : u = v :=
    DFunLike.ext _ _ fun x => Subtype.ext <| WithLp.ofLp_injective 2 <|
      Prod.ext (hf x) (PiLp.ext (ha x))
  have h3 (u : SmoothSection F.imaginaryPairs) : ‖h.pair u‖ = ‖u‖ := by
    have h4 (x : X) : ‖h.pair u x‖ = ‖u x‖ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
      rw [Submodule.coe_norm, Submodule.coe_norm, WithLp.prod_norm_sq_eq_of_L2,
        WithLp.prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      exact congrArg₂ (· + ·) (congrArg (· ^ 2) ((V x).symm.norm_map _))
        (Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) ((V x).symm.norm_map _))
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, SmoothSection.inner_def,
      SmoothSection.inner_def]
    simp only [real_inner_self_eq_norm_sq, h4]
  exact ⟨{
    toFun := h.pair
    invFun := IsBundleMap.pair h1
    map_add' := fun u v => h2 _ _ (fun x => map_add _ _ _) fun x i => map_add _ _ _
    map_smul' := fun c u => h2 _ _ (fun x => map_smul (V x).symm c _) fun x i =>
      map_smul (V x).symm c _
    left_inv := fun u => h2 _ _ (fun x => (V x).apply_symm_apply _) fun x i =>
      (V x).apply_symm_apply _
    right_inv := fun u => h2 _ _ (fun x => (V x).symm_apply_apply _) fun x i =>
      (V x).symm_apply_apply _
    norm_map' := h3 }, fun u x => ⟨rfl, fun i => rfl⟩, h.hessian_pair⟩

end FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap
