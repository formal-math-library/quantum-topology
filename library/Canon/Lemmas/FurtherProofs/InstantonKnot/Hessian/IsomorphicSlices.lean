/-
Non-degenerate flat connections on isomorphic bundles over three-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceFieldSum
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.CoverCalculus

/-!
# Flat connections on isomorphic slices

An isomorphism of bundles over an isometry of two closed three-manifolds carries the extended
Hessians at connections to each other.  So flat connections are non-degenerate on one of them if
they are so on the other.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.covForm_eq`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.covDivergence_eq`,
  `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.covExtDeriv_eq`: covariant derivatives
  correspond.
* `FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap.isRegular`: non-degenerate flat
  connections.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {j : OpenPartialHomeomorph N M} {U : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {x : N}

section Forms

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} {B : N → Matrix (Fin n) (Fin n) ℝ}
  {b : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {A a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  (h : IsBundleMap F' F j U B b) (hx : x ∈ j.source)
include h

theorem symm_map_mul (p q : ℍ[ℝ]) : (U x).symm (p * q) = (U x).symm p * (U x).symm q :=
  (U x).injective (by simp [h.map_mul])

/-- The brackets of two one-forms. -/
private theorem lie_formMap (A a : PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i k : Fin n) :
    ⁅formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) A i,
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a k⁆ =
        (U x).symm (∑ l, ∑ m, (B x i l * B x k m) • ⁅A l, a m⁆) := by
  rw [formMap_apply_eq, formMap_apply_eq, Ring.lie_def, ← h.symm_map_mul, ← h.symm_map_mul,
    ← map_sub]
  congr 1
  simp only [Ring.lie_def, smul_sub, Finset.sum_sub_distrib, Finset.sum_mul_sum,
    smul_mul_smul_comm]
  congr 1
  rw [Finset.sum_comm]
  simp only [mul_comm]

include hx

/-- **Covariant derivatives correspond.** -/
theorem covForm_eq {φ : M → ℍ[ℝ]} (hφ : F.IsDiffAt φ (j x)) :
    F'.covForm (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
      (fun y => (U y).symm (φ (j y))) x = formMap (B x) (U x).symm (F.covForm A φ (j x)) := by
  ext i : 1
  rw [covForm_apply, h.deriv_comp i hx hφ, formMap_apply_eq, PiLp.add_apply, formMap_apply_eq]
  simp only [covForm_apply, smul_add, Finset.sum_add_distrib, map_add]
  have h1 : (U x).symm (∑ l, B x i l • ⁅A (j x) l, φ (j x)⁆) =
      ⁅(U x).symm (∑ l, B x i l • A (j x) l), (U x).symm (φ (j x))⁆ := by
    simp only [Ring.lie_def, ← h.symm_map_mul, ← map_sub, Finset.sum_mul, Finset.mul_sum,
      smul_sub, Finset.sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
  rw [h1, Ring.lie_def, Ring.lie_def, Ring.lie_def]
  noncomm_ring

variable (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ)
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space N]
include hB

/-- **Covariant divergences correspond.** -/
theorem covDivergence_eq (ha : F.forms.IsDiffAt a (j x)) :
    F'.covDivergence (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
      (fun y => formMap (B y) (U y).symm (a (j y))) x =
        (U x).symm (F.covDivergence A a (j x)) := by
  have h1 (i l : Fin n) : ∑ k, B x k i * B x k l = if i = l then 1 else 0 := by
    have h := congrFun (congrFun ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
      (Matrix.mem_specialOrthogonalGroup_iff.1 (hB x hx)).1) i) l
    rwa [Matrix.mul_apply, Matrix.one_apply] at h
  have h2 : ∑ i, ⁅formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j x)) i,
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a (j x)) i⁆ =
        (U x).symm (∑ i, ⁅A (j x) i, a (j x) i⁆) := by
    simp only [h.lie_formMap]
    rw [← map_sum, Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul, h1, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  rw [covDivergence, covDivergence, h.divergence_eq hB hx ha, map_add, ← h2]
  simp only [PiLp.add_apply, Ring.lie_def, add_mul, mul_add, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  abel

variable [BoundarylessManifold I M] [BoundarylessManifold I' N]

/-- **Covariant exterior derivatives correspond.** -/
theorem covExtDeriv_eq (hA : F.forms.IsSmoothAt A (j x)) (ha : F.forms.IsSmoothAt a (j x))
    (i k : Fin n) : F'.covExtDeriv (fun y => formMap (B y) (U y).symm (A (j y)) + b y)
      (fun y => formMap (B y) (U y).symm (a (j y))) i k x =
        (U x).symm (∑ l, ∑ m, (B x i l * B x k m) • F.covExtDeriv A a l m (j x)) := by
  have hc : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc' : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h1 (c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hc : F.forms.IsSmoothAt c (j x)) :
      F'.forms.IsDiffAt (fun y => formMap (B y) (U y).symm (c (j y))) x :=
    (h.isSmoothAt_form hx hc).isDiffAt
  have h2 := curvature_add ((h1 A hA).add (h.isSmoothAt_shift hx).isDiffAt) (h1 a ha) i k
  have h3 : (fun y => formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j y)) + b y +
      formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a (j y))) =
        fun y => formMap (B y) ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A (j y) + a (j y)) + b y :=
    funext fun y => by rw [map_add]; abel
  have h4 (c : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hc : F.forms.IsSmoothAt c (j x)) :=
    h.curvature_eq hB hx hc.isDiffAt i k
  rw [h3, h4 _ (hA.add ha), h4 A hA, h.lie_formMap] at h2
  have h5 (l m : Fin n) := curvature_add hA.isDiffAt ha.isDiffAt l m
  simp only [h5, smul_add, Finset.sum_add_distrib, map_add] at h2
  exact (add_left_cancel (add_right_cancel h2)).symm

end Forms

section Regular

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space N]
  [CompactSpace M] [CompactSpace N] {T : MetricFrame I M 3} {T' : MetricFrame I' N 3}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'} {B : N → Matrix (Fin 3) (Fin 3) ℝ}
  {b : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : M → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (h : IsBundleMap F' F j U B b)
  (hB : ∀ x ∈ j.source, B x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ)
include h hB

/-- **Extended Hessians correspond**: the functions. -/
theorem hessian_fst_eq (hA : F.forms.IsSmooth A)
    (hA' : F'.forms.IsSmooth fun y => formMap (B y) (U y).symm (A (j y)) + b y)
    (u : SmoothSection F.imaginaryPairs) (v : SmoothSection F'.imaginaryPairs)
    (hv : ∀ x, (v x).1.snd = formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u (j x)).1.snd)
    {x : N} (hx : x ∈ j.source) :
    (F'.hessian hA' v x).1.fst = (U x).symm (F.hessian hA u (j x)).1.fst := by
  have h2 : (fun x => (v x).1.snd) = fun x =>
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u (j x)).1.snd := funext hv
  have hu := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
  have h3 := h.covDivergence_eq (A := A) hx hB (MetricBundle.isSmooth_iff.1 hu.2 (j x)).isDiffAt
  rw [← h2] at h3
  rw [hessian_fst hA u (j x), hessian_fst hA' v x]
  exact h3

/-- **Extended Hessians correspond**: the one-forms. -/
theorem hessian_snd_eq (hA : F.forms.IsSmooth A)
    (hA' : F'.forms.IsSmooth fun y => formMap (B y) (U y).symm (A (j y)) + b y)
    (u : SmoothSection F.imaginaryPairs) (v : SmoothSection F'.imaginaryPairs)
    (hv : ∀ x, (v x).1 = WithLp.toLp 2 ((U x).symm (u (j x)).1.fst,
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u (j x)).1.snd))
    {x : N} (hx : x ∈ j.source) (i : Fin 3) :
    (F'.hessian hA' v x).1.snd i =
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (F.hessian hA u (j x)).1.snd i := by
  have h1 : (fun x => (v x).1.fst) = fun x => (U x).symm (u (j x)).1.fst :=
    funext fun x => congrArg WithLp.fst (hv x)
  have h2 : (fun x => (v x).1.snd) = fun x =>
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u (j x)).1.snd :=
    funext fun x => congrArg WithLp.snd (hv x)
  have hu := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
  have h3 := h.covExtDeriv_eq hx hB (MetricBundle.isSmooth_iff.1 hA (j x))
    (MetricBundle.isSmooth_iff.1 hu.2 (j x)) (i + 1) (i + 2)
  have h4 := h.covForm_eq (A := A) hx (MetricBundle.isSmooth_iff.1 hu.1 (j x)).isDiffAt
  rw [← h2, TwistedCover.sum_mul_smul_eq (hB x hx)] at h3
  rw [← h1] at h4
  rw [hessian_snd hA' v x, h3, h4, formMap_apply_eq, formMap_apply_eq, ← map_sub,
    ← Finset.sum_sub_distrib]
  · simp only [← smul_sub, ← hessian_snd hA u]
  · intro l m
    simp only [covExtDeriv, MetricBundle.extDeriv]
    abel

omit hB [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [MeasurableSpace E] [BorelSpace E]
  [MeasurableSpace E'] [BorelSpace E'] [I.Boundaryless] [I'.Boundaryless] [T2Space M] [T2Space N]
  [CompactSpace M] [CompactSpace N] in
theorem re_formMap (x : N) {a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : ∀ i, (a i).re = 0) (i : Fin 3) :
    (formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) a i).re = 0 := by
  rw [formMap_apply_eq, re_apply_of_map_mul h.symm_map_mul]
  exact re_sum_eq_zero fun l => by rw [Quaternion.re_smul, ha, smul_zero]

omit hB [T2Space M] [T2Space N] [CompactSpace M] [CompactSpace N] in
/-- Pairs of a section and a one-form are carried to pairs. -/
theorem exists_smoothSection (hj : j.source = univ) (u : SmoothSection F.imaginaryPairs) :
    ∃ v : SmoothSection F'.imaginaryPairs, ∀ x, (v x).1 = WithLp.toLp 2
      ((U x).symm (u (j x)).1.fst,
        formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u (j x)).1.snd) := by
  have hc : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc' : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have hu := QuaternionBundle.isSmooth_imaginaryPairs.1 u.isSmooth
  have hv (x : N) : WithLp.toLp 2 ((U x).symm (u (j x)).1.fst,
      formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u (j x)).1.snd) ∈
        pairsIn imaginary (valuesIn 3 imaginary) :=
    ⟨(re_apply_of_map_mul h.symm_map_mul _).trans (u (j x)).2.1, h.re_formMap x (u (j x)).2.2⟩
  have h1 : F'.IsSmooth fun x => (U x).symm (u (j x)).1.fst := MetricBundle.isSmooth_iff.2 fun x =>
    h.isSmoothAt_comp (φ := fun y => (u y).1.fst) (hj ▸ mem_univ x)
      (MetricBundle.isSmooth_iff.1 hu.1 (j x))
  have h2 : F'.forms.IsSmooth fun x => formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ])
      (u (j x)).1.snd := MetricBundle.isSmooth_iff.2 fun x =>
    h.isSmoothAt_form (a := fun y => (u y).1.snd) (hj ▸ mem_univ x)
      (MetricBundle.isSmooth_iff.1 hu.2 (j x))
  exact ⟨.mk F'.imaginaryPairs (fun x => ⟨_, hv x⟩) (isSmooth_imaginaryPairs.2 ⟨h1, h2⟩),
    fun x => rfl⟩

omit h hB in
/-- **Flat connections are non-degenerate** if they are so on an isomorphic bundle. -/
theorem isRegular [MeasurableSpace M] [BorelSpace M] [MeasurableSpace N] [BorelSpace N]
    (h : IsBundleMap F' F j U B b) (hf : T'.IsIsometry T j) (hj : j.source = univ)
    (hj' : j.target = univ) (h' : (0 : SliceTerm F').IsRegular) : (0 : SliceTerm F).IsRegular := by
  intro A hA u hu
  have hx (x : N) : x ∈ j.source := hj ▸ mem_univ x
  have hB (x : N) : B x ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
    h.mem_specialOrthogonalGroup hf (hx x)
  have hc : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hc' : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  have h0 (i k : Fin 3) (y : M) : F.curvature A i k y = 0 := norm_le_zero_iff.1 <| by
    refine ((0 : SliceTerm F).norm_curvature_le hA.1 i k y).trans ?_
    rw [((0 : SliceTerm F).isCritical_iff.1 hA).2, norm_zero, zero_add]
    show ((0 + 0 : NNReal) : ℝ) ≤ 0
    simp
  have hA1 (x : N) := MetricBundle.isSmooth_iff.1 hA.1.1 (j x)
  have hA' : F'.IsConnection fun y => formMap (B y) (U y).symm (A (j y)) + b y :=
    ⟨MetricBundle.isSmooth_iff.2 fun x =>
      (h.isSmoothAt_form (hx x) (hA1 x)).add (h.isSmoothAt_shift (hx x)), fun x i => by
        rw [PiLp.add_apply, Quaternion.re_add, h.re_formMap x (hA.1.2 _), h.re_eq_zero, add_zero]⟩
  have h1 : (0 : SliceTerm F').IsCritical fun y => formMap (B y) (U y).symm (A (j y)) + b y :=
    (0 : SliceTerm F').isCritical_iff.2 ⟨hA', fun x => PiLp.ext fun i => by
      have h2 := h.curvature_eq (fun x _ => hB x) (hx x) (hA1 x).isDiffAt (i + 1) (i + 2)
      simp only [h0, smul_zero, Finset.sum_const_zero, map_zero] at h2
      exact (add_zero _).trans h2⟩
  have h0F : (0 : SliceTerm F).hessian hA.1 = F.hessian hA.1.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  have h0F' : (0 : SliceTerm F').hessian h1.1 = F'.hessian h1.1.1 :=
    add_eq_left.2 (LinearMap.ext fun v => DFunLike.ext _ _ fun y => rfl)
  obtain ⟨v, hv⟩ := h.exists_smoothSection hj u
  have h2 (x : N) : F.hessian hA.1.1 u (j x) = 0 := by rw [← h0F, hu]; rfl
  have h3 : v = 0 := h' _ h1 v (by
    rw [h0F']
    refine DFunLike.ext _ _ fun x => Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_
      (PiLp.ext fun i => ?_)))
    · refine (h.hessian_fst_eq (fun x _ => hB x) hA.1.1 h1.1.1 u v
        (fun x => congrArg WithLp.snd (hv x)) (hx x)).trans ?_
      rw [h2]
      exact map_zero _
    · refine (h.hessian_snd_eq (fun x _ => hB x) hA.1.1 h1.1.1 u v hv (hx x) i).trans ?_
      rw [h2]
      exact congrArg (fun a : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => a i)
        (map_zero (formMap (B x) ((U x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]))))
  refine DFunLike.ext _ _ fun y => ?_
  have hy : y ∈ j.target := hj' ▸ mem_univ y
  have h4 := hv (j.symm y)
  rw [h3, j.right_inv hy] at h4
  have h5 : (U (j.symm y)).symm (u y).1.fst = 0 := (congrArg WithLp.fst h4).symm
  have h6 : formMap (B (j.symm y)) ((U (j.symm y)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (u y).1.snd = 0 :=
    (congrArg WithLp.snd h4).symm
  refine Subtype.ext (WithLp.ofLp_injective 2 (Prod.ext ?_ ?_))
  · exact (U (j.symm y)).symm.map_eq_zero_iff.1 h5
  · have h7 := congrArg (formMap (B (j.symm y)).transpose (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ])) h6
    rw [formMap_formMap, transpose_mul_of_mem (hB _), map_zero] at h7
    have h8 : (U (j.symm y) : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L ((U (j.symm y)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) =
        .id ℝ _ := ContinuousLinearMap.ext fun p => (U (j.symm y)).apply_symm_apply p
    rwa [h8, formMap_one_id] at h7

end Regular

end FurtherProofs.InstantonKnot.QuaternionBundle.IsBundleMap
