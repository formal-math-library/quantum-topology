/-
Connections which are carried back along a smooth family of symmetries.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderForms
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Reflection.Images

/-!
# Connections carried back along families of symmetries

Symmetries which depend on a real parameter are one map of the cylinder.  So a connection is carried
back to a smooth family of connections.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry.isSmoothFamily_carry`
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {T : MetricFrame I M n} {F : QuaternionBundle T}
  {r : ℝ → Equiv.Perm M} {U : ℝ → M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Set M} (h : F.IsSymmetry r U C)
include h

/-- The symmetries as one map of the cylinder. -/
private def total : OpenPartialHomeomorph (ℝ × M) (ℝ × M) where
  toFun q := (q.1, r q.1 q.2)
  invFun q := (q.1, (r q.1).symm q.2)
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' q _ := Prod.ext rfl ((r q.1).symm_apply_apply _)
  right_inv' q _ := Prod.ext rfl ((r q.1).apply_symm_apply _)
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun := (continuous_fst.prodMk h.contMDiff.continuous).continuousOn
  continuousOn_invFun := (continuous_fst.prodMk h.contMDiff_symm.continuous).continuousOn

private theorem mfderiv_total (q : ℝ × M) (s : ℝ) (v : TangentSpace I q.2) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) h.total q ((s, (v : E)) : ℝ × E) =
      ((s, (mfderiv 𝓘(ℝ, ℝ) I (fun t => r t q.2) q.1 s + mfderiv I I (r q.1) q.2 v : E)) :
        ℝ × E) := by
  have h1 : MDifferentiableAt (𝓘(ℝ, ℝ).prod I) I (fun q : ℝ × M => r q.1 q.2) q :=
    h.contMDiff.mdifferentiableAt (by simp)
  have h2 := mfderiv_prodMk (mdifferentiableAt_fst (I := 𝓘(ℝ, ℝ)) (I' := I) (x := q)) h1
  refine (congrArg (fun L : TangentSpace (𝓘(ℝ, ℝ).prod I) q →L[ℝ]
    TangentSpace (𝓘(ℝ, ℝ).prod I) (h.total q) => L ((s, (v : E)) : ℝ × E)) h2).trans ?_
  refine Prod.ext ?_ (mfderiv_prod_eq_add_apply (v := ((s, (v : E)) : ℝ × E)) h1)
  exact congrArg (fun L : ℝ × E →L[ℝ] ℝ => L (s, v)) mfderiv_fst

private theorem isPositive_total : T.cylinder.IsPositive T.cylinder h.total where
  contMDiffOn := (contMDiff_fst.prodMk h.contMDiff).contMDiffOn
  contMDiffOn_symm := (contMDiff_fst.prodMk h.contMDiff_symm).contMDiffOn
  exists_matrix q _ := by
    obtain ⟨B, hB, hB'⟩ := h.exists_matrix q.1 q.2
    let w : TangentSpace I (r q.1 q.2) := mfderiv 𝓘(ℝ, ℝ) I (fun t => r t q.2) q.1 (1 : ℝ)
    refine ⟨Matrix.of (Fin.cons (Fin.cons 1 fun j => T.coeff j _ w) fun i => Fin.cons 0 (B i)),
      ?_, Fin.cases ?_ fun i => ?_⟩
    · rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp only [Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero, Fin.val_zero, pow_zero, one_mul]
      exact hB
    · refine (h.mfderiv_total q 1 0).trans (Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm)
      exact Prod.ext rfl (((congrArg (w + ·) (map_zero _)).trans (add_zero w)).trans
        (T.sum_coeff_smul _ w).symm)
    · refine (h.mfderiv_total q 0 (T.frame i q.2)).trans
        (Eq.trans ?_ (sum_smul_cylinderFrame _ _).symm)
      exact Prod.ext rfl (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans (hB' i))

private theorem isCovered_total :
    F.cylinder.IsCovered F.cylinder.toMetricBundle h.total fun q => U q.1 q.2 :=
  fun _ _ _ _ hk hm => h.contMDiffAt_lift hk hm

section

variable {B : ℝ × M → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
  {b : ℝ × M → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]}
  (hb : F.cylinder.IsBundleMap F.cylinder h.total (fun q => U q.1 q.2) B b) (q : ℝ × M)
include hb

/-- The derivatives of the single symmetries. -/
private theorem matrix_total : (∀ i : Fin n, B q i.succ 0 = 0) ∧
    T.derivMatrix T (r q.1) q.2 = Matrix.of fun i j => B q i.succ j.succ := by
  have h1 (i : Fin n) := (sum_smul_cylinderFrame _ _).symm.trans
    ((hb.mfderiv_frame i.succ (mem_univ q)).symm.trans (h.mfderiv_total q 0 (T.frame i q.2)))
  exact ⟨fun i => congrArg Prod.fst (h1 i), T.eq_of_sum_smul_frame_eq fun i =>
    ((congrArg Prod.snd (h1 i)).trans (((congrArg (· + _) (map_zero _)).trans (zero_add _)).trans
      (MetricFrame.mfderiv_frame_eq_sum T T (r q.1) q.2 i))).symm⟩

/-- The shifts of the single symmetries. -/
private theorem shift_total [T2Space M] (hC : IsCompact C) (i : Fin n) :
    (h.isEquivalence q.1 hC).shift q.2 i = b q i.succ := by
  have hs := (h.isEquivalence q.1 hC).isBundleMap
  refine sub_eq_zero.1 (eq_zero_of_forall_lie ?_ fun v => ?_)
  · rw [Quaternion.re_sub, hb.re_eq_zero, hs.re_eq_zero]
    exact sub_zero _
  set k := T.index (r q.1 q.2)
  set φ : M → ℍ[ℝ] := fun y => (F.turn k y).symm (F.turn k (r q.1 q.2) (U q.1 q.2 v)) with hφ
  have h1 : F.IsSmoothAt φ (r q.1 q.2) := (MetricBundle.isSmoothAt_iff (T.mem_source_index _)).2
    ((contMDiffAt_const (c := F.turn k (r q.1 q.2) (U q.1 q.2 v))).congr_of_eventuallyEq
      (.of_forall fun y => (F.turn k y).apply_symm_apply _))
  have h2 : F.cylinder.IsSmoothAt (fun p => φ p.2) (h.total q) :=
    ContMDiffAt.comp (f := Prod.snd) (h.total q) h1 contMDiffAt_snd
  have h3 : (U q.1 q.2).symm (φ (r q.1 q.2)) = v := by simp [hφ]
  have h4 := hb.deriv_comp i.succ (mem_univ q) h2.isDiffAt
  have h5 : F.deriv i (fun y => (U q.1 y).symm (φ (r q.1 y))) q.2 = (U q.1 q.2).symm
      (∑ j, T.derivMatrix T (r q.1) q.2 i j • F.deriv j φ (r q.1 q.2)) - ⁅b q i.succ, v⁆ := by
    rw [Fin.sum_univ_succ, (h.matrix_total hb q).1, zero_smul, zero_add] at h4
    rw [(h.matrix_total hb q).2]
    exact (MetricBundle.cylinder_deriv_succ (hb.isSmoothAt_comp (mem_univ q) h2).isDiffAt
      i).symm.trans (h4.trans (congrArg₂ _ (congrArg _ (Finset.sum_congr rfl fun j _ =>
        congrArg _ (MetricBundle.cylinder_deriv_succ h2.isDiffAt j))) (congrArg _ h3)))
  have h6 := (congrArg _ h3).symm.trans (sub_right_injective
    ((hs.deriv_comp i (mem_univ q.2) h1.isDiffAt).symm.trans h5))
  simp only [Ring.lie_def] at h6 ⊢
  rw [sub_mul, mul_sub, sub_sub_sub_comm, h6, sub_self]

end

/-- **A connection is carried back to a smooth family of connections.** -/
theorem isSmoothFamily_carry [FiniteDimensional ℝ E] [BoundarylessManifold I M] [T2Space M]
    (hC : IsCompact C) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.forms.IsSmooth A) :
    F.forms.IsSmoothFamily univ fun l => (h.isEquivalence l hC).carry A := by
  obtain ⟨B, b, hb⟩ := exists_isBundleMap h.isPositive_total (fun q => h.map_mul q.1 q.2)
    h.isCovered_total
  have h1 : F.cylinder.forms.IsSmooth fun q => toLp 2 (Fin.cons (0 : ℍ[ℝ]) (A q.2)) :=
    MetricBundle.isSmooth_forms_cylinder_iff.2 ⟨MetricBundle.isSmooth_zero,
      fun k => (hA k).comp contMDiff_snd.contMDiffOn fun _ hq => hq⟩
  have h2 : F.cylinder.forms.IsSmooth fun q => formMap (B q) (U q.1 q.2).symm
      (toLp 2 (Fin.cons (0 : ℍ[ℝ]) (A (r q.1 q.2)))) + b q :=
    MetricBundle.isSmooth_iff.2 fun q => (hb.isSmoothAt_form (mem_univ q) (h1.isSmoothAt _)).add
      (hb.isSmoothAt_shift (mem_univ q))
  refine fun k => ((MetricBundle.isSmooth_forms_cylinder_iff.1 h2).2 k).congr_mono
    (fun q _ => congrArg (F.forms.turn k q.2) (PiLp.ext fun i => ?_)) fun q hq => hq.2
  show formMap (T.derivMatrix T (r q.1) q.2) (U q.1 q.2).symm (A (r q.1 q.2)) i +
      (h.isEquivalence q.1 hC).shift q.2 i =
    formMap (B q) (U q.1 q.2).symm (toLp 2 (Fin.cons (0 : ℍ[ℝ]) (A (r q.1 q.2)))) i.succ +
      b q i.succ
  rw [h.shift_total hb q hC, formMap_apply, formMap_apply, Fin.sum_univ_succ,
    (h.matrix_total hb q).1, zero_smul, zero_add, (h.matrix_total hb q).2]
  rfl

end FurtherProofs.InstantonKnot.QuaternionBundle.IsSymmetry
