/-
One-forms on a cylinder as paths of functions and forms on the slice.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Prod

/-!
# One-forms on a cylinder

A one-form on the cylinder over a Riemannian manifold `N` is a path of pairs of a function and a
one-form on `N`.  This identification preserves the metrics and the connections.

## Main definition

* `FurtherProofs.InstantonKnot.consForm`: pairs as one-forms on the cylinder, at a point.

## Main results

* `FurtherProofs.InstantonKnot.MetricBundle.isParallel_consForm`: it is parallel.
* `FurtherProofs.InstantonKnot.MetricBundle.extDeriv_cylinder_zero`,
  `FurtherProofs.InstantonKnot.MetricBundle.extDeriv_cylinder_succ`,
  `FurtherProofs.InstantonKnot.MetricBundle.divergence_cylinder`: the exterior derivative and the
  divergence.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Manifold WithLp

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A vector and a form as a form in one variable more. -/
def consForm (n : ℕ) (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    WithLp 2 (V × PiLp 2 fun _ : Fin n => V) ≃ₗᵢ[ℝ] PiLp 2 fun _ : Fin (n + 1) => V where
  toFun q := toLp 2 (Fin.cons q.fst q.snd)
  invFun a := toLp 2 (a 0, toLp 2 fun i => a i.succ)
  map_add' q q' := PiLp.ext (Fin.cases rfl fun _ => rfl)
  map_smul' c q := PiLp.ext (Fin.cases rfl fun _ => rfl)
  left_inv _ := rfl
  right_inv a := PiLp.ext (Fin.cases rfl fun _ => rfl)
  norm_map' q := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [prod_norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    exact Fin.sum_univ_succ _

section

variable {n : ℕ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

@[simp]
theorem consForm_zero (q : WithLp 2 (V × PiLp 2 fun _ : Fin n => V)) :
    consForm n V q 0 = q.fst := rfl

@[simp]
theorem consForm_succ (q : WithLp 2 (V × PiLp 2 fun _ : Fin n => V)) (i : Fin n) :
    consForm n V q i.succ = q.snd i := rfl

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]
  [IsManifold I ∞ N] {n : ℕ} {T : MetricFrame I N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {V' : Type*} [NormedAddCommGroup V'] [InnerProductSpace ℝ V']

/-- The inverse of a parallel map is parallel. -/
theorem IsParallel.symm {F : MetricBundle T V} {F' : MetricBundle T V'} {L : V ≃ₗᵢ[ℝ] V'}
    (hL : IsParallel F F' L.toLinearEquiv.toLinearMap) :
    IsParallel F' F L.symm.toLinearEquiv.toLinearMap where
  turn {k p} hk q := L.injective (by simpa using (hL.turn hk (L.symm q)).symm)
  form {k p} hk i q := L.injective (by simpa using (hL.form hk i (L.symm q)).symm)

namespace MetricBundle

/-- The slices of a differentiable section are differentiable. -/
theorem IsDiffAt.slice {F : MetricBundle T V} {f : ℝ × N → V} {p : ℝ × N}
    (hf : F.cylinder.IsDiffAt f p) : F.IsDiffAt (fun y => f (p.1, y)) p.2 :=
  MDifferentiableAt.comp (f := fun y => (p.1, y)) p.2 hf
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)

variable [FiniteDimensional ℝ V']

/-- The sum of two bundles over the slice, pulled back to the cylinder. -/
theorem isParallel_cylinder_prod (F : MetricBundle T V) (F' : MetricBundle T V') :
    IsParallel (F.prod F').cylinder (F.cylinder.prod F'.cylinder) .id where
  turn _ _ := rfl
  form _ i _ := Fin.cases rfl (fun _ => rfl) i

variable [FiniteDimensional ℝ E] [BoundarylessManifold I N] [FiniteDimensional ℝ V]

/-- **One-forms on a cylinder are paths of pairs.** -/
theorem isParallel_consForm (F : MetricBundle T V) :
    IsParallel (F.prod F.forms).cylinder F.cylinder.forms (consForm n V).toLinearEquiv.toLinearMap
    where
  turn {k p} _ q := PiLp.ext fun i => by
    refine (Fin.sum_univ_succ fun j => T.cylinder.turn k p i j •
      F.cylinder.turn k p (consForm n V q j)).trans ?_
    refine Fin.cases ?_ (fun i => ?_) i
    · show (1 : ℝ) • F.turn k p.2 q.fst + ∑ j, (0 : ℝ) • F.turn k p.2 (q.snd j) = _
      simp only [one_smul, zero_smul, Finset.sum_const_zero, add_zero]
      rfl
    · show (0 : ℝ) • F.turn k p.2 q.fst + ∑ j, T.turn k p.2 i j • F.turn k p.2 (q.snd j) = _
      rw [zero_smul, zero_add]
      rfl
  form {k p} hk i q := PiLp.ext fun j => by
    have h0 {c : ℝ} (hc : c = 0) (v : V) : c • v = 0 := by rw [hc, zero_smul]
    refine Fin.cases ?_ (fun i => ?_) i
    · refine (congrArg ((0 : V) - ·) (Finset.sum_eq_zero fun m _ =>
        h0 (T.cylinder_connection_zero hk j m) _)).trans ((sub_zero _).trans ?_)
      exact Fin.cases rfl (fun _ => rfl) j
    · refine Fin.cases ?_ (fun j => ?_) j
      · exact (congrArg (F.form k i p.2 q.fst - ·) (Finset.sum_eq_zero fun m _ =>
          h0 (T.cylinder_connection_left_zero hk i.succ m) _)).trans (sub_zero _)
      · refine congrArg (F.form k i p.2 (q.snd j) - ·) ((Fin.sum_univ_succ fun m =>
          T.cylinder.connection k i.succ p j.succ m • consForm n V q m).trans ?_)
        exact (congrArg₂ (· + ·) (h0 (T.cylinder_connection_right_zero hk i.succ j.succ) _)
          (Finset.sum_congr rfl fun m _ =>
            congrArg (· • q.snd m) (T.cylinder_connection_succ hk i j m))).trans (zero_add _)

variable {F : MetricBundle T V} {a : ℝ × N → PiLp 2 fun _ : Fin (n + 1) => V} {p : ℝ × N}

/-- A one-form on the cylinder is smooth if it is a smooth path of pairs. -/
theorem isSmooth_forms_cylinder_iff : F.cylinder.forms.IsSmooth a ↔
    F.cylinder.IsSmooth (fun p => a p 0) ∧
      F.forms.cylinder.IsSmooth fun p => toLp 2 fun i => a p i.succ := by
  have h : (F.prod F.forms).cylinder.IsSmooth (fun p => (consForm n V).symm (a p)) ↔
      (F.cylinder.prod F.forms.cylinder).IsSmooth fun p => (consForm n V).symm (a p) := Iff.rfl
  rw [isSmooth_prod] at h
  refine Iff.trans ⟨F.isParallel_consForm.symm.isSmooth, fun h => ?_⟩ h
  simpa using F.isParallel_consForm.isSmooth h

private theorem isParallel_consForm_symm (F : MetricBundle T V) : IsParallel F.cylinder.forms
    (F.cylinder.prod F.forms.cylinder) (consForm n V).symm.toLinearEquiv.toLinearMap :=
  ⟨F.isParallel_consForm.symm.turn, fun hk i q => ((F.isParallel_cylinder_prod F.forms).form hk i
    ((consForm n V).symm q)).trans (F.isParallel_consForm.symm.form hk i q)⟩

variable (ha : F.cylinder.forms.IsDiffAt a p)
include ha

theorem isDiffAt_forms_cylinder : F.cylinder.IsDiffAt (fun q => a q 0) p ∧
    F.forms.cylinder.IsDiffAt (fun q => toLp 2 fun j => a q j.succ) p :=
  isDiffAt_prod.1 (F.isParallel_consForm_symm.isDiffAt ha)

/-- The derivatives of the component in the direction of the line. -/
theorem deriv_forms_cylinder_left (i : Fin (n + 1)) :
    F.cylinder.forms.deriv i a p 0 = F.cylinder.deriv i (fun q => a q 0) p :=
  congrArg WithLp.fst ((F.isParallel_consForm_symm.deriv ha i).symm.trans
    (deriv_prod (F.isParallel_consForm_symm.isDiffAt ha) i))

/-- The derivatives of the components in the directions of the slices. -/
theorem deriv_forms_cylinder_right (i : Fin (n + 1)) (j : Fin n) :
    F.cylinder.forms.deriv i a p j.succ =
      F.forms.cylinder.deriv i (fun q => toLp 2 fun j => a q j.succ) p j :=
  congrArg (fun q => q.snd j) ((F.isParallel_consForm_symm.deriv ha i).symm.trans
    (deriv_prod (F.isParallel_consForm_symm.isDiffAt ha) i))

/-- **The exterior derivative of a one-form** in the direction of the line. -/
theorem extDeriv_cylinder_zero (j : Fin n) : F.cylinder.extDeriv a 0 j.succ p =
    _root_.deriv (fun t => a (t, p.2) j.succ) p.1 - F.deriv j (fun y => a (p.1, y) 0) p.2 := by
  obtain ⟨h1, h2⟩ := isDiffAt_forms_cylinder ha
  have h3 := ((PiLp.proj 2 (fun _ : Fin n => V) j : _ →L[ℝ] V).hasFDerivAt.comp_hasDerivAt p.1
    (hasDerivAt_cylinder h2)).deriv
  rw [extDeriv, deriv_forms_cylinder_left ha, deriv_forms_cylinder_right ha,
    cylinder_deriv_succ h1]
  exact congrArg (· - _) h3.symm

/-- The exterior derivative of a one-form in the directions of the slices. -/
theorem extDeriv_cylinder_succ (i j : Fin n) : F.cylinder.extDeriv a i.succ j.succ p =
    F.extDeriv (fun y => toLp 2 fun j => a (p.1, y) j.succ) i j p.2 := by
  have h2 := (isDiffAt_forms_cylinder ha).2
  rw [extDeriv, deriv_forms_cylinder_right ha, deriv_forms_cylinder_right ha,
    cylinder_deriv_succ h2, cylinder_deriv_succ h2]
  rfl

/-- **The divergence of a one-form.** -/
theorem divergence_cylinder : F.cylinder.divergence a p =
    _root_.deriv (fun t => a (t, p.2) 0) p.1 +
      F.divergence (fun y => toLp 2 fun j => a (p.1, y) j.succ) p.2 := by
  obtain ⟨h1, h2⟩ := isDiffAt_forms_cylinder ha
  rw [divergence, Fin.sum_univ_succ, deriv_forms_cylinder_left ha, cylinder_deriv_zero h1]
  refine congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)
  rw [deriv_forms_cylinder_right ha, cylinder_deriv_succ h2]

end MetricBundle

end FurtherProofs.InstantonKnot
