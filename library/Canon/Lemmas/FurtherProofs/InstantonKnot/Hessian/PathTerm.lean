/-
The extended Hessian along a path of connections.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.HessianBound
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SectionPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.SliceHessian
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.Leibniz

/-!
# The extended Hessian along a path

Along a path of connections with bounded covariant derivatives the extended Hessian of a perturbed
Chern-Simons function differs from that of one connection by a term of order zero of the equation on
paths.

## Main result

* `FurtherProofs.InstantonKnot.SliceTerm.exists_isOrderZero_hessian`
-/

open scoped Manifold ContDiff Quaternion ENNReal NNReal RealInnerProductSpace
open scoped BoundedContinuousFunction
open Set Manifold MeasureTheory Module UniformSpace
open FurtherProofs.PropertyP (formBracket)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The bracket of a form with a pair as a bracket of forms on the cylinder. -/
theorem consForm_hessianBracket (b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (p : WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    consForm 3 ℍ[ℝ] (hessianBracket b p) =
      formBracket (headForm 3 ℍ[ℝ] b) (consForm 3 ℍ[ℝ] p) := by
  have h0 (q : ℍ[ℝ]) : ⁅(0 : ℍ[ℝ]), q⁆ = 0 := by rw [Ring.lie_def, zero_mul, mul_zero, sub_zero]
  refine PiLp.ext (Fin.cases ?_ fun j => ?_)
  · refine (hessianBracket_fst b p).trans (Eq.trans ?_ (Fin.sum_univ_succ _).symm)
    exact ((congrArg (· + _) (h0 _)).trans (zero_add _)).symm
  · refine (hessianBracket_snd b p j).trans ?_
    show _ = ⁅(0 : ℍ[ℝ]), p.snd j⁆ - ⁅b j, p.fst⁆ +
      (⁅b (j + 1), p.snd (j + 2)⁆ - ⁅b (j + 2), p.snd (j + 1)⁆)
    rw [h0]
    abel

/-- The bracket with a path of forms as a bracket over the cylinder. -/
private theorem hessianBracket_eq {X : Type*} (b : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ])
    (u : X → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])) :
    (fun q => hessianBracket (b q) (u q)) = fun q => (consForm 3 ℍ[ℝ]).symm
      (formBracket (headForm 3 ℍ[ℝ] (b q)) (consForm 3 ℍ[ℝ] (u q))) := funext fun q => by
  rw [← consForm_hessianBracket, LinearIsometryEquiv.symm_apply_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {T : MetricFrame I N 3} {F : QuaternionBundle T}

section Bracket

variable {b : ℝ × N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  {u : ℝ × N → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}

omit [MeasurableSpace E] [BorelSpace E] in
/-- The bracket of one-forms over the cylinder is parallel. -/
private theorem isParallelPairing_cylinder (F : QuaternionBundle T) : IsParallelPairing
    F.cylinder.forms F.cylinder.forms F.cylinder.forms formBracket.toLinearMap₁₂ :=
  F.toMetricBundle.cylinder_values ▸ F.cylinder.isParallelPairing_formBracket

variable (hb : F.forms.cylinder.IsSmooth b)
  (hu : (F.toMetricBundle.prod F.forms).cylinder.IsSmooth u)

omit [MeasurableSpace E] [BorelSpace E] in
include hb hu in
/-- The bracket with a path of forms is smooth. -/
private theorem isSmooth_hessianBracket :
    (F.toMetricBundle.prod F.forms).cylinder.IsSmooth fun q => hessianBracket (b q) (u q) := by
  rw [hessianBracket_eq]
  exact F.toMetricBundle.isParallel_consForm.symm.isSmooth ((isParallelPairing_cylinder F).isSmooth
    (F.toMetricBundle.isParallel_headForm.isSmooth hb)
      (F.toMetricBundle.isParallel_consForm.isSmooth hu))

omit [MeasurableSpace E] [BorelSpace E] in
/-- The covariant derivatives of the bracket with a path of forms. -/
private theorem exists_orderSize_hessianBracket_le (F : QuaternionBundle T) (m : ℕ) : ∃ C : ℝ≥0,
    ∀ {b : ℝ × N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
      {u : ℝ × N → WithLp 2 (ℍ[ℝ] × PiLp 2 fun _ : Fin 3 => ℍ[ℝ])}, F.forms.cylinder.IsSmooth b →
      (F.toMetricBundle.prod F.forms).cylinder.IsSmooth u → ∀ p,
        (F.toMetricBundle.prod F.forms).cylinder.orderSize m
            (fun q => hessianBracket (b q) (u q)) p ≤
          C * F.forms.cylinder.orderSize m b p *
            (F.toMetricBundle.prod F.forms).cylinder.orderSize m u p := by
  obtain ⟨C, hC⟩ := (isParallelPairing_cylinder F).exists_orderSize_le m
  refine ⟨C, fun {b u} hb hu p => ?_⟩
  have h1 := F.toMetricBundle.isParallel_headForm.isSmooth hb
  have h2 := F.toMetricBundle.isParallel_consForm.isSmooth hu
  have h3 := hC _ _ h1 h2 p 1 _ _ le_rfl
    (fun i hi => (((F.toMetricBundle.isParallel_headForm.orderSize_le
      (fun v => (norm_headForm v).le) i hb p).trans (MetricBundle.orderSize_le_orderSize hi))).trans
        (by rw [one_pow, mul_one]))
    (fun i hi => (((F.toMetricBundle.isParallel_consForm.orderSize_le
      (fun v => ((consForm 3 ℍ[ℝ]).norm_map v).le) i hu p).trans
        (MetricBundle.orderSize_le_orderSize hi))).trans (by rw [one_pow, mul_one]))
  rw [one_pow, mul_one] at h3
  refine le_trans ?_ h3
  rw [hessianBracket_eq]
  exact F.toMetricBundle.isParallel_consForm.symm.orderSize_le
    (fun v => ((consForm 3 ℍ[ℝ]).symm.norm_map v).le) m
    ((isParallelPairing_cylinder F).isSmooth h1 h2) p

end Bracket

variable [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] (S : SliceTerm F)
  {A₀ : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : ℝ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}

namespace SliceTerm

omit [T2Space N] in
/-- The covariant derivatives of the derivative of the gradient along a path. -/
private theorem exists_orderSize_deriv_le (hA : F.IsConnectionPath A)
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ p, F.forms.cylinder.orderSize m (fun p => A p.1 p.2) p ≤ C) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ a, F.IsConnection a → ∀ t x,
      F.forms.cylinder.orderSize m (fun p => S.deriv (A p.1) a p.2) (t, x) ≤
        C * S.majorant.toFun (F.forms.orderSize m a) x := by
  obtain ⟨C, hC⟩ := S.orderSize_deriv_le m
  obtain ⟨D, hD⟩ := hb m
  set R : ℝ≥0 := max 1 (D * S.bound)
  have hR : 1 ≤ R := le_max_left _ _
  refine ⟨C * R ^ m, fun a ha t x => ?_⟩
  obtain ⟨D', hD'⟩ := ha.1.exists_orderSize_le m
  obtain ⟨B, hB⟩ : ∃ B : ℝ≥0, (B : ℝ≥0∞) = S.majorant.toFun (F.forms.orderSize m a) x :=
    ⟨_, ENNReal.coe_toNNReal (ne_top_of_le_ne_top
      (ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top) (S.majorant_le hD' x))⟩
  have h := hC A (fun _ => a) t x R B hA ha.path hR (fun i hi him => ?_) fun i him => ?_
  · rw [← hB, ENNReal.coe_mul, ENNReal.coe_pow, mul_right_comm]
    exact h
  · refine (S.majorant_le (fun y => (MetricBundle.orderSize_le_orderSize him).trans
      (hD (t, y))) x).trans ?_
    rw [← ENNReal.coe_mul, ← ENNReal.coe_pow]
    exact ENNReal.coe_le_coe.2 ((le_max_right 1 _).trans (le_self_pow₀ hR (by omega)))
  · simp only [F.forms.orderSize_cylinder i ha.1]
    refine (S.majorant.mono (fun y => F.forms.orderSize_le_orderSize him) x).trans ?_
    rw [← hB]
    exact le_mul_of_one_le_right zero_le (one_le_pow₀ (ENNReal.one_le_coe_iff.2 hR))

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] in
/-- A path of connections with bounded derivatives is Lipschitz. -/
private theorem exists_norm_sub_le (hA : F.IsConnectionPath A)
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ p, F.forms.cylinder.orderSize m (fun p => A p.1 p.2) p ≤ C) :
    ∃ C : ℝ≥0, ∀ s t x, ‖A s x - A t x‖ ≤ C * |s - t| := by
  obtain ⟨C, hC⟩ := hb 1
  refine ⟨C, fun s t x => ?_⟩
  have h := convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => A s x) (C := C)
    (fun r _ => (MetricBundle.hasDerivAt_cylinder (hA.isSmooth.isDiffAt (r, x))).hasDerivWithinAt)
    (fun r _ => enorm_le_coe.1 ((F.forms.orderSize_deriv_zero_le 0 hA.isSmooth (r, x)).trans
      (hC (r, x)))) (mem_univ t) (mem_univ s)
  rwa [Real.norm_eq_abs] at h

section Difference

variable (hA₀ : F.IsConnection A₀) (hA : F.IsConnectionPath A) (u : SmoothSection F.imaginaryPairs)

/-- The difference of the Hessians has two parts. -/
private theorem coe_hessian_sub (q : ℝ × N) :
    ((S.hessian (hA.isConnection q.1) - F.hessian hA₀.1) u q.2).1 =
      hessianBracket (A q.1 q.2 - A₀ q.2) (u q.2).1 + (consForm 3 ℍ[ℝ]).symm
        (headForm 3 ℍ[ℝ] (S.deriv (A q.1) (fun y => (u y).1.snd) q.2)) := by
  have h1 : ((S.hessian (hA.isConnection q.1) - F.hessian hA₀.1) u q.2).1 =
      (F.hessian (hA.isConnection q.1).1 u q.2).1 + (consForm 3 ℍ[ℝ]).symm
        (headForm 3 ℍ[ℝ] (S.deriv (A q.1) (fun y => (u y).1.snd) q.2)) -
          (F.hessian hA₀.1 u q.2).1 := rfl
  rw [h1, QuaternionBundle.coe_hessian, QuaternionBundle.coe_hessian]
  simp only [map_sub, LinearMap.sub_apply]
  abel

omit [MeasurableSpace E] [BorelSpace E] [MeasurableSpace N] [BorelSpace N] [T2Space N]
  [CompactSpace N] in
/-- One-forms as pairs over the cylinder. -/
private theorem isParallel_pair (F : QuaternionBundle T) : IsParallel F.forms.cylinder
    (F.toMetricBundle.prod F.forms).cylinder
      ((consForm 3 ℍ[ℝ]).symm.toLinearEquiv.toLinearMap ∘ₗ headForm 3 ℍ[ℝ]) :=
  F.toMetricBundle.isParallel_consForm.symm.comp F.toMetricBundle.isParallel_headForm

omit [MeasurableSpace N] [BorelSpace N] [T2Space N] [CompactSpace N] in
/-- A pair of the slice as a section over the cylinder. -/
private theorem isSmooth_coe_snd :
    (F.toMetricBundle.prod F.forms).cylinder.IsSmooth fun q : ℝ × N => (u q.2).1 :=
  ((MetricBundle.isSmooth_restrict (F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms)).1
    u.isSmooth).comp_snd

/-- The difference of the Hessians as a projection. -/
private theorem projection_hessian_sub :
    (fun q : ℝ × N => (pairsIn imaginary (valuesIn 3 imaginary)).orthogonalProjectionOnto
      (hessianBracket (A q.1 q.2 - A₀ q.2) (u q.2).1 + (consForm 3 ℍ[ℝ]).symm
        (headForm 3 ℍ[ℝ] (S.deriv (A q.1) (fun y => (u y).1.snd) q.2)))) =
      fun q => (S.hessian (hA.isConnection q.1) - F.hessian hA₀.1) u q.2 := funext fun q => by
  rw [← S.coe_hessian_sub hA₀ hA u q]
  exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self _

/-- The difference of the Hessians carries sections to sections over the cylinder. -/
theorem isSmooth_hessian_sub : F.imaginaryPairs.cylinder.IsSmooth fun q =>
    (S.hessian (hA.isConnection q.1) - F.hessian hA₀.1) u q.2 := by
  rw [← S.projection_hessian_sub hA₀ hA u]
  exact (MetricBundle.isParallel_projection (F.isInvariant_imaginary.prod
    F.isInvariant_imaginary.forms)).cylinder.isSmooth ((isSmooth_hessianBracket
      (hA.isSmooth.sub hA₀.1.comp_snd) (isSmooth_coe_snd u)).add ((isParallel_pair F).isSmooth
        (S.isConnectionPath_deriv hA (isConnection_snd u).path).isSmooth))

end Difference

/-- The covariant derivatives of the difference of the Hessians. -/
private theorem exists_orderSize_hessian_sub_le (hA₀ : F.IsConnection A₀)
    (hA : F.IsConnectionPath A)
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ p, F.forms.cylinder.orderSize m (fun p => A p.1 p.2) p ≤ C) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ (u : SmoothSection F.imaginaryPairs) t x,
      F.imaginaryPairs.cylinder.orderSize m (fun q =>
        (S.hessian (hA.isConnection q.1) - F.hessian hA₀.1) u q.2) (t, x) ≤ C *
          (F.imaginaryPairs.orderSize m u x +
            S.majorant.toFun (F.forms.orderSize m fun y => (u y).1.snd) x) := by
  have hi := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
  obtain ⟨C, hC⟩ := exists_orderSize_hessianBracket_le F m
  obtain ⟨D, hD⟩ := S.exists_orderSize_deriv_le hA hb m
  have hd := hA.isSmooth.sub hA₀.1.comp_snd
  obtain ⟨R, hR⟩ : ∃ R : ℝ≥0, ∀ p,
      F.forms.cylinder.orderSize m (fun q => A q.1 q.2 - A₀ q.2) p ≤ R := by
    obtain ⟨R, hR⟩ := hb m
    obtain ⟨R₀, hR₀⟩ := hA₀.neg.1.exists_orderSize_le m
    refine ⟨R + R₀, fun p => ?_⟩
    have h1 := MetricBundle.orderSize_add_le m hA.isSmooth hA₀.neg.1.comp_snd p
    simp only [Pi.neg_apply, ← sub_eq_add_neg] at h1
    refine h1.trans ((add_le_add (hR p) ?_).trans_eq (ENNReal.coe_add R R₀).symm)
    exact (F.forms.orderSize_cylinder m hA₀.neg.1 p).trans_le (hR₀ p.2)
  refine ⟨C * R + D, fun u t x => ?_⟩
  have ha := (S.isConnectionPath_deriv hA (isConnection_snd u).path).isSmooth
  have h2 := (hC hd (isSmooth_coe_snd u) (t, x)).trans
    (mul_le_mul' (mul_le_mul' le_rfl (hR (t, x))) le_rfl)
  rw [(F.toMetricBundle.prod F.forms).orderSize_cylinder m ((MetricBundle.isSmooth_restrict hi).1
    u.isSmooth), ← MetricBundle.orderSize_restrict m x hi u.isSmooth] at h2
  have h3 := ((isParallel_pair F).orderSize_le (fun b => (((consForm 3 ℍ[ℝ]).symm.norm_map _).trans
    (norm_headForm b)).le) m ha (t, x)).trans (hD _ (isConnection_snd u) t x)
  rw [← S.projection_hessian_sub hA₀ hA u]
  refine ((MetricBundle.isParallel_projection hi).cylinder.orderSize_le
    (Submodule.norm_orthogonalProjectionOnto_apply_le _) m ((isSmooth_hessianBracket hd
      (isSmooth_coe_snd u)).add ((isParallel_pair F).isSmooth ha)) (t, x)).trans
        ((MetricBundle.orderSize_add_le m (isSmooth_hessianBracket hd (isSmooth_coe_snd u))
          ((isParallel_pair F).isSmooth ha) (t, x)).trans ((add_le_add h2 h3).trans ?_))
  rw [ENNReal.coe_add, ENNReal.coe_mul, add_mul, mul_add, mul_add]
  exact add_le_add le_self_add le_add_self

/-- **The extended Hessian along a path of connections** differs from that of one connection by a
term of order zero. -/
theorem exists_isOrderZero_hessian (hA₀ : F.IsConnection A₀) (hA : F.IsConnectionPath A)
    (hb : ∀ m, ∃ C : ℝ≥0, ∀ p, F.forms.cylinder.orderSize m (fun p => A p.1 p.2) p ≤ C) {a b}
    (h : F.imaginaryPairs.readings.IsDirac (finBasis ℝ E) (-F.hessian hA₀.1) a b) :
    ∃ B : ℝ →ᵇ (Completion (SmoothSection F.imaginaryPairs) →L[ℝ]
        Completion (SmoothSection F.imaginaryPairs)),
      IsOrderZero h.solvableOperator (fun t => S.hessian (hA.isConnection t) - F.hessian hA₀.1)
        B := by
  refine MetricBundle.exists_isOrderZero h
    (fun {u} hu => (QuaternionBundle.isSmooth_hessian_path hA₀.1 hu).neg)
      (S.isSmooth_hessian_sub hA₀ hA) (fun m => ?_) ?_
  · obtain ⟨C, hC⟩ := S.exists_orderSize_hessian_sub_le hA₀ hA hb m
    refine ⟨C * (1 + S.majorant.bound), fun t u => ?_⟩
    set a := fun y => (u y).1.snd
    have ha := isConnection_snd u
    have hma := MetricBundle.measurable_orderSize m ha.1
    have h1 := eLpNorm_le_mul_eLpNorm_of_ae_le_mul' (μ := T.volume) (c := C)
      (f := fun x => F.imaginaryPairs.cylinder.orderSize m (fun q =>
        (S.hessian (hA.isConnection q.1) - F.hessian hA₀.1) u q.2) (t, x))
      (g := fun x => F.imaginaryPairs.orderSize m u x + S.majorant.toFun (F.forms.orderSize m a) x)
      (.of_forall fun x => by rw [enorm_eq_self, enorm_eq_self]; exact hC u t x) 2
    have h2 : eLpNorm (F.forms.orderSize m a) 2 T.volume ≤
        eLpNorm (F.imaginaryPairs.orderSize m u) 2 T.volume := eLpNorm_mono_enorm fun x => by
      have hi := F.isInvariant_imaginary.prod F.isInvariant_imaginary.forms
      exact (MetricBundle.orderSize_snd_le m x ((MetricBundle.isSmooth_restrict hi).1
        u.isSmooth)).trans_eq (MetricBundle.orderSize_restrict m x hi u.isSmooth).symm
    have h3 := (eLpNorm_add_le
      (MetricBundle.measurable_orderSize m u.isSmooth).aestronglyMeasurable
      (S.majorant.measurable hma).aestronglyMeasurable one_le_two (μ := T.volume)).trans
        (add_le_add le_rfl ((S.majorant.eLpNorm_le hma one_le_two).trans (mul_le_mul' le_rfl h2)))
    refine h1.trans ((mul_le_mul' le_rfl h3).trans_eq ?_)
    rw [ENNReal.coe_mul, ENNReal.coe_add, ENNReal.coe_one, mul_assoc, add_mul, one_mul]
  · obtain ⟨C, hC0, hC⟩ := S.exists_norm_hessian_sub_le
    obtain ⟨D, hD⟩ := exists_norm_sub_le hA hb
    refine ⟨C * D, fun s t u => ?_⟩
    have h1 := hC (A s) (A t) (hA.isConnection s) (hA.isConnection t) _ (hD s t) u
    rw [LinearMap.sub_apply, LinearMap.sub_apply, sub_sub_sub_cancel_right]
    exact h1.trans_eq (by ring)

end SliceTerm

end FurtherProofs.InstantonKnot
