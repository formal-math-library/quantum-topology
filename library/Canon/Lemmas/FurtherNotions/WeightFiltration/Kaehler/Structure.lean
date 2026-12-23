/-
Kähler metrics on manifolds with holomorphic charts, and the operator `d^c`.
-/
import Canon.Manifold.DeRhamMap
import Canon.Manifold.LeviCivita

/-!
# Kähler manifolds and the operator `d^c`

A manifold modelled on `ℝⁿ` has holomorphic charts for a complex structure `J` of `ℝⁿ` when the
derivatives of the changes of charts commute with `J`.  Then `J` acts on every tangent space, which
is `ℝⁿ`, and `d^c = J⁻¹ d J` is a second differential on the smooth forms.

## Main definitions

* `FurtherNotions.WeightFiltration.CommutesWithCharts A M`: the changes of charts commute with `A`.
* `FurtherNotions.WeightFiltration.IsKahler J g`: the charts are holomorphic and the metric is
  `J`-invariant with closed two-form.
* `FurtherNotions.WeightFiltration.rotate A η`: the form `η (A ·, …, A ·)`.
* `FurtherNotions.WeightFiltration.conjDeriv J η`: the form `d^c η`.

## Main results

* `FurtherNotions.WeightFiltration.pullback_conjDeriv`: `d^c` commutes with holomorphic pull-backs.
-/

open Bundle Manifold
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.WeightFiltration

variable {n : ℕ} (A J : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
  (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- The derivatives of the changes of charts of `M` commute with the linear map `A`; for a complex
structure `A` the changes of charts are holomorphic. -/
def CommutesWithCharts : Prop :=
  ∀ x y z : M, z ∈ (extChartAt (𝓡 n) x).source → z ∈ (extChartAt (𝓡 n) y).source →
    ∀ v, tangentCoordChange (𝓡 n) x y z (A v) = A (tangentCoordChange (𝓡 n) x y z v)

variable {M}

/-- The metric `g` is a Kähler metric for the complex structure `J` of `ℝⁿ`: the charts are
holomorphic, `g` is `J`-invariant and the two-form `g (J u, v)` is closed, read in the chart at each
point. -/
structure IsKahler (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)) : Prop where
  /-- The square of `J` is minus the identity. -/
  apply_apply : ∀ v, J (J v) = -v
  /-- The changes of charts are holomorphic. -/
  commutes : CommutesWithCharts J M
  /-- The metric is invariant. -/
  inner_apply : ∀ (x : M) (u v : EuclideanSpace ℝ (Fin n)),
    (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ from g.inner x)
      (J u) (J v) = g.inner x u v
  /-- The two-form is closed. -/
  closed : ∀ (c : M) (u v w : EuclideanSpace ℝ (Fin n)),
    fderiv ℝ (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) u (J v) w +
      fderiv ℝ (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) v (J w) u +
        fderiv ℝ (leviCivita.chartMetric g c) (extChartAt (𝓡 n) c c) w (J u) v = 0

variable {A J} {k : ℕ}

omit [IsManifold (𝓡 n) ∞ M] in
variable (A) in
/-- The form `η (A ·, …, A ·)`, the linear map `A` of `ℝⁿ` acting on every tangent space. -/
def rotate (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
  (η x).compContinuousLinearMap (show TangentSpace (𝓡 n) x →L[ℝ] TangentSpace (𝓡 n) x from A)

variable (J) in
/-- The form `d^c η = J⁻¹ d (J η)` for a complex structure `J`. -/
def conjDeriv (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    (x : M) → TangentSpace (𝓡 n) x [⋀^Fin (k + 1)]→L[ℝ] ℝ :=
  rotate (-J) (extDeriv (𝓡 n) (rotate J η))

/-- A rotated form in a chart. -/
theorem formInChartB_rotate (hA : CommutesWithCharts A M) (c : M) {z : EuclideanSpace ℝ (Fin n)}
    (hz : z ∈ (extChartAt (𝓡 n) c).target)
    (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    formInChartB (𝓡 n) c (rotate A η) z = (formInChartB (𝓡 n) c η z).compContinuousLinearMap A :=
  ContinuousAlternatingMap.ext fun v =>
    congrArg (η ((extChartAt (𝓡 n) c).symm z)) (funext fun i => (hA c _ _
      ((extChartAt (𝓡 n) c).map_target hz) (mem_extChartAt_source _) (v i)).symm)

/-- A rotated smooth form is smooth. -/
theorem isSmoothForm_rotate (hA : CommutesWithCharts A M)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) :
    IsSmoothForm (𝓡 n) (rotate A η) := fun c =>
  (contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
    ((hη c).prodMk contDiffOn_const)).congr fun _ hz => formInChartB_rotate hA c hz η

/-- The derivative of a form in the direction of the images under `B`, made alternating. -/
theorem rotate_extDeriv_rotate {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hA : CommutesWithCharts A M) (hAB : ∀ v, A (B v) = v)
    {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 n) η) (x : M) :
    rotate B (extDeriv (𝓡 n) (rotate A η)) x = ContinuousAlternatingMap.alternatizeUncurryFin
      ((fderiv ℝ (formInChartB (𝓡 n) x η) (extChartAt (𝓡 n) x x)).comp B) := by
  set z := extChartAt (𝓡 n) x x
  have hz := mem_extChartAt_target (I := 𝓡 n) x
  have hd : DifferentiableAt ℝ (formInChartB (𝓡 n) x η) z :=
    ((hη x).differentiableOn (by simp)).differentiableAt ((isOpen_extChartAt_target x).mem_nhds hz)
  let T := ContinuousAlternatingMap.compContinuousLinearMapCLM (F := ℝ) (ι := Fin k) A
  have hev : formInChartB (𝓡 n) x (rotate A η) =ᶠ[𝓝 z] T ∘ formInChartB (𝓡 n) x η :=
    ((isOpen_extChartAt_target x).eventually_mem hz).mono fun y hy => formInChartB_rotate hA x hy η
  have hf : fderiv ℝ (formInChartB (𝓡 n) x (rotate A η)) z =
      T.comp (fderiv ℝ (formInChartB (𝓡 n) x η) z) :=
    hev.fderiv_eq.trans (T.hasFDerivAt.comp z hd.hasFDerivAt).fderiv
  have hv : ∀ v : Fin (k + 1) → EuclideanSpace ℝ (Fin n),
      extDerivWithin (formInChartB (𝓡 n) x (rotate A η)) (Set.range (𝓡 n)) z (B ∘ v) =
        ContinuousAlternatingMap.alternatizeUncurryFin
          ((fderiv ℝ (formInChartB (𝓡 n) x η) z).comp B) v := fun v => by
    rw [ModelWithCorners.range_eq_univ, extDerivWithin_univ, _root_.extDeriv, hf,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply,
      ContinuousAlternatingMap.alternatizeUncurryFin_apply]
    refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
    show fderiv ℝ (formInChartB (𝓡 n) x η) z (B (v i)) (fun j => A (B (v (i.succAbove j)))) = _
    simp only [hAB]
    rfl
  exact ContinuousAlternatingMap.ext hv

omit [IsManifold (𝓡 n) ∞ M] in
/-- A rotation is additive. -/
theorem rotate_add (η ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    rotate A (η + ζ) = rotate A η + rotate A ζ := rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- A rotation commutes with scalars. -/
theorem rotate_smul (r : ℝ) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    rotate A (r • η) = r • rotate A η := rfl

omit [IsManifold (𝓡 n) ∞ M] in
/-- A rotation and its inverse cancel. -/
theorem rotate_rotate_eq {B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (hAB : ∀ v, A (B v) = v) (η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ) :
    rotate B (rotate A η) = η :=
  funext fun x => ContinuousAlternatingMap.ext fun v =>
    congrArg (η x) (funext fun i => hAB (v i))

omit [IsManifold (𝓡 n) ∞ M] in
/-- The inverse of a map that commutes with the changes of charts commutes with them. -/
theorem CommutesWithCharts.neg [IsManifold (𝓡 n) ∞ M] (hA : CommutesWithCharts A M) :
    CommutesWithCharts (-A) M := fun x y z hx hy v => by
  simp only [_root_.neg_apply, map_neg, hA x y z hx hy v]

section Complex

variable (hM : CommutesWithCharts J M)

include hM

/-- The form `d^c η` of a smooth form is smooth. -/
theorem isSmoothForm_conjDeriv {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) : IsSmoothForm (𝓡 n) (conjDeriv J η) :=
  isSmoothForm_rotate hM.neg (isSmoothForm_rotate hM hη).extDeriv

/-- The operator `d^c` is additive. -/
theorem conjDeriv_add {η ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) (hζ : IsSmoothForm (𝓡 n) ζ) :
    conjDeriv J (η + ζ) = conjDeriv J η + conjDeriv J ζ := by
  rw [conjDeriv, rotate_add, extDeriv_add (isSmoothForm_rotate hM hη) (isSmoothForm_rotate hM hζ)]
  rfl

variable (hJ : ∀ v, J (J v) = -v)

include hJ

/-- The operator `d^c` squares to zero. -/
theorem conjDeriv_conjDeriv {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) : conjDeriv J (conjDeriv J η) = 0 := by
  rw [conjDeriv, conjDeriv, rotate_rotate_eq (fun v => by simp [hJ]),
    extDeriv_extDeriv (isSmoothForm_rotate hM hη)]
  rfl

/-- **The operators `d` and `d^c` anticommute.** -/
theorem extDeriv_conjDeriv {η : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ}
    (hη : IsSmoothForm (𝓡 n) η) :
    extDeriv (𝓡 n) (conjDeriv J η) = -conjDeriv J (extDeriv (𝓡 n) η) := by
  set I := ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))
  set A := I + J
  set B := (1 / 2 : ℝ) • (I - J)
  have hA : CommutesWithCharts A M := fun x y z hx hy v => by
    simp only [A, I, add_apply, ContinuousLinearMap.id_apply, map_add, hM x y z hx hy v]
  have hAB : ∀ v, A (B v) = v := fun v => by
    simp only [A, B, I, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_smul,
      map_sub, hJ]
    module
  have hBA : ∀ v, B (A v) = v := fun v => by
    simp only [A, B, I, add_apply, smul_apply, sub_apply, ContinuousLinearMap.id_apply, map_add,
      hJ]
    module
  have key : ∀ {q : ℕ} {ζ : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin q]→L[ℝ] ℝ},
      IsSmoothForm (𝓡 n) ζ → rotate B (extDeriv (𝓡 n) (rotate A ζ)) =
        (1 / 2 : ℝ) • (extDeriv (𝓡 n) ζ + conjDeriv J ζ) := fun {q ζ} hζ => funext fun x => by
    have h1 := rotate_extDeriv_rotate (A := I) (B := I) (fun _ _ _ _ _ _ => rfl) (fun v => rfl) hζ x
    have h2 := rotate_extDeriv_rotate (B := -J) hM (fun v => by simp [hJ]) hζ x
    have h3 := rotate_extDeriv_rotate hA hAB hζ x
    set F := fderiv ℝ (formInChartB (𝓡 n) x ζ) (extChartAt (𝓡 n) x x)
    have hF : F.comp B = (1 / 2 : ℝ) • (F.comp I + F.comp (-J)) :=
      ContinuousLinearMap.ext fun v => by simp [B, I, sub_eq_add_neg]
    refine h3.trans ?_
    rw [hF, ContinuousAlternatingMap.alternatizeUncurryFin_smul,
      ContinuousAlternatingMap.alternatizeUncurryFin_add]
    exact congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) h1.symm h2.symm)
  have hd := hη.extDeriv
  have hc := isSmoothForm_conjDeriv hM hη
  have h0 : rotate B (extDeriv (𝓡 n) (rotate A (rotate B (extDeriv (𝓡 n) (rotate A η))))) = 0 := by
    rw [rotate_rotate_eq hBA, extDeriv_extDeriv (isSmoothForm_rotate hA hη)]
    rfl
  rw [key hη, rotate_smul, Manifold.extDeriv_smul, rotate_smul, key (hd.add hc),
    Manifold.extDeriv_add hd hc, conjDeriv_add hM hd hc, conjDeriv_conjDeriv hM hJ hη,
    extDeriv_extDeriv hη, zero_add, add_zero, smul_smul, smul_eq_zero] at h0
  exact eq_neg_of_add_eq_zero_left (h0.resolve_left (by norm_num))

end Complex

section Pullback

variable {m : ℕ} {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin m)) N]
  [IsManifold (𝓡 m) ∞ N] {A' J' : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m)}
  {f : M → N}

omit [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 m) ∞ N] in
/-- The pull-back of a rotated form along a map whose derivatives carry one linear map to the
other. -/
theorem pullback_rotate
    (h : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), mfderiv (𝓡 n) (𝓡 m) f x (A v) =
      (A' (mfderiv (𝓡 n) (𝓡 m) f x v) : EuclideanSpace ℝ (Fin m)))
    (η : (y : N) → TangentSpace (𝓡 m) y [⋀^Fin k]→L[ℝ] ℝ) :
    pullback (𝓡 n) (𝓡 m) f (rotate A' η) = rotate A (pullback (𝓡 n) (𝓡 m) f η) :=
  funext fun x => ContinuousAlternatingMap.ext fun v =>
    congrArg (η (f x)) (funext fun i => (h x (v i)).symm)

/-- **The operator `d^c` commutes with holomorphic pull-backs.** -/
theorem pullback_conjDeriv (hf : ContMDiff (𝓡 n) (𝓡 m) ∞ f) (hN : CommutesWithCharts J' N)
    (h : ∀ (x : M) (v : EuclideanSpace ℝ (Fin n)), mfderiv (𝓡 n) (𝓡 m) f x (J v) =
      (J' (mfderiv (𝓡 n) (𝓡 m) f x v) : EuclideanSpace ℝ (Fin m)))
    {η : (y : N) → TangentSpace (𝓡 m) y [⋀^Fin k]→L[ℝ] ℝ} (hη : IsSmoothForm (𝓡 m) η) :
    pullback (𝓡 n) (𝓡 m) f (conjDeriv J' η) = conjDeriv J (pullback (𝓡 n) (𝓡 m) f η) := by
  rw [conjDeriv, conjDeriv, ← pullback_rotate h, extDeriv_pullback (isSmoothForm_rotate hN hη) hf]
  refine pullback_rotate (fun x v => ?_) _
  simp only [_root_.neg_apply]
  exact (map_neg (mfderiv (𝓡 n) (𝓡 m) f x) (J v)).trans (congrArg (- ·) (h x v))

end Pullback

end FurtherNotions.WeightFiltration

end
