/-
The two-form of a one-form and a map to the group.
-/
import Canon.FurtherTheory.WessZuminoWitten
import Canon.Lemmas.ChernSimons.Universal.ChernWeilSmooth
import Canon.Lemmas.Gauge.ChernWeilPullback
import Canon.Lemmas.Gauge.MaurerCartanSmooth
import Canon.Lemmas.Geometry.Manifold.ChainCross
import Canon.Lemmas.Geometry.Manifold.ChainIntegralPush
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action
import Canon.Lemmas.Manifold.DeRhamHomotopy
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth

/-!
# The form `⟨a ∧ dg g⁻¹⟩`

The right Maurer–Cartan form is minus the left one pulled back by the inversion, so for a smooth
one-form `a` and a smooth map `g` the form `⟨a ∧ dg g⁻¹⟩ = ⟨Ad g⁻¹ a ∧ g⁻¹dg⟩` is smooth.

## Main results

* `LieGroup.rightMaurerCartan_eq_neg_pullback_inv`: the two Maurer–Cartan forms.
* `FurtherTheory.WessZuminoWitten.form_eq`: the lagrangian is `-⅙ ⟨θ ∧ [θ ∧ θ]⟩`.
* `FurtherTheory.WessZuminoWitten.isSmoothForm_gaugeForm`: the form is smooth.
* `FurtherTheory.WessZuminoWitten.pullback_gaugeForm`: its pullbacks.
* `FurtherTheory.WessZuminoWitten.wedgeOne_adjoint_inv_eq_gaugeForm`: the form with `g⁻¹dg`.
-/

open Bundle MulOpposite Manifold Manifold.SmoothSimplex LieGroup
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace LieGroup

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [LieGroup I ∞ G]

/-- The right Maurer–Cartan form is minus the left one pulled back by the inversion. -/
theorem rightMaurerCartan_eq_neg_pullback_inv :
    rightMaurerCartan I (G := G) = -pullback I I (fun g => g⁻¹) (leftMaurerCartan I) := by
  funext g
  refine ContinuousAlternatingMap.ext fun (v : Fin 1 → E) => ?_
  obtain ⟨u, rfl⟩ : ∃ u, v = ![u] := ⟨v 0, funext fun i => by fin_cases i; rfl⟩
  have hinv : MDifferentiableAt I I (fun h : G => h⁻¹) g :=
    (contMDiffAt_id.inv).mdifferentiableAt (n := ∞) (by simp)
  have h1 := leftMaurerCartan_mfderiv (I := I) hinv u
  have h2 := mfderiv_mul_of_eq_one (I := I) (J := I) (f := fun h : G => h * g⁻¹)
    (g := fun h : G => (g⁻¹)⁻¹ * h⁻¹) (x := g) 
    ((contMDiff_mul_right (I := I) (n := ∞)).mdifferentiableAt (by simp))
    (((contMDiff_mul_left (I := I) (n := ∞)).mdifferentiableAt (by simp)).comp g hinv)
    (by simp) (by simp) u
  have he : (fun h : G => h * g⁻¹ * ((g⁻¹)⁻¹ * h⁻¹)) = fun _ => 1 := funext fun h => by simp
  rw [he, mfderiv_const] at h2
  refine (eq_neg_of_add_eq_zero_left h2.symm).trans (congrArg Neg.neg (h1.symm.trans ?_))
  exact congrArg (leftMaurerCartan I g⁻¹) (funext fun i => by fin_cases i; rfl)

/-- The left Maurer–Cartan form is smooth. -/
theorem isSmoothForm_maurerCartan : IsSmoothForm I (leftMaurerCartan I (G := G)) :=
  isSmoothForm_oneForm (I := I) (J := I) (G := G)
    (Θ := fun g => (mfderiv I I (fun h : G => g⁻¹ * h) g : E →L[ℝ] E)) (contMDiff_maurerCartan I)

omit [LieGroup I ∞ G] in
/-- The pullback of a one-form by a constant map vanishes. -/
theorem oneForm_comp_mfderiv_const {EY HY EN HN : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY]
    [TopologicalSpace HY] {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y]
    [ChartedSpace HY Y] [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
    {K : ModelWithCorners ℝ EN HN} {N : Type} [TopologicalSpace N] [ChartedSpace HN N] (c : N)
    (Θ : TangentSpace K c →L[ℝ] GroupLieAlgebra I G) :
    oneForm (fun y : Y => Θ ∘L mfderiv J K (fun _ : Y => c) y) = 0 := by
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  show @id E (Θ (mfderiv J K (fun _ : Y => c) y (v 0))) = 0
  rw [mfderiv_const]
  exact map_zero (show EN →L[ℝ] E from Θ)

end LieGroup

namespace FurtherTheory.WessZuminoWitten

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  (P : LieGroup.InvariantQuadraticForm I G)
  {EY HY : Type} [NormedAddCommGroup EY] [NormedSpace ℝ EY] [TopologicalSpace HY]
  {J : ModelWithCorners ℝ EY HY} {Y : Type} [TopologicalSpace Y] [ChartedSpace HY Y]
  {EZ HZ : Type} [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {K : ModelWithCorners ℝ EZ HZ} {Z : Type} [TopologicalSpace Z] [ChartedSpace HZ Z]

/-- The form of the lagrangian is `-⅙ ⟨θ ∧ [θ ∧ θ]⟩`. -/
theorem form_eq : form P = -(6⁻¹ : ℝ) • wedgeOne I P.trCLM (leftMaurerCartan I)
    (wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) := by
  rw [form, InvariantQuadraticForm.wessZuminoThreeForm, smul_smul]
  congr 1
  field_simp
  norm_num

/-- The form of the lagrangian is smooth. -/
theorem isSmoothForm_form : IsSmoothForm I (form P) :=
  ((isSmoothForm_maurerCartan.wedgeOne P.trCLM (isSmoothForm_maurerCartan.wedgeOne
    (lieBracketCLM I G) isSmoothForm_maurerCartan)).const_smul _).const_smul _

/-- The form `⟨a ∧ dg g⁻¹⟩` is smooth. -/
theorem isSmoothForm_gaugeForm [IsManifold J ∞ Y]
    {a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E} (ha : IsSmoothForm J a) {g : Y → G}
    (hg : ContMDiff J I ∞ g) : IsSmoothForm J (gaugeForm P a g) := by
  refine ha.wedgeOne P.trCLM ?_
  rw [rightMaurerCartan_eq_neg_pullback_inv]
  have h : pullback J I g (-pullback I I (fun g => g⁻¹) (leftMaurerCartan I (G := G))) =
      -pullback J I g (pullback I I (fun g => g⁻¹) (leftMaurerCartan I)) := rfl
  rw [h]
  exact ((isSmoothForm_maurerCartan.pullback (contMDiff_id.inv)).pullback hg).neg

/-- The pullback of `⟨a ∧ dg g⁻¹⟩` by a map `ψ`. -/
theorem pullback_gaugeForm (a : (y : Y) → TangentSpace J y [⋀^Fin 1]→L[ℝ] E) {g : Y → G}
    (hg : MDifferentiable J I g) {ψ : Z → Y} (hψ : MDifferentiable K J ψ) :
    pullback K J ψ (gaugeForm P a g) = gaugeForm P (pullback K J ψ a) (g ∘ ψ) := by
  rw [gaugeForm, gaugeForm, pullback_wedgeOne, pullback_comp hg hψ]

/-- The integral of the form `⟨a ∧ dΔ Δ⁻¹⟩` over the boundary of the cylinder over a surface, for a
map `Δ` that is constant along the cylinder. -/
theorem chainIntegral_gaugeForm_cylinder [IsManifold J ∞ Y]
    (a : (p : ℝ × Y) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin 1]→L[ℝ] E) {Δ : Y → G}
    (hΔ : ContMDiff J I ∞ Δ) (y : SmoothSimplex J Y 2 →₀ ℤ) :
    chainIntegral (𝓘(ℝ, ℝ).prod J) (gaugeForm P a (Δ ∘ Prod.snd))
        (chainBoundary 2 (crossOne 2 (Finsupp.single unitPath 1) y)) =
      chainIntegral J (gaugeForm P (pullback J (𝓘(ℝ, ℝ).prod J) (fun x => (1, x)) a) Δ) y -
        chainIntegral J (gaugeForm P (pullback J (𝓘(ℝ, ℝ).prod J) (fun x => (0, x)) a) Δ) y -
      chainIntegral (𝓘(ℝ, ℝ).prod J) (gaugeForm P a (Δ ∘ Prod.snd))
        (crossOne 1 (Finsupp.single unitPath 1) (chainBoundary 1 y)) := by
  have h := chainBoundary_crossOne_two (I := 𝓘(ℝ, ℝ)) (J := J) unitPath y
  have hs : ∀ t : ℝ, pullback J (𝓘(ℝ, ℝ).prod J) (fun x : Y => (t, x))
      (gaugeForm P a (Δ ∘ Prod.snd)) =
        gaugeForm P (pullback J (𝓘(ℝ, ℝ).prod J) (fun x => (t, x)) a) Δ := fun t =>
    pullback_gaugeForm P a ((hΔ.comp contMDiff_snd).mdifferentiable (by simp))
      ((contMDiff_const.prodMk contMDiff_id).mdifferentiable (n := ∞) (by simp))
  rw [eq_sub_of_add_eq h, map_sub, map_sub, chainIntegral_pushChain, chainIntegral_pushChain,
    unitPath_vertex_one, unitPath_vertex_zero, hs, hs]

/-- `⟨Ad g⁻¹ a ∧ g⁻¹dg⟩ = ⟨a ∧ dg g⁻¹⟩`. -/
theorem wedgeOne_adjoint_inv_eq_gaugeForm (a : ∀ y : Y, TangentSpace J y →L[ℝ] GroupLieAlgebra I G)
    (g : Y → G) :
    wedgeOne J P.trCLM (oneForm fun y => adjoint I G (g y)⁻¹ ∘L a y)
        (pullback J I g (leftMaurerCartan I)) = gaugeForm P (oneForm a) g := by
  funext y
  refine ContinuousAlternatingMap.ext fun (v : Fin 2 → EY) => ?_
  obtain ⟨u, w, rfl⟩ : ∃ u w, v = ![u, w] :=
    ⟨v 0, v 1, funext fun i => by fin_cases i <;> rfl⟩
  have hτ : ∀ b c : E, P.trCLM (@id E (adjoint I G (g y)⁻¹ b)) (@id E (adjoint I G (g y)⁻¹ c)) =
      P.trCLM b c := fun b c => by
    refine Eq.trans (congrArg P.1 (funext fun i => ?_)) (P.2.2 (g y)⁻¹ ![b, c])
    fin_cases i <;> rfl
  have key : ∀ u w : EY, P.trCLM (@id E (adjoint I G (g y)⁻¹ (a y u)))
      (leftMaurerCartan I (g y) ![mfderiv J I g y w]) =
        P.trCLM (a y u) (rightMaurerCartan I (g y) ![mfderiv J I g y w]) := fun u w => by
    rw [rightMaurerCartan_eq_adjointRep]
    exact (congrArg (P.trCLM _) (adjointRep_inv_apply (I := I) (g y) _).symm).trans (hτ _ _)
  have hp : ∀ (η : (x : G) → TangentSpace I x [⋀^Fin 1]→L[ℝ] E) (w : EY),
      pullback J I g η y ![w] = η (g y) ![mfderiv J I g y w] := fun η w => by
    rw [pullback_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  refine (wedgeOne_apply_one _ _ _ y u w).trans (Eq.trans ?_ (wedgeOne_apply_one _ _ _ y u w).symm)
  rw [hp, hp, hp, hp]
  exact congrArg₂ (· - ·) (key _ _) (key _ _)

end FurtherTheory.WessZuminoWitten
