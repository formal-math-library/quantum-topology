/-
The exterior derivative of the pairing of two pulled-back Maurer–Cartan forms.
-/
import Canon.Geometry.Manifold.LieGroup.WessZuminoForm
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.MaurerCartanChart
import Canon.Lemmas.Goldman.LieGroup.CycleForm
import Canon.Lemmas.Manifold.DifferentialForm.Basic
import Canon.Lemmas.Manifold.DifferentialForm.WedgeLeibniz

/-!
# Pulled-back Maurer–Cartan forms on a manifold

For maps `f`, `g` of a manifold without boundary to a Lie group, the forms `f^*θ^L` and `g^*θ^R`
read in a chart are logarithmic derivatives, hence smooth, and
`d (f^*θ^L, g^*θ^R) = -2 ((f g)^*χ - f^*χ - g^*χ)` for an invariant symmetric form, where `χ` is
the Cartan three-form `(u, v, w) ↦ ½ (θ u, [θ v, θ w])`.

## Main results

* `LieGroup.formInChartB_pullback_leftMaurerCartan`,
  `LieGroup.formInChartB_pullback_rightMaurerCartan`: the forms in a chart.
* `LieGroup.maurerCartan_mfderiv_mul`, `LieGroup.maurerCartan_mfderiv_inv`: the forms pulled back
  by a product and by an inverse.
* `LieGroup.extDeriv_wedgeOne_pullback_maurerCartan`: the identity for the product of two maps.
-/

open Set Filter Function Manifold LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace LieGroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {f g : M → G} {x : M}

omit [I.Boundaryless] [Group G] [LieGroup I ∞ G] in
/-- A smooth map read in the chart at `x₀` is smooth near the coordinates of a point. -/
theorem contMDiffAt_comp_extChartAt_symm {x₀ : M} {z : E'} (hz : z ∈ (extChartAt J x₀).target)
    (hf : ContMDiffAt J I ∞ f ((extChartAt J x₀).symm z)) :
    ContMDiffAt 𝓘(ℝ, E') I ∞ (f ∘ (extChartAt J x₀).symm) z :=
  hf.comp z ((contMDiffOn_extChartAt_symm x₀).contMDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hz))

omit [I.Boundaryless] in
/-- `f^*θ^L` read in a chart is the logarithmic derivative. -/
theorem formInChartB_pullback_leftMaurerCartan {x₀ : M} {z : E'}
    (hz : z ∈ (extChartAt J x₀).target)
    (hf : MDifferentiableAt J I f ((extChartAt J x₀).symm z)) :
    formInChartB J x₀ (pullback J I f (leftMaurerCartan I)) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1)
        (logDeriv I (f ∘ (extChartAt J x₀).symm) z) := by
  ext v
  exact maurerCartan_comp_tangentCoordChange I hz hf (v 0)

/-- `g^*θ^R` read in a chart is the right logarithmic derivative. -/
theorem formInChartB_pullback_rightMaurerCartan
    {β : (a : G) → TangentSpace I a [⋀^Fin 1]→L[ℝ] E}
    (hβ : ∀ a w, β a ![w] = adjointRep I a (leftMaurerCartan I a ![w])) {x₀ : M} {z : E'}
    (hz : z ∈ (extChartAt J x₀).target)
    (hf : MDifferentiableAt J I f ((extChartAt J x₀).symm z)) :
    formInChartB J x₀ (pullback J I f β) z =
      ContinuousAlternatingMap.ofSubsingleton ℝ E' E (0 : Fin 1)
        (rightLogDeriv I (f ∘ (extChartAt J x₀).symm) z) := by
  ext v
  have h1 := hβ (f ((extChartAt J x₀).symm z))
    (mfderiv J I f ((extChartAt J x₀).symm z)
      (tangentCoordChange J x₀ ((extChartAt J x₀).symm z) ((extChartAt J x₀).symm z) (v 0)))
  have h2 := maurerCartan_comp_tangentCoordChange I hz hf (v 0)
  have h3 := chartAd_eq_adjointRep I (f ((extChartAt J x₀).symm z))
  have hv : v = fun _ => v 0 := funext fun i => by rw [Subsingleton.elim i 0]
  rw [hv]
  refine Eq.trans ?_ (h1.trans ((DFunLike.congr_fun h3 _).symm.trans
    (congrArg (chartAd I (f ((extChartAt J x₀).symm z))) h2)))
  refine congrArg (β _) (funext fun i => ?_)
  fin_cases i
  rfl

omit [I.Boundaryless] in
/-- Pull-backs of the left Maurer–Cartan form by smooth maps are smooth. -/
theorem isSmoothForm_pullback_leftMaurerCartan (hf : ContMDiff J I ∞ f) :
    IsSmoothForm J (pullback J I f (leftMaurerCartan I)) := fun x₀ =>
  ContDiffOn.congr (fun z hz => ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E')
      (F := E) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (contDiffAt_logDeriv I (contMDiffAt_comp_extChartAt_symm hz (hf _)))).contDiffWithinAt)
    fun _ hz => formInChartB_pullback_leftMaurerCartan hz ((hf _).mdifferentiableAt (by simp))

/-- Pull-backs of the right Maurer–Cartan form by smooth maps are smooth. -/
theorem isSmoothForm_pullback_rightMaurerCartan
    {β : (a : G) → TangentSpace I a [⋀^Fin 1]→L[ℝ] E}
    (hβ : ∀ a w, β a ![w] = adjointRep I a (leftMaurerCartan I a ![w])) (hf : ContMDiff J I ∞ f) :
    IsSmoothForm J (pullback J I f β) := fun x₀ =>
  ContDiffOn.congr (fun z hz => ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E')
      (F := E) (0 : Fin 1)).toContinuousLinearEquiv.contDiff.contDiffAt.comp z
      (contDiffAt_rightLogDeriv I (contMDiffAt_comp_extChartAt_symm hz (hf _)))).contDiffWithinAt)
    fun _ hz => formInChartB_pullback_rightMaurerCartan hβ hz ((hf _).mdifferentiableAt (by simp))

omit [I.Boundaryless] in
/-- The logarithmic derivative at the coordinates of `x` is `θ^L ∘ df` at `x`. -/
theorem logDeriv_extChartAt_self (hf : MDifferentiableAt J I f x) (u : E') :
    logDeriv I (f ∘ (extChartAt J x).symm) (extChartAt J x x) u =
      pullback J I f (leftMaurerCartan I) x ![u] := by
  have h := formInChartB_pullback_leftMaurerCartan (z := extChartAt J x x) (x₀ := x)
    (mem_extChartAt_target x) (by rwa [extChartAt_to_inv])
  rw [formInChart_extChartAt_self] at h
  exact (DFunLike.congr_fun h ![u]).symm

/-- The left Maurer–Cartan form pulled back by a product. -/
theorem maurerCartan_mfderiv_mul (hf : ContMDiffAt J I ∞ f x) (hg : ContMDiffAt J I ∞ g x)
    (u : TangentSpace J x) :
    pullback J I (fun y => f y * g y) (leftMaurerCartan I) x ![u] =
      @id E (adjointRep I (g x)⁻¹ (pullback J I f (leftMaurerCartan I) x ![u])) +
        pullback J I g (leftMaurerCartan I) x ![u] := by
  have hz := mem_extChartAt_target (I := J) x
  have h := DFunLike.congr_fun (logDeriv_mul I
    (contMDiffAt_comp_extChartAt_symm hz (by rwa [extChartAt_to_inv] : ContMDiffAt J I ∞ f _))
    (contMDiffAt_comp_extChartAt_symm hz (by rwa [extChartAt_to_inv] : ContMDiffAt J I ∞ g _)))
    (show E' from u)
  rw [add_apply, ContinuousLinearMap.comp_apply,
    logDeriv_extChartAt_self (hf.mdifferentiableAt (by simp)),
    logDeriv_extChartAt_self (hg.mdifferentiableAt (by simp)), chartAd_eq_adjointRep,
    Function.comp_apply, extChartAt_to_inv] at h
  exact (logDeriv_extChartAt_self ((hf.mul hg).mdifferentiableAt (by simp)) u).symm.trans h

/-- The left Maurer–Cartan form pulled back by an inverse. -/
theorem maurerCartan_mfderiv_inv (hf : ContMDiffAt J I ∞ f x) (u : TangentSpace J x) :
    pullback J I (fun y => (f y)⁻¹) (leftMaurerCartan I) x ![u] =
      -@id E (adjointRep I (f x) (pullback J I f (leftMaurerCartan I) x ![u])) := by
  have hz := mem_extChartAt_target (I := J) x
  have h := DFunLike.congr_fun (logDeriv_inv I
    (contMDiffAt_comp_extChartAt_symm hz (by rwa [extChartAt_to_inv] : ContMDiffAt J I ∞ f _)))
    (show E' from u)
  rw [neg_apply, ContinuousLinearMap.comp_apply,
    logDeriv_extChartAt_self (hf.mdifferentiableAt (by simp)), chartAd_eq_adjointRep,
    Function.comp_apply, extChartAt_to_inv] at h
  exact (logDeriv_extChartAt_self (hf.inv.mdifferentiableAt (by simp)) u).symm.trans h

/-- The bracket as a bilinear map is minus the structure form. -/
theorem lieBracketCLM_eq_neg_structureForm [FiniteDimensional ℝ E] (a b : E) :
    lieBracketCLM I G a b = -structureForm I G a b :=
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  bracket_eq_neg_structureForm I (G := G) a b

omit [I.Boundaryless] [Group G] [LieGroup I ∞ G] in
/-- A map smooth near `x` is smooth near the coordinates of `x`. -/
theorem eventually_contMDiffAt_comp_symm (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt J I ∞ f y) :
    ∀ᶠ z in 𝓝 (extChartAt J x x), ContMDiffAt 𝓘(ℝ, E') I ∞ (f ∘ (extChartAt J x).symm) z := by
  have ht : Tendsto (extChartAt J x).symm (𝓝 (extChartAt J x x)) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm (I := J) x).tendsto
    rwa [extChartAt_to_inv] at h
  filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x),
    ht.eventually hf] with z hz hfz
  exact contMDiffAt_comp_extChartAt_symm hz hfz

/-- **The product identity for the Cartan form.** For an invariant symmetric form `B`, the
exterior derivative of `(f^*θ^L, g^*θ^R)` is minus twice the defect of additivity of the pulled
back Cartan form `(u, v, w) ↦ ½ B (θ u, [θ v, θ w])` under the pointwise product. -/
theorem extDeriv_wedgeOne_pullback_maurerCartan [FiniteDimensional ℝ E] (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hB : ∀ a v w, B (adjointRep I (a : G) v) (adjointRep I a w) = B v w)
    (hsym : ∀ v w, B v w = B w v)
    {β : (a : G) → TangentSpace I a [⋀^Fin 1]→L[ℝ] E}
    (hβ : ∀ a w, β a ![w] = adjointRep I a (leftMaurerCartan I a ![w]))
    (hf : ∀ᶠ y in 𝓝 x, ContMDiffAt J I ∞ f y) (hg : ∀ᶠ y in 𝓝 x, ContMDiffAt J I ∞ g y)
    (u v w : TangentSpace J x) :
    Manifold.extDeriv J
      (wedgeOne J B (pullback J I f (leftMaurerCartan I)) (pullback J I g β)) x ![u, v, w] =
      -(B (pullback J I (fun y => f y * g y) (leftMaurerCartan I) x ![u])
          (lieBracketCLM I G (pullback J I (fun y => f y * g y) (leftMaurerCartan I) x ![v])
            (pullback J I (fun y => f y * g y) (leftMaurerCartan I) x ![w])) -
        B (pullback J I f (leftMaurerCartan I) x ![u])
          (lieBracketCLM I G (pullback J I f (leftMaurerCartan I) x ![v])
            (pullback J I f (leftMaurerCartan I) x ![w])) -
        B (pullback J I g (leftMaurerCartan I) x ![u])
          (lieBracketCLM I G (pullback J I g (leftMaurerCartan I) x ![v])
            (pullback J I g (leftMaurerCartan I) x ![w]))) := by
  have hB' : ∀ (a : G) (v w : E), B (chartAd I a v) (chartAd I a w) = B v w := fun a v w => by
    rw [chartAd_eq_adjointRep]
    exact hB a v w
  have hF := eventually_contMDiffAt_comp_symm hf
  have hG := eventually_contMDiffAt_comp_symm hg
  set F := f ∘ (extChartAt J x).symm
  set F' := g ∘ (extChartAt J x).symm
  set z₀ := extChartAt J x x
  have ht : Tendsto (extChartAt J x).symm (𝓝 z₀) (𝓝 x) := by
    have h := (continuousAt_extChartAt_symm (I := J) x).tendsto
    rwa [extChartAt_to_inv] at h
  let L : (E' →L[ℝ] E) →L[ℝ] E' [⋀^Fin 1]→L[ℝ] E :=
    (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E') (F := E)
      (0 : Fin 1)).toContinuousLinearEquiv
  set η := formInChartB J x
    (wedgeOne J B (pullback J I f (leftMaurerCartan I)) (pullback J I g β))
  have heq : η =ᶠ[𝓝 z₀]
      fun z => ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E' ℝ
        (wedgeOneCurried B (L (logDeriv I F z)) (L (rightLogDeriv I F' z))) := by
    filter_upwards [(isOpen_extChartAt_target x).mem_nhds (mem_extChartAt_target x),
      ht.eventually hf, ht.eventually hg] with z hz hfz hgz
    show formInChartB J x _ z = _
    rw [formInChart_wedgeOne, wedgeOneAt_eq_alternatizeUncurryFin,
      formInChartB_pullback_leftMaurerCartan hz (hfz.mdifferentiableAt (by simp)),
      formInChartB_pullback_rightMaurerCartan hβ hz (hgz.mdifferentiableAt (by simp))]
    rfl
  have hdiff : DifferentiableAt ℝ η z₀ := by
    refine DifferentiableAt.congr_of_eventuallyEq ?_ heq
    exact (ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ E' ℝ).differentiableAt.comp
      z₀ (((wedgeOneCurried B).differentiableAt.comp z₀ (L.differentiableAt.comp z₀
        ((contDiffAt_logDeriv I hF.self_of_nhds).differentiableAt (by simp)))).clm_apply
        (L.differentiableAt.comp z₀
          ((contDiffAt_rightLogDeriv I hG.self_of_nhds).differentiableAt (by simp))))
  have hpair : ∀ p q r : E', fderiv ℝ η z₀ p ![q, r] =
      fderiv ℝ (fun z => pairForm I B F F' z q r) z₀ p := fun p q r => by
    have h : (fun z => pairForm I B F F' z q r) =ᶠ[𝓝 z₀] fun z => η z ![q, r] :=
      heq.mono fun z hz => by
        show _ = η z ![q, r]
        rw [hz]
        simp [pairForm, L, ContinuousAlternatingMap.alternatizeUncurryFin_apply,
          Fin.sum_univ_two, wedgeOneCurried_apply, sub_eq_add_neg, Fin.removeNth, Fin.succAbove]
    rw [h.fderiv_eq]
    exact (DFunLike.congr_fun ((ContinuousAlternatingMap.apply ℝ E' ℝ ![q, r]).hasFDerivAt.comp z₀
      hdiff.hasFDerivAt).fderiv p).symm
  have hswap : ∀ p q r : E', fderiv ℝ η z₀ p ![q, r] = -fderiv ℝ η z₀ p ![r, q] := fun p q r => by
    have h := (fderiv ℝ η z₀ p).toAlternatingMap.map_swap ![r, q]
      (show (0 : Fin 2) ≠ 1 by decide)
    have e : ![r, q] ∘ Equiv.swap (0 : Fin 2) 1 = ![q, r] := by
      funext i
      fin_cases i <;> simp
    rw [e] at h
    exact h
  have hd : Manifold.extDeriv J
      (wedgeOne J B (pullback J I f (leftMaurerCartan I)) (pullback J I g β)) x ![u, v, w] =
      fderiv ℝ η z₀ u ![(v : E'), w] + fderiv ℝ η z₀ v ![(w : E'), u] +
        fderiv ℝ η z₀ w ![(u : E'), v] := by
    have key : ∀ p q r : E', extDerivWithin η (range J) z₀ ![p, q, r] =
        fderiv ℝ η z₀ p ![q, r] + fderiv ℝ η z₀ q ![r, p] + fderiv ℝ η z₀ r ![p, q] :=
      fun p q r => by
        have r0 : Fin.removeNth (0 : Fin 3) ![p, q, r] = ![q, r] := by
          funext j; fin_cases j <;> rfl
        have r1 : Fin.removeNth (1 : Fin 3) ![p, q, r] = ![p, r] := by
          funext j; fin_cases j <;> rfl
        have r2 : Fin.removeNth (2 : Fin 3) ![p, q, r] = ![p, q] := by
          funext j; fin_cases j <;> rfl
        rw [J.range_eq_univ, extDerivWithin_univ, _root_.extDeriv,
          ContinuousAlternatingMap.alternatizeUncurryFin_apply, Fin.sum_univ_three, r0, r1, r2,
          hswap q r p]
        simp
    exact key u v w
  have hfx := hf.self_of_nhds.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hgx := hg.self_of_nhds.mdifferentiableAt (by simp : (∞ : WithTop ℕ∞) ≠ 0)
  have hfgx : MDifferentiableAt J I (fun y => f y * g y) x :=
    (hf.self_of_nhds.mul hg.self_of_nhds).mdifferentiableAt (by simp)
  have hcub : ∀ a b c : E, B a (lieBracketCLM I G b c) = -cubicForm I G B a b c := fun a b c => by
    rw [lieBracketCLM_eq_neg_structureForm, map_neg, hsym a,
      ← cubicForm_cyclic I B hB' hsym b c a]
    rfl
  have key : ∀ p q r : E',
      fderiv ℝ η z₀ p ![q, r] + fderiv ℝ η z₀ q ![r, p] + fderiv ℝ η z₀ r ![p, q] =
        cubicForm I G B (logDeriv I (fun z => F z * F' z) z₀ p)
            (logDeriv I (fun z => F z * F' z) z₀ q) (logDeriv I (fun z => F z * F' z) z₀ r) -
          cubicForm I G B (logDeriv I F z₀ p) (logDeriv I F z₀ q) (logDeriv I F z₀ r) -
          cubicForm I G B (logDeriv I F' z₀ p) (logDeriv I F' z₀ q) (logDeriv I F' z₀ r) :=
    fun p q r => by
      rw [hpair, hpair, hpair]
      exact cyclic_fderiv_pairForm I B hB' hsym hF hG p q r
  rw [hd, hcub, hcub, hcub,
    ← logDeriv_extChartAt_self hfgx u, ← logDeriv_extChartAt_self hfgx v,
    ← logDeriv_extChartAt_self hfgx w, ← logDeriv_extChartAt_self hfx u,
    ← logDeriv_extChartAt_self hfx v, ← logDeriv_extChartAt_self hfx w,
    ← logDeriv_extChartAt_self hgx u, ← logDeriv_extChartAt_self hgx v,
    ← logDeriv_extChartAt_self hgx w]
  refine (key u v w).trans ?_
  show _ = -(-cubicForm I G B (logDeriv I (fun z => F z * F' z) z₀ _) _ _ - _ - _)
  ring!

end LieGroup
