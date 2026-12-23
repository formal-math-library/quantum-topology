/-
Integrals of forms over the product of a path with a cycle of a surface.
-/
import Canon.Lemmas.Geometry.Manifold.ChainCrossIntegral
import Canon.Lemmas.Geometry.Manifold.ChainIntegralFamily
import Canon.Lemmas.Geometry.Manifold.ChainStokes
import Canon.Lemmas.Manifold.ModelSpaceChart
import Canon.Manifold.Orientation.Prod

/-!
# Integration along the fibre over a path

The contraction of a form of `ℝ × N` with the unit vector of the line gives a smooth family of
forms of `N`.  For a three-form on `ℝ × N`, with `N` of dimension two, the integral over the
product of a path with a cycle is the integral along the path of the integrals of the contraction
over the cycle, by Stokes' formula for the primitive along the line.  With Fubini's theorem on
cylinders this gives the formula over a square.

## Main definitions

* `Manifold.sliceContraction`: the contraction with the unit vector of the line at a time.

## Main results

* `Manifold.chainIntegral_crossOne_two`: integration along the fibre over a path.
* `Manifold.chainIntegral_crossOne_square`: integration along the fibre over a square.
-/

open MeasureTheory Set Filter
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E H : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type} [TopologicalSpace N] [ChartedSpace H N]
  {k : ℕ}

/-- The unit vector of the line inserted in the first slot of a form, on the vectors of the other
factor. -/
def insertTime (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] (k : ℕ) :
    ((ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℝ) →L[ℝ] E [⋀^Fin k]→L[ℝ] ℝ :=
  (ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.inr ℝ ℝ E)).comp
    ((ContinuousLinearMap.apply ℝ _ ((1, 0) : ℝ × E)).comp
      (ContinuousAlternatingMap.curryLeftLI (𝕜 := ℝ) (E := ℝ × E) (F := ℝ)
        (n := k)).toContinuousLinearMap)

/-- The contraction at the time `t` of a form of `ℝ × N` with the unit vector of the line. -/
def sliceContraction (α : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin (k + 1)]→L[ℝ] ℝ)
    (t : ℝ) : (x : N) → TangentSpace J x [⋀^Fin k]→L[ℝ] ℝ := fun x =>
  show E [⋀^Fin k]→L[ℝ] ℝ from
    insertTime E k (show (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℝ from α (t, x))

/-- The values of the contraction. -/
theorem sliceContraction_apply
    (α : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin (k + 1)]→L[ℝ] ℝ) (t : ℝ) (x : N)
    (u : Fin k → E) :
    (show E [⋀^Fin k]→L[ℝ] ℝ from sliceContraction α t x) u =
      (show (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℝ from α (t, x))
        (Matrix.vecCons ((1, 0) : ℝ × E) fun i => (0, u i)) :=
  rfl

variable [IsManifold J ∞ N]

/-- The change of coordinates of tangent vectors of `ℝ × N` between product charts. -/
theorem tangentCoordChange_line_prod {x₀ p : N} (hp : p ∈ (extChartAt J x₀).source) (t₀ t : ℝ)
    (v : ℝ × E) :
    tangentCoordChange (𝓘(ℝ, ℝ).prod J) ((t₀, x₀) : ℝ × N) (t, p) (t, p) v =
      (v.1, tangentCoordChange J x₀ p p v.2) := by
  have h : t ∈ (extChartAt 𝓘(ℝ, ℝ) t₀).source ∩ (extChartAt 𝓘(ℝ, ℝ) t).source := by
    simp [chartAt_self_eq]
  rw [tangentCoordChange_prod (p := ((t₀, x₀) : ℝ × N)) (q := ((t, p) : ℝ × N))
    (z := ((t, p) : ℝ × N)) h ⟨hp, mem_extChartAt_source p⟩]
  refine Prod.ext ?_ rfl
  show tangentCoordChange 𝓘(ℝ, ℝ) t₀ t t v.1 = v.1
  rw [tangentCoordChange_modelSpace_eq_id]
  rfl

/-- The contraction of a form read in a chart is the contraction of its reading in a product
chart. -/
theorem formInChartB_sliceContraction
    (α : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin (k + 1)]→L[ℝ] ℝ) (t : ℝ) (x₀ : N)
    {z : E} (hz : z ∈ (extChartAt J x₀).target) :
    formInChartB J x₀ (sliceContraction α t) z =
      insertTime E k (formInChartB (𝓘(ℝ, ℝ).prod J) ((0, x₀) : ℝ × N) α (t, z)) := by
  have hsymm : (extChartAt (𝓘(ℝ, ℝ).prod J) ((0, x₀) : ℝ × N)).symm (t, z) =
      (t, (extChartAt J x₀).symm z) := by
    rw [extChartAt_prod]
    rfl
  ext u
  show _ = formInChartB (𝓘(ℝ, ℝ).prod J) ((0, x₀) : ℝ × N) α (t, z)
    (Matrix.vecCons ((1, 0) : ℝ × E) fun i => (0, u i))
  rw [formInChart_apply, formInChart_apply, hsymm]
  refine (sliceContraction_apply α t _ _).trans
    (congrArg (show (ℝ × E) [⋀^Fin (k + 1)]→L[ℝ] ℝ from α (t, (extChartAt J x₀).symm z))
      (funext fun i => ?_))
  rw [tangentCoordChange_line_prod ((extChartAt J x₀).map_target hz)]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp
  · simp

/-- The contractions of a smooth family of forms of `ℝ × N` form a smooth family in the parameter
and the time. -/
theorem IsSmoothFormFamily.sliceContraction {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {α : V → (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothFormFamily (𝓘(ℝ, ℝ).prod J) α) :
    IsSmoothFormFamily J fun z : V × ℝ => Manifold.sliceContraction (α z.1) z.2 := fun x₀ =>
  ((insertTime E k).contDiff.comp_contDiffOn ((hα ((0, x₀) : ℝ × N)).comp
    (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)).contDiffOn
    fun y hy => ⟨mem_univ _, by
      rw [extChartAt_prod, extChartAt_model_space_eq_id]
      exact ⟨mem_univ _, hy.2⟩⟩)).congr fun y hy => formInChartB_sliceContraction _ _ x₀ hy.2

/-- The contractions of a smooth form of `ℝ × N` form a smooth family in the time. -/
theorem IsSmoothForm.sliceContraction
    {α : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin (k + 1)]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓘(ℝ, ℝ).prod J) α) :
    IsSmoothFormFamily J (Manifold.sliceContraction α) := by
  have h : IsSmoothFormFamily (𝓘(ℝ, ℝ).prod J) fun _ : ℝ => α := fun x₀ =>
    (hα x₀).comp contDiff_snd.contDiffOn fun _ hy => hy.2
  exact h.sliceContraction.comp (r := fun t : ℝ => ((0, t) : ℝ × ℝ))
    (contDiff_const.prodMk contDiff_id)

variable [FiniteDimensional ℝ E] [J.Boundaryless]

/-- A smooth three-form on `ℝ × N`, with `N` of dimension two, is the exterior derivative of a
two-form whose slice at each time is the integral of the contraction from time zero. -/
theorem exists_extDeriv_eq_of_finrank (hE : Module.finrank ℝ E = 2)
    {α : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin 3]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓘(ℝ, ℝ).prod J) α) :
    ∃ η : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin 2]→L[ℝ] ℝ,
      IsSmoothForm (𝓘(ℝ, ℝ).prod J) η ∧ extDeriv (𝓘(ℝ, ℝ).prod J) η = α ∧
        ∀ t, pullback J (𝓘(ℝ, ℝ).prod J) (fun x : N => (t, x)) η =
          formIntegral (sliceContraction α) 0 t := by
  have hγ := hα.sliceContraction
  have hB := hγ.formIntegral 0
  let B := fun t => formIntegral (sliceContraction α) 0 t
  let S : (E [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ] (ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ :=
    ContinuousAlternatingMap.compContinuousLinearMapCLM (ContinuousLinearMap.snd ℝ ℝ E)
  let η : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin 2]→L[ℝ] ℝ := fun p =>
    show (ℝ × E) [⋀^Fin 2]→L[ℝ] ℝ from S (show E [⋀^Fin 2]→L[ℝ] ℝ from B p.1 p.2)
  have hchart : ∀ (t₀ : ℝ) (x₀ : N) (y : ℝ × E), y.2 ∈ (extChartAt J x₀).target →
      formInChartB (𝓘(ℝ, ℝ).prod J) ((t₀, x₀) : ℝ × N) η y =
        S (formInChartB J x₀ (B y.1) y.2) := by
    intro t₀ x₀ y hy
    have hsymm : (extChartAt (𝓘(ℝ, ℝ).prod J) ((t₀, x₀) : ℝ × N)).symm y =
        (y.1, (extChartAt J x₀).symm y.2) := by
      rw [extChartAt_prod]
      rfl
    ext u
    show _ = formInChartB J x₀ (B y.1) y.2 fun i => (u i).2
    rw [formInChart_apply, formInChart_apply, hsymm]
    refine congrArg (show E [⋀^Fin 2]→L[ℝ] ℝ from B y.1 ((extChartAt J x₀).symm y.2))
      (funext fun i => ?_)
    show (tangentCoordChange (𝓘(ℝ, ℝ).prod J) _ _ _ (u i)).2 = _
    rw [tangentCoordChange_line_prod ((extChartAt J x₀).map_target hy)]
  have htarget : ∀ (t₀ : ℝ) (x₀ : N),
      (extChartAt (𝓘(ℝ, ℝ).prod J) ((t₀, x₀) : ℝ × N)).target =
        univ ×ˢ (extChartAt J x₀).target := fun t₀ x₀ => by
    rw [extChartAt_prod, extChartAt_model_space_eq_id]
    rfl
  have hη : IsSmoothForm (𝓘(ℝ, ℝ).prod J) η := fun p => by
    rw [htarget p.1 p.2]
    exact (S.contDiff.comp_contDiffOn (hB p.2)).congr fun y hy => hchart p.1 p.2 y hy.2
  refine ⟨η, hη, funext fun p => ?_, fun t => funext fun x => ?_⟩
  · obtain ⟨t, x⟩ := p
    set z : E := extChartAt J x x
    have hz : z ∈ (extChartAt J x).target := mem_extChartAt_target x
    have hopen : IsOpen ((univ : Set ℝ) ×ˢ (extChartAt J x).target) :=
      isOpen_univ.prod (isOpen_extChartAt_target x)
    let G : ℝ × E → E [⋀^Fin 2]→L[ℝ] ℝ := fun y => formInChartB J x (B y.1) y.2
    have hG : DifferentiableAt ℝ G (t, z) :=
      ((hB x).differentiableOn (by simp)).differentiableAt (hopen.mem_nhds ⟨mem_univ t, hz⟩)
    have heq : formInChartB (𝓘(ℝ, ℝ).prod J) ((t, x) : ℝ × N) η =ᶠ[𝓝 (t, z)] S ∘ G :=
      eventually_of_mem (hopen.mem_nhds ⟨mem_univ t, hz⟩) fun y hy => hchart t x y hy.2
    have hpt : extChartAt (𝓘(ℝ, ℝ).prod J) ((t, x) : ℝ × N) (t, x) = (t, z) := by
      rw [extChartAt_prod, extChartAt_model_space_eq_id]
      rfl
    show extDerivWithin (formInChartB (𝓘(ℝ, ℝ).prod J) ((t, x) : ℝ × N) η)
      (range (𝓘(ℝ, ℝ).prod J)) (extChartAt (𝓘(ℝ, ℝ).prod J) ((t, x) : ℝ × N) (t, x)) = α (t, x)
    rw [hpt, ModelWithCorners.Boundaryless.range_eq_univ, extDerivWithin_univ, heq.extDeriv_eq]
    let e : Module.Basis (Fin 2) ℝ E := Module.finBasisOfFinrankEq ℝ E hE
    let b : Module.Basis (Fin 3) ℝ (ℝ × E) :=
      ((Module.Basis.singleton (Fin 1) ℝ).prod e).reindex finSumFinEquiv
    refine ContinuousAlternatingMap.toAlternatingMap_injective
      (b.ext_alternating fun v hv => ?_)
    have hσ : Function.Bijective v := Finite.injective_iff_bijective.1 hv
    suffices h : _root_.extDeriv (S ∘ G) (t, z) b =
        (show (ℝ × E) [⋀^Fin 3]→L[ℝ] ℝ from α (t, x)) b by
      refine ((AlternatingMap.map_perm _ _ (Equiv.ofBijective v hσ)).trans ?_).trans
        (AlternatingMap.map_perm _ _ (Equiv.ofBijective v hσ)).symm
      exact congrArg _ h
    have hb : (b : Fin 3 → ℝ × E) =
        Matrix.vecCons ((1, 0) : ℝ × E) fun i => ((0 : ℝ), e i) := by
      funext i
      fin_cases i <;> simp [b, finSumFinEquiv, Module.Basis.prod_apply,
        Fin.addCases]
    rw [hb]
    have hd : DifferentiableAt ℝ (S ∘ G) (t, z) := S.differentiableAt.comp _ hG
    have hzero : ∀ u : E, fderiv ℝ (fun y => S (G y) ![((1, 0) : ℝ × E), (0, u)]) (t, z) = 0 :=
      fun u => by
        have h0 : (fun y => S (G y) ![((1, 0) : ℝ × E), (0, u)]) = fun _ => (0 : ℝ) :=
          funext fun y => (G y).map_coord_zero (i := 0) rfl
        rw [h0, fderiv_fun_const]
        rfl
    have htime : fderiv ℝ (fun y => S (G y) ![((0 : ℝ), e 0), (0, e 1)]) (t, z) (1, 0) =
        (show E [⋀^Fin 2]→L[ℝ] ℝ from sliceContraction α t x) ![e 0, e 1] := by
      let A := ContinuousAlternatingMap.apply ℝ E ℝ ![e 0, e 1]
      have h0 : (fun y => S (G y) ![((0 : ℝ), e 0), (0, e 1)]) = A ∘ G := by
        funext y
        exact congrArg (G y) (funext fun i => by fin_cases i <;> rfl)
      have h1 : HasDerivAt (fun s : ℝ => A (G (s, z))) (A (fderiv ℝ G (t, z) (1, 0))) t :=
        HasFDerivAt.comp_hasDerivAt (l := A ∘ G) (f := fun s : ℝ => (s, z)) t
          (A.hasFDerivAt.comp _ hG.hasFDerivAt) ((hasDerivAt_id t).prodMk (hasDerivAt_const t z))
      have h2 : HasDerivAt (fun s : ℝ => A (G (s, z)))
          (A (show E [⋀^Fin 2]→L[ℝ] ℝ from sliceContraction α t x)) t := by
        have hc := (hγ.contDiff_eval x).continuous
        refine (A.hasFDerivAt.comp_hasDerivAt t (intervalIntegral.integral_hasDerivAt_right
          (hc.intervalIntegrable 0 t) hc.aestronglyMeasurable.stronglyMeasurableAtFilter
          hc.continuousAt)).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
        exact formInChart_self x (B s) ![e 0, e 1]
      rw [h0, (A.hasFDerivAt.comp _ hG.hasFDerivAt).fderiv]
      exact h1.unique h2
    rw [_root_.extDeriv_apply hd, Fin.sum_univ_three]
    have hr0 : (0 : Fin 3).removeNth
        (Matrix.vecCons ((1, 0) : ℝ × E) fun i => ((0 : ℝ), e i)) = ![(0, e 0), (0, e 1)] := by
      funext i
      fin_cases i <;> rfl
    have hr1 : (1 : Fin 3).removeNth
        (Matrix.vecCons ((1, 0) : ℝ × E) fun i => ((0 : ℝ), e i)) = ![(1, 0), (0, e 1)] := by
      funext i
      fin_cases i <;> rfl
    have hr2 : (2 : Fin 3).removeNth
        (Matrix.vecCons ((1, 0) : ℝ × E) fun i => ((0 : ℝ), e i)) = ![(1, 0), (0, e 0)] := by
      funext i
      fin_cases i <;> rfl
    simp only [hr0, hr1, hr2, Function.comp_apply, hzero]
    simp only [Fin.val_zero, pow_zero, one_smul, Matrix.cons_val_zero,
      zero_apply, smul_zero, add_zero, htime]
    rw [sliceContraction_apply]
    exact congrArg _ (funext fun i => by fin_cases i <;> rfl)
  · ext u
    rw [pullback_apply]
    show (show E [⋀^Fin 2]→L[ℝ] ℝ from B t x)
      (fun i => (mfderiv J (𝓘(ℝ, ℝ).prod J) (fun y : N => (t, y)) x (u i) : ℝ × E).2) = _
    rw [mfderiv_prod_right]
    rfl

/-- **Integration along the fibre over a path**: for a surface `N`, the integral of a smooth
three-form over the product of a path of `ℝ` with a cycle is the integral between the ends of the
path of the integrals of the contraction over the cycle. -/
theorem chainIntegral_crossOne_two (hE : Module.finrank ℝ E = 2)
    {α : (p : ℝ × N) → TangentSpace (𝓘(ℝ, ℝ).prod J) p [⋀^Fin 3]→L[ℝ] ℝ}
    (hα : IsSmoothForm (𝓘(ℝ, ℝ).prod J) α) (σ : SmoothSimplex 𝓘(ℝ, ℝ) ℝ 1)
    {c : SmoothSimplex J N 2 →₀ ℤ} (hc : chainBoundary 1 c = 0) :
    chainIntegral (𝓘(ℝ, ℝ).prod J) α (crossOne 2 (Finsupp.single σ 1) c) =
      ∫ t in σ.1 (stdSimplex.vertex 0)..σ.1 (stdSimplex.vertex 1),
        chainIntegral J (sliceContraction α t) c := by
  obtain ⟨η, hη, hdη, hslice⟩ := exists_extDeriv_eq_of_finrank hE hα
  have hb := chainBoundary_crossOne_two σ c
  rw [hc, map_zero, add_zero] at hb
  conv_lhs => rw [← hdη]
  rw [chainIntegral_extDeriv_three hη, hb, map_sub, chainIntegral_pushChain,
    chainIntegral_pushChain, hslice, hslice, hα.sliceContraction.chainIntegral_formIntegral,
    hα.sliceContraction.chainIntegral_formIntegral]
  have hcont := (hα.sliceContraction.contDiff_chainIntegral c).continuous
  exact intervalIntegral.integral_interval_sub_left (hcont.intervalIntegrable _ _)
    (hcont.intervalIntegrable _ _)

/-- **Integration along the fibre over a square**: for a surface `N`, the integral of a smooth
four-form over the product of the unit square with a cycle is the iterated integral of the
integrals over the cycle of the double contraction. -/
theorem chainIntegral_crossOne_square (hE : Module.finrank ℝ E = 2)
    {Ω : (p : ℝ × (ℝ × N)) →
      TangentSpace (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) p [⋀^Fin 4]→L[ℝ] ℝ}
    (hΩ : IsSmoothForm (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) Ω)
    {c : SmoothSimplex J N 2 →₀ ℤ} (hc : chainBoundary 1 c = 0) :
    chainIntegral (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod J)) Ω
        (crossOne 3 (Finsupp.single SmoothSimplex.unitPath 1)
          (crossOne 2 (Finsupp.single SmoothSimplex.unitPath 1) c)) =
      ∫ t in (0 : ℝ)..1, ∫ s in (0 : ℝ)..1,
        chainIntegral J (sliceContraction (sliceContraction Ω s) t) c := by
  have hγ := hΩ.sliceContraction
  set β := formIntegral (sliceContraction Ω) 0 1
  have hβ : IsSmoothForm (𝓘(ℝ, ℝ).prod J) β := (hγ.formIntegral 0).isSmoothForm 1
  rw [chainIntegral_crossOne_unitPath hΩ (β := β) (fun x v =>
      ((ContinuousAlternatingMap.apply ℝ (ℝ × E) ℝ v).intervalIntegral_comp_comm
        ((hγ.contDiff_eval x).continuous.intervalIntegrable 0 1)).symm),
    chainIntegral_crossOne_two hE hβ SmoothSimplex.unitPath hc]
  have h0 : (SmoothSimplex.unitPath).1 (stdSimplex.vertex 0) = (0 : ℝ) := by
    simp [SmoothSimplex.unitPath]
  have h1 : (SmoothSimplex.unitPath).1 (stdSimplex.vertex 1) = (1 : ℝ) := by
    simp [SmoothSimplex.unitPath]
  rw [h0, h1]
  refine intervalIntegral.integral_congr fun t _ => ?_
  have hfam : IsSmoothFormFamily J fun s => sliceContraction (sliceContraction Ω s) t :=
    hγ.sliceContraction.comp (r := fun s : ℝ => ((s, t) : ℝ × ℝ))
      (contDiff_id.prodMk contDiff_const)
  show chainIntegral J (sliceContraction β t) c = _
  rw [show sliceContraction β t =
      formIntegral (fun s => sliceContraction (sliceContraction Ω s) t) 0 1 from funext fun x =>
    ((insertTime E 2).intervalIntegral_comp_comm
      ((hγ.contDiff_eval (t, x)).continuous.intervalIntegrable 0 1)).symm]
  exact hfam.chainIntegral_formIntegral 0 1 c

end Manifold

end
