/-
Primitives of smooth families of closed one-forms given by products.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Operator.ParameterDerivative
import Canon.Lemmas.FurtherTheory.Faithful.Ricci.Primitive
import Canon.Lemmas.Manifold.DifferentialForm.Leibniz

/-!
# Primitives of families of products

On a manifold whose closed one-forms are exact let `f` and `g` be smooth families of functions such
that the one-forms `f dg` are closed.  Then they are the differentials of a smooth family of
functions.

## Main results

* `FurtherTheory.Faithful.exists_primitive_of_closed`
-/

open Manifold Disproofs Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {E H M V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {U G : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup G] [NormedSpace ℝ G]

/-- The differential of a function with values in a vector space, as a one-form. -/
def oneForm (g : M → G) : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] G :=
  Manifold.extDeriv I fun x =>
    ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace I x) (Fin 0) (g x)

/-- The products of a smooth family of functions with the differentials of another one are a smooth
family of one-forms. -/
theorem isSmoothFormFamily_mul_oneForm [I.Boundaryless] (B : U →L[ℝ] G →L[ℝ] ℝ) {f : V × M → U}
    (hf : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, U) ∞ f) {g : V × M → G}
    (hg : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, G) ∞ g) :
    IsSmoothFormFamily I fun y x =>
      (B (f (y, x))).compContinuousAlternatingMap (oneForm (I := I) (fun x => g (y, x)) x) := by
  intro x₀
  have hg' : ∀ y, ContMDiff I 𝓘(ℝ, G) ∞ fun x => g (y, x) := fun y =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  set F : V × E → U := fun q => f (q.1, (extChartAt I x₀).symm q.2) with hF
  set K : V × E → G := fun q => g (q.1, (extChartAt I x₀).symm q.2) with hK
  have hFs : ContDiffOn ℝ ∞ F (univ ×ˢ (extChartAt I x₀).target) := contDiffOn_chart_family hf x₀
  have hKs : ContDiffOn ℝ ∞ K (univ ×ˢ (extChartAt I x₀).target) := contDiffOn_chart_family hg x₀
  have ho : IsOpen ((univ : Set V) ×ˢ (extChartAt I x₀).target) :=
    isOpen_univ.prod (isOpen_extChartAt_target x₀)
  have hDK : ContDiffOn ℝ ∞ (fun q => (fderiv ℝ K q).comp (ContinuousLinearMap.inr ℝ V E))
      (univ ×ˢ (extChartAt I x₀).target) :=
    (hKs.fderiv_of_isOpen ho (m := ∞) le_rfl).clm_comp contDiffOn_const
  have h1 := (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E G ℝ
    (Fin 1)).isBoundedBilinearMap.contDiff.comp_contDiffOn (((B.contDiff (n := ∞)).comp_contDiffOn
      hFs).prodMk ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E) (F := G)
        (0 : Fin 1)).contDiff.comp_contDiffOn hDK))
  refine h1.congr fun q hq => ?_
  have h2 := formInChart_extDeriv ((isSmoothForm_constOfIsEmpty_iff _).2 (hg' q.1)) x₀ hq.2
  rw [formInChart_clm_comp]
  have h3 : HasFDerivAt (fun z => K (q.1, z))
      ((fderiv ℝ K q).comp (ContinuousLinearMap.inr ℝ V E)) q.2 :=
    HasFDerivAt.comp (g := K) (f := fun z => (q.1, z)) q.2
      ((hKs.contDiffAt (ho.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
      (hasFDerivAt_prodMk_right q.1 q.2)
  refine congrArg (ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ E G ℝ (Fin 1) (B (F q)))
    (h2.trans ?_)
  rw [formInChart_constOfIsEmpty, I.range_eq_univ, extDerivWithin_constOfIsEmpty _
    uniqueDiffWithinAt_univ, fderivWithin_univ, h3.fderiv]
  rfl

/-- **Primitives of a smooth family of closed one-forms** that are products of functions with
differentials. -/
theorem exists_primitive_of_closed [I.Boundaryless] [PreconnectedSpace M]
    (hexact : ∀ γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I γ →
      Manifold.extDeriv I γ = 0 → ∃ f : M → ℝ, MDifferentiable I 𝓘(ℝ) f ∧
        ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w]) (B : U →L[ℝ] G →L[ℝ] ℝ) {f : V × M → U}
    (hf : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, U) ∞ f) {g : V × M → G}
    (hg : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, G) ∞ g)
    (hfg : ∀ y x (v w : E), B (rawDeriv I 𝓘(ℝ, U) (fun x => f (y, x)) x v)
      (rawDeriv I 𝓘(ℝ, G) (fun x => g (y, x)) x w) =
        B (rawDeriv I 𝓘(ℝ, U) (fun x => f (y, x)) x w)
          (rawDeriv I 𝓘(ℝ, G) (fun x => g (y, x)) x v)) :
    ∃ Φ : V → M → ℝ, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ) ∞ (fun q : V × M => Φ q.1 q.2) ∧
      ∀ y x (v : E), rawDeriv I 𝓘(ℝ) (Φ y) x v =
        B (f (y, x)) (rawDeriv I 𝓘(ℝ, G) (fun x => g (y, x)) x v) := by
  have hf' : ∀ y, ContMDiff I 𝓘(ℝ, U) ∞ fun x => f (y, x) := fun y =>
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hg' : ∀ y, ContMDiff I 𝓘(ℝ, G) ∞ fun x => g (y, x) := fun y =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hβ := isSmoothFormFamily_mul_oneForm B hf hg
  have h1 : ∀ y x (v : E), oneForm (I := I) (fun x => g (y, x)) x ![v] =
      rawDeriv I 𝓘(ℝ, G) (fun x => g (y, x)) x v := fun y x v =>
    extDeriv_constOfIsEmpty_apply _ x ((hg' y).mdifferentiableAt (by simp)) v
  obtain ⟨Φ, hΦ, hΦβ⟩ := exists_smooth_primitive hβ fun y => hexact _ (hβ.isSmoothForm y) <| by
    have h2 : IsSmoothForm I (oneForm (I := I) fun x => g (y, x)) :=
      ((isSmoothForm_constOfIsEmpty_iff _).2 (hg' y)).extDeriv
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    refine (extDeriv_bilinear_comp_apply B ((hf' y).mdifferentiableAt (by simp))
      (h2.differentiableWithinAt_of_mem_target x (mem_extChartAt_target x)) v).trans ?_
    have h3 : Manifold.extDeriv I (oneForm (I := I) fun x => g (y, x)) = 0 :=
      extDeriv_extDeriv ((isSmoothForm_constOfIsEmpty_iff _).2 (hg' y))
    have h4 : Fin.removeNth (0 : Fin 2) v = ![v 1] := funext fun i => by fin_cases i; rfl
    have h5 : Fin.removeNth (1 : Fin 2) v = ![v 0] := funext fun i => by fin_cases i; rfl
    have h6 : B (rawDeriv I 𝓘(ℝ, U) (fun x => f (y, x)) x (v 0))
        (oneForm (I := I) (fun x => g (y, x)) x ![v 1]) =
      B (rawDeriv I 𝓘(ℝ, U) (fun x => f (y, x)) x (v 1))
        (oneForm (I := I) (fun x => g (y, x)) x ![v 0]) := by
      rw [h1 y x (v 0), h1 y x (v 1)]
      exact hfg y x (v 0) (v 1)
    rw [h3, Fin.sum_univ_two, h4, h5]
    refine (congrArg₂ (· + ·) (congrArg₂ (· + ·) (one_smul ℤ _) (neg_one_smul ℤ _))
      (map_zero _)).trans ?_
    rw [add_zero]
    exact add_neg_eq_zero.2 h6
  exact ⟨Φ, hΦ, fun y x v => (hΦβ y x v).trans (congrArg (B (f (y, x))) (h1 y x v))⟩

/-- **Complex primitives of a smooth family of closed one-forms.** -/
theorem exists_complex_primitive_of_closed [I.Boundaryless] [PreconnectedSpace M]
    (hexact : ∀ γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I γ →
      Manifold.extDeriv I γ = 0 → ∃ f : M → ℝ, MDifferentiable I 𝓘(ℝ) f ∧
        ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w]) (B : U →L[ℝ] G →L[ℝ] ℂ) {f : V × M → U}
    (hf : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, U) ∞ f) {g : V × M → G}
    (hg : ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, G) ∞ g)
    (hfg : ∀ y x (v w : E), B (rawDeriv I 𝓘(ℝ, U) (fun x => f (y, x)) x v)
      (rawDeriv I 𝓘(ℝ, G) (fun x => g (y, x)) x w) =
        B (rawDeriv I 𝓘(ℝ, U) (fun x => f (y, x)) x w)
          (rawDeriv I 𝓘(ℝ, G) (fun x => g (y, x)) x v)) :
    ∃ Φ : V → M → ℂ, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℂ) ∞ (fun q : V × M => Φ q.1 q.2) ∧
      ∀ y x (v : E), rawDeriv I 𝓘(ℝ, ℂ) (Φ y) x v =
        B (f (y, x)) (rawDeriv I 𝓘(ℝ, G) (fun x => g (y, x)) x v) := by
  obtain ⟨Φ, hΦ, hΦB⟩ := exists_primitive_of_closed hexact
    ((ContinuousLinearMap.compL ℝ G ℂ ℝ Complex.reCLM).comp B) hf hg
    fun y x v w => congrArg Complex.re (hfg y x v w)
  obtain ⟨Φ', hΦ', hΦB'⟩ := exists_primitive_of_closed hexact
    ((ContinuousLinearMap.compL ℝ G ℂ ℝ Complex.imCLM).comp B) hf hg
    fun y x v w => congrArg Complex.im (hfg y x v w)
  let L : ℝ →L[ℝ] ℂ := Complex.I • Complex.ofRealCLM
  refine ⟨fun y x => Complex.ofRealCLM (Φ y x) + L (Φ' y x),
    (Complex.ofRealCLM.contDiff.comp_contMDiff hΦ).add (L.contDiff.comp_contMDiff hΦ'),
      fun y x v => ?_⟩
  have h1 : HasMFDerivAt I 𝓘(ℝ) (Φ y) x (rawDeriv I 𝓘(ℝ) (Φ y) x) :=
    ((hΦ.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasMFDerivAt I 𝓘(ℝ) (Φ' y) x (rawDeriv I 𝓘(ℝ) (Φ' y) x) :=
    ((hΦ'.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 := (Complex.ofRealCLM.hasMFDerivAt.comp x h1).add (L.hasMFDerivAt.comp x h2)
  refine (congrArg (fun L : E →L[ℝ] ℂ => L v) h3.mfderiv).trans ?_
  change (rawDeriv I 𝓘(ℝ) (Φ y) x v : ℂ) + Complex.I * (rawDeriv I 𝓘(ℝ) (Φ' y) x v : ℂ) = _
  rw [hΦB, hΦB', mul_comm]
  exact Complex.re_add_im _

/-- **Primitives of a smooth family of closed one-forms** `∑ f j dg j`. -/
theorem exists_primitive_sum [I.Boundaryless] [PreconnectedSpace M]
    (hexact : ∀ γ : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm I γ →
      Manifold.extDeriv I γ = 0 → ∃ f : M → ℝ, MDifferentiable I 𝓘(ℝ) f ∧
        ∀ x w, mfderiv I 𝓘(ℝ) f x w = γ x ![w]) {κ : Type*} [Fintype κ] {f g : κ → V → M → ℂ}
    (hf : ∀ j, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℂ) ∞ fun q : V × M => f j q.1 q.2)
    (hg : ∀ j, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℂ) ∞ fun q : V × M => g j q.1 q.2)
    (hfg : ∀ y x v w, ∑ j, rawDeriv I 𝓘(ℝ, ℂ) (f j y) x v * rawDeriv I 𝓘(ℝ, ℂ) (g j y) x w =
      ∑ j, rawDeriv I 𝓘(ℝ, ℂ) (f j y) x w * rawDeriv I 𝓘(ℝ, ℂ) (g j y) x v) :
    ∃ Φ : V → M → ℂ, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℂ) ∞ (fun q : V × M => Φ q.1 q.2) ∧
      ∀ y x v, rawDeriv I 𝓘(ℝ, ℂ) (Φ y) x v =
        ∑ j, f j y x * rawDeriv I 𝓘(ℝ, ℂ) (g j y) x v := by
  let B : (κ → ℂ) →L[ℝ] (κ → ℂ) →L[ℝ] ℂ := ∑ j, (ContinuousLinearMap.mul ℝ ℂ).bilinearComp
    (ContinuousLinearMap.proj j) (ContinuousLinearMap.proj j)
  have hB : ∀ a b, B a b = ∑ j, a j * b j := fun a b => by
    simp only [B, sum_apply]
    rfl
  have hpi : ∀ {h : κ → V → M → ℂ}, (∀ j, ContMDiff (𝓘(ℝ, V).prod I) 𝓘(ℝ, ℂ) ∞
      fun q : V × M => h j q.1 q.2) → ∀ y x v j,
        rawDeriv I 𝓘(ℝ, κ → ℂ) (fun x j => h j y x) x v j = rawDeriv I 𝓘(ℝ, ℂ) (h j y) x v :=
    fun {h} hh y x v j => by
      have h1 : ContMDiff I 𝓘(ℝ, κ → ℂ) ∞ fun x j => h j y x :=
        contMDiff_pi_space.2 fun j => (hh j).comp (contMDiff_const.prodMk contMDiff_id)
      have h2 := (ContinuousLinearMap.hasMFDerivAt
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : κ => ℂ) j)).comp x
          (h1.mdifferentiableAt (by simp) (x := x)).hasMFDerivAt
      exact (congrArg (fun L : E →L[ℝ] ℂ => L v) h2.mfderiv).symm
  obtain ⟨Φ, hΦ, hΦB⟩ := exists_complex_primitive_of_closed hexact B
    (f := fun q j => f j q.1 q.2) (contMDiff_pi_space.2 hf) (g := fun q j => g j q.1 q.2)
    (contMDiff_pi_space.2 hg) fun y x v w => by
      simp only [hB, hpi hf, hpi hg]
      exact hfg y x v w
  exact ⟨Φ, hΦ, fun y x v => by rw [hΦB, hB]; simp only [hpi hg]⟩

end FurtherTheory.Faithful
