import Canon.Lemmas.Links3.Proofs.Manifold.GlobalForms
import Canon.Lemmas.Links3.Proofs.Manifold.KahlerCodifferential
import Canon.Lemmas.Manifold.BilinearFormSection
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.QuantumGroup.Positivity.Hodge.Semidefinite
import Canon.Lemmas.StatementNotions.AxelrodSinger.Counterexample.LocalDiffeoForms
import Canon.Published3.Manifold.CoexactForm

/-!
# Coexact forms on the manifold glued from a chart atlas

The proof of the Hodge-Riemann relations has the codifferential of the metric `w (u, i v)` of a form
`w`, chart by chart, and the coexact forms among the square integrable ones.  These metrics give one
on the manifold glued from the charts.  Its codifferential is that of the proof times `(-1) ^ d`, and
its coexact forms are those of the proof.

## Main definitions

* `Published3.Links.CoexactForms.complexOrientation`: the orientation of the glued manifold.
* `Published3.Links.CoexactForms.IsMetricOf`: the metric on the glued manifold is `w (u, i v)`.

## Main results

* `Published3.Links.CoexactForms.codifferential_pullback`: the codifferential is natural in local
  isometries that preserve the orientation.
* `Published3.Links.CoexactForms.exists_metric_codifferential`: the codifferentials agree.
* `Published3.Links.CoexactForms.inner_diff_codiffSmooth`: they are adjoint to the exterior
  derivative.
* `Published3.Links.CoexactForms.mem_coexact_iff`: the coexact forms agree.
-/

open HodgeRiemann Module Set Topology Bundle
open scoped Manifold ContDiff InnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Published3.Links.CoexactForms

open CoordinateForms GluedAtlas

section Natural

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **The codifferential is natural** in local isometries that preserve the orientation. -/
theorem codifferential_pullback {f : M → N} (hf : IsLocalDiffeomorph I I' ∞ f)
    {g : ContMDiffRiemannianMetric I ∞ E (fun x : M => TangentSpace I x)}
    {g' : ContMDiffRiemannianMetric I' ∞ E (fun y : N => TangentSpace I' y)}
    (hg : ∀ x v w, g'.inner (f x) (mfderiv I I' f x v) (mfderiv I I' f x w) = g.inner x v w)
    {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' N} (ho : o.Preserves o' f) {k : ℕ}
    (η : (y : N) → TangentSpace I' y [⋀^Fin (k + 1)]→L[ℝ] V) :
    codifferential g o (Manifold.pullback I I' f η) =
      Manifold.pullback I I' f (codifferential g' o' η) := by
  have h1 : ∀ {k : ℕ} l (ζ : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V),
      Manifold.hodgeStar g o l (Manifold.pullback I I' f ζ) =
        Manifold.pullback I I' f (Manifold.hodgeStar g' o' l ζ) := fun l ζ => funext fun x =>
    StatementNotions.AxelrodSinger.hodgeStar_pullback_of_inner_eq (hg x) (ho x) l ζ
  have h2 : ∀ {k : ℕ} (ζ : (y : N) → TangentSpace I' y [⋀^Fin k]→L[ℝ] V),
      Manifold.extDeriv I (Manifold.pullback I I' f ζ) =
        Manifold.pullback I I' f (Manifold.extDeriv I' ζ) := fun ζ => funext fun x =>
    StatementNotions.AxelrodSinger.extDeriv_pullback_of_isLocalDiffeomorphAt (hf x) ζ
  rw [codifferential, h1, h2, h1]
  rfl

end Natural

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}

set_option backward.isDefEq.respectTransparency false in
/-- **Compatible metrics glue**: metrics on the charts for which the transition maps are isometries
are the restrictions of a metric on the glued manifold. -/
theorem exists_metric_glued (g : ι → ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun z : Fin d → ℂ => TangentSpace 𝓘(ℝ, Fin d → ℂ) z))
    (hg : ∀ σ τ, ∀ z ∈ X.dom σ τ, ∀ u v : Fin d → ℂ,
      (g τ).inner (X.trans σ τ z) (fderiv ℝ (X.trans σ τ) z u) (fderiv ℝ (X.trans σ τ) z v) =
        (g σ).inner z u v) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : Space X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x), ∀ σ (z u v : Fin d → ℂ),
        G.inner (param X σ z) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z u)
          (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z v) = (g σ).inner z u v := by
  let B (σ : ι) (z : Fin d → ℂ) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := (g σ).inner z
  have hB : ∀ σ, ContDiff ℝ ∞ (B σ) := fun σ =>
    (contMDiff_bilinearFormSection_iff (B σ)).1 (g σ).contMDiff
  let C (x : Space X) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ := B (index x) (chart X (index x) x)
  have hpos : ∀ x u, u ≠ 0 → 0 < C x u u := fun x u hu => (g _).pos _ u hu
  have hC : ∀ σ (z u v : Fin d → ℂ), C (param X σ z)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z u)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z v) = B σ z u v := fun σ z u v => by
    have h1 : chart X (index (param X σ z)) (param X σ z) = X.trans σ (index (param X σ z)) z :=
      chart_param_of_mem mem_dom_index
    have h2 := hg σ (index (param X σ z)) z mem_dom_index u v
    rw [← h1, ← mfderiv_param] at h2
    exact h2
  refine ⟨{
    inner := C
    symm := fun x u v => (g _).symm _ u v
    pos := hpos
    isVonNBounded := fun x => isVonNBounded_setOf_posDef_lt_one (F := Fin d → ℂ) (C x) (hpos x)
    contMDiff := fun x₀ => ?_ }, hC⟩
  rw [contMDiffAt_section]
  have h0 : ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ) ∞
      (fun y => B (index x₀) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ y)) x₀ :=
    (hB (index x₀)).contMDiff.contMDiffAt.comp x₀ contMDiffAt_extChartAt
  refine h0.congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (Fin d → ℂ) x₀).open_source.mem_nhds (mem_chart_source _ x₀)] with y hy
  ext v w
  have hL : B (index x₀) (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ y) v w =
      C y ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x₀).symmL ℝ y v)
        ((trivializationAt (Fin d → ℂ) (TangentSpace 𝓘(ℝ, Fin d → ℂ)) x₀).symmL ℝ y w) := by
    rw [TangentBundle.symmL_trivializationAt_eq_core hy]
    obtain ⟨z, -, rfl⟩ := hy
    have h1 : extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ (param X (index x₀) z) = z := chart_param
    have h2 : tangentCoordChange 𝓘(ℝ, Fin d → ℂ) x₀ (param X (index x₀) z)
        (param X (index x₀) z) =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X (index x₀)) z := by
      rw [tangentCoordChange_def, h1, (contMDiff_param.mdifferentiableAt (by simp)).mfderiv]
      rfl
    have h3 := hC (index x₀) z v w
    rw [← h2] at h3
    exact (congrArg (fun z => B (index x₀) z v w) h1).trans h3.symm
  rw [hL]
  simp [hom_trivializationAt_apply, ContinuousLinearMap.inCoordinates,
    Trivialization.linearMapAt_apply, TangentSpace, hy]

variable (X) in
/-- The orientation of the glued manifold in which `dx₁ ∧ dy₁ ∧ dx₂ ∧ dy₂ ∧ …` is positive in every
chart. -/
abbrev complexOrientation : Manifold.Orientation 𝓘(ℝ, Fin d → ℂ) (Space X) :=
  orientation X ((coordBasis d).reindex (KahlerHodgeStar.coordIndex d).symm.toEquiv).orientation

/-- The inverses of the charts preserve the orientation. -/
theorem preserves_param (σ : ι) :
    (KahlerHodgeStar.complexOrientation d).Preserves (complexOrientation X) (param X σ) :=
      fun z => by
  let T : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z
  have hT : 0 < LinearMap.det T.toLinearMap :=
    (det_fderiv_trans_pos mem_dom_index).trans_eq
      (congrArg (fun A : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) => LinearMap.det A.toLinearMap)
        mfderiv_param.symm)
  let A : (Fin d → ℂ) ≃ₗ[ℝ] (Fin d → ℂ) := LinearMap.equivOfDetNeZero _ hT.ne'
  have h : ∀ {m : ℕ} (hm : m = m) (u : Orientation ℝ (Fin d → ℂ) (Fin m)),
      Orientation.reindex ℝ _ (finCongr hm) u = u := fun hm u => by simp
  exact ⟨A, fun v => rfl, (h _ _).trans ((Orientation.map_eq_iff_det_pos
    ((coordBasis d).reindex (KahlerHodgeStar.coordIndex d).symm.toEquiv).orientation A
      (by simp)).2 hT)⟩

/-- The inverses of the charts are local diffeomorphisms. -/
theorem isLocalDiffeomorph_param (σ : ι) :
    IsLocalDiffeomorph 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (param X σ) := fun z => by
  obtain ⟨A, hA, -⟩ := preserves_param (X := X) σ z
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun y => contMDiff_param y) ?_
  rw [← show ⇑A = mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z from funext hA]
  exact A.bijective

/-- The metric `G` on the glued manifold is in every chart the metric `w (u, i v)`. -/
def IsMetricOf (G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
    (fun x : Space X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x)) (w : ι → (Fin d → ℂ) → Form d) : Prop :=
  ∀ σ (z u v : Fin d → ℂ),
    G.inner (param X σ z) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z u)
      (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X σ) z v) =
        alternating 2 (w σ z) ![u, Complex.I • v]

variable {w : ι → (Fin d → ℂ) → Form d}

/-- The transition maps are isometries for the metrics `w (u, i v)` of a global form `w`. -/
theorem alternating_trans (hw : X.IsGlobal w) {σ τ : ι} {z : Fin d → ℂ} (hz : z ∈ X.dom σ τ)
    (u v : Fin d → ℂ) : alternating 2 (w τ (X.trans σ τ z))
      ![fderiv ℝ (X.trans σ τ) z u, Complex.I • fderiv ℝ (X.trans σ τ) z v] =
        alternating 2 (w σ z) ![u, Complex.I • v] := by
  rw [← hw.2 σ τ z hz, KahlerHodgeStar.alternating_pullback]
  congr 1
  funext i
  fin_cases i
  · rfl
  · change Complex.I • fderiv ℝ (X.trans σ τ) z v = fderiv ℝ (X.trans σ τ) z (Complex.I • v)
    rw [X.fderiv_trans hz]
    exact ((fderiv ℂ (X.trans σ τ) z).map_smul Complex.I v).symm

/-- **The codifferentials agree**: the star operators of a global form `w` are those of a metric on
the glued manifold, and the codifferential between the spaces of smooth forms is `(-1) ^ d` times the
official one. -/
theorem exists_metric_codifferential (P : StarField X) (hw : X.IsGlobal w)
    (hP : ∀ σ z, Form.IsStarAt (w σ z) (P.star σ z).toLinearMap) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : Space X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x), IsMetricOf G w ∧
      ∀ {k l : ℕ} (h : k + 1 = l) (hl : l ≤ 2 * d) (a : P.toHodgeStar.Smooth l),
        form (X := X) (P.toHodgeStar.toForm k (P.codiffSmooth h hl a)) k = (-1 : ℝ) ^ d •
          codifferential G (complexOrientation X) (form (P.toHodgeStar.toForm l a) (k + 1)) := by
  choose g hg hcod using fun σ => KahlerCodifferential.alternating_codiffSmooth P (hw.1 σ) (hP σ)
  obtain ⟨G, hG⟩ := exists_metric_glued g fun σ τ z hz u v => by
    rw [hg, hg, alternating_trans hw hz]
  refine ⟨G, fun σ z u v => (hG σ z u v).trans (hg σ z u v), fun {k l} h hl a => funext fun x => ?_⟩
  have h1 := congrFun (codifferential_pullback (isLocalDiffeomorph_param (index x)) (hG (index x))
    (preserves_param (index x)) (form (P.toHodgeStar.toForm l a) (k + 1))) (chart X (index x) x)
  have h2 : Manifold.pullback 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) (param X (index x))
      (form (P.toHodgeStar.toForm l a) (k + 1)) =
        fun z => alternating (k + 1) (P.toHodgeStar.toForm l a (index x) z) :=
    funext fun z => pullback_form (P.toHodgeStar.toForm_mem a).1
  rw [h2] at h1
  rw [Pi.smul_apply, apply_eq_pullback (codifferential G _ _) x, ← h1]
  exact hcod (index x) h hl a (chart X (index x) x)

/-- `(-1) ^ d` times the codifferential of the star operators is adjoint to the exterior
derivative. -/
theorem inner_diff_codiffSmooth (P : StarField X) {k l : ℕ} (h : k + 1 = l) (hl : l ≤ 2 * d)
    (a : P.toHodgeStar.Smooth k) (b : P.toHodgeStar.Smooth l) :
    ⟪P.toHodgeStar.diff h a, b⟫_ℝ = ⟪a, (-1 : ℝ) ^ d • P.codiffSmooth h hl b⟫_ℝ := by
  refine P.toHodgeStar.inner_diff h ((-1 : ℝ) ^ d • P.codiffSmooth h hl) (fun b => ?_) a b
  rw [LinearMap.smul_apply, map_smul, map_smul, P.toForm_codiffSmooth]
  funext σ z
  change _ = (-1 : ℝ) ^ d • P.star σ z (P.star σ z _)
  rw [P.star_star, smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  rfl

/-- **The coexact forms agree**: for the star operators of a global form `w`, a square integrable
form is coexact in a Kähler calculus with the exterior derivative if and only if it is a smooth form
that is coexact on the glued manifold. -/
theorem mem_coexact_iff (P : StarField X) (hw : X.IsGlobal w)
    (hP : ∀ σ z, Form.IsStarAt (w σ z) (P.star σ z).toLinearMap) :
    ∃ G : ContMDiffRiemannianMetric 𝓘(ℝ, Fin d → ℂ) ∞ (Fin d → ℂ)
      (fun x : Space X => TangentSpace 𝓘(ℝ, Fin d → ℂ) x), IsMetricOf G w ∧
      ∀ {m n : ℕ} (_ : n + 1 ≤ 2 * d) (K : P.toHodgeStar.MiddleCalculus m n)
        (_ : ∀ a, P.toHodgeStar.toForm (n + 1) (K.dMid a) =
          ChartAtlas.extD (P.toHodgeStar.toForm n a)) (y : P.toHodgeStar.L2 n),
        y ∈ K.coexact ↔ ∃ a : P.toHodgeStar.Smooth n, P.toHodgeStar.incl n a = y ∧
          form (X := X) (P.toHodgeStar.toForm n a) n ∈
            coexactForms G (complexOrientation X) n := by
  obtain ⟨G, hG, hcod⟩ := exists_metric_codifferential P hw hP
  refine ⟨G, hG, fun {m n} hn K hK y => ?_⟩
  let δ : P.toHodgeStar.Smooth (n + 1) →ₗ[ℝ] P.toHodgeStar.Smooth n :=
    (-1 : ℝ) ^ d • P.codiffSmooth rfl hn
  let F : P.toHodgeStar.Smooth n →ₗ[ℝ]
      ((x : Space X) → TangentSpace 𝓘(ℝ, Fin d → ℂ) x [⋀^Fin n]→L[ℝ] ℝ) :=
    { toFun := fun a => form (P.toHodgeStar.toForm n a) n
      map_add' := fun a b => funext fun x => map_add (alternating n) _ _
      map_smul' := fun c a => funext fun x => map_smul (alternating n) _ _ }
  have hδ (b) : F (δ b) = codifferential G (complexOrientation X)
      (form (P.toHodgeStar.toForm (n + 1) b) (n + 1)) := by
    refine (F.map_smul _ _).trans ((congrArg ((-1 : ℝ) ^ d • ·) (hcod rfl hn b)).trans ?_)
    rw [smul_smul, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]
  have hincl : ∀ b, P.toHodgeStar.incl n (K.codiffAbove b) = P.toHodgeStar.incl n (δ b) :=
    fun b => by
    have h : ∀ x, ⟪x, K.codiffAbove b - δ b⟫_ℝ = 0 := fun x => by
      have hx : K.dMid x = P.toHodgeStar.diff rfl x := P.toHodgeStar.toForm_injective (hK x)
      rw [inner_sub_right, ← K.adjoint_mid, hx, inner_diff_codiffSmooth P rfl hn]
      exact sub_self _
    rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero]
    refine (UniformSpace.Completion.norm_coe _).trans ?_
    rw [← sq_eq_zero_iff, ← real_inner_self_eq_norm_sq, h]
  constructor
  · rintro ⟨b, rfl⟩
    refine ⟨_, (hincl b).symm, ?_⟩
    change F (δ b) ∈ _
    rw [hδ]
    exact Submodule.subset_span ⟨_, isSmoothForm_form (P.toHodgeStar.toForm_mem b).1 _, rfl⟩
  · rintro ⟨a, rfl, ha⟩
    obtain ⟨b, hb⟩ : form (P.toHodgeStar.toForm n a) n ∈ LinearMap.range (F ∘ₗ δ) := by
      refine Submodule.span_le.2 ?_ ha
      rintro _ ⟨η, hη, rfl⟩
      obtain ⟨f, ⟨hf, rfl⟩, -⟩ := existsUnique_global hη
      exact ⟨P.toHodgeStar.ofForm f hf, hδ _⟩
    refine ⟨b, (hincl b).trans (congrArg _ (P.toHodgeStar.toForm_injective ?_))⟩
    exact (existsUnique_global (isSmoothForm_form (P.toHodgeStar.toForm_mem a).1 n)).unique
      ⟨P.toHodgeStar.toForm_mem _, hb⟩ ⟨P.toHodgeStar.toForm_mem a, rfl⟩

end Published3.Links.CoexactForms
