import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Matrix.Normed
import Canon.Lemmas.Manifold.AlgebraConnection.Curvature
import Canon.Lemmas.Manifold.DifferentialForm.Local
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Existence
import Canon.Published2.DifferentialForm.Basic

/-!
# One-forms with values in matrices

`Canon.MatrixOneForm I M n` consists of all families of linear maps from the tangent spaces of `M`
to the complex `n × n` matrices. On a manifold without boundary the smooth ones are the connections
with values in the algebra of these matrices, `Manifold.AlgebraValuedConnection`. The pullback of a
form to a vector space, `Canon.MatrixOneForm.pullback`, is the pullback of differential forms. On a
vector space `Canon.curvature` of such a form, evaluated on two constant vectors, is the curvature
of the connection.

## Main results

* `Published2.Links.Gauge.existsUnique_connection_equiv`: connections with values in matrices are
  the smooth matrix one-forms.
* `Published2.Links.Gauge.exists_pullback_eq`: the pullbacks agree.
* `Published2.Links.Gauge.curvature_eq`: the curvatures agree.
-/

open scoped Manifold ContDiff Matrix.Norms.Elementwise
open Set

noncomputable section

namespace Published2.Links.Gauge

variable {n : ℕ}

section Forms

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] in
/-- The value of a one-form on a family with one member is its value on that vector. -/
private theorem apply_eq {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (a : E [⋀^Fin 1]→L[ℝ] V) (w : Fin 1 → E) : a w = a ![w 0] :=
  congrArg a (funext fun i => by fin_cases i; rfl)

/-- A form with values in matrices is smooth exactly when its entries are smooth in charts. -/
theorem isSmooth_iff_isSmoothForm {A : Canon.MatrixOneForm I M n}
    {η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ}
    (h : ∀ x v, η x ![v] = A x v) : A.IsSmooth ↔ Manifold.IsSmoothForm I η := by
  refine forall_congr' fun x => ?_
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := E)
    (F := Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)).toContinuousLinearEquiv
  have key : ∀ v, ∀ y ∈ (extChartAt I x).target,
      L.symm (Manifold.formInChartB I x η y) v = A.pullback (extChartAt I x).symm y v := by
    intro v y hy
    refine (apply_eq (E := E) (η ((extChartAt I x).symm y)) _).trans ((h _ _).trans ?_)
    rw [Canon.MatrixOneForm.pullback, Canon.mfderiv_extChartAt_symm hy]
    rfl
  rw [← L.symm.comp_contDiffOn_iff, contDiffOn_clm_apply]
  refine forall_congr' fun v => ?_
  refine Iff.trans ?_ (contDiffOn_congr (key v)).symm
  exact (contDiffOn_pi.trans (forall_congr' fun i => contDiffOn_pi)).symm

/-- **Matrix one-forms.** On a manifold without boundary there is exactly one bijection between the
connections with values in the complex `n × n` matrices and the smooth forms of
`Canon.MatrixOneForm` that keeps the value on every tangent vector. -/
theorem existsUnique_connection_equiv :
    ∃! e : Manifold.AlgebraValuedConnection I M (Matrix (Fin n) (Fin n) ℂ) ≃
        {A : Canon.MatrixOneForm I M n // A.IsSmooth},
      ∀ Ω x v, (e Ω : Canon.MatrixOneForm I M n) x v = Ω x ![v] := by
  let f : Manifold.AlgebraValuedConnection I M (Matrix (Fin n) (Fin n) ℂ) →
      {A : Canon.MatrixOneForm I M n // A.IsSmooth} := fun Ω =>
    ⟨fun x => ((ContinuousAlternatingMap.ofSubsingleton ℝ E (Matrix (Fin n) (Fin n) ℂ)
        (0 : Fin 1)).symm (Ω x)).toLinearMap,
      (isSmooth_iff_isSmoothForm fun x v => (apply_eq (E := E) (Ω x) fun _ => v).symm).2
        ((Manifold.contDiffOnTVS_oneFormInChart_iff_isSmoothForm Ω.toFun).1 Ω.smooth')⟩
  have hf : ∀ Ω x v, (f Ω : Canon.MatrixOneForm I M n) x v = Ω x ![v] := fun Ω x v =>
    apply_eq (E := E) (Ω x) fun _ => v
  have hbij : Function.Bijective f := by
    constructor
    · intro Ω Ω' h
      have h' : Ω.toFun = Ω'.toFun := by
        funext x
        refine ContinuousAlternatingMap.ext fun w => ?_
        refine (apply_eq (E := E) (Ω x) w).trans (Eq.trans ?_ (apply_eq (E := E) (Ω' x) w).symm)
        exact (hf Ω x (w 0)).symm.trans ((by rw [h] :
          (f Ω : Canon.MatrixOneForm I M n) x (w 0) = (f Ω' : Canon.MatrixOneForm I M n) x (w 0)
          ).trans (hf Ω' x (w 0)))
      cases Ω
      cases Ω'
      congr
    · rintro ⟨A, hA⟩
      let η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun x =>
        ContinuousAlternatingMap.ofSubsingleton ℝ E (Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)
          (LinearMap.toContinuousLinearMap (A x : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ))
      refine ⟨⟨η, (Manifold.contDiffOnTVS_oneFormInChart_iff_isSmoothForm η).2
        ((isSmooth_iff_isSmoothForm fun x v => rfl).1 hA)⟩, Subtype.ext ?_⟩
      funext x
      exact LinearMap.ext fun v => rfl
  refine ⟨Equiv.ofBijective f hbij, hf, fun e he => Equiv.ext fun Ω => Subtype.ext ?_⟩
  funext x
  exact LinearMap.ext fun v => (he Ω x v).trans (hf Ω x v).symm

omit [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- **The pullbacks agree.** Every family of linear maps from the tangent spaces of a manifold to
the complex `n × n` matrices is a differential form `η` of degree one, and its pullback along any
map `g` from a vector space, in the sense of `Canon.MatrixOneForm.pullback`, is the pullback `g^* η`
of this form. -/
theorem exists_pullback_eq (A : Canon.MatrixOneForm I M n) {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (g : V → M) :
    ∃ η : (x : M) → TangentSpace I x [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ,
      (∀ x v, η x ![v] = A x v) ∧
        ∀ y v, A.pullback g y v = DifferentialForm.pullback 𝓘(ℝ, V) I g η y ![v] :=
  ⟨fun x => ContinuousAlternatingMap.ofSubsingleton ℝ E (Matrix (Fin n) (Fin n) ℂ) (0 : Fin 1)
    (LinearMap.toContinuousLinearMap (A x : E →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ)),
    fun _ _ => rfl, fun _ _ => rfl⟩

end Forms

/-- **The curvatures agree.** For a connection on a vector space with values in the complex `n × n`
matrices, `Canon.curvature` of its form is its curvature, at every point and on every pair of
vectors. -/
theorem curvature_eq {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (Ω : Manifold.AlgebraValuedConnection 𝓘(ℝ, V) V (Matrix (Fin n) (Fin n) ℂ)) (y u v : V) :
    Ω.curvature y ![u, v] = Canon.curvature (fun z w => Ω z ![w]) y u v := by
  let β : V → V [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ := fun z => Ω z
  have hβ : Manifold.oneFormInChart 𝓘(ℝ, V) Ω.toFun y = β :=
    (Manifold.formInChart_modelSpace (I := 𝓘(ℝ, V)) y Ω.toFun).trans rfl
  have hd : DifferentiableAt ℝ β y := by
    have h := Ω.differentiableWithinAt_oneFormInChart y
    rwa [hβ, modelWithCornersSelf_coe, range_id, differentiableWithinAt_univ,
      extChartAt_self_apply] at h
  have key : ∀ p q : V, fderiv ℝ β y q ![p] =
      Canon.directionalDerivative (fun z w => Ω z ![w]) y q p := by
    intro p q
    ext i j
    let L : (V [⋀^Fin 1]→L[ℝ] Matrix (Fin n) (Fin n) ℂ) →L[ℝ] ℂ :=
      (LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)).comp
        (ContinuousAlternatingMap.apply ℝ V (Matrix (Fin n) (Fin n) ℂ) ![p])
    have hL : HasFDerivAt (fun z => L (β z)) (L.comp (fderiv ℝ β y)) y :=
      hasFDerivWithinAt_univ.1 (Manifold.hasFDerivWithinAt_continuousLinearMap_comp L
        hd.hasFDerivAt.hasFDerivWithinAt)
    exact (DFunLike.congr_fun hL.fderiv q).symm
  have h := Ω.curvature_apply_fderivWithin y u v
  rw [hβ] at h
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_self_apply,
    id_eq] at h
  rw [h, Canon.curvature, ← key, ← key]

end Published2.Links.Gauge
