/-
The Cartan three-form: values, symmetries, products, and the derivative of the fusion form.
-/
import Canon.Geometry.Manifold.QuasiHamiltonian
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.Action
import Canon.Lemmas.Geometry.Manifold.QuasiHamiltonian.PolyakovWiegmann
import Canon.Lemmas.Manifold.DifferentialForm.Linear
import Canon.Lemmas.Manifold.DifferentialForm.WedgeSmooth

/-!
# The Cartan three-form

The manifold `M` on which forms are pulled back may have boundary and corners.

## Main results

* `LieGroup.pullback_leftMaurerCartan_mul`, `LieGroup.pullback_leftMaurerCartan_inv`: `θ^L` pulled
  back by products and inverses.
* `LieGroup.pullback_cartanThreeForm_mul_const`, `LieGroup.pullback_cartanThreeForm_inv`: right
  translations preserve `χ`, inversion negates it.
* `LieGroup.pullback_cartanThreeForm_prodMk`: `χ` of a product group.
* `LieGroup.extDeriv_wedgeOne_pullback`: `d (f^*θ, g^*θ̄) = -2 ((f g)^*χ - f^*χ - g^*χ)`.
* `LieGroup.extDeriv_fusionForm`: the derivative of the fusion form.
* `LieGroup.extDeriv_wedgeOne_pullback_conj`: the conjugacy class form along the orbit map.
-/

open Set Filter Function Manifold LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

universe u w

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {E₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
  {H₃ : Type*} [TopologicalSpace H₃] {I₃ : ModelWithCorners ℝ E₃ H₃}
  {M₃ : Type*} [TopologicalSpace M₃] [ChartedSpace H₃ M₃]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {k : ℕ}

/-- The pull-back along a composite is the composite of the pull-backs. -/
theorem pullback_comp_form {f : M₁ → M₂} {g : M₂ → M₃} (hg : MDifferentiable I₂ I₃ g)
    (hf : MDifferentiable I₁ I₂ f) (η : (y : M₃) → TangentSpace I₃ y [⋀^Fin k]→L[ℝ] V) :
    pullback I₁ I₃ (g ∘ f) η = pullback I₁ I₂ f (pullback I₂ I₃ g η) := by
  funext x
  ext v
  simp only [pullback_apply, mfderiv_comp x (hg (f x)) (hf x)]
  rfl

/-- The pull-back along a composite, on one vector. -/
theorem pullback_comp_apply_one {f : M₁ → M₂} {g : M₂ → M₃} {x : M₁}
    (hg : MDifferentiableAt I₂ I₃ g (f x)) (hf : MDifferentiableAt I₁ I₂ f x)
    (η : (y : M₃) → TangentSpace I₃ y [⋀^Fin 1]→L[ℝ] V) (u : TangentSpace I₁ x) :
    pullback I₁ I₃ (g ∘ f) η x ![u] =
      pullback I₂ I₃ g η (f x) ![mfderiv I₁ I₂ f x u] := by
  simp only [pullback_apply, mfderiv_comp x hg hf]
  congr 1
  funext i
  fin_cases i
  rfl

/-- The pull-back of a one-form by a constant map vanishes. -/
theorem pullback_const_apply_one (y : M₂) (η : (y : M₂) → TangentSpace I₂ y [⋀^Fin 1]→L[ℝ] V)
    (x : M₁) (u : TangentSpace I₁ x) : pullback I₁ I₂ (fun _ => y) η x ![u] = 0 := by
  rw [pullback_apply]
  refine (η y).map_coord_zero (0 : Fin 1) ?_
  simp

end Manifold

namespace LieGroup

variable {E H G : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {E' H' : Type w} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H' M]
  {f g : M → G} {x : M}

/-- The adjoint representation on the model space is the adjoint action in the chart. -/
theorem id_adjointRep (a : G) (z : GroupLieAlgebra I G) :
    @id E (adjointRep I a z) = chartAd I a z := by
  rw [chartAd_eq_adjointRep]
  rfl

/-- `θ^R` pulled back is `Ad` of `θ^L` pulled back. -/
theorem pullback_rightMaurerCartan_eq_chartAd (f : M → G) (x : M) (u : TangentSpace J x) :
    pullback J I f (rightMaurerCartan I) x ![u] =
      chartAd I (f x) (pullback J I f (leftMaurerCartan I) x ![u]) :=
  have h : ∀ η : (y : G) → TangentSpace I y [⋀^Fin 1]→L[ℝ] E,
      pullback J I f η x ![u] = η (f x) ![mfderiv J I f x u] := fun η => by
    rw [pullback_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  (h _).trans (((rightMaurerCartan_eq_adjointRep (f x) _).trans (id_adjointRep _ _)).trans
    (congrArg (chartAd I (f x)) (h _).symm))

/-- `θ^L` pulled back by a product. -/
theorem pullback_leftMaurerCartan_mul (hf : MDifferentiableAt J I f x)
    (hg : MDifferentiableAt J I g x) (u : TangentSpace J x) :
    pullback J I (fun y => f y * g y) (leftMaurerCartan I) x ![u] =
      chartAd I (g x)⁻¹ (pullback J I f (leftMaurerCartan I) x ![u]) +
        pullback J I g (leftMaurerCartan I) x ![u] := by
  let Ψ : M → G × G := fun y => (f y, g y)
  have hΨ : MDifferentiableAt J (I.prod I) Ψ x := hf.prodMk hg
  have h1 := pullback_comp_apply_one (g := fun p : G × G => p.1) mdifferentiableAt_fst hΨ
    (leftMaurerCartan I) u
  have h2 := pullback_comp_apply_one (g := fun p : G × G => p.2) mdifferentiableAt_snd hΨ
    (leftMaurerCartan I) u
  have h3 := pullback_comp_apply_one (g := fun p : G × G => p.1 * p.2)
    ((contMDiff_mul I (∞ : WithTop ℕ∞)).contMDiffAt.mdifferentiableAt (by simp)) hΨ
    (leftMaurerCartan I) u
  have key := maurerCartan_mfderiv_mul (J := I.prod I) (I := I) (f := fun p : G × G => p.1)
    (g := fun p : G × G => p.2) (x := Ψ x) contMDiffAt_fst contMDiffAt_snd
    (mfderiv J (I.prod I) Ψ x u)
  rw [← h1, ← h2, ← h3] at key
  exact key.trans (congrArg (· + _) (id_adjointRep _ _))

/-- `θ^L` pulled back by an inverse. -/
theorem pullback_leftMaurerCartan_inv (hf : MDifferentiableAt J I f x) (u : TangentSpace J x) :
    pullback J I (fun y => (f y)⁻¹) (leftMaurerCartan I) x ![u] =
      -chartAd I (f x) (pullback J I f (leftMaurerCartan I) x ![u]) := by
  have h1 := pullback_comp_apply_one (g := fun p : G => p) mdifferentiableAt_id hf
    (leftMaurerCartan I) u
  have h2 := pullback_comp_apply_one (g := fun p : G => p⁻¹)
    ((LieGroup.contMDiff_inv (I := I) (n := (∞ : WithTop ℕ∞)) (G := G)).mdifferentiable
      (by simp) _) hf
    (leftMaurerCartan I) u
  have key := maurerCartan_mfderiv_inv (J := I) (I := I) (f := fun p : G => p) (x := f x)
    contMDiffAt_id (mfderiv J I f x u)
  rw [← h1, ← h2] at key
  exact key.trans (congrArg Neg.neg (id_adjointRep _ _))

/-- `θ^L` pulled back by a right translate. -/
theorem pullback_leftMaurerCartan_mul_const (hf : MDifferentiableAt J I f x) (c : G)
    (u : TangentSpace J x) :
    pullback J I (fun y => f y * c) (leftMaurerCartan I) x ![u] =
      chartAd I c⁻¹ (pullback J I f (leftMaurerCartan I) x ![u]) := by
  rw [pullback_leftMaurerCartan_mul hf mdifferentiableAt_const, pullback_const_apply_one, add_zero]

/-- The left Maurer–Cartan form is smooth. -/
theorem isSmoothForm_leftMaurerCartan : IsSmoothForm I (leftMaurerCartan I (G := G)) := by
  have h := isSmoothForm_pullback_leftMaurerCartan (I := I) (J := I) (f := id) (G := G)
    contMDiff_id
  convert h using 1
  funext y
  ext v
  simp [pullback_apply]

/-- The right Maurer–Cartan form is smooth. -/
theorem isSmoothForm_rightMaurerCartan : IsSmoothForm I (rightMaurerCartan I (G := G)) := by
  have h := isSmoothForm_pullback_rightMaurerCartan (I := I) (J := I) (f := id) (G := G)
    rightMaurerCartan_eq_adjointRep contMDiff_id
  convert h using 1
  funext y
  ext v
  simp [pullback_apply]

section Form

variable [FiniteDimensional ℝ E] (m : OrthogonalStructure I G)

omit [I.Boundaryless] [LieGroup I ∞ G] in
/-- The form of an orthogonal structure is symmetric. -/
theorem formCLM_comm (a b : E) : m.formCLM a b = m.formCLM b a :=
  m.isSymm.eq a b

omit [I.Boundaryless] [LieGroup I ∞ G] in
/-- The form of an orthogonal structure is invariant. -/
theorem formCLM_adjointRep (a : G) (v w : E) :
    m.formCLM (adjointRep I a v) (adjointRep I a w) = m.formCLM v w :=
  m.adjoint_invariant a v w

/-- The form of an orthogonal structure is invariant under the adjoint action in the chart. -/
theorem formCLM_chartAd (a : G) (v w : E) :
    m.formCLM (chartAd I a v) (chartAd I a w) = m.formCLM v w := by
  rw [chartAd_eq_adjointRep]
  exact formCLM_adjointRep m a v w

/-- The adjoint action respects the bracket. -/
theorem lieBracketCLM_chartAd (a : G) (v w : E) :
    lieBracketCLM I G (chartAd I a v) (chartAd I a w) = chartAd I a (lieBracketCLM I G v w) := by
  rw [lieBracketCLM_eq_neg_structureForm, lieBracketCLM_eq_neg_structureForm, map_neg,
    chartAd_structureForm]

/-- The bracket as a bilinear map is antisymmetric. -/
theorem lieBracketCLM_swap (v w : E) :
    lieBracketCLM I G v w = -lieBracketCLM I G w v := by
  rw [lieBracketCLM_eq_neg_structureForm, lieBracketCLM_eq_neg_structureForm,
    structureForm_swap I G v w]

/-- The value of the Cartan three-form. -/
theorem cartanThreeForm_apply (a : G) (u v w : TangentSpace I a) :
    m.cartanThreeForm a ![u, v, w] = 1 / 2 * m.formCLM (leftMaurerCartan I a ![u])
      (lieBracketCLM I G (leftMaurerCartan I a ![v]) (leftMaurerCartan I a ![w])) := by
  have hB := formCLM_chartAd m
  have hcyc : ∀ p q r : E, m.formCLM p (lieBracketCLM I G q r) =
      m.formCLM q (lieBracketCLM I G r p) := fun p q r => by
    have e := cubicForm_cyclic I m.formCLM hB (formCLM_comm m) r p q
    simp only [cubicForm] at e
    simp only [lieBracketCLM_eq_neg_structureForm, map_neg, neg_inj]
    rw [formCLM_comm m p, formCLM_comm m q, e]
  show (12 : ℝ)⁻¹ * wedgeOne I m.formCLM (leftMaurerCartan I)
    (wedgeOne I (lieBracketCLM I G) (leftMaurerCartan I) (leftMaurerCartan I)) a ![u, v, w] = _
  rw [wedgeOne_apply_two, wedgeOne_apply_one, wedgeOne_apply_one, wedgeOne_apply_one]
  generalize leftMaurerCartan I a ![u] = p, leftMaurerCartan I a ![v] = q,
    leftMaurerCartan I a ![w] = r
  rw [lieBracketCLM_swap (G := G) r q, lieBracketCLM_swap (G := G) p r,
    lieBracketCLM_swap (G := G) q p]
  simp only [map_sub, map_neg, ← hcyc p q r, hcyc r p q]
  ring

/-- The value of a pull-back of the Cartan three-form. -/
theorem pullback_cartanThreeForm_apply (f : M → G) (x : M) (u v w : TangentSpace J x) :
    pullback J I f m.cartanThreeForm x ![u, v, w] =
      1 / 2 * m.formCLM (pullback J I f (leftMaurerCartan I) x ![u])
        (lieBracketCLM I G (pullback J I f (leftMaurerCartan I) x ![v])
          (pullback J I f (leftMaurerCartan I) x ![w])) := by
  have h1 : ∀ z, pullback J I f (leftMaurerCartan I) x ![z] =
      leftMaurerCartan I (f x) ![mfderiv J I f x z] := fun z => by
    rw [pullback_apply]
    congr 1
    funext i
    fin_cases i
    rfl
  rw [h1, h1, h1, ← cartanThreeForm_apply, pullback_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- The Cartan three-form is invariant under right translations. -/
theorem pullback_cartanThreeForm_mul_const (hf : MDifferentiable J I f) (c : G) :
    pullback J I (fun y => f y * c) m.cartanThreeForm = pullback J I f m.cartanThreeForm := by
  funext x
  ext v
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl,
    pullback_cartanThreeForm_apply, pullback_cartanThreeForm_apply]
  simp only [pullback_leftMaurerCartan_mul_const (hf x), lieBracketCLM_chartAd,
    formCLM_chartAd]

/-- Inversion negates the Cartan three-form. -/
theorem pullback_cartanThreeForm_inv (hf : MDifferentiable J I f) :
    pullback J I (fun y => (f y)⁻¹) m.cartanThreeForm = -pullback J I f m.cartanThreeForm := by
  funext x
  ext v
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl, Pi.neg_apply,
    ContinuousAlternatingMap.neg_apply, pullback_cartanThreeForm_apply,
    pullback_cartanThreeForm_apply]
  simp only [pullback_leftMaurerCartan_inv (hf x), map_neg, neg_apply, neg_neg,
    lieBracketCLM_chartAd, formCLM_chartAd]
  ring

variable [IsManifold J ∞ M]

/-- The pairing of two pulled-back Maurer–Cartan forms is smooth. -/
theorem isSmoothForm_wedgeOne_pullback (hf : ContMDiff J I ∞ f) (hg : ContMDiff J I ∞ g) :
    IsSmoothForm J (wedgeOne J m.formCLM (pullback J I f (leftMaurerCartan I))
      (pullback J I g (rightMaurerCartan I))) :=
  (isSmoothForm_leftMaurerCartan.pullback hf).wedgeOne _
    (isSmoothForm_rightMaurerCartan.pullback hg)

/-- **The multiplication identity for the Cartan three-form**:
`d (f^*θ, g^*θ̄) = -2 ((f g)^*χ - f^*χ - g^*χ)`. -/
theorem extDeriv_wedgeOne_pullback (hf : ContMDiff J I ∞ f) (hg : ContMDiff J I ∞ g) :
    Manifold.extDeriv J (wedgeOne J m.formCLM (pullback J I f (leftMaurerCartan I))
        (pullback J I g (rightMaurerCartan I))) =
      (-2 : ℝ) • (pullback J I (fun y => f y * g y) m.cartanThreeForm -
        pullback J I f m.cartanThreeForm - pullback J I g m.cartanThreeForm) := by
  let Ψ : M → G × G := fun y => (f y, g y)
  have hΨ : ContMDiff J (I.prod I) ∞ Ψ := hf.prodMk hg
  have hΨd : MDifferentiable J (I.prod I) Ψ := hΨ.mdifferentiable (by simp)
  have hmul : MDifferentiable (I.prod I) I (fun p : G × G => p.1 * p.2) :=
    (contMDiff_mul I (∞ : WithTop ℕ∞)).mdifferentiable (by simp)
  have hw : wedgeOne J m.formCLM (pullback J I f (leftMaurerCartan I))
      (pullback J I g (rightMaurerCartan I)) = pullback J (I.prod I) Ψ
        (wedgeOne (I.prod I) m.formCLM (pullback (I.prod I) I Prod.fst (leftMaurerCartan I))
          (pullback (I.prod I) I Prod.snd (rightMaurerCartan I))) := by
    rw [pullback_wedgeOne, ← pullback_comp_form mdifferentiable_fst hΨd,
      ← pullback_comp_form mdifferentiable_snd hΨd]
    rfl
  have hG : Manifold.extDeriv (I.prod I)
      (wedgeOne (I.prod I) m.formCLM (pullback (I.prod I) I Prod.fst (leftMaurerCartan I))
        (pullback (I.prod I) I Prod.snd (rightMaurerCartan I))) =
      (-2 : ℝ) • (pullback (I.prod I) I (fun p : G × G => p.1 * p.2) m.cartanThreeForm -
        pullback (I.prod I) I Prod.fst m.cartanThreeForm -
          pullback (I.prod I) I Prod.snd m.cartanThreeForm) := by
    funext p
    ext v
    rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl]
    rw [extDeriv_wedgeOne_pullback_maurerCartan m.formCLM (formCLM_adjointRep m) (formCLM_comm m)
      rightMaurerCartan_eq_adjointRep (Eventually.of_forall fun q => contMDiffAt_fst)
      (Eventually.of_forall fun q => contMDiffAt_snd)]
    simp only [Pi.smul_apply, Pi.sub_apply, ContinuousAlternatingMap.smul_apply,
      ContinuousAlternatingMap.sub_apply, smul_eq_mul, pullback_cartanThreeForm_apply]
    ring
  rw [hw, extDeriv_pullback (isSmoothForm_wedgeOne_pullback m contMDiff_fst contMDiff_snd) hΨ, hG,
    pullback_smul]
  funext y
  have e1 := congrFun (pullback_comp_form hmul hΨd m.cartanThreeForm) y
  have e2 := congrFun (pullback_comp_form (g := (Prod.fst : G × G → G)) mdifferentiable_fst hΨd
    m.cartanThreeForm) y
  have e3 := congrFun (pullback_comp_form (g := (Prod.snd : G × G → G)) mdifferentiable_snd hΨd
    m.cartanThreeForm) y
  simp only [Pi.smul_apply, Pi.sub_apply]
  congr 1
  exact (congrArg₂ (· - ·) (congrArg₂ (· - ·) e1 e2) e3).symm

omit [IsManifold J ∞ M] in
/-- The form `(θ, θ̄)` of the maps `y ↦ f y c` and `y ↦ (f y)⁻¹` is the skew bracket
`(Ad c θ u, θ v) - (Ad c θ v, θ u)`, twice the conjugacy class form along the orbit map. -/
theorem wedgeOne_pullback_conj_apply (hf : MDifferentiable J I f) (c : G) (x : M)
    (u v : TangentSpace J x) :
    wedgeOne J m.formCLM (pullback J I (fun y => f y * c) (leftMaurerCartan I))
        (pullback J I (fun y => (f y)⁻¹) (rightMaurerCartan I)) x ![u, v] =
      m.formCLM (chartAd I c (pullback J I f (leftMaurerCartan I) x ![u]))
          (pullback J I f (leftMaurerCartan I) x ![v]) -
        m.formCLM (chartAd I c (pullback J I f (leftMaurerCartan I) x ![v]))
          (pullback J I f (leftMaurerCartan I) x ![u]) := by
  rw [wedgeOne_apply_one]
  simp only [pullback_leftMaurerCartan_mul_const (hf x), pullback_rightMaurerCartan_eq_chartAd,
    pullback_leftMaurerCartan_inv (hf x), map_neg]
  have hinv : ∀ z : E, chartAd I (f x)⁻¹ (chartAd I (f x) z) = z := fun z => by
    have h := chartAd_apply_inv I (f x)⁻¹ z
    rwa [inv_inv] at h
  have hc : ∀ p q : E, m.formCLM (chartAd I c⁻¹ p) q = m.formCLM p (chartAd I c q) := fun p q => by
    rw [← formCLM_chartAd m c, chartAd_apply_inv]
  simp only [hinv, hc, formCLM_comm m (pullback J I f (leftMaurerCartan I) x _) (chartAd I c _)]
  ring

/-- The exterior derivative of half of `wedgeOne_pullback_conj_apply` is minus the Cartan form
pulled back by the orbit map `y ↦ f y c (f y)⁻¹`. -/
theorem extDeriv_wedgeOne_pullback_conj (hf : ContMDiff J I ∞ f) (c : G) :
    Manifold.extDeriv J ((1 / 2 : ℝ) • wedgeOne J m.formCLM
        (pullback J I (fun y => f y * c) (leftMaurerCartan I))
        (pullback J I (fun y => (f y)⁻¹) (rightMaurerCartan I))) =
      -pullback J I (fun y => f y * c * (f y)⁻¹) m.cartanThreeForm := by
  have hfd : MDifferentiable J I f := hf.mdifferentiable (by simp)
  have hfc : ContMDiff J I ∞ fun y => f y * c := hf.mul contMDiff_const
  have hfi : ContMDiff J I ∞ fun y => (f y)⁻¹ := hf.inv
  rw [Manifold.extDeriv_smul, extDeriv_wedgeOne_pullback m hfc hfi,
    pullback_cartanThreeForm_mul_const m hfd, pullback_cartanThreeForm_inv m hfd]
  module

/-- The fusion form of a smooth two-form is smooth. -/
theorem isSmoothForm_fusionForm {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : IsSmoothForm J σ) (hf : ContMDiff J I ∞ f) (hg : ContMDiff J I ∞ g) :
    IsSmoothForm J (m.fusionForm J σ f g) :=
  hσ.add ((isSmoothForm_wedgeOne_pullback m hf hg).const_smul _)

/-- The exterior derivative of the fusion form. -/
theorem extDeriv_fusionForm {σ : (x : M) → TangentSpace J x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : IsSmoothForm J σ) (hf : ContMDiff J I ∞ f) (hg : ContMDiff J I ∞ g) :
    Manifold.extDeriv J (m.fusionForm J σ f g) = Manifold.extDeriv J σ -
      (pullback J I (fun y => f y * g y) m.cartanThreeForm -
        pullback J I f m.cartanThreeForm - pullback J I g m.cartanThreeForm) := by
  rw [OrthogonalStructure.fusionForm,
    extDeriv_add hσ ((isSmoothForm_wedgeOne_pullback m hf hg).const_smul _),
    Manifold.extDeriv_smul, extDeriv_wedgeOne_pullback m hf hg]
  module

end Form

section Prod

variable [FiniteDimensional ℝ E] {E'' H'' G'' : Type u} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
  [FiniteDimensional ℝ E''] [TopologicalSpace H''] {I'' : ModelWithCorners ℝ E'' H''}
  [I''.Boundaryless] [TopologicalSpace G''] [ChartedSpace H'' G''] [Group G''] [LieGroup I'' ∞ G'']

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E''] [I.Boundaryless] [I''.Boundaryless] in
/-- The left Maurer–Cartan form of a product group, component by component. -/
theorem leftMaurerCartan_prod (p : G × G'') (w : TangentSpace (I.prod I'') p) :
    @id (E × E'') (leftMaurerCartan (I.prod I'') p ![w]) =
      (leftMaurerCartan I p.1 ![(@id (E × E'') w).1],
        leftMaurerCartan I'' p.2 ![(@id (E × E'') w).2]) := by
  have h : (fun q : G × G'' => p⁻¹ * q) =
      Prod.map (fun h : G => p.1⁻¹ * h) fun h : G'' => p.2⁻¹ * h := rfl
  show @id (E × E'') (mfderiv (I.prod I'') (I.prod I'') (fun q => p⁻¹ * q) p w) = _
  rw [h, mfderiv_prodMap
    ((contMDiff_mul_left (n := (∞ : WithTop ℕ∞))).contMDiffAt.mdifferentiableAt (by simp))
    ((contMDiff_mul_left (n := (∞ : WithTop ℕ∞))).contMDiffAt.mdifferentiableAt (by simp))]
  rfl

/-- The bracket of a product group, component by component. -/
theorem lieBracketCLM_prod (a b : E × E'') :
    lieBracketCLM (I.prod I'') (G × G'') a b =
      (lieBracketCLM I G a.1 b.1, lieBracketCLM I'' G'' a.2 b.2) := by
  let x : E × E'' → G × G'' := param (I.prod I'') (G × G'')
  have hx : ∀ᶠ q in 𝓝 (origin (I.prod I'') (G × G'')),
      ContMDiffAt 𝓘(ℝ, E × E'') (I.prod I'') ∞ x q :=
    Eventually.mono ((isOpen_extChartAt_target (1 : G × G'')).mem_nhds
      (mem_extChartAt_target 1)) fun q hq => contMDiffAt_param (I.prod I'') hq
  have hx1 := hx.mono fun q hq => hq.fst
  have hx2 := hx.mono fun q hq => hq.snd
  have hsplit : logDeriv (I.prod I'') x =ᶠ[𝓝 (origin (I.prod I'') (G × G''))] fun q =>
      (logDeriv I (fun r => (x r).1) q).prod (logDeriv I'' (fun r => (x r).2) q) := by
    filter_upwards [hx1, hx2] with q h1 h2
    have hd1 : DifferentiableAt ℝ (fun r => chart I G ((x q).1⁻¹ * (x r).1)) q :=
      (contDiffAt_chart_comp_of_eq_one I (contMDiffAt_const.mul h1)
        (inv_mul_cancel _)).differentiableAt (by simp)
    have hd2 : DifferentiableAt ℝ (fun r => chart I'' G'' ((x q).2⁻¹ * (x r).2)) q :=
      (contDiffAt_chart_comp_of_eq_one I'' (contMDiffAt_const.mul h2)
        (inv_mul_cancel _)).differentiableAt (by simp)
    exact hd1.fderiv_prodMk hd2
  have hd1 := (contDiffAt_logDeriv I hx1.self_of_nhds).differentiableAt (by simp)
  have hd2 := (contDiffAt_logDeriv I'' hx2.self_of_nhds).differentiableAt (by simp)
  have h0 : logDeriv (I.prod I'') x (origin (I.prod I'') (G × G'')) =
      ContinuousLinearMap.id ℝ (E × E'') := chartLogDeriv_origin _ _
  have h1 : ∀ z, logDeriv I (fun r => (x r).1) (origin (I.prod I'') (G × G'')) z = z.1 :=
    fun z => congrArg Prod.fst (DFunLike.congr_fun (hsplit.eq_of_nhds.symm.trans h0) z)
  have h2 : ∀ z, logDeriv I'' (fun r => (x r).2) (origin (I.prod I'') (G × G'')) z = z.2 :=
    fun z => congrArg Prod.snd (DFunLike.congr_fun (hsplit.eq_of_nhds.symm.trans h0) z)
  have h := fderiv_logDeriv_sub (I.prod I'') hx a b
  have e1 := fderiv_logDeriv_sub I hx1 a b
  have e2 := fderiv_logDeriv_sub I'' hx2 a b
  rw [h0] at h
  rw [h1, h1] at e1
  rw [h2, h2] at e2
  let L : ((E × E'' →L[ℝ] E) × (E × E'' →L[ℝ] E'')) →L[ℝ] (E × E'' →L[ℝ] E × E'') :=
    (ContinuousLinearMap.prodₗᵢ ℝ : ((E × E'' →L[ℝ] E) × (E × E'' →L[ℝ] E'')) ≃ₗᵢ[ℝ]
      (E × E'' →L[ℝ] E × E'')).toContinuousLinearEquiv
  have hd : HasFDerivAt
      (fun q => (logDeriv I (fun r => (x r).1) q).prod (logDeriv I'' (fun r => (x r).2) q))
      (L ∘L ((fderiv ℝ (logDeriv I fun r => (x r).1) (origin (I.prod I'') (G × G''))).prod
        (fderiv ℝ (logDeriv I'' fun r => (x r).2) (origin (I.prod I'') (G × G'')))))
      (origin (I.prod I'') (G × G'')) :=
    L.hasFDerivAt.comp _ (hd1.hasFDerivAt.prodMk hd2.hasFDerivAt)
  rw [hsplit.fderiv_eq, hd.fderiv] at h
  simp only [lieBracketCLM_eq_neg_structureForm, ← e1, ← e2]
  exact congrArg Neg.neg h.symm

/-- The Cartan three-form of a product group pulls back to the sum of those of the factors. -/
theorem pullback_cartanThreeForm_prodMk (m : OrthogonalStructure I G)
    (m' : OrthogonalStructure I'' G'') {f : M → G} {g : M → G''}
    (hf : MDifferentiable J I f) (hg : MDifferentiable J I'' g) :
    pullback J (I.prod I'') (fun y => (f y, g y)) (m.prod m').cartanThreeForm =
      pullback J I f m.cartanThreeForm + pullback J I'' g m'.cartanThreeForm := by
  funext x
  ext v
  rw [show v = ![v 0, v 1, v 2] by funext i; fin_cases i <;> rfl, Pi.add_apply,
    ContinuousAlternatingMap.add_apply, pullback_cartanThreeForm_apply,
    pullback_cartanThreeForm_apply, pullback_cartanThreeForm_apply]
  have h : ∀ z, @id (E × E'') (pullback J (I.prod I'') (fun y => (f y, g y))
      (leftMaurerCartan (I.prod I'')) x ![z]) = (pullback J I f (leftMaurerCartan I) x ![z],
        pullback J I'' g (leftMaurerCartan I'') x ![z]) := fun z => by
    have hz : ∀ {F K N : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
        {L : ModelWithCorners ℝ F K} [TopologicalSpace N] [ChartedSpace K N] (φ : M → N)
        (η : (y : N) → TangentSpace L y [⋀^Fin 1]→L[ℝ] F),
        pullback J L φ η x ![z] = η (φ x) ![mfderiv J L φ x z] := fun φ η => by
      rw [pullback_apply]
      congr 1
      funext i
      fin_cases i
      rfl
    rw [hz, hz, hz, mfderiv_prodMk (hf x) (hg x)]
    exact leftMaurerCartan_prod _ _
  have key : ∀ p q r : E × E'', (m.prod m').formCLM p (lieBracketCLM (I.prod I'') (G × G'') q r) =
      m.formCLM p.1 (lieBracketCLM I G q.1 r.1) +
        m'.formCLM p.2 (lieBracketCLM I'' G'' q.2 r.2) := fun p q r => by
    rw [lieBracketCLM_prod]
    rfl
  show 1 / 2 * (m.prod m').formCLM (@id (E × E'') _)
    (lieBracketCLM (I.prod I'') (G × G'') (@id (E × E'') _) (@id (E × E'') _)) = _
  rw [h, h, h, key, mul_add]

end Prod

end LieGroup
