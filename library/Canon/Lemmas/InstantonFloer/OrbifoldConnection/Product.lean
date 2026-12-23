/-
Product bundles of rank three with the connections given by matrices of one-forms.
-/
import Mathlib.Analysis.InnerProductSpace.NormDet
import Canon.InstantonFloer.Webs.BifoldConnection
import Canon.Lemmas.InstantonFloer.OrbifoldConnection.Basic
import Canon.Lemmas.Manifold.ChernWeil.OneForm
import Canon.Lemmas.Manifold.DerivativeSection
import Canon.Lemmas.Manifold.Orientation.Opens

/-!
# Product bundles with connection

A smooth one-form `θ` with values in the skew endomorphisms of `ℝ³` gives the `SO(3)` connection
`d + θ` on the product bundle.

## Main definitions

* `InstantonWeb.SO3Connection.product`: the product bundle with the connection `d + θ`.
* `InstantonWeb.SO3Connection.chartProduct`: over an open set of Euclidean space, with the
  components of the form.

## Main results

* `InstantonWeb.SO3Connection.pullsBackAt_product_of_frame`: when a product bundle is a pull-back.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

noncomputable section

namespace InstantonWeb.SO3Connection

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

section Product

/-- A section of the product bundle is differentiable where it is a differentiable function. -/
theorem mdifferentiableAt_trivial {τ : (x : N) → Bundle.Trivial N (EuclideanSpace ℝ (Fin 3)) x}
    {x : N} :
    MDifferentiableAt J (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y (τ y)) x ↔
      MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (τ : N → EuclideanSpace ℝ (Fin 3)) x := by
  rw [mdifferentiableAt_section]
  rfl

/-- A section of the product bundle is smooth where it is a smooth function. -/
theorem contMDiffAt_trivial {τ : (x : N) → Bundle.Trivial N (EuclideanSpace ℝ (Fin 3)) x} {x : N}
    {k : ℕ∞ω} :
    ContMDiffAt J (J.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) k
      (fun y => TotalSpace.mk' (EuclideanSpace ℝ (Fin 3)) y (τ y)) x ↔
      ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) k (τ : N → EuclideanSpace ℝ (Fin 3)) x := by
  rw [contMDiffAt_section]
  rfl

variable (J) in
/-- The covariant derivative `d + θ`. -/
def productDeriv (θ : N → E →L[ℝ] End3) (τ : N → EuclideanSpace ℝ (Fin 3)) (x : N) :
    TangentSpace J x →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  let L : TangentSpace J x →L[ℝ] EuclideanSpace ℝ (Fin 3) := (θ x).flip (τ x)
  mvfderiv J τ x + L

variable {θ : N → E →L[ℝ] End3}

/-- The covariant derivative `d + θ` is one. -/
theorem isCovariantDerivativeOn_productDeriv :
    IsCovariantDerivativeOn (EuclideanSpace ℝ (Fin 3)) (I := J)
      (V := Bundle.Trivial N (EuclideanSpace ℝ (Fin 3))) (productDeriv J θ) univ where
  add {σ σ' x} hσ hσ' _ := by
    have h := mvfderiv_add (mdifferentiableAt_trivial.1 hσ) (mdifferentiableAt_trivial.1 hσ')
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg₂ (· + ·) (congrArg (fun L => L v) h) (map_add (θ x v) (σ x) (σ' x))).trans ?_
    exact add_add_add_comm _ _ _ _
  leibniz {σ g x} hσ hg _ := by
    have h := mvfderiv_smul hg (mdifferentiableAt_trivial.1 hσ)
    refine ContinuousLinearMap.ext fun v => ?_
    refine (congrArg₂ (· + ·) (congrArg (fun L => L v) h) (map_smul (θ x v) (g x) (σ x))).trans ?_
    change g x • mvfderiv J (σ : N → EuclideanSpace ℝ (Fin 3)) x v + mvfderiv J g x v • σ x +
      g x • θ x v (σ x) =
      g x • (mvfderiv J (σ : N → EuclideanSpace ℝ (Fin 3)) x v + θ x v (σ x)) +
        mvfderiv J g x v • σ x
    rw [smul_add]
    abel

/-- The derivative of the inner product of two functions. -/
theorem mvfderiv_inner {a b : N → EuclideanSpace ℝ (Fin 3)} {x : N}
    (ha : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) a x)
    (hb : MDifferentiableAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b x) (v : TangentSpace J x) :
    mvfderiv J (fun y => inner ℝ (a y) (b y)) x v =
      inner ℝ (mvfderiv J a x v) (b x) + inner ℝ (a x) (mvfderiv J b x v) := by
  have h : HasMFDerivAt J 𝓘(ℝ, ℝ) (fun y => inner ℝ (a y) (b y)) x _ :=
    ⟨ha.continuousAt.inner hb.continuousAt, ha.hasMFDerivAt.2.inner ℝ hb.hasMFDerivAt.2⟩
  refine (DFunLike.congr_fun h.mfderiv v).trans ?_
  have e (c : N → EuclideanSpace ℝ (Fin 3)) :
      writtenInExtChartAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) x c (extChartAt J x x) = c x := by
    simp [writtenInExtChartAt]
    rfl
  refine (fderivInnerCLM_apply (𝕜 := ℝ) _ _).trans ((add_comm _ _).trans ?_)
  exact congrArg₂ (· + ·) (congrArg (inner ℝ _ ·) (e b)) (congrArg (inner ℝ · _) (e a))

/-- A skew endomorphism is skew for the inner product. -/
theorem inner_add_inner_of_skew {a : End3} (ha : star a = -a) (v w : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (a v) w + inner ℝ v (a w) = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint, ha,
    ← inner_add_right]
  simp

/-- The derivative of a constant section. -/
theorem mvfderiv_const_apply (u : EuclideanSpace ℝ (Fin 3)) (x : N) (v : TangentSpace J x) :
    mvfderiv J (fun _ : N => u) x v = 0 :=
  DFunLike.congr_fun (mfderiv_const (I := J) (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))) v

variable [IsManifold J ∞ N]

variable (J θ) in
/-- The values of the form on the fields which are constant in a chart are smooth. -/
def IsSmoothForm : Prop :=
  ∀ (x : N) (v : E), ContMDiffAt J 𝓘(ℝ, End3) ∞
    (fun y => θ y (show E from ChernWeil.chartField J x v y)) x

/-- The covariant derivative `d + θ` is smooth. -/
theorem contMDiff_productDeriv [FiniteDimensional ℝ E] (hθ : IsSmoothForm J θ) :
    CovariantDerivative.ContMDiffCovariantDerivative
      (⟨productDeriv J θ, isCovariantDerivativeOn_productDeriv⟩ :
        CovariantDerivative J (EuclideanSpace ℝ (Fin 3))
          (Bundle.Trivial N (EuclideanSpace ℝ (Fin 3)))) ∞ := by
  refine ⟨⟨fun {σ} hσ => contMDiffOn_univ.2 fun x₀ => ?_⟩⟩
  refine ChernWeil.contMDiffAt_hom_of_chartField fun v => ?_
  have hX := (ChernWeil.contMDiffOn_chartField x₀ v).contMDiffAt
    ((isOpen_extChartAt_source x₀).mem_nhds (mem_extChartAt_source (I := J) x₀))
  refine contMDiffAt_trivial.2 ?_
  have hσ' : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
      (σ : N → EuclideanSpace ℝ (Fin 3)) univ := fun x _ =>
    (contMDiffAt_trivial.1 (contMDiffOn_univ.1 hσ x)).contMDiffWithinAt
  have h1 := Manifold.contMDiffAt_mfderiv_section isOpen_univ (mem_univ x₀) hσ' hX
  exact h1.add ((hθ x₀ v).clm_apply (hσ'.contMDiffAt Filter.univ_mem))

/-- The covariant derivative `d + θ` preserves the metric. -/
theorem isMetricCompatible_productDeriv (hs : ∀ x v, star (θ x v) = -θ x v) :
    CovariantDerivative.IsMetricCompatible
      (⟨productDeriv J θ, isCovariantDerivativeOn_productDeriv⟩ :
        CovariantDerivative J (EuclideanSpace ℝ (Fin 3))
          (Bundle.Trivial N (EuclideanSpace ℝ (Fin 3)))) := by
  refine (CovariantDerivative.isMetricCompatible_iff _).2 fun {x X σ τ} hX hσ hτ => ?_
  have h1 := inner_add_inner_of_skew (hs x (X x)) (σ x) (τ x)
  refine (mvfderiv_inner (mdifferentiableAt_trivial.1 hσ) (mdifferentiableAt_trivial.1 hτ)
    _).trans ?_
  refine Eq.trans ?_ (congrArg₂ (· + ·)
    (inner_add_left (𝕜 := ℝ) (mvfderiv J (σ : N → EuclideanSpace ℝ (Fin 3)) x (X x))
      (θ x (X x) (σ x)) (τ x))
    (inner_add_right (𝕜 := ℝ) (σ x) (mvfderiv J (τ : N → EuclideanSpace ℝ (Fin 3)) x (X x))
      (θ x (X x) (τ x)))).symm
  rw [add_add_add_comm, h1, add_zero]

variable (J θ) in
/-- The product bundle with the connection `d + θ`. -/
def product [FiniteDimensional ℝ E] (hθ : IsSmoothForm J θ) (hs : ∀ x v, star (θ x v) = -θ x v) :
    SO3Connection J N where
  Fibre := Bundle.Trivial N (EuclideanSpace ℝ (Fin 3))
  orientation _ := standardOrientation
  exists_frame _ := ⟨fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)),
    Filter.Eventually.of_forall fun _ =>
    ⟨fun _ => contMDiffAt_trivial.2 contMDiffAt_const, by
      rw [LinearIsometryEquiv.toLinearEquiv_refl, Orientation.map_refl]
      rfl⟩⟩
  cov := ⟨productDeriv J θ, isCovariantDerivativeOn_productDeriv⟩
  contMDiff_cov := contMDiff_productDeriv hθ
  isMetricCompatible := isMetricCompatible_productDeriv hs

variable {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N' : Type*} [TopologicalSpace N'] [ChartedSpace H' N']
  [IsManifold J' ∞ N'] {V : SO3Connection J' N'} [FiniteDimensional ℝ E] {hθ : IsSmoothForm J θ}
  {hs : ∀ x v, star (θ x v) = -θ x v} {f : N → N'}
  {Φ : ∀ x, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre (f x)} {x : N}

/-- A product bundle is a pull-back if the frames pull back. -/
theorem pullsBackAt_product_of_frame (hf : ContMDiffAt J J' ∞ f x)
    {e : ∀ q, EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] V.Fibre q}
    (he : ∀ u, V.SmoothAt (fun q => e q u) (f x))
    (h : ∀ u, ContMDiffAt J 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => (Φ y).symm (e (f y) u)) x ∧
      ∀ v, Φ x (mvfderiv J (fun y => (Φ y).symm (e (f y) u)) x v +
        θ x v ((Φ x).symm (e (f x) u))) = V.cov (fun q => e q u) (f x) (mfderiv J J' f x v)) :
    (product J θ hθ hs).PullsBackAt V f Φ x :=
  PullsBackAt.of_frame hf he fun u => ⟨contMDiffAt_trivial.2 (h u).1, (h u).2⟩

end Product

section Chart

variable {n : ℕ} {D : TopologicalSpace.Opens (Coord n)} {B : Coord n → Fin n → End3}

/-- The one-form with the components `B`. -/
def formOf (B : Coord n → Fin n → End3) (x : Coord n) : Coord n →L[ℝ] End3 :=
  ∑ μ, (EuclideanSpace.proj μ : Coord n →L[ℝ] ℝ).smulRight (B x μ)

/-- The values of the form. -/
theorem formOf_apply (B : Coord n → Fin n → End3) (x v : Coord n) :
    formOf B x v = ∑ μ, v μ • B x μ := by
  rw [formOf, _root_.sum_apply]
  rfl

/-- The components of the form. -/
theorem formOf_single (B : Coord n → Fin n → End3) (x : Coord n) (μ : Fin n) :
    formOf B x (EuclideanSpace.single μ 1) = B x μ := by
  rw [formOf_apply, Finset.sum_eq_single μ (fun ν _ h => ?_) (by simp)]
  · simp
  · rw [show (EuclideanSpace.single μ (1 : ℝ) : Coord n) ν = 0 by simp [h]]
    exact zero_smul ℝ (B x ν)

/-- The form is skew if its components are. -/
theorem star_formOf (hs : ∀ x μ, star (B x μ) = -B x μ) (x v : Coord n) :
    star (formOf B x v) = -formOf B x v := by
  rw [formOf_apply, ← Finset.sum_neg_distrib]
  refine (map_sum (starL' ℝ : End3 ≃L[ℝ] End3) _ _).trans (Finset.sum_congr rfl fun μ _ => ?_)
  refine (map_smul (starL' ℝ : End3 ≃L[ℝ] End3) (v μ) (B x μ)).trans ?_
  exact (congrArg (v μ • ·) (hs x μ)).trans (smul_neg _ _)

/-- On an open set of Euclidean space the constant fields are constant in the charts. -/
theorem chartField_opens (x y : D) (v : Coord n) :
    ChernWeil.chartField 𝓘(ℝ, Coord n) x v y = v := by
  have h : tangentCoordChange 𝓘(ℝ, Coord n) y x y v = v := by
    rw [Manifold.tangentCoordChange_opens, tangentCoordChange,
      TangentBundle.coordChange_model_space]
    rfl
  have hs (z : D) : y ∈ (extChartAt 𝓘(ℝ, Coord n) z).source := by
    rw [extChartAt_source, TopologicalSpace.Opens.chartAt_eq,
      OpenPartialHomeomorph.subtypeRestr_source]
    exact mem_univ _
  calc tangentCoordChange 𝓘(ℝ, Coord n) x y y v
      = tangentCoordChange 𝓘(ℝ, Coord n) x y y (tangentCoordChange 𝓘(ℝ, Coord n) y x y v) := by
        rw [h]
    _ = v := (tangentCoordChange_comp ⟨⟨hs y, hs x⟩, hs y⟩).trans (tangentCoordChange_self (hs y))

/-- The form is smooth if its components are. -/
theorem isSmoothForm_formOf (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) D) :
    IsSmoothForm 𝓘(ℝ, Coord n) fun x : D => formOf B x := fun x v => by
  simp only [chartField_opens]
  have h : ContDiffOn ℝ ∞ (fun y => formOf B y v) D := by
    simp only [formOf_apply]
    exact ContDiffOn.sum fun μ _ => (hB μ).const_smul (v μ)
  exact ((h.contDiffAt (D.isOpen.mem_nhds x.2)).contMDiffAt).comp x (contMDiff_subtype_val x)

variable (D) in
/-- The product bundle over an open set of Euclidean space with the connection `d + B`. -/
def chartProduct (B : Coord n → Fin n → End3) (hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) D)
    (hs : ∀ x μ, star (B x μ) = -B x μ) : SO3Connection 𝓘(ℝ, Coord n) D :=
  product 𝓘(ℝ, Coord n) (fun x : D => formOf B x) (isSmoothForm_formOf hB)
    fun x v => star_formOf hs x v

variable {D' : TopologicalSpace.Opens (Coord n)} {a : D → D'} {ψ : Coord n → Coord n} {x : D}

/-- Smooth maps between open sets of Euclidean space. -/
theorem contMDiffAt_opens (ha : ∀ y : D, (a y : Coord n) = ψ y) (hψ : ContDiffAt ℝ ∞ ψ x) :
    ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ a x :=
  (ContMDiffAt.subtypeVal_comp_iff D' a x).1 ((hψ.contMDiffAt.comp x
    (contMDiff_subtype_val x)).congr_of_eventuallyEq (Filter.Eventually.of_forall ha))

/-- The derivative of a function on an open set of Euclidean space. -/
theorem mvfderiv_opens {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {c : Coord n → F}
    (hc : ContDiffAt ℝ ∞ c x) (v : Coord n) :
    mvfderiv 𝓘(ℝ, Coord n) (fun y : D => c y) x v = fderiv ℝ c x v := by
  have h := (hc.differentiableAt (by simp)).hasFDerivAt.hasMFDerivAt.comp x
    ((contMDiff_subtype_val (I := 𝓘(ℝ, Coord n)) (n := ∞) x).mdifferentiableAt
      (by simp)).hasMFDerivAt
  refine (DFunLike.congr_fun h.mfderiv v).trans (congrArg (fderiv ℝ c x) ?_)
  exact DFunLike.congr_fun (Manifold.mfderiv_opens_subtype_val (I := 𝓘(ℝ, Coord n)) D x) v

/-- The derivative of a map between open sets of Euclidean space. -/
theorem mfderiv_opens (ha : ∀ y : D, (a y : Coord n) = ψ y) (hψ : ContDiffAt ℝ ∞ ψ x)
    (v : Coord n) : mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) a x v = fderiv ℝ ψ x v := by
  rw [← mvfderiv_opens hψ, ← funext ha]
  have h := ((contMDiff_subtype_val (I := 𝓘(ℝ, Coord n)) (n := ∞) (a x)).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp x
      ((contMDiffAt_opens ha hψ).mdifferentiableAt (by simp)).hasMFDerivAt
  refine Eq.trans ?_ (DFunLike.congr_fun h.mfderiv v).symm
  exact (DFunLike.congr_fun
    (Manifold.mfderiv_opens_subtype_val (I := 𝓘(ℝ, Coord n)) D' (a x)) _).symm

variable {B' : Coord n → Fin n → End3} {hB : ∀ μ, ContDiffOn ℝ ∞ (fun x => B x μ) D}
  {hs : ∀ x μ, star (B x μ) = -B x μ} {hB' : ∀ μ, ContDiffOn ℝ ∞ (fun x => B' x μ) D'}
  {hs' : ∀ x μ, star (B' x μ) = -B' x μ}
  {G : D → EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}

/-- When a change of frames of product bundles respects the connections. -/
theorem pullsBackAt_chartProduct_iff (ha : ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) ∞ a x) :
    (chartProduct D B hB hs).PullsBackAt (chartProduct D' B' hB' hs') a G x ↔
      ∀ u, ContMDiffAt 𝓘(ℝ, Coord n) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (fun y => (G y).symm u) x ∧
        ∀ v : Coord n, G x (mvfderiv 𝓘(ℝ, Coord n) (fun y => (G y).symm u) x v +
          formOf B x v ((G x).symm u)) =
            formOf B' (a x) (mfderiv 𝓘(ℝ, Coord n) 𝓘(ℝ, Coord n) a x v) u := by
  have h1 (u : EuclideanSpace ℝ (Fin 3)) (v : Coord n) :
      (chartProduct D' B' hB' hs').cov (fun _ => u) (a x) v =
      formOf B' (a x) v u :=
    (congrArg (· + _) (mvfderiv_const_apply u (a x) v)).trans (zero_add _)
  constructor
  · intro h u
    obtain ⟨h2, h3⟩ := h (fun _ => u) (contMDiffAt_trivial.2 contMDiffAt_const)
    exact ⟨contMDiffAt_trivial.1 h2, fun v => (h3 v).trans (h1 u _)⟩
  · intro h
    exact pullsBackAt_product_of_frame (V := chartProduct D' B' hB' hs') ha
      (e := fun _ => LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)))
      (fun u => contMDiffAt_trivial.2 contMDiffAt_const) fun u => ⟨(h u).1, fun v =>
        ((h u).2 v).trans (h1 u _).symm⟩

end Chart

/-- An isometry that keeps the orientation is a rotation. -/
theorem isRotation_of_map_eq (T : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (h : Orientation.map (Fin 3) T.toLinearEquiv standardOrientation = standardOrientation) :
    IsRotation (T : End3) := by
  have h1 : star (T : End3) * (T : End3) = 1 := by
    rw [ContinuousLinearMap.star_eq_adjoint, LinearIsometryEquiv.adjoint_eq_symm]
    ext v k
    simp
  refine ⟨h1, ?_⟩
  have h2 := (Orientation.map_eq_iff_det_pos standardOrientation T.toLinearEquiv (by simp)).1 h
  have h3 := T.toLinearIsometry.normDet_eq_one
  rw [LinearMap.normDet_eq_abs_det] at h3
  exact (abs_of_pos h2).symm.trans h3

end InstantonWeb.SO3Connection

end
