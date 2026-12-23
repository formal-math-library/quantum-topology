/-
Maps which differ along the gradient of a function act equally on vanishing cycles.
-/
import Canon.Lemmas.FurtherNotions.ChartChains.Potential
import Canon.Lemmas.FurtherNotions.ChartMonodromy.AutomorphismCycles
import Canon.Lemmas.FurtherNotions.ChartMonodromy.GradientFamilies
import Canon.Lemmas.FurtherNotions.PerverseFamilies.SymplecticFamilies

/-!
# Maps which differ along the gradient

Two maps between functions with parameters which differ along the gradient induce the same map of
vanishing cycles near a critical point.
-/

noncomputable section

namespace FurtherNotions.ChartMonodromy

/-!
### Local isomorphisms which differ along the gradient

Two local isomorphisms of a complex space whose difference is a matrix times the gradient of a
function `f` differ by a map `q ↦ q + M q ∇f(q)`.  The same holds for maps of some of the
coordinates which depend on the others as parameters, with the partial derivatives in the
coordinates.

#### Main definitions

* `FurtherNotions.ChartMonodromy.parameterMap`: a map of the coordinates which depends on parameters, as
  a map of the whole space.

#### Main results

* `FurtherNotions.ChartMonodromy.exists_comparison`: local isomorphisms without parameters.
* `FurtherNotions.ChartMonodromy.exists_comparison_parameters`: local isomorphisms with parameters.
* `FurtherNotions.ChartMonodromy.eventually_fderiv_eq_zero`: a function with parameters which comes from
  a function without parameters is critical in the parameters at its critical points.
-/

section GradientComparison

open Set Filter Topology Matrix FurtherTheory.LagrangianFloer

open scoped Matrix.Norms.Operator

variable {n : ℕ} {f : Coord n → ℂ} {x : Coord n}

/-- The difference of the values of a holomorphic map is a matrix times the difference of the
points. -/
theorem exists_hadamard {Ψ : Coord n → Coord n} (hΨ : AnalyticAt ℂ Ψ x) :
    ∃ J : Coord n × Coord n → Matrix (Fin n) (Fin n) ℂ, AnalyticAt ℂ J (x, 0) ∧
      fderiv ℂ Ψ x = LinearMap.toContinuousLinearMap (J (x, 0)).toLin' ∧
      ∀ᶠ w in 𝓝 (x, 0), Ψ (w.1 + w.2) = Ψ w.1 + J w *ᵥ w.2 := by
  have hi : ∀ i, AnalyticAt ℂ (fun q => Ψ q i) x := analyticAt_pi_iff.1 hΨ
  choose R hR hR0 hRe using fun i => exists_taylor (hi i)
  let J : Coord n × Coord n → Fin n → Fin n → ℂ := fun w i =>
    differential (fun q => Ψ q i) w.1 + R i w *ᵥ w.2
  have hJ : AnalyticAt ℂ J (x, 0) := analyticAt_pi_iff.2 fun i =>
    ((analyticAt_differential (hi i)).comp_of_eq analyticAt_fst rfl).add
      (analyticAt_mulVec (hR i) analyticAt_snd)
  refine ⟨fun w => of (J w), analyticAt_of hJ, ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v => funext fun i => ?_
    have h := (hasFDerivAt_pi'.1 hΨ.differentiableAt.hasFDerivAt i).fderiv
    change fderiv ℂ Ψ x v i = (of (J (x, 0)) *ᵥ v) i
    rw [show fderiv ℂ Ψ x v i = fderiv ℂ (fun q => Ψ q i) x v by rw [h]; rfl, apply_eq_dotProduct]
    change _ = J (x, 0) i ⬝ᵥ v
    simp only [J, mulVec_zero, add_zero]
    rfl
  · filter_upwards [eventually_all.2 hRe] with w hw
    funext i
    have h : (J w i) ⬝ᵥ w.2 = differential (fun q => Ψ q i) w.1 ⬝ᵥ w.2 + w.2 ⬝ᵥ R i w *ᵥ w.2 := by
      rw [add_dotProduct, dotProduct_comm w.2]
    exact ((hw i).2.trans (add_assoc _ _ _)).trans (congrArg (Ψ w.1 i + ·) h.symm)

/-- **Local isomorphisms which differ along the gradient** of a function differ by a map that moves
the points along the gradient. -/
theorem exists_comparison (hf : AnalyticAt ℂ f x) (hx : differential f x = 0)
    {Ψ₀ Ψ₁ : Coord n → Coord n} (h₀ : AnalyticAt ℂ Ψ₀ x) (hdet : (fderiv ℂ Ψ₀ x).det ≠ 0)
    {C : Coord n → Fin n → Fin n → ℂ} (hC : AnalyticAt ℂ C x)
    (h : ∀ᶠ q in 𝓝 x, Ψ₁ q = Ψ₀ q + of (C q) *ᵥ differential f q) :
    ∃ M : Coord n → Fin n → Fin n → ℂ, AnalyticAt ℂ M x ∧
      (∀ᶠ q in 𝓝 x, Ψ₁ q = Ψ₀ (q + of (M q) *ᵥ differential f q)) ∧
      (fderiv ℂ Ψ₀ x).det * (fderiv ℂ (fun q => q + of (M q) *ᵥ differential f q) x).det =
        (fderiv ℂ Ψ₁ x).det := by
  have := FiniteDimensional.complete ℂ (Matrix (Fin n) (Fin n) ℂ)
  obtain ⟨J, hJ, hJx, hJe⟩ := exists_hadamard h₀
  have hi : HasFDerivAt Ψ₀ (((fderiv ℂ Ψ₀ x).toContinuousLinearEquivOfDetNeZero hdet :
      Coord n ≃L[ℂ] Coord n) : Coord n →L[ℂ] Coord n) x :=
    h₀.differentiableAt.hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v => rfl)
  obtain ⟨e, h₁, -, h₂, -, h₃, -⟩ :=
    FarTopology.SkeinFloer.exists_biholomorphism h₀ hi univ_mem
  have h₀₁ : Ψ₁ x = Ψ₀ x := by
    rw [h.self_of_nhds, hx, mulVec_zero, add_zero]
  have hΨ₁ : AnalyticAt ℂ Ψ₁ x := AnalyticAt.congr (h₀.add (analyticAt_mulVec (analyticAt_of hC)
    (analyticAt_differential hf))) (h.mono fun q hq => hq.symm)
  have hxt : Ψ₁ x ∈ e.target := by
    rw [h₀₁, ← h₂]
    exact e.map_source h₁
  let δ : Coord n → Coord n := fun q => e.symm (Ψ₁ q) - q
  have hδ : AnalyticAt ℂ δ x := ((h₃ _ hxt).comp hΨ₁).sub analyticAt_id
  have hδx : δ x = 0 := by
    change e.symm (Ψ₁ x) - x = 0
    rw [h₀₁, ← h₂, e.left_inv h₁, sub_self]
  let K : Coord n → Matrix (Fin n) (Fin n) ℂ := fun q => J (q, δ q)
  have hpair : AnalyticAt ℂ (fun q => (q, δ q)) x := analyticAt_id.prod hδ
  have hpx : (x, δ x) = (x, 0) := by rw [hδx]
  have hK : AnalyticAt ℂ K x := hJ.comp_of_eq hpair hpx
  have hKx : (K x).det ≠ 0 := by
    have hKJ : K x = J (x, 0) := congrArg J hpx
    rwa [hKJ, ← LinearMap.det_toLin', ← LinearMap.coe_toContinuousLinearMap (toLin' (J (x, 0))),
      ← hJx]
  have hinv : AnalyticAt ℂ (fun q => (K q)⁻¹) x := by
    obtain ⟨v, hv⟩ := (isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hKx)
    simp only [nonsing_inv_eq_ringInverse]
    exact (analyticAt_inverse (𝕜 := ℂ) v).comp_of_eq hK hv.symm
  let l : Matrix (Fin n) (Fin n) ℂ →L[ℂ] Fin n → Fin n → ℂ :=
    LinearMap.toContinuousLinearMap (ofLinearEquiv ℂ).symm.toLinearMap
  have hMan := (l.analyticAt _).comp (hinv.mul (analyticAt_of hC))
  have hM : ∀ᶠ q in 𝓝 x, Ψ₁ q = Ψ₀ (q + ((K q)⁻¹ * of (C q)) *ᵥ differential f q) := by
    have hJe' := hpx.symm ▸ hJe
    filter_upwards [h, hΨ₁.continuousAt.eventually (e.open_target.eventually_mem hxt),
      hpair.continuousAt.eventually hJe',
      (Continuous.matrix_det continuous_id).continuousAt.comp hK.continuousAt |>.eventually_ne hKx]
      with q h₄ h₅ h₆ h₇
    have h₈ : Ψ₀ (q + δ q) = Ψ₁ q := by
      rw [show q + δ q = e.symm (Ψ₁ q) from add_sub_cancel _ _, ← h₂, e.right_inv h₅]
    have h₉ : K q *ᵥ δ q = of (C q) *ᵥ differential f q :=
      add_left_cancel ((h₆.symm.trans h₈).trans h₄)
    rw [← mulVec_mulVec, ← h₉, mulVec_mulVec,
      nonsing_inv_mul (K q) (isUnit_iff_ne_zero.2 h₇), one_mulVec, h₈]
  refine ⟨_, hMan, hM, ?_⟩
  have hφ := hasFDerivAt_add_mulVec hf hx (analyticAt_of hMan)
  have hx' : HasFDerivAt Ψ₀ (fderiv ℂ Ψ₀ x) (x + of ((l ∘ fun q => (K q)⁻¹ * of (C q)) x) *ᵥ
      differential f x) := by
    rw [hx, mulVec_zero, add_zero]
    exact h₀.differentiableAt.hasFDerivAt
  have h₁₀ := ((hx'.comp x hφ).congr_of_eventuallyEq hM).fderiv
  rw [h₁₀, hφ.fderiv]
  exact (LinearMap.det_comp _ _).symm

/-- The determinant of a map of a product over the first factor. -/
theorem det_eq_of_fst {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W] (D : V × W →ₗ[ℂ] V × W)
    (hD : ∀ p, (D p).1 = p.1) :
    LinearMap.det D = LinearMap.det (LinearMap.snd ℂ V W ∘ₗ D ∘ₗ LinearMap.inr ℂ V W) := by
  let b := Module.finBasis ℂ V
  let b' := Module.finBasis ℂ W
  have h : LinearMap.toMatrix (b.prod b') (b.prod b') D = fromBlocks 1 0
      (LinearMap.toMatrix b b' (LinearMap.snd ℂ V W ∘ₗ D ∘ₗ LinearMap.inl ℂ V W))
      (LinearMap.toMatrix b' b' (LinearMap.snd ℂ V W ∘ₗ D ∘ₗ LinearMap.inr ℂ V W)) := by
    ext (i | i) (j | j) <;>
      simp [LinearMap.toMatrix_apply, hD, one_apply, Finsupp.single_apply, eq_comm]
  rw [← LinearMap.det_toMatrix (b.prod b'), h, det_fromBlocks_zero₁₂, det_one, one_mul,
    LinearMap.det_toMatrix]

section Parameters

variable {d N : ℕ} (ε : (Coord d × Coord n) ≃L[ℂ] Coord N) {F : Coord d × Coord n → ℂ}
  {z : Coord d × Coord n}

/-- A map of the coordinates which depends on parameters, as a map of the whole space, in linear
coordinates. -/
def parameterMap (ψ : Coord d × Coord n → Coord n) (y : Coord N) : Coord N :=
  ε ((ε.symm y).1, ψ (ε.symm y))

/-- The derivative of a map that depends on parameters, as a map of the whole space. -/
theorem hasFDerivAt_parameterMap {ψ : Coord d × Coord n → Coord n} (h : AnalyticAt ℂ ψ z) :
    HasFDerivAt (parameterMap ε ψ) ((ε : _ →L[ℂ] Coord N).comp
      (((ContinuousLinearMap.fst ℂ _ _).prod (fderiv ℂ ψ z)).comp (ε.symm : Coord N →L[ℂ] _)))
        (ε z) := by
  have h₁ : HasFDerivAt (fun w => (w.1, ψ w)) ((ContinuousLinearMap.fst ℂ _ _).prod (fderiv ℂ ψ z))
      (ε.symm (ε z)) := by
    rw [ε.symm_apply_apply]
    exact hasFDerivAt_fst.prodMk h.differentiableAt.hasFDerivAt
  exact ε.hasFDerivAt.comp (ε z) (h₁.comp (ε z) ε.symm.hasFDerivAt)

/-- The derivative of a map that depends on parameters has the determinant of the derivative for
fixed parameters. -/
theorem det_parameterMap {ψ : Coord d × Coord n → Coord n} (h : AnalyticAt ℂ ψ z) :
    (fderiv ℂ (parameterMap ε ψ) (ε z)).det = (fderiv ℂ (fun q => ψ (z.1, q)) z.2).det := by
  have h₁ : fderiv ℂ (fun q => ψ (z.1, q)) z.2 =
      (fderiv ℂ ψ z).comp (ContinuousLinearMap.inr ℂ _ _) :=
    (h.differentiableAt.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  rw [(hasFDerivAt_parameterMap ε h).fderiv, h₁]
  refine (LinearMap.det_conj ((ContinuousLinearMap.fst ℂ _ _).prod (fderiv ℂ ψ z)).toLinearMap
    ε.toLinearEquiv).trans (det_eq_of_fst _ fun p => rfl)

/-- The gradient in the coordinates, from that of the function on the whole space. -/
theorem gradient_eq_mulVec : PerverseFamilies.gradient F z =
    (LinearMap.toMatrix' (ε.toLinearMap ∘ₗ LinearMap.inr ℂ (Coord d) (Coord n)))ᵀ *ᵥ
      differential (F ∘ ε.symm) (ε z) := by
  funext j
  have h : fderiv ℂ (F ∘ ε.symm) (ε z) = (fderiv ℂ F z).comp (ε.symm : Coord N →L[ℂ] _) := by
    rw [ε.symm.comp_right_fderiv, ε.symm_apply_apply]
  have h₁ : fderiv ℂ (F ∘ ε.symm) (ε z) (ε (0, Pi.single j 1)) =
      fderiv ℂ F z (0, Pi.single j 1) := by
    rw [h]
    exact congrArg (fderiv ℂ F z) (ε.symm_apply_apply _)
  rw [mulVec_transpose]
  refine h₁.symm.trans ((apply_eq_dotProduct _ _).trans ?_)
  refine congrArg (_ ⬝ᵥ ·) (funext fun i => ?_)
  rw [LinearMap.toMatrix'_apply]
  rfl

/-- **Local isomorphisms which depend on parameters** and differ along the gradient differ by a map
that moves the points along the gradient of the function on the whole space. -/
theorem exists_comparison_parameters (hF : AnalyticAt ℂ F z) (hz : fderiv ℂ F z = 0)
    {ψ₀ ψ₁ : Coord d × Coord n → Coord n} (h₀ : AnalyticAt ℂ ψ₀ z)
    (hdet : (fderiv ℂ (fun q => ψ₀ (z.1, q)) z.2).det ≠ 0)
    {C : Coord d × Coord n → Fin n → Fin n → ℂ} (hC : AnalyticAt ℂ C z)
    (h : ∀ᶠ w in 𝓝 z, ψ₁ w = ψ₀ w + of (C w) *ᵥ PerverseFamilies.gradient F w) :
    ∃ M : Coord N → Fin N → Fin N → ℂ, AnalyticAt ℂ M (ε z) ∧
      (∀ᶠ w in 𝓝 z, ∃ w', ε w' = ε w + of (M (ε w)) *ᵥ differential (F ∘ ε.symm) (ε w) ∧
        w'.1 = w.1 ∧ ψ₀ w' = ψ₁ w) ∧
      (fderiv ℂ (fun q => ψ₀ (z.1, q)) z.2).det *
          (fderiv ℂ (fun y => y + of (M y) *ᵥ differential (F ∘ ε.symm) y) (ε z)).det =
        (fderiv ℂ (fun q => ψ₁ (z.1, q)) z.2).det := by
  let E := LinearMap.toMatrix' (ε.toLinearMap ∘ₗ LinearMap.inr ℂ (Coord d) (Coord n))
  let L : (Fin n → Fin n → ℂ) →L[ℂ] Fin N → Fin N → ℂ := LinearMap.toContinuousLinearMap
    { toFun := fun X => of.symm (E * of X * Eᵀ)
      map_add' := fun X Y => by
        change E * (of X + of Y) * Eᵀ = E * of X * Eᵀ + E * of Y * Eᵀ
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun a X => by
        change E * (a • of X) * Eᵀ = a • (E * of X * Eᵀ)
        rw [Matrix.mul_smul, Matrix.smul_mul] }
  have hε : ε.symm (ε z) = z := ε.symm_apply_apply z
  have hεan : AnalyticAt ℂ (ε.symm : Coord N → Coord d × Coord n) (ε z) :=
    (ε.symm : Coord N →L[ℂ] Coord d × Coord n).analyticAt _
  have hF' : AnalyticAt ℂ (F ∘ ε.symm) (ε z) := hF.comp_of_eq hεan hε
  have hz' : differential (F ∘ ε.symm) (ε z) = 0 := funext fun i => by
    rw [differential, ε.symm.comp_right_fderiv, hε, hz]
    rfl
  let l : (Coord d × Coord n) →L[ℂ] Coord N := ε
  have hΨ : ∀ {ψ : Coord d × Coord n → Coord n}, AnalyticAt ℂ ψ z →
      AnalyticAt ℂ (parameterMap ε ψ) (ε z) := fun {ψ} hψ =>
    (l.analyticAt _).comp (f := fun y => ((ε.symm y).1, ψ (ε.symm y)))
      ((analyticAt_fst.comp hεan).prod (hψ.comp_of_eq hεan hε))
  have hψ₁ : AnalyticAt ℂ ψ₁ z := (h₀.add (analyticAt_mulVec (analyticAt_of hC)
    (PerverseFamilies.analyticAt_gradient hF))).congr (h.mono fun w hw => hw.symm)
  obtain ⟨M, hM, hMe, hMdet⟩ := exists_comparison (Ψ₁ := parameterMap ε ψ₁) hF' hz' (hΨ h₀)
    (by rwa [det_parameterMap ε h₀]) (C := fun y => L (C (ε.symm y)))
    ((L.analyticAt _).comp (hC.comp_of_eq hεan hε)) (by
      have hε' : Tendsto ε.symm (𝓝 (ε z)) (𝓝 z) := by
        simpa only [hε] using ε.symm.continuous.tendsto (ε z)
      filter_upwards [hε'.eventually h] with y hy
      have h₁ := gradient_eq_mulVec ε (F := F) (z := ε.symm y)
      rw [ε.apply_symm_apply] at h₁
      have h₂ : ∀ b, E *ᵥ b = ε (0, b) := fun b => LinearMap.toMatrix'_mulVec _ _
      have h₃ : of (L (C (ε.symm y))) = E * of (C (ε.symm y)) * Eᵀ := rfl
      rw [h₃, ← mulVec_mulVec, ← h₁, ← mulVec_mulVec, h₂]
      simp only [parameterMap]
      rw [hy, ← map_add, Prod.mk_add_mk, add_zero])
  rw [det_parameterMap ε h₀, det_parameterMap ε hψ₁] at hMdet
  refine ⟨M, hM, ?_, hMdet⟩
  filter_upwards [(ε.continuous.tendsto z).eventually hMe] with w hw
  refine ⟨ε.symm (ε w + of (M (ε w)) *ᵥ differential (F ∘ ε.symm) (ε w)), ε.apply_symm_apply _, ?_⟩
  have h' := ε.injective hw
  rw [ε.symm_apply_apply] at h'
  exact ⟨(congrArg Prod.fst h').symm, (congrArg Prod.snd h').symm⟩

omit ε in
/-- A function with parameters which is the pull back of a function without parameters is critical
in all variables where it is critical in the coordinates. -/
theorem eventually_fderiv_eq_zero {ψ : Coord d × Coord n → Coord n} (hf : AnalyticAt ℂ f (ψ z))
    (hψ : AnalyticAt ℂ ψ z) (hdet : (fderiv ℂ (fun q => ψ (z.1, q)) z.2).det ≠ 0)
    (h : ∀ᶠ w in 𝓝 z, F w = f (ψ w)) :
    ∀ᶠ w in 𝓝 z, PerverseFamilies.gradient F w = 0 → fderiv ℂ F w = 0 := by
  have h₁ : fderiv ℂ (fun q => ψ (z.1, q)) z.2 =
      (fderiv ℂ ψ z).comp (ContinuousLinearMap.inr ℂ _ _) :=
    (hψ.differentiableAt.hasFDerivAt.comp z.2 (hasFDerivAt_prodMk_right z.1 z.2)).fderiv
  have h₂ : ∀ᶠ w in 𝓝 z, ((fderiv ℂ ψ w).comp (ContinuousLinearMap.inr ℂ _ _)).det ≠ 0 := by
    refine ContinuousAt.eventually_ne ?_ (by rwa [← h₁])
    exact ContinuousLinearMap.continuous_det.continuousAt.comp
      (hψ.fderiv.continuousAt.clm_comp continuousAt_const)
  have h' : F =ᶠ[𝓝 z] fun w => f (ψ w) := h
  filter_upwards [h₂, h'.fderiv (𝕜 := ℂ), hψ.eventually_analyticAt,
    hψ.continuousAt.eventually hf.eventually_analyticAt] with w h₃ h₄ h₅ h₆ h₇
  have h₈ : fderiv ℂ F w = (fderiv ℂ f (ψ w)).comp (fderiv ℂ ψ w) :=
    h₄.trans (fderiv_comp w h₆.differentiableAt h₅.differentiableAt)
  have h₉ : fderiv ℂ f (ψ w) = 0 := ContinuousLinearMap.ext fun v => by
    let D := ((fderiv ℂ ψ w).comp
      (ContinuousLinearMap.inr ℂ _ _)).toContinuousLinearEquivOfDetNeZero h₃
    have h₁₀ := PerverseFamilies.fderiv_apply_eq_sum (F := F) w (D.symm v)
    rw [h₇, h₈] at h₁₀
    simpa using (congrArg (fderiv ℂ f (ψ w)) (D.apply_symm_apply v)).symm.trans h₁₀
  rw [h₈, h₉, ContinuousLinearMap.zero_comp]

end Parameters

end GradientComparison

/-!
### The determinant of a change of coordinates between charts

A symplectic map of `T*ℂⁿ` which keeps the zero section and takes the graph of the differential of a
function `f₂` to that of a function `f₁` changes the coordinates of the points of both.  Let `ψ` be
an equivalence of the two functions which agrees with the first change of coordinates modulo the
partial derivatives of `f₂`.  At a critical point the square of the determinant of `ψ` is the
product of the determinants of the two changes of coordinates.

#### Main results

* `FurtherNotions.ChartMonodromy.det_sq_eq`: the statement for the derivatives.
* `FurtherNotions.ChartMonodromy.det_fderiv_sq_eq`: the statement for the maps.
-/

section HessianDeterminant

open Filter Topology Matrix FurtherTheory.LagrangianFloer
open scoped Matrix.Norms.Operator

variable {n : ℕ}

section Matrix

variable {H H₁ G K P A E : Matrix (Fin n) (Fin n) ℂ}

/-- If the form of `H (1 + s H)` becomes that of `H` along `1 + a H`, the determinant of `1 + s H`
is inverse to the square of that of `1 + a H`. -/
theorem det_sq_eq_of_isometry {a s : Matrix (Fin n) (Fin n) ℂ} (hH : Hᵀ = H)
    (h : (1 + a * H)ᵀ * (H * (1 + s * H)) * (1 + a * H) = H) :
    (1 + a * H).det ^ 2 * (1 + s * H).det = 1 := by
  obtain ⟨r, _, _, L, h₁, h₂⟩ := exists_orthonormal_rows hH
  have h₃ : H * (1 + s * H) * Lᵀ * L * H = H * (1 + s * H) := by
    calc _ = H * Lᵀ * L * H + H * s * (H * Lᵀ * L * H) := by
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.mul_assoc]
      _ = _ := by rw [h₂, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
  have h₄ : (L * H * (1 + a * H) * Lᵀ)ᵀ * (L * H * (1 + s * H) * Lᵀ) * (L * H * (1 + a * H) * Lᵀ) =
      1 := by
    calc _ = L * (1 + a * H)ᵀ * (H * Lᵀ * L * H) * (1 + s * H) * Lᵀ * L * H * (1 + a * H) * Lᵀ := by
          simp only [transpose_mul, transpose_transpose, hH, Matrix.mul_assoc]
      _ = L * (1 + a * H)ᵀ * (H * (1 + s * H) * Lᵀ * L * H) * (1 + a * H) * Lᵀ := by
          rw [h₂]; simp only [Matrix.mul_assoc]
      _ = L * ((1 + a * H)ᵀ * (H * (1 + s * H)) * (1 + a * H)) * Lᵀ := by
          rw [h₃]; simp only [Matrix.mul_assoc]
      _ = 1 := by rw [h, h₁]
  have h₅ := congrArg det h₄
  rw [det_mul, det_mul, det_transpose, det_one, det_quotient h₁ h₂, det_quotient h₁ h₂] at h₅
  rw [← h₅]
  ring

/-- Two charts along a Lagrangian have the Hessians `H` and `H₁`, and the change of coordinates from
the first to the second one is `G` on the first Lagrangian and `K` on the second one.  If `P` is an
equivalence of the functions which agrees with `G` modulo the gradient, then the square of its
determinant is `G.det * K.det`. -/
theorem det_sq_eq (hH : Hᵀ = H) (hG : G.det ≠ 0) (hK : K.det ≠ 0) (h₁ : P = G + A * H)
    (h₂ : K = G + E * H) (h₃ : Pᵀ * H₁ * P = H) (h₄ : Gᵀ * H₁ * K = H) :
    P.det ^ 2 = G.det * K.det := by
  have hG' := isUnit_iff_ne_zero.2 hG
  have hK' := isUnit_iff_ne_zero.2 hK
  have e₁ : P = G * (1 + G⁻¹ * A * H) := by
    rw [h₁, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hG']
  have e₂ : K = G * (1 + G⁻¹ * E * H) := by
    rw [h₂, Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hG']
  have e₃ : K⁻¹ * G = 1 + -(K⁻¹ * E) * H := by
    have : K⁻¹ * K = K⁻¹ * G + K⁻¹ * E * H := by
      nth_rw 2 [h₂]
      rw [Matrix.mul_add, Matrix.mul_assoc]
    rw [nonsing_inv_mul _ hK'] at this
    rw [Matrix.neg_mul, ← sub_eq_add_neg, this, add_sub_cancel_right]
  have e₄ : Gᵀ * H₁ * G = H * (1 + -(K⁻¹ * E) * H) := by
    rw [← e₃, ← h₄]
    simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ hK']
  have h := det_sq_eq_of_isometry (a := G⁻¹ * A) (s := -(K⁻¹ * E)) hH (by
    rw [← e₄]
    refine Eq.trans ?_ h₃
    rw [e₁, transpose_mul]
    simp only [Matrix.mul_assoc])
  rw [← e₃, det_mul, det_nonsing_inv, Ring.inverse_eq_inv'] at h
  have e₅ := congrArg det e₁
  rw [det_mul] at e₅
  rw [e₅, mul_pow]
  field_simp at h
  linear_combination G.det * h

end Matrix

section Calculus

variable {T : Coord n × Coord n → Coord n × Coord n} {f₁ f₂ : Coord n → ℂ} {q : Coord n}

/-- **The determinant of an equivalence of functions** which agrees on the zero section with a
symplectic map modulo the partial derivatives.  The map keeps the zero section and takes the graph
of the differential of `f₂` to that of `f₁`. -/
theorem det_fderiv_sq_eq (hf₁ : AnalyticAt ℂ f₁ (T (q, 0)).1) (hf₂ : AnalyticAt ℂ f₂ q)
    (hq : differential f₂ q = 0) (hT : AnalyticAt ℂ T (q, 0))
    (hform : ∀ u v, canonicalForm (fderiv ℂ T (q, 0) u) (fderiv ℂ T (q, 0) v) = canonicalForm u v)
    (hzero : ∀ᶠ a in 𝓝 q, (T (a, 0)).2 = 0)
    (hgraph : ∀ᶠ a in 𝓝 q, (T (a, differential f₂ a)).2 =
      differential f₁ (T (a, differential f₂ a)).1)
    {A : Coord n → Matrix (Fin n) (Fin n) ℂ} (hA : AnalyticAt ℂ A q) {ψ : Coord n → Coord n}
    (hψ : ∀ᶠ a in 𝓝 q, ψ a = (T (a, 0)).1 + A a *ᵥ differential f₂ a)
    (hfψ : ∀ᶠ a in 𝓝 q, f₁ (ψ a) = f₂ a) :
    (fderiv ℂ (fun a => (T (a, 0)).1) q).det ≠ 0 ∧
      (fderiv ℂ (fun a => (T (a, differential f₂ a)).1) q).det ≠ 0 ∧
        (fderiv ℂ ψ q).det ^ 2 = (fderiv ℂ (fun a => (T (a, 0)).1) q).det *
          (fderiv ℂ (fun a => (T (a, differential f₂ a)).1) q).det := by
  set B := fderiv ℂ T (q, 0) with hB
  have hTB : HasFDerivAt T B (q, 0) := hT.differentiableAt.hasFDerivAt
  set H := hessian f₂ q with hH
  set G : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (ContinuousLinearMap.fst ℂ _ _ ∘L B ∘L
    ContinuousLinearMap.inl ℂ (Coord n) (Coord n)).toLinearMap with hG
  set E : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix' (ContinuousLinearMap.fst ℂ _ _ ∘L B ∘L
    ContinuousLinearMap.inr ℂ (Coord n) (Coord n)).toLinearMap with hE
  have hGv : ∀ v, G *ᵥ v = (B (v, 0)).1 := fun v => by
    rw [hG, LinearMap.toMatrix'_mulVec]
    rfl
  have hEv : ∀ v, E *ᵥ v = (B (0, v)).1 := fun v => by
    rw [hE, LinearMap.toMatrix'_mulVec]
    rfl
  have hinl : HasFDerivAt (fun a : Coord n => (a, (0 : Coord n)))
    (ContinuousLinearMap.inl ℂ (Coord n) (Coord n)) q := hasFDerivAt_prodMk_left q 0
  have hdf := hasFDerivAt_differential hf₂
  have hgr : HasFDerivAt (fun a => (a, differential f₂ a)) ((ContinuousLinearMap.id ℂ _).prod
    (LinearMap.toContinuousLinearMap H.toLin')) q := (hasFDerivAt_id q).prodMk hdf
  have hTB' : HasFDerivAt T B (q, differential f₂ q) := by rwa [hq]
  have h₁ := hTB.comp q hinl
  have h₂ := hTB'.comp q hgr
  -- the three changes of coordinates
  have dG : HasFDerivAt (fun a => (T (a, 0)).1) (LinearMap.toContinuousLinearMap G.toLin') q :=
    h₁.fst.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [toLin'_apply, hGv])
  have dK : HasFDerivAt (fun a => (T (a, differential f₂ a)).1)
      (LinearMap.toContinuousLinearMap (G + E * H).toLin') q :=
    h₂.fst.congr_fderiv (ContinuousLinearMap.ext fun v => by
      change (B (v, H *ᵥ v)).1 = (G + E * H) *ᵥ v
      rw [add_mulVec, ← mulVec_mulVec, hGv, hEv, ← Prod.fst_add, ← map_add, Prod.mk_add_mk,
        add_zero, zero_add])
  have dP : HasFDerivAt ψ (LinearMap.toContinuousLinearMap (G + A q * H).toLin') q := by
    have h := ((mulVecL n).hasFDerivAt.comp q hA.differentiableAt.hasFDerivAt).clm_apply hdf
    refine ((dG.add h).congr_of_eventuallyEq hψ).congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
    simp [hq, mulVecL, toLin'_apply, ← hH]
  have hdet : ∀ M : Matrix (Fin n) (Fin n) ℂ,
      (LinearMap.toContinuousLinearMap M.toLin').det = M.det := fun M => LinearMap.det_toLin' M
  rw [dG.fderiv, dK.fderiv, dP.fderiv, hdet, hdet, hdet]
  -- the images of the zero section and of the graph
  set H₁ := hessian f₁ (T (q, 0)).1 with hH₁
  have hB0 : ∀ v, B (v, 0) = (G *ᵥ v, 0) := fun v => Prod.ext (hGv v).symm <| by
    have h := h₁.snd.unique ((hasFDerivAt_const (0 : Coord n) q).congr_of_eventuallyEq hzero)
    exact congrArg (fun l => l v) h
  have hB1 : ∀ v, B (v, H *ᵥ v) = ((G + E * H) *ᵥ v, H₁ *ᵥ (G + E * H) *ᵥ v) := fun v =>
    Prod.ext (congrArg (fun l => l v) (h₂.fst.unique dK)) <| by
      have h := h₂.snd.unique (((hasFDerivAt_differential (by rwa [hq])).comp q
        dK).congr_of_eventuallyEq hgraph)
      refine (congrArg (fun l => l v) h).trans ?_
      simp only [hq]
      rfl
  have hG0 : G.det ≠ 0 := fun h => by
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 h
    refine hv (congrArg Prod.fst (ChartChains.eq_zero_of_canonicalForm_eq hform
      (u := (v, 0)) ?_))
    rw [hB0, h]
    rfl
  have hK0 : (G + E * H).det ≠ 0 := fun h => by
    obtain ⟨v, hv, h⟩ := exists_mulVec_eq_zero_iff.2 h
    refine hv (congrArg Prod.fst (ChartChains.eq_zero_of_canonicalForm_eq hform
      (u := (v, H *ᵥ v)) ?_))
    rw [hB1, h, mulVec_zero]
    rfl
  have hψq : ψ q = (T (q, 0)).1 := by
    rw [hψ.self_of_nhds, hq, mulVec_zero, add_zero]
  have hq₁ : differential f₁ (T (q, 0)).1 = 0 := by
    have h := hgraph.self_of_nhds
    rw [hq, hzero.self_of_nhds] at h
    exact h.symm
  refine ⟨hG0, hK0, det_sq_eq (H₁ := H₁) (transpose_hessian hf₂) hG0 hK0 rfl rfl
    (transpose_mul_hessian_mul hf₁ hq₁ ?_ hψq dP hfψ) ?_⟩
  · refine AnalyticAt.congr ?_ (hψ.mono fun _ h => h.symm)
    exact (analyticAt_fst.comp (hT.comp (f := fun a => (a, (0 : Coord n)))
      (analyticAt_id.prod analyticAt_const))).add
        (analyticAt_mulVec hA (analyticAt_differential hf₂))
  · refine ext_of_mulVec_single fun i => funext fun j => ?_
    have h := hform (Pi.single j 1, 0) (Pi.single i 1, H *ᵥ Pi.single i 1)
    rw [hB0, hB1, ChartChains.canonicalForm_eq, ChartChains.canonicalForm_eq] at h
    rw [zero_dotProduct, zero_dotProduct, zero_sub, zero_sub, neg_inj, dotProduct_single_one] at h
    dsimp only at h
    rw [← hH, ← h, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single_one, ← mulVec_mulVec,
      ← mulVec_mulVec]

end Calculus

end HessianDeterminant

/-!
### Maps which differ along the gradient act equally on vanishing cycles

Let two maps present a function with parameters as the pull back of the same function without
parameters, both locally invertible in the coordinates.  If they differ by a matrix times the
partial derivatives in the coordinates, they induce the same map of vanishing cycles near a critical
point, provided that their lifts to the double covers differ there by the quotient of their
determinants.

#### Main results

* `FurtherNotions.ChartMonodromy.exists_cyclesMap_eq_of_gradient`: such maps near a critical point.
-/

section GermComparison

open CategoryTheory Set Filter Topology Matrix FurtherTheory.LagrangianFloer
  FurtherNotions.PerverseFamilies

/-- **Maps which differ along the gradient** induce the same map of vanishing cycles near a critical
point, if their lifts to the double covers differ there by the quotient of their determinants. -/
theorem exists_cyclesMap_eq_of_gradient (k : Type) [CommRing k] {A B : Potential} {g₀ g₁ : A ⟶ B}
    {x : B.carrier} (hx : x ∈ B.zeros) {d n : ℕ}
    {e : OpenPartialHomeomorph B.carrier (Coord d × Coord n)} (he : x ∈ e.source)
    {F : Coord d × Coord n → ℂ} (hF : ∀ᶠ u in 𝓝 x, B.function u = F (e u))
    (hZ : ∀ᶠ u in 𝓝 x, u ∈ B.zeros → B.function u = 0 ∧ gradient F (e u) = 0)
    {c : OpenPartialHomeomorph A.carrier (Coord n)} (hc₀ : g₀.map x ∈ c.source)
    (hc₁ : g₁.map x ∈ c.source) {f : Coord n → ℂ} (hf : AnalyticAt ℂ f (c (g₀.map x)))
    (hfc : ∀ᶠ a in 𝓝 (g₀.map x), A.function a = f (c a)) {ψ₀ ψ₁ : Coord d × Coord n → Coord n}
    (h₀ : AnalyticAt ℂ ψ₀ (e x)) (hdet : (fderiv ℂ (fun q => ψ₀ ((e x).1, q)) (e x).2).det ≠ 0)
    (hψ₀ : ∀ᶠ u in 𝓝 x, c (g₀.map u) = ψ₀ (e u)) (hψ₁ : ∀ᶠ u in 𝓝 x, c (g₁.map u) = ψ₁ (e u))
    {C : Coord d × Coord n → Fin n → Fin n → ℂ} (hC : AnalyticAt ℂ C (e x))
    (h : ∀ᶠ w in 𝓝 (e x), ψ₁ w = ψ₀ w + of (C w) *ᵥ gradient F w)
    (hl : ∀ y, B.projection y = x → g₁.lift y =
      if (fderiv ℂ (fun q => ψ₁ ((e x).1, q)) (e x).2).det =
        (fderiv ℂ (fun q => ψ₀ ((e x).1, q)) (e x).2).det then g₀.lift y
          else A.isDoubleCovering.sheetSwap (g₀.lift y)) :
    ∃ O ∈ 𝓝 x, ∀ (C : Potential) (r : B ⟶ C), (∀ u, r.map u ∈ O) →
      Potential.cyclesMap k (g₀ ≫ r) = Potential.cyclesMap k (g₁ ≫ r) := by
  let ε : (Coord d × Coord n) ≃L[ℂ] Coord (d + n) := .ofFinrankEq (by simp)
  have he' : Tendsto e.symm (𝓝 (e x)) (𝓝 x) := e.tendsto_symm he
  have ht := e.open_target.eventually_mem (e.map_source he)
  have hg₀ : Tendsto g₀.map (𝓝 x) (𝓝 (g₀.map x)) := g₀.map.continuous.tendsto x
  have hFψ : ∀ᶠ w in 𝓝 (e x), F w = f (ψ₀ w) := by
    filter_upwards [he'.eventually (hF.and (hψ₀.and (hg₀.eventually hfc))), ht] with w h₁ h₂
    rw [e.right_inv h₂] at h₁
    rw [← h₁.1, ← h₁.2.1, ← h₁.2.2, g₀.function_eq]
  rw [hψ₀.self_of_nhds] at hf
  have hFa : AnalyticAt ℂ F (e x) := (hf.comp h₀).congr (hFψ.mono fun w hw => hw.symm)
  have hcrit := eventually_fderiv_eq_zero hf h₀ hdet hFψ
  have hFx : fderiv ℂ F (e x) = 0 := hcrit.self_of_nhds (hZ.self_of_nhds hx).2
  obtain ⟨M, hM, hMe, hMdet⟩ := exists_comparison_parameters ε hFa hFx h₀ hdet hC h
  have hε : AnalyticAt ℂ (ε.symm : Coord (d + n) → Coord d × Coord n) (ε (e x)) :=
    (ε.symm : Coord (d + n) →L[ℂ] Coord d × Coord n).analyticAt _
  have hF' : AnalyticAt ℂ (F ∘ ε.symm) (ε (e x)) := hFa.comp_of_eq hε (ε.symm_apply_apply _)
  have hd {w} (hw : fderiv ℂ F w = 0) : differential (F ∘ ε.symm) (ε w) = 0 := funext fun i => by
    rw [differential, ε.symm.comp_right_fderiv, ε.symm_apply_apply, hw]
    rfl
  let φ w := ε.symm (ε w + of (M (ε w)) *ᵥ differential (F ∘ ε.symm) (ε w))
  have hφ : Tendsto φ (𝓝 (e x)) (𝓝 (e x)) := by
    have : ContinuousAt φ (e x) := ε.symm.continuous.continuousAt.comp
      ((analyticAt_add_mulVec hF' (analyticAt_of hM)).continuousAt.comp ε.continuous.continuousAt)
    simpa [φ, hd hFx] using this.tendsto
  refine exists_cyclesMap_eq k hx (e := e.transHomeomorph ε.toHomeomorph) he (f := F ∘ ε.symm) hF'
    (hF.mono fun u hu => hu.trans (congrArg F (ε.symm_apply_apply _).symm))
    (((e.continuousAt he).eventually hcrit).mp (hZ.mono fun u hu hu' h =>
      ⟨(hu h).1, hd (hu' (hu h).2)⟩)) hM ?_ fun y hy => ?_
  · have hex := (e.continuousAt he).tendsto
    have h₁ := (g₁.map.continuous.tendsto x).eventually (c.open_source.eventually_mem hc₁)
    have h₂ := (hg₀.comp he').eventually (c.open_source.eventually_mem hc₀)
    filter_upwards [hψ₁, hex.eventually (hMe.and (hφ.eventually (ht.and
      (h₂.and (he'.eventually hψ₀))))), h₁] with u h₃ h₄ h₅
    obtain ⟨⟨w, hw, -, hw'⟩, h₆, h₇, h₈⟩ := h₄
    have hwφ : φ (e u) = w := (congrArg ε.symm hw.symm).trans (ε.symm_apply_apply w)
    rw [hwφ] at h₆ h₇ h₈
    refine Eq.trans ?_ (congrArg (fun z => g₀.map (e.symm z)) hwφ.symm)
    refine c.injOn h₅ h₇ (h₃.trans (hw'.symm.trans ?_))
    rw [h₈, e.right_inv h₆]
  · rw [hl y hy]
    refine if_congr ?_ rfl rfl
    rw [← hMdet]
    exact mul_eq_left₀ hdet

end GermComparison

end FurtherNotions.ChartMonodromy

end
