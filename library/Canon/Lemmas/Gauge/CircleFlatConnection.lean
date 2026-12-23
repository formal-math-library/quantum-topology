/-
Flat connections on the product of the circle and the group `U(1)`.
-/
import Canon.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup.Core
import Canon.Lemmas.Bordism.FlatDifferential
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Gauge.HyperplaneFlat
import Canon.Lemmas.Gauge.MaurerCartanFlat
import Canon.Lemmas.Gauge.TrivializationForm
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Topology.CircleMonodromy

/-!
# Flat connections on the circle

On the product of the circle, with coordinate `z`, and the group `U(1)`, with coordinate `u`, the
form `u⁻¹ du + a z⁻¹ dz` is a flat connection.  Over the plane of the angles `(t, s)` it is
`ds + a dt`, so along a horizontal curve the angle `s` of `u` changes by `-a` times that of `z`.

## Main results

* `CircleConnection.form_mem_flatConnections`: the form is a flat connection.
* `CircleConnection.angle_eq_of_horizontal`, `CircleConnection.exists_horizontal`: its horizontal
  curves.
-/

open MulOpposite Set PrincipalBundle
open scoped Manifold ContDiff

noncomputable section

namespace CircleConnection

/-- The product of the lines over the product of the circles. -/
def cover (q : ℝ × ℝ) : Circle × Circle := (Circle.exp q.1, Circle.exp q.2)

theorem isLocalDiffeomorph_cover : IsLocalDiffeomorph 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ cover := by
  have h : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ((𝓡 1).prod (𝓡 1)) ∞ cover :=
    Manifold.isLocalDiffeomorph_circleExp.prodMap Manifold.isLocalDiffeomorph_circleExp
  rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h

theorem surjective_cover : Function.Surjective cover :=
  Circle.exp_surjective.prodMap Circle.exp_surjective

/-- The logarithmic derivative of `exp (i f)`. -/
theorem mfderiv_exp_div (f : ℝ × ℝ →L[ℝ] ℝ) (q v : ℝ × ℝ) :
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 1) (fun y => (Circle.exp (f q))⁻¹ * Circle.exp (f y)) q v :
      EuclideanSpace ℝ (Fin 1)) = f v • Manifold.circleExpVelocity 0 := by
  have h1 : (fun y => (Circle.exp (f q))⁻¹ * Circle.exp (f y)) =
      Circle.exp ∘ fun y => f y - f q := funext fun y => by simp [Circle.exp_sub, div_eq_inv_mul]
  have h2 : HasFDerivAt (fun y => f y - f q) f q := f.hasFDerivAt.sub_const _
  have h3 := mfderiv_comp_apply_of_eq (I := 𝓘(ℝ, ℝ × ℝ)) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 1)
    (g := Circle.exp) (f := fun y => f y - f q) (y := 0) q (Manifold.mdifferentiableAt_circleExp 0)
    h2.differentiableAt.mdifferentiableAt (sub_self _) v
  rw [mfderiv_eq_fderiv, h2.fderiv] at h3
  rw [h1]
  exact h3.trans (Manifold.mfderiv_circleExp_apply 0 (f v))

/-- The logarithmic derivative of a function that is `exp (i f)` on the plane. -/
theorem mfderiv_div_cover {τ : Circle × Circle → Circle}
    (hτ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ τ) {f : ℝ × ℝ →L[ℝ] ℝ}
    (hf : ∀ q, τ (cover q) = Circle.exp (f q)) (q v : ℝ × ℝ) :
    (mfderiv ((𝓡 1).prod (𝓡 1)) (𝓡 1) (fun y => (τ (cover q))⁻¹ * τ y) (cover q)
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) cover q v) : EuclideanSpace ℝ (Fin 1)) =
        f v • Manifold.circleExpVelocity 0 := by
  have h1 := mfderiv_comp_apply_of_eq (g := fun y : Circle × Circle => (τ (cover q))⁻¹ * τ y)
    (f := cover) q ((contMDiff_const.mul hτ).mdifferentiableAt (by simp))
    (isLocalDiffeomorph_cover.mdifferentiable (by simp) q) rfl v
  have h2 : (fun y : Circle × Circle => (τ (cover q))⁻¹ * τ y) ∘ cover =
      fun y => (Circle.exp (f q))⁻¹ * Circle.exp (f y) := funext fun y => by simp [hf]
  rw [h2] at h1
  exact h1.symm.trans (mfderiv_exp_div f q v)

attribute [local instance] PrincipalBundle.trivialChartedSpace PrincipalBundle.isManifold_trivial

/-- The form `u⁻¹ du + a z⁻¹ dz` on the product of the circle, with coordinate `z`, and the group
`U(1)`, with coordinate `u`. -/
def form (a : ℝ) (p : (trivial Circle Circle).E) :
    TangentSpace ((𝓡 1).prod (𝓡 1)) p →L[ℝ] GroupLieAlgebra (𝓡 1) Circle :=
  trivializationForm (𝓡 1) ((𝓡 1).prod (𝓡 1)) (Q := trivial Circle Circle)
      (Prod.snd : Circle × Circle → Circle) p +
    a • trivializationForm (𝓡 1) ((𝓡 1).prod (𝓡 1)) (Q := trivial Circle Circle)
      (Prod.fst : Circle × Circle → Circle) p

/-- Over the plane of the angles the form is `ds + a dt`. -/
theorem form_cover (a : ℝ) (q v : ℝ × ℝ) :
    (form a (cover q) (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) cover q v) :
      EuclideanSpace ℝ (Fin 1)) = (v.2 + a * v.1) • Manifold.circleExpVelocity 0 := by
  have h1 := mfderiv_div_cover (τ := Prod.snd) contMDiff_snd (f := .snd ℝ ℝ ℝ) (fun _ => rfl) q v
  have h2 := mfderiv_div_cover (τ := Prod.fst) contMDiff_fst (f := .fst ℝ ℝ ℝ) (fun _ => rfl) q v
  refine (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 1) => x + a • y) h1 h2).trans ?_
  rw [add_smul, mul_smul]
  rfl

theorem adjoint_apply (g : Circle) (ξ : GroupLieAlgebra (𝓡 1) Circle) :
    LieGroup.adjoint (𝓡 1) Circle g ξ = ξ := by
  have e : (fun h : Circle => g * h * g⁻¹) = id := funext fun h => by
    rw [mul_comm g h, mul_inv_cancel_right, id]
  have h : (mfderiv (𝓡 1) (𝓡 1) (fun h : Circle => g * h * g⁻¹) 1 ξ : EuclideanSpace ℝ (Fin 1)) =
      ξ := by
    rw [e, mfderiv_id]
    rfl
  exact h

theorem isConnection_form (a : ℝ) : (trivial Circle Circle).IsConnection (𝓡 1)
    ((𝓡 1).prod (𝓡 1)) (isSmooth_trivial (𝓡 1) (𝓡 1) Circle Circle) (form a) := by
  have hT := isSmooth_trivial (𝓡 1) (𝓡 1) Circle Circle
  have h := isConnection_trivializationForm hT
    (τ := (Prod.snd : Circle × Circle → Circle)) contMDiff_snd fun _ _ => rfl
  let π : (trivial Circle Circle).E → Circle := (Prod.fst : Circle × Circle → Circle)
  have hπ : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ π := contMDiff_fst (M := Circle) (N := Circle)
  refine ⟨h.contMDiff.add ((contDiff_const_smul a).contMDiff.comp
    (((LieGroup.contMDiff_maurerCartan (𝓡 1)).comp (hπ.contMDiff_tangentMap le_rfl)).congr
      fun v => trivializationForm_apply hπ v.1 v.2)), fun g p v => ?_, fun p ξ => ?_⟩
  · have e := mfderiv_comp_apply_of_eq (g := fun y => (π p)⁻¹ * π y)
      (f := fun q : (trivial Circle Circle).E => op g • q) p
      ((contMDiff_const.mul hπ).mdifferentiableAt (by simp))
      ((hT.contMDiff_smul.comp (contMDiff_id.prodMk contMDiff_const)).mdifferentiableAt (by simp))
      rfl v
    exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 1) => x + a • y)
      ((h.equivariant g p v).trans (adjoint_apply _ _)) e.symm).trans (adjoint_apply g⁻¹ _).symm
  · have e := trivializationForm_mfderiv_eq_zero hπ (s := fun a : Circle => op a • p) (c := π p)
      (fun _ => rfl) ((hT.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt (by simp)) (n := 1) ξ
    exact (congrArg₂ (fun x y : EuclideanSpace ℝ (Fin 1) => x + a • y) (h.vertical p ξ)
      ((form_apply_congr _ (one_smul _ p).symm _).trans e)).trans
        ((congrArg (HAdd.hAdd (α := EuclideanSpace ℝ (Fin 1)) ξ) (smul_zero a)).trans (add_zero _))

/-- The form is a flat connection. -/
theorem form_mem_flatConnections (a : ℝ) : form a ∈ (trivial Circle Circle).flatConnections (𝓡 1)
    ((𝓡 1).prod (𝓡 1)) (isSmooth_trivial (𝓡 1) (𝓡 1) Circle Circle) := by
  refine ⟨isConnection_form a, fun p v w => ?_⟩
  obtain ⟨q, rfl⟩ := surjective_cover p
  obtain ⟨v, rfl⟩ := ((isLocalDiffeomorph_cover q).mfderivToContinuousLinearEquiv
    (by simp)).surjective v
  obtain ⟨w, rfl⟩ := ((isLocalDiffeomorph_cover q).mfderivToContinuousLinearEquiv
    (by simp)).surjective w
  have h1 := LieGroup.curvatureForm_comp_mfderiv (K := 𝓘(ℝ, ℝ × ℝ)) (Z := ℝ × ℝ)
    (f := (cover : ℝ × ℝ → (trivial Circle Circle).E))
    isLocalDiffeomorph_cover.contMDiff
    (LieGroup.differentiableWithinAt_formInChart (isConnection_form a).contMDiff) q v w
  refine h1.symm.trans ?_
  let f : ℝ × ℝ →L[ℝ] ℝ := .snd ℝ ℝ ℝ + a • .fst ℝ ℝ ℝ
  have hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 1) ∞ fun q => Circle.exp (f q) :=
    contMDiff_circleExp.comp f.contDiff.contMDiff
  refine Eq.trans ?_ (LieGroup.curvatureForm_logDeriv (.of_forall hf) v w)
  refine congrArg (fun Θ : ∀ q : ℝ × ℝ, TangentSpace 𝓘(ℝ, ℝ × ℝ) q →L[ℝ]
    GroupLieAlgebra (𝓡 1) Circle => LieGroup.curvatureForm (𝓡 1) 𝓘(ℝ, ℝ × ℝ) Θ q v w)
      (funext fun q => ContinuousLinearMap.ext fun v => ?_)
  exact (form_cover a q v).trans (mfderiv_exp_div f q v).symm

/-- A smooth curve in the circle has a smooth angle. -/
theorem exists_angle {c : ℝ → Circle} (hc : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ c (Icc 0 1)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ ContDiffOn ℝ ∞ θ (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (θ t) = c t := by
  let γ : Path (c 0) (c 1) :=
    { toFun := fun t => c t
      continuous_toFun := hc.continuousOn.domRestrict
      source' := rfl
      target' := rfl }
  obtain ⟨Γ, hΓ⟩ := Circle.exists_lift_exp γ
  have h : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (IccExtend zero_le_one Γ t) = c t := fun t ht => by
    rw [IccExtend_of_mem _ _ ht]
    exact hΓ ⟨t, ht⟩
  refine ⟨IccExtend zero_le_one Γ, Γ.continuous.Icc_extend', fun t ht => ?_, h⟩
  obtain ⟨Φ, hΦ, he⟩ := Manifold.isLocalDiffeomorph_circleExp (n := ∞) (IccExtend zero_le_one Γ t)
  have hev : ∀ᶠ s in nhdsWithin t (Icc 0 1), IccExtend zero_le_one Γ s ∈ Φ.source :=
    (Γ.continuous.Icc_extend' (h := zero_le_one)).continuousWithinAt.eventually
      (Φ.open_source.mem_nhds hΦ)
  have hs : ∀ s ∈ Icc (0 : ℝ) 1, IccExtend zero_le_one Γ s ∈ Φ.source →
      IccExtend zero_le_one Γ s = Φ.toPartialEquiv.symm (c s) := fun s hs hsΦ => by
    rw [← h s hs, he hsΦ]
    exact (Φ.toPartialEquiv.left_inv hsΦ).symm
  have hct : c t ∈ Φ.target := by
    rw [← h t ht, he hΦ]
    exact Φ.toPartialEquiv.map_source hΦ
  have h1 : ContMDiffWithinAt 𝓘(ℝ) 𝓘(ℝ) ∞ (Φ.toPartialEquiv.symm ∘ c) (Icc 0 1) t :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hct)).comp_contMDiffWithinAt t (hc t ht)
  refine (h1.congr_of_eventuallyEq ?_ (hs t ht hΦ)).contDiffWithinAt
  filter_upwards [hev, self_mem_nhdsWithin] with s h2 h3 using hs s h3 h2

/-- The form on the velocity of a curve with the angles `θ` and `ψ` is `ψ' + a θ'`. -/
theorem form_mfderivWithin (a : ℝ) {θ ψ : ℝ → ℝ} (hθ : ContDiffOn ℝ ∞ θ (Icc 0 1))
    (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 1)) {c : ℝ → (trivial Circle Circle).E}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, c t = cover (θ t, ψ t)) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (form a (c t) (mfderivWithin 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) c (Icc 0 1) t (1 : ℝ)) :
      EuclideanSpace ℝ (Fin 1)) =
        derivWithin (fun t => ψ t + a * θ t) (Icc 0 1) t • Manifold.circleExpVelocity 0 := by
  have hθ' := (hθ.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hψ' := (hψ.differentiableOn (by simp) t ht).hasDerivWithinAt
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) t := uniqueDiffOn_Icc zero_lt_one t ht
  have h1 : HasMFDerivWithinAt 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) c (Icc 0 1) t
      ((mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) cover (θ t, ψ t)).comp
        ((ContinuousLinearMap.toSpanSingleton ℝ (derivWithin θ (Icc 0 1) t)).prod
          (ContinuousLinearMap.toSpanSingleton ℝ (derivWithin ψ (Icc 0 1) t)))) :=
    ((isLocalDiffeomorph_cover.mdifferentiable (by simp) _).hasMFDerivAt.comp_hasMFDerivWithinAt t
      (hθ'.hasFDerivWithinAt.prodMk hψ'.hasFDerivWithinAt).hasMFDerivWithinAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem self_mem_nhdsWithin hc) (hc t ht)
  rw [(hψ'.fun_add (hθ'.const_mul a)).derivWithin hu,
    h1.mfderivWithin (uniqueMDiffWithinAt_iff_uniqueDiffWithinAt.2 hu)]
  refine (form_apply_congr (form a) (hc t ht) _).trans ((form_cover a (θ t, ψ t) _).trans
    (congrArg (· • Manifold.circleExpVelocity 0) ?_))
  show (1 : ℝ) • derivWithin ψ (Icc 0 1) t + a * ((1 : ℝ) • derivWithin θ (Icc 0 1) t) = _
  rw [one_smul, one_smul]

/-- Along a horizontal curve `ψ + a θ` is constant. -/
theorem angle_eq_of_horizontal {a : ℝ} {c : ℝ → (trivial Circle Circle).E}
    (hc : ContMDiffOn 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) ∞ c (Icc 0 1))
    (hh : ∀ t ∈ Icc (0 : ℝ) 1,
      form a (c t) (mfderivWithin 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) c (Icc 0 1) t (1 : ℝ)) = 0) :
    ∃ θ ψ : C(ℝ, ℝ), (∀ t ∈ Icc (0 : ℝ) 1, c t = (Circle.exp (θ t), Circle.exp (ψ t))) ∧
      ψ 1 + a * θ 1 = ψ 0 + a * θ 0 := by
  obtain ⟨θ, hθc, hθ, h1⟩ := exists_angle (c := fun t => (c t : Circle × Circle).1)
    ((contMDiff_fst (M := Circle) (N := Circle)).comp_contMDiffOn hc)
  obtain ⟨ψ, hψc, hψ, h2⟩ := exists_angle (c := fun t => (c t : Circle × Circle).2)
    ((contMDiff_snd (M := Circle) (N := Circle)).comp_contMDiffOn hc)
  have h : ∀ t ∈ Icc (0 : ℝ) 1, c t = (Circle.exp (θ t), Circle.exp (ψ t)) := fun t ht =>
    Prod.ext (h1 t ht).symm (h2 t ht).symm
  refine ⟨⟨θ, hθc⟩, ⟨ψ, hψc⟩, h, ?_⟩
  refine constant_of_derivWithin_zero (f := fun t => ψ t + a * θ t)
    ((hψ.add (contDiffOn_const.mul hθ)).differentiableOn (by simp)) (fun t ht => ?_) 1
    (right_mem_Icc.2 zero_le_one)
  have e := (form_mfderivWithin a hθ hψ h (Ico_subset_Icc_self ht)).symm.trans
    (hh t (Ico_subset_Icc_self ht))
  exact (smul_eq_zero.1 e).resolve_right (Manifold.circleExpVelocity_ne_zero 0)

/-- The horizontal lift of a curve from the unit. -/
theorem exists_horizontal (a : ℝ) {γ : ℝ → Circle} (hγ : ContMDiffOn 𝓘(ℝ) (𝓡 1) ∞ γ (Icc 0 1)) :
    ∃ θ ψ : C(ℝ, ℝ), (∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (θ t) = γ t) ∧
      (∀ t, ψ t = -a * (θ t - θ 0)) ∧
      ContMDiffOn 𝓘(ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (fun t => (γ t, Circle.exp (ψ t))) (Icc 0 1) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, form a (γ t, Circle.exp (ψ t)) (mfderivWithin 𝓘(ℝ)
        ((𝓡 1).prod (𝓡 1)) (fun t => (γ t, Circle.exp (ψ t))) (Icc 0 1) t (1 : ℝ)) = 0 := by
  obtain ⟨θ, hθc, hθ, h⟩ := exists_angle hγ
  have hψ : ContDiffOn ℝ ∞ (fun t => -a * (θ t - θ 0)) (Icc 0 1) :=
    contDiffOn_const.mul (hθ.sub contDiffOn_const)
  refine ⟨⟨θ, hθc⟩, ⟨fun t => -a * (θ t - θ 0), by fun_prop⟩, h, fun t => rfl,
    hγ.prodMk (contMDiff_circleExp.comp_contMDiffOn hψ.contMDiffOn), fun t ht => ?_⟩
  have e := form_mfderivWithin a hθ hψ (c := fun t => (γ t, Circle.exp (-a * (θ t - θ 0))))
    (fun t ht => Prod.ext (h t ht).symm rfl) ht
  refine e.trans ?_
  have hc : (fun t => -a * (θ t - θ 0) + a * θ t) = fun _ => a * θ 0 := funext fun t => by ring
  rw [hc, derivWithin_fun_const]
  exact zero_smul _ _

/-- Every loop in the circle runs `k` times round it for some `k`. -/
theorem exists_mk_eq_loop (γ : Path (Circle.exp 0) (Circle.exp 0)) :
    ∃ k : ℤ, FundamentalGroup.Concat.mk γ = FundamentalGroup.Concat.mk (Circle.loop 0 k) :=
  ⟨(Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (.mk γ))).toAdd, congrArg op
    ((Circle.fundamentalGroupEquiv _).injective (Circle.fundamentalGroupEquiv_loop 0 _).symm)⟩

/-- Every value can be prescribed on the loop that runs once round the circle. -/
theorem exists_hom (u : Circle) : ∃ φ : FundamentalGroup.Concat Circle (Circle.exp 0) →* Circle,
    ∀ k : ℤ, φ (FundamentalGroup.Concat.mk (Circle.loop 0 k)) = u ^ k :=
  ⟨(zpowersHom Circle u).comp
    ((MulEquiv.op (Circle.fundamentalGroupEquiv _)).trans opMulEquiv.symm).toMonoidHom, fun k =>
      congrArg (zpowersHom Circle u) (Circle.fundamentalGroupEquiv_loop 0 k)⟩

/-- A loop in the circle runs `k` times round it when its angle grows by `2πk`. -/
theorem mk_eq_loop_iff {γ : Path (Circle.exp 0) (Circle.exp 0)} {θ : C(ℝ, ℝ)}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, Circle.exp (θ t) = γ.extend t) {k : ℤ} :
    FundamentalGroup.Concat.mk γ = FundamentalGroup.Concat.mk (Circle.loop 0 k) ↔
      θ 1 = θ 0 + k * (2 * Real.pi) := by
  have e := Circle.fundamentalGroupEquiv_apply_eq_iff γ ⟨fun t => θ t, by fun_prop⟩
    (fun t => (h t t.2).trans (γ.extend_apply t.2)) k
  rw [← Circle.fundamentalGroupEquiv_loop 0 k, EmbeddingLike.apply_eq_iff_eq] at e
  exact op_inj.trans e

end CircleConnection
