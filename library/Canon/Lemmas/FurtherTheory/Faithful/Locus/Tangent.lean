/-
The tangent spaces of the irreducible locus are the cocycles modulo coboundaries.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Atlas
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Conjugate
import Canon.Lemmas.FurtherTheory.Faithful.Locus.Curves

/-!
# The tangent map

For every moduli atlas of the irreducible locus the tangent vectors at a class are the tangent
cocycles modulo coboundaries.

## Main result

* `FurtherTheory.Faithful.IsModuliAtlas.exists_isTangentMap`
-/

open Filter Topology Matrix FlatConnection QuantumRep.SUn
open scoped ContDiff Manifold Matrix.Norms.L2Operator

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n}

/-- The matrices of a smooth curve of representations, and their derivative. -/
theorem hasDerivAt_values {γ : ℝ → IrreducibleRep g n d} (hγ : IsSmoothRepCurve γ) :
    HasDerivAt (fun t => values (tuple (γ t)))
      (fun x => velocity γ (FreeGroup.of x) * (tuple (γ 0) x).1) 0 := by
  refine hasDerivAt_pi.2 fun x => ?_
  have h1 : (fun t => values (tuple (γ t)) x) = fun t => ∑ i, ∑ j,
      (γ t).holonomy (FreeGroup.of x) i j • Matrix.single i j (1 : ℂ) := funext fun t => by
    rw [values_tuple]
    exact (matrix_eq_sum_single ((γ t).holonomy (FreeGroup.of x))).trans (by
      simp [Matrix.smul_single])
  have h2 : velocity γ (FreeGroup.of x) * (tuple (γ 0) x).1 = ∑ i, ∑ j,
      deriv (fun t => (γ t).holonomy (FreeGroup.of x) i j) 0 • Matrix.single i j (1 : ℂ) := by
    have h3 : star ((γ 0).holonomy (FreeGroup.of x)) * (tuple (γ 0) x).1 = 1 := by
      rw [← values_tuple]
      exact su_star_mul _
    rw [velocity, mul_assoc, h3, mul_one]
    exact (matrix_eq_sum_single _).trans (by simp [Matrix.smul_single])
  rw [h1, h2]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ =>
    ((hγ x i j).differentiable (by simp) 0).hasDerivAt.smul_const _

/-- The coordinates of the classes along a smooth curve of representations have a derivative that
is a linear function of the velocity. -/
theorem ModuliChart.exists_coordMap (e : ModuliChart g n d) {ρ : IrreducibleRep g n d}
    (hρ : ρ.toModuli ∈ e.source) :
    ∃ T : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)),
      ∀ (γ : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (h : γ 0 = ρ),
        HasDerivAt (fun t => e.toOpenPartialHomeomorph (γ t).toModuli)
          (T (hγ.velocityCocycle h)) 0 := by
  obtain ⟨κ, k, hκ, -, hev⟩ := e.exists_coord ρ hρ
  let B : ρ.tangentCocycles →ₗ[ℝ] Fin g × Fin 2 → Matrix (Fin n) (Fin n) ℂ :=
    { toFun := fun c x => c.1 (FreeGroup.of x) * (tuple ρ x).1
      map_add' := fun c c' => funext fun x => add_mul _ _ _
      map_smul' := fun r c => funext fun x =>
        smul_mul_assoc r (c.1 (FreeGroup.of x)) (tuple ρ x).1 }
  refine ⟨(fderiv ℝ κ (values (tuple ρ))).toLinearMap ∘ₗ B, fun γ hγ h => ?_⟩
  subst h
  refine HasDerivAt.congr_of_eventuallyEq ?_
    (((isSmoothRepCurve_iff.1 hγ 0).continuousAt.eventually hev).mono fun t ht => ht.1.symm)
  exact (hκ.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_values hγ)

/-- The conjugates of a representation by a one-parameter group are a smooth curve whose velocity is
a coboundary. -/
theorem exists_conjugateCurve (ρ : IrreducibleRep g n d) (X : skewTraceFree n) :
    ∃ γ : ℝ → IrreducibleRep g n d, ∃ (hγ : IsSmoothRepCurve γ) (h : γ 0 = ρ),
      hγ.velocityCocycle h = coboundary ρ X ∧ ∀ t, (γ t).toModuli = ρ.toModuli := by
  let Y : suAlgebra n := ⟨X.1, X.2⟩
  let k : ℝ → specialUnitaryGroup (Fin n) ℂ := fun t => suExp (t • Y)
  have hk : ContDiff ℝ ∞ fun t => (k t).1 := contDiff_suExp.comp (contDiff_id.smul contDiff_const)
  have hγ : IsSmoothRepCurve fun t => conjugate (k t) ρ := fun x i j => by
    simp only [holonomy_conjugate]
    exact (Matrix.entryLinearMap ℝ ℂ i j).toContinuousLinearMap.contDiff.comp
      ((hk.mul contDiff_const).mul ((starL' ℝ : Matrix (Fin n) (Fin n) ℂ ≃L[ℝ]
        Matrix (Fin n) (Fin n) ℂ).contDiff.comp hk))
  have hk0 : (k 0).1 = 1 := by simp [k]
  have h0 : conjugate (k 0) ρ = ρ := irreducibleRep_ext fun x => by
    rw [holonomy_conjugate, hk0, star_one, one_mul, mul_one]
  have hkd : HasDerivAt (fun t => (k t).1) X.1 0 :=
    ((hasFDerivAt_suExp (n := n)).comp_hasDerivAt_of_eq 0
      ((hasDerivAt_id (0 : ℝ)).smul_const Y) (by simp)).congr_deriv
        (congrArg Subtype.val (one_smul ℝ Y))
  refine ⟨_, hγ, h0, tangentCocycles_ext fun x => ?_, fun t => toModuli_conjugate _ ρ⟩
  have h1 := hasDerivAt_pi.1 (hasDerivAt_values hγ) x
  simp only [values_tuple, holonomy_conjugate] at h1
  have h2 := h1.unique ((hkd.mul_const (ρ.holonomy (FreeGroup.of x))).mul hkd.star)
  have h3 : (tuple (conjugate (k 0) ρ) x).1 = ρ.holonomy (FreeGroup.of x) := by
    rw [h0]
    exact values_tuple ρ x
  rw [h3, hk0, star_one, mul_one, one_mul, X.2.1] at h2
  show velocity (fun t => conjugate (k t) ρ) (FreeGroup.of x) =
    X.1 - ρ.holonomy (FreeGroup.of x) * X.1 * star (ρ.holonomy (FreeGroup.of x))
  have h4 := congrArg (· * star (ρ.holonomy (FreeGroup.of x))) h2
  simp only [mul_assoc, add_mul, ρ.holonomy_mul_star, mul_one, neg_mul, mul_neg] at h4
  rw [h4, ← sub_eq_add_neg, mul_assoc]

/-- The variation of a matrix under conjugation by a path from a matrix that commutes with it. -/
theorem eq_sub_of_conj {v D K R : Matrix (Fin n) (Fin n) ℂ} (hK : star K * K = 1)
    (hR : R * star R = 1) (h1 : v * R = D * R * star K + K * R * star D)
    (h2 : K * R * star K = R) (hX : star (D * star K) = -(D * star K)) :
    v = D * star K - R * (D * star K) * star R := by
  have h3 : K * R = R * K := by
    rw [← mul_one (K * R), ← hK, ← mul_assoc, h2]
  have h4 : R * star K = star K * R := by
    rw [← one_mul (R * star K), ← hK, mul_assoc (star K), ← mul_assoc K, h2]
  rw [StarMul.star_mul, star_star] at hX
  have h5 : v = D * (R * star K) * star R + K * R * star D * star R := by
    rw [← mul_assoc D, ← add_mul, ← h1, mul_assoc, hR, mul_one]
  rw [h5, h4, h3, ← mul_assoc D, mul_assoc (D * star K), hR, mul_one, mul_assoc R, hX, mul_neg,
    neg_mul, sub_eq_add_neg]

/-- A smooth curve of representations along which the coordinates of the classes are stationary has
a coboundary as its velocity. -/
theorem ModuliChart.exists_coboundary (e : ModuliChart g n d) {γ : ℝ → IrreducibleRep g n d}
    (hγ : IsSmoothRepCurve γ) (hρ : (γ 0).toModuli ∈ e.source)
    (hF : e.family (e.toOpenPartialHomeomorph (γ 0).toModuli) = γ 0)
    (h0 : HasDerivAt (fun t => e.toOpenPartialHomeomorph (γ t).toModuli) 0 0) :
    ∃ X, hγ.velocityCocycle rfl = coboundary (γ 0) X := by
  obtain ⟨κ, k, -, hk, hev⟩ := e.exists_coord _ hρ
  have hA := hasDerivAt_values hγ
  let K : ℝ → specialUnitaryGroup (Fin n) ℂ := fun t => k (values (tuple (γ t)))
  have hK' := (hk.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt 0 hA
  have hK : HasDerivAt (fun t => (K t).1) _ 0 := hK'
  have hX := fderiv_mul_star_mem hK.differentiableAt 1
  rw [fderiv_apply_one_eq_deriv, hK.deriv] at hX
  refine ⟨⟨_, hX⟩, tangentCocycles_ext fun x => ?_⟩
  have hR : HasDerivAt (fun t => (tuple (e.family (e.toOpenPartialHomeomorph (γ t).toModuli)) x).1)
      0 0 := by
    have h := ((e.contDiffAt_family _ (e.map_source hρ) x).differentiableAt
      (by simp)).hasFDerivAt.comp_hasDerivAt 0 h0
    rwa [map_zero] at h
  have hev' := (isSmoothRepCurve_iff.1 hγ 0).continuousAt.eventually hev
  have h1 := (hasDerivAt_pi.1 hA x).unique (((hK.mul hR).mul hK.star).congr_of_eventuallyEq
    (hev'.mono fun t ht => (congrArg Subtype.val (congrFun ht.2 x)).symm))
  have h2 := congrArg Subtype.val (congrFun hev'.self_of_nhds.2 x)
  rw [mul_zero, add_zero] at h1
  change _ = _ + (K 0).1 * (tuple (e.family (e.toOpenPartialHomeomorph (γ 0).toModuli)) x).1 * _
    at h1
  change (K 0).1 * (tuple (e.family (e.toOpenPartialHomeomorph (γ 0).toModuli)) x).1 *
    star (K 0).1 = _ at h2
  rw [hF] at h1 h2
  exact (eq_sub_of_conj (su_star_mul (K 0)) (su_mul_star (tuple (γ 0) x)) h1 h2 hX.1).trans
    (congrArg (fun R : Matrix (Fin n) (Fin n) ℂ => _ - R * _ * star R) (values_tuple (γ 0) x))

/-- The coordinates of the classes, on velocities: a linear map onto the Euclidean space whose
kernel consists of the coboundaries. -/
theorem ModuliChart.exists_surjective_coordMap (e : ModuliChart g n d) {ρ : IrreducibleRep g n d}
    (hρ : ρ.toModuli ∈ e.source) (hF : e.family (e.toOpenPartialHomeomorph ρ.toModuli) = ρ) :
    ∃ T : ρ.tangentCocycles →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)),
      Function.Surjective T ∧ (∀ c, T c = 0 ↔ IsCoboundary c) ∧
      ∀ (γ : ℝ → IrreducibleRep g n d) (hγ : IsSmoothRepCurve γ) (h : γ 0 = ρ),
        HasDerivAt (fun t => e.toOpenPartialHomeomorph (γ t).toModuli)
          (T (hγ.velocityCocycle h)) 0 := by
  obtain ⟨T, hT⟩ := e.exists_coordMap hρ
  refine ⟨T, fun v => ?_, fun c => ⟨fun h0 => ?_, ?_⟩, hT⟩
  · have ht : ∀ᶠ y in 𝓝 (e.toOpenPartialHomeomorph ρ.toModuli), y ∈ e.target :=
      e.open_target.mem_nhds (e.map_source hρ)
    obtain ⟨c, hc0, hcv, hc⟩ := exists_curve_of_isSmoothFamilyAt
      (ht.mono fun y hy => e.isSmoothFamilyAt hy) v
    refine ⟨_, (hT _ hc (by rw [hc0, hF])).unique (hcv.congr_of_eventuallyEq ?_)⟩
    filter_upwards [hcv.continuousAt.eventually (hc0.symm ▸ ht)] with t h
    rw [e.toModuli_family _ h]
    exact e.right_inv h
  · obtain ⟨γ, hγ, rfl, hv⟩ := exists_curve ρ c
    have hc : hγ.velocityCocycle rfl = c := Subtype.ext hv
    obtain ⟨X, hX⟩ := e.exists_coboundary hγ hρ hF (by
      rw [← h0, ← hc]
      exact hT γ hγ rfl)
    rw [← hc, hX]
    exact ⟨X.1, X.2.1, X.2.2, fun w => rfl⟩
  · rintro ⟨X, hX, hX0, hc⟩
    obtain ⟨γ, hγ, h, hv, hm⟩ := exists_conjugateCurve ρ ⟨X, hX, hX0⟩
    have h1 := hT γ hγ h
    simp only [hm] at h1
    rw [show c = coboundary ρ ⟨X, hX, hX0⟩ from Subtype.ext (funext hc), ← hv]
    exact h1.unique (hasDerivAt_const _ _)

/-- **The tangent map exists** at every representation, for every moduli atlas. -/
theorem IsModuliAtlas.exists_isTangentMap
    [ChartedSpace (EuclideanSpace ℝ (Fin (moduliDim g n))) (irreducibleModuli g n d)]
    [IsManifold (𝓡 (moduliDim g n)) ∞ (irreducibleModuli g n d)] (hA : IsModuliAtlas g n d)
    (hg : 0 < g) (ρ : IrreducibleRep g n d) : ∃ L, IsTangentMap ρ L := by
  obtain ⟨e, hρ, hF⟩ := exists_chart hg ρ
  obtain ⟨T, hTs, hT0, hT⟩ := e.exists_surjective_coordMap hρ hF
  have hy := e.map_source hρ
  have hA1 := ((hA.contMDiffAt_chart_symm e hy).mdifferentiableAt (by simp)).hasMFDerivAt
  have hB1 := ((hA.contMDiffAt_chart e (e.map_target hy)).mdifferentiableAt (by simp)).hasMFDerivAt
  let A : EuclideanSpace ℝ (Fin (moduliDim g n)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) :=
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin (moduliDim g n))) (𝓡 (moduliDim g n))
      e.toOpenPartialHomeomorph.symm (e.toOpenPartialHomeomorph ρ.toModuli)).toLinearMap
  have hA' : Function.Injective A := Function.LeftInverse.injective (DFunLike.congr_fun
    (hasMFDerivAt_unique ((hB1.comp _ hA1).congr_of_eventuallyEq (Filter.mem_of_superset
      (e.open_target.mem_nhds hy) fun y hy => (e.right_inv hy).symm)) (hasMFDerivAt_id _)))
  refine ⟨A ∘ₗ T, (LinearMap.injective_iff_surjective.1 hA').comp hTs, fun c => ?_,
    fun γ hγ h => ?_, fun γ hγ h => ?_⟩
  · rw [← hT0, LinearMap.comp_apply]
    exact map_eq_zero_iff A hA'
  · exact ((hA.contMDiffAt_toModuli hg (isSmoothRepCurve_iff.1 hγ 0)).mdifferentiableAt (by simp))
  · subst h
    have h1 : (fun t => (γ t).toModuli) =ᶠ[𝓝 0] e.toOpenPartialHomeomorph.symm ∘
        fun t => e.toOpenPartialHomeomorph (γ t).toModuli := by
      filter_upwards [(isOpenQuotientMap_toModuli.continuous.continuousAt.tendsto.comp
        (isSmoothRepCurve_iff.1 hγ 0).continuousAt).eventually (e.open_source.mem_nhds hρ)] with t ht
      exact (e.left_inv ht).symm
    have h2 := ((hA1.comp (0 : ℝ) (hT γ hγ rfl).hasFDerivAt.hasMFDerivAt).congr_of_eventuallyEq
      h1).mfderiv
    exact (congrArg (fun B : ℝ →L[ℝ] EuclideanSpace ℝ (Fin (moduliDim g n)) => B 1) h2).trans
      (congrArg A (one_smul ℝ _))

end FurtherTheory.Faithful
