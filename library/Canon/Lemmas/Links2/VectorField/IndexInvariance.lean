/-
The index of a vector field under homotopies and changes of coordinates.
-/
import Canon.Lemmas.Links2.VectorField.Index
import Canon.Lemmas.Manifold.LocalCycleAffine
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.VectorField

/-!
# Invariance of the index of a vector field

The index of a vector field at an isolated zero does not change under homotopies without other
zeros near the point, nor under `C¹` changes of coordinates.

## Main results

* `Published2.VectorField.HasIndexAt.of_homotopy`
* `Published2.VectorField.HasIndexAt.pullback`
-/

noncomputable section

namespace Published2.VectorField

open AlgebraicTopology Module Topology Set
open Published2.SingularHomology
open scoped Manifold

variable {n : ℕ} {v u : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
  {p : EuclideanSpace ℝ (Fin n)} {k : ℤ}

/-- The boundary of a positively oriented simplex around a point misses the point. -/
theorem apply_ne_of_isPositiveSimplex {τ : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin n))}
    (hτ : IsPositiveSimplex (OpenPartialHomeomorph.refl _) p τ)
    {s : stdSimplex ℝ (Fin (n + 1))} (hs : ∃ i, s i = 0) : τ s ≠ p := by
  obtain ⟨a, t, hta, hdet, -, ht, hp⟩ := hτ
  obtain ⟨b, hb, -⟩ := exists_basis_of_det_pos hdet
  obtain ⟨i, hi⟩ := hs
  intro h
  have h1 : SingularSimplex.affine a s = SingularSimplex.affine a t :=
    (hta s).2.symm.trans (h.trans hp)
  exact (ht i).ne' (affine_injective_of_basis a b hb h1 ▸ hi)

/-- The index does not change under a homotopy without other zeros near the point. -/
theorem HasIndexAt.of_homotopy {U : Set (EuclideanSpace ℝ (Fin n))} (hU : U ∈ 𝓝 p)
    {K : ℝ × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hK : ContinuousOn K (Icc 0 1 ×ˢ U)) (h0 : ∀ q ∈ U, K (0, q) = v q)
    (h1 : ∀ q ∈ U, K (1, q) = u q) (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ q ∈ U, K (t, q) = 0 → q = p)
    (h : HasIndexAt v p k) : HasIndexAt u p k := by
  obtain ⟨τ, hτ, hτU⟩ := exists_isPositiveSimplex_mem hU
  let J : C(stdSimplex ℝ (Fin (n + 1)) × unitInterval, EuclideanSpace ℝ (Fin n)) :=
    ⟨fun q => K (q.2, τ q.1), hK.comp_continuous (by fun_prop) fun q => ⟨q.2.2, hτU q.1⟩⟩
  have key := Manifold.homologousRel_single_ofMap_of_homotopy {0}ᶜ J
    (fun s hs t ht => apply_ne_of_isPositiveSimplex hτ hs (hne t t.2 _ (hτU s) ht))
    (σ₀ := J.comp ⟨fun s => (s, 0), by fun_prop⟩) (σ₁ := J.comp ⟨fun s => (s, 1), by fun_prop⟩)
    (fun _ => rfl) fun _ => rfl
  obtain ⟨hw0, hk0⟩ := hasIndexAt_iff_localDegree (v := v)
    (w := J.comp ⟨fun s => (s, 0), by fun_prop⟩) hτ (fun s => h0 _ (hτU s))
    fun s hs => hne 0 ⟨le_rfl, zero_le_one⟩ _ (hτU s) hs
  obtain ⟨hw1, hk1⟩ := hasIndexAt_iff_localDegree (v := u)
    (w := J.comp ⟨fun s => (s, 1), by fun_prop⟩) hτ (fun s => h1 _ (hτU s))
    fun s hs => hne 1 ⟨zero_le_one, le_rfl⟩ _ (hτU s) hs
  rw [hk1, ← localDegree_eq_of_homologousRel hw0 hw1 key]
  exact (hk0 k).1 h

/-- A vector field with an index is continuous near the point and has no other zeros there. -/
theorem HasIndexAt.exists_mem_nhds (h : HasIndexAt v p k) :
    ∃ U ∈ 𝓝 p, ContinuousOn v U ∧ ∀ q ∈ U, v q = 0 → q = p := by
  obtain ⟨τ, w, ⟨a, t, hτ, hdet, -, ht, hp⟩, hw, h0, -⟩ := h
  obtain ⟨b, hb, -⟩ := exists_basis_of_det_pos hdet
  have h1 : ∀ s, τ s = SingularSimplex.affine a s := fun s => (hτ s).2
  refine ⟨range (SingularSimplex.affine a), Filter.mem_of_superset
    ((isOpen_openSimplex a b hb).mem_nhds ?_) ?_, continuousOn_range_affine (w := w) hb
      fun s => h1 s ▸ hw s, ?_⟩
  · rw [show p = SingularSimplex.affine a t from hp]
    exact affine_mem_openSimplex a ht
  · rintro _ ⟨s, -, rfl⟩
    exact ⟨s, rfl⟩
  · rintro _ ⟨s, rfl⟩ hs
    rw [← h1] at hs ⊢
    exact h0 s ((hw s).trans hs)

/-- The index does not change under an affine change of coordinates. -/
theorem HasIndexAt.pullback_affine {q : EuclideanSpace ℝ (Fin n)} (h : HasIndexAt v q k)
    (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)) :
    HasIndexAt (fun y => A.symm (v (q + A (y - p)))) p k := by
  obtain ⟨U, hU, hvU, hv0⟩ := h.exists_mem_nhds
  let f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) := fun y => q + A (y - p)
  have hfc : Continuous f := by fun_prop
  have hfp : f p = q := by simp [f]
  have hf : ∀ {y}, f y = q → y = p := fun {y} hy => by simpa [f, sub_eq_zero] using hy
  obtain ⟨τ, hτ, hτU⟩ := exists_isPositiveSimplex_mem (hfc.continuousAt.preimage_mem_nhds
    (t := U) (hfp.symm ▸ hU))
  let w : C(stdSimplex ℝ (Fin (n + 1)), EuclideanSpace ℝ (Fin n)) :=
    ⟨fun s => v (f (τ s)), hvU.comp_continuous (by fun_prop) hτU⟩
  obtain ⟨hw, hk⟩ := hasIndexAt_iff_localDegree (p := p) (v := fun y => A.symm (v (f y)))
    (w := ContinuousMap.comp ⟨A.symm, A.symm.continuous⟩ w) hτ (fun _ => rfl) fun s hs =>
      hf (hv0 _ (hτU s) (A.symm.map_eq_zero_iff.1 hs))
  obtain ⟨a, t, hta, hdet, -, ht, hp⟩ := hτ
  obtain ⟨b, hb, hbo⟩ := exists_basis_of_det_pos hdet
  have hf' : ∀ s, SingularSimplex.affine (fun i => f (a i)) s = f (SingularSimplex.affine a s) :=
    fun s => (affineMap_affine (⟨f, A.toLinearMap, fun y z => by
      change q + A (z + y - p) = A z + (q + A (y - p))
      rw [add_sub_assoc, map_add]
      exact add_left_comm _ _ _⟩ :
        EuclideanSpace ℝ (Fin n) →ᵃ[ℝ] EuclideanSpace ℝ (Fin n)) a s).symm
  have hτa : ∀ s, f (τ s) = SingularSimplex.affine (fun i => f (a i)) s := fun s =>
    (congrArg f (hta s).2).trans (hf' s).symm
  have hb' : ∀ i, b.map A.toLinearEquiv i = f (a i.succ) - f (a 0) := fun i => by
    rw [Basis.map_apply, hb]
    simp [f]
  have hq : SingularSimplex.affine (fun i => f (a i)) t = q :=
    (hf' t).trans ((congrArg f hp.symm).trans hfp)
  have h1 : ∀ s, w s = v (SingularSimplex.affine (fun i => f (a i)) s) := fun s =>
    congrArg v (hτa s)
  have h2 : ∀ s, w s = 0 → SingularSimplex.affine (fun i => f (a i)) s = q := fun s hs =>
    hτa s ▸ hv0 _ (hτU s) hs
  have h3 := single_mem_relativeCycles hb' ht hq h1 h2
  have h4 := h.localDegree_eq hb' ht hq h1 h2 h3
  have hA : LinearMap.det (A.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
      LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) = 1 :=
    A.toLinearEquiv.det_symm_mul_det
  have hA' : (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (b.map A.toLinearEquiv) =
      LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) *
        (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det b := by
    rw [← Basis.det_comp]
    rfl
  have h5 := localDegree_push (p := 0) (x := 0) (f := ⟨A.symm, A.symm.continuous⟩) A.symm.injective
    (A := (A.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)).toAffineMap)
    (Filter.Eventually.of_forall fun _ => rfl) (left_ne_zero_of_mul_eq_one hA)
    (map_zero A.symm) h3 (by rw [singularChainPush_single]; exact hw)
  rw [h4, hA', sign_mul, sign_pos hbo, mul_one, ← mul_assoc, ← SignType.coe_mul] at h5
  have h6 : SignType.sign (LinearMap.det (A.symm : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin n))) * SignType.sign (LinearMap.det (A : EuclideanSpace ℝ (Fin n) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin n))) = 1 := by rw [← sign_mul, hA, sign_one]
  refine (hk k).2 (Eq.trans ?_ (h5.trans ?_))
  · exact congrArg _ (Subtype.ext (singularChainPush_single n ⟨A.symm, A.symm.continuous⟩
      (SingularSimplex.ofMap w) 1).symm)
  · exact (congrArg (fun ε : SignType => (ε : ℤ) * k) h6).trans (one_mul k)

/-- A linear isomorphism does not shrink vectors too much. -/
theorem exists_forall_norm_le (A : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ c > 0, ∀ x, ‖A x‖ ≤ c * ‖x‖ → x = 0 := by
  refine ⟨(‖(A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))‖ + 1)⁻¹,
    by positivity, fun x hx => norm_le_zero_iff.1 ?_⟩
  have h1 := (A.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).le_opNorm (A x)
  rw [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.symm_apply_apply] at h1
  rw [inv_mul_eq_div, le_div_iff₀ (by positivity)] at hx
  have h2 : ‖A x‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  rwa [h2, mul_zero] at h1

/-- The index does not change under a `C¹` change of coordinates. -/
theorem HasIndexAt.pullback {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 1 f p) (hA : (fderiv ℝ f p).IsInvertible) (h : HasIndexAt v (f p) k) :
    HasIndexAt (VectorField.pullback ℝ f v) p k := by
  obtain ⟨A, hA⟩ := hA
  obtain ⟨U, hU, hvU, hv0⟩ := h.exists_mem_nhds
  obtain ⟨r, hr, hB⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨c, hc, hcA⟩ := exists_forall_norm_le A
  obtain ⟨c', hc', hcA'⟩ := exists_forall_norm_le A.symm
  have hfd : HasFDerivAt f (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) p :=
    hA ▸ (hf.differentiableAt one_ne_zero).hasFDerivAt
  have h1 : ∀ᶠ y in 𝓝 p, ‖f y - f p - A (y - p)‖ ≤ c * ‖y - p‖ := hfd.isLittleO.def hc
  have h2 : ∀ᶠ y in 𝓝 p, f y ∈ Metric.ball (f p) r :=
    hf.continuousAt.eventually (Metric.ball_mem_nhds _ hr)
  have h3 : ∀ᶠ y in 𝓝 p, f p + A (y - p) ∈ Metric.ball (f p) r := by
    have h : ContinuousAt (fun y => f p + A (y - p)) p := by fun_prop
    refine h.eventually (Metric.isOpen_ball.mem_nhds ?_)
    simpa using hr
  have h4 : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ 1 f y := hf.eventually (by simp)
  have h5 : ∀ᶠ y in 𝓝 p, (fderiv ℝ f y).IsInvertible :=
    (hf.continuousAt_fderiv one_ne_zero).eventually (hA ▸ A.nhds)
  have h6 : ∀ᶠ y in 𝓝 p, ‖(fderiv ℝ f y).inverse - A.symm‖ < c' := by
    have h : ContinuousAt (fun y => (fderiv ℝ f y).inverse) p :=
      (hA ▸ (contDiffAt_map_inverse (n := 0) A).continuousAt :
        ContinuousAt ContinuousLinearMap.inverse (fderiv ℝ f p)).comp
          (hf.continuousAt_fderiv one_ne_zero)
    have h' := h.eventually (Metric.ball_mem_nhds _ hc')
    simpa only [← hA, ContinuousLinearMap.inverse_equiv, Metric.mem_ball, dist_eq_norm] using h'
  obtain ⟨W, hW, hWp⟩ : ∃ W ∈ 𝓝 p, ∀ y ∈ W, ‖f y - f p - A (y - p)‖ ≤ c * ‖y - p‖ ∧
      f y ∈ Metric.ball (f p) r ∧ f p + A (y - p) ∈ Metric.ball (f p) r ∧ ContDiffAt ℝ 1 f y ∧
        (fderiv ℝ f y).IsInvertible ∧ ‖(fderiv ℝ f y).inverse - A.symm‖ < c' :=
    ⟨_, h1.and (h2.and (h3.and (h4.and (h5.and h6)))), fun _ => id⟩
  have hfW : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => f z.2) (Icc 0 1 ×ˢ W) :=
    fun z hz =>
      ((hWp _ hz.2).2.2.2.1.continuousAt.comp (x := z) continuousAt_snd).continuousWithinAt
  -- from the affine approximation of the coordinates to the coordinates
  have h8 : HasIndexAt (fun y => A.symm (v (f y))) p k := by
    refine (h.pullback_affine A p).of_homotopy hW
      (K := fun z => A.symm (v ((1 - z.1) • (f p + A (z.2 - p)) + z.1 • f z.2))) ?_ (fun q hq => ?_)
      (fun q hq => ?_) fun t ht q hq hz => ?_
    · refine A.symm.continuous.comp_continuousOn (hvU.comp (((continuousOn_const.sub
        continuousOn_fst).smul (by fun_prop)).add (continuousOn_fst.smul hfW)) fun z hz => hB ?_)
      exact convex_ball _ _ (hWp _ hz.2).2.2.1 (hWp _ hz.2).2.1 (sub_nonneg.2 hz.1.2) hz.1.1
        (by ring)
    · simp
    · simp
    · have h9 := hv0 _ (hB (convex_ball _ _ (hWp _ hq).2.2.1 (hWp _ hq).2.1 (sub_nonneg.2 ht.2) ht.1
        (by ring))) (A.symm.map_eq_zero_iff.1 hz)
      refine sub_eq_zero.1 (hcA _ (le_trans (le_of_eq ?_) ((mul_le_of_le_one_left (norm_nonneg _)
        ht.2).trans (hWp _ hq).1)))
      rw [← abs_of_nonneg ht.1, ← Real.norm_eq_abs, ← norm_smul, ← norm_neg]
      congr 1
      have h10 : -A (q - p) - t • (f q - f p - A (q - p)) =
          f p - ((1 - t) • (f p + A (q - p)) + t • f q) := by module
      exact sub_eq_zero.1 (h10.trans (sub_eq_zero.2 h9.symm))
  -- from the derivative at the point to the derivatives near the point
  refine h8.of_homotopy hW
    (K := fun z => (1 - z.1) • A.symm (v (f z.2)) + z.1 • (fderiv ℝ f z.2).inverse (v (f z.2))) ?_
    (fun q hq => ?_) (fun q hq => ?_) fun t ht q hq hz => ?_
  · have hvf := hvU.comp hfW fun z hz => hB (hWp _ hz.2).2.1
    have hinv : ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => (fderiv ℝ f z.2).inverse)
        (Icc 0 1 ×ˢ W) := fun z hz => by
      obtain ⟨B, hB'⟩ := (hWp _ hz.2).2.2.2.2.1
      have h9 := (contDiffAt_map_inverse (𝕜 := ℝ) (n := 0) B).continuousAt
      rw [hB'] at h9
      exact (h9.comp (x := z) (f := fun z : ℝ × EuclideanSpace ℝ (Fin n) => fderiv ℝ f z.2)
        (((hWp _ hz.2).2.2.2.1.continuousAt_fderiv one_ne_zero).comp (x := z)
          continuousAt_snd)).continuousWithinAt
    exact ((continuousOn_const.sub continuousOn_fst).smul
      (A.symm.continuous.comp_continuousOn hvf)).add (continuousOn_fst.smul (hinv.clm_apply hvf))
  · simp
  · simp [VectorField.pullback]
  · have h9 : A.symm (v (f q)) = -(t • ((fderiv ℝ f q).inverse - A.symm) (v (f q))) := by
      rw [eq_neg_iff_add_eq_zero, ← hz]
      simp only [sub_apply, ContinuousLinearEquiv.coe_coe]
      module
    have h10 : v (f q) = 0 := by
      refine hcA' _ ?_
      rw [h9, norm_neg, norm_smul, Real.norm_of_nonneg ht.1]
      refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ?_
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right (hWp _ hq).2.2.2.2.2.le (norm_nonneg _))
    have h11 := (hWp _ hq).1
    rw [hv0 _ (hB (hWp _ hq).2.1) h10, sub_self, zero_sub, norm_neg] at h11
    exact sub_eq_zero.1 (hcA _ h11)

end Published2.VectorField

end
