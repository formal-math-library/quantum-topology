/-
Charts of the boundary of a linked ball that differ by a diffeomorphism of space.
-/
import Canon.FoamCategories.Ball.Linked
import Canon.Lemmas.FloerAnalysis.CR.GLPath
import Canon.Lemmas.Lasagna.DiffeoIsotopy.SpaceMotion
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Charts joined by paths

An orientation-preserving diffeomorphism of `ℝ³` after a chart of the boundary of a linked ball
gives a chart again, and a smooth path of charts joins the two: the diffeomorphism is shrunk to
its linear part at the origin, and that is moved to the identity among the linear maps of
positive determinant.

## Main results

* `FoamCat.BallLink.IsChart.comp_diffeo`: the chart after a positive diffeomorphism.
* `FoamCat.IsPositiveDiffeo.exists_preimage_link`: a link pulled back along one.
* `FoamCat.exists_motion_to_id`: a positive diffeomorphism of `ℝ³` is joined to the identity.
-/

open scoped Manifold ContDiff
open Module Function Knot.Link.Isotopy

noncomputable section

namespace FoamCat

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The entries of a linear map of space. -/
def linearEntries (L : E₃ →L[ℝ] E₃) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun r i => L (EuclideanSpace.single i 1) r

theorem linearEntries_det (L : E₃ →L[ℝ] E₃) :
    (linearEntries L).det = LinearMap.det (L : E₃ →ₗ[ℝ] E₃) := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  congr 1

/-- The linear map of space with given entries. -/
def ofEntries (M : Matrix (Fin 3) (Fin 3) ℝ) : E₃ →L[ℝ] E₃ :=
  ∑ i, ∑ r, M r i • (EuclideanSpace.proj i).smulRight (EuclideanSpace.single r (1 : ℝ))

theorem linearEntries_ofEntries (M : Matrix (Fin 3) (Fin 3) ℝ) :
    linearEntries (ofEntries M) = M := by
  ext r i
  simp [linearEntries, ofEntries, Fin.sum_univ_three]
  fin_cases r <;> fin_cases i <;> simp

theorem linearEntries_injective : Injective linearEntries := fun L L' h => by
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.ext fun i => ?_)
  ext r
  simpa [linearEntries] using congrFun (congrFun h r) i

/-- A smooth bijection of space with everywhere positive Jacobian. -/
def IsPositiveDiffeo (g : E₃ → E₃) : Prop :=
  ContDiff ℝ ∞ g ∧ Bijective g ∧ ∀ x, 0 < LinearMap.det (fderiv ℝ g x : E₃ →ₗ[ℝ] E₃)

/-- Applying a map of positive determinant to the last three vectors of a positive frame keeps it
positive. -/
theorem IsPositiveFrame.cons_map {W : Type*} [TopologicalSpace W]
    [ChartedSpace (EuclideanHalfSpace 4) W] [IsManifold (𝓡∂ 4) ∞ W]
    {o : Manifold.Orientation (𝓡∂ 4) W} {x : W} {ν : TangentSpace (𝓡∂ 4) x}
    {D : E₃ →L[ℝ] TangentSpace (𝓡∂ 4) x} {L : E₃ →L[ℝ] E₃}
    (h : IsPositiveFrame o x (Fin.cons ν fun i => D (EuclideanSpace.single i (1 : ℝ))))
    (hL : 0 < LinearMap.det (L : E₃ →ₗ[ℝ] E₃)) :
    IsPositiveFrame o x (Fin.cons ν fun i => D (L (EuclideanSpace.single i (1 : ℝ)))) := by
  obtain ⟨b, hb, hbo⟩ := h
  let σ := finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 4))
  let e : Basis (Fin 4) ℝ (TangentSpace (𝓡∂ 4) x) := b.reindex σ
  have he : ∀ j, e j = (Fin.cons ν fun i => D (EuclideanSpace.single i (1 : ℝ)) :
      Fin 4 → TangentSpace (𝓡∂ 4) x) j := fun j => (b.reindex_apply σ j).trans (hb j)
  let M : Matrix (Fin 4) (Fin 4) ℝ := fun r j =>
    (Fin.cons (if r = 0 then (1 : ℝ) else 0)
      (fun i => (Fin.cons (0 : ℝ) (fun r => linearEntries L r i) : Fin 4 → ℝ) r) :
        Fin 4 → ℝ) j
  have hM : 0 < M.det := by
    have : M.det = (linearEntries L).det := by
      rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
      simp [M, Matrix.submatrix, Matrix.of]
      rfl
    rwa [this, linearEntries_det]
  have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 4) x) := Module.Finite.of_basis e
  let T₀ : TangentSpace (𝓡∂ 4) x →ₗ[ℝ] TangentSpace (𝓡∂ 4) x := Matrix.toLin e e M
  have hT₀ : 0 < LinearMap.det T₀ := by rwa [LinearMap.det_toLin]
  let T : TangentSpace (𝓡∂ 4) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 4) x :=
    T₀.equivOfDetNeZero hT₀.ne'
  refine ⟨b.map T, fun j => ?_, ?_⟩
  · rw [Basis.map_apply, show b (Fin.cast _ j) = e j from (b.reindex_apply σ j).symm]
    show T₀ (e j) = _
    rw [Matrix.toLin_self]
    refine Fin.cases ?_ (fun i => ?_) j
    · simp [M, he]
    · have hs : L (EuclideanSpace.single i (1 : ℝ)) =
          ∑ r, linearEntries L r i • EuclideanSpace.single r (1 : ℝ) := by
        ext r
        fin_cases r <;> simp [linearEntries, Fin.sum_univ_three]
      simp [M, he, Fin.sum_univ_succ, hs, map_smul]
  · rw [Basis.orientation_map, hbo]
    refine ((o.toFun x).map_eq_iff_det_pos T (finrank_eq_card_basis b).symm).2 ?_
    exact hT₀

/-- A chart after a positive diffeomorphism of space is a chart. -/
theorem BallLink.IsChart.comp_diffeo {X : BallLink} {p : X.space} {ψ : E₃ → X.space}
    (h : X.IsChart p ψ) {g : E₃ → E₃} (hg : IsPositiveDiffeo g) : X.IsChart p (ψ ∘ g) := by
  obtain ⟨hp, hn, hs, hi, hd, hr, ho⟩ := h
  obtain ⟨hgs, hgb, hgd⟩ := hg
  have hm : ∀ x, mfderiv (𝓡 3) (𝓡∂ 4) (ψ ∘ g) x =
      (mfderiv (𝓡 3) (𝓡∂ 4) ψ (g x)).comp (fderiv ℝ g x) := fun x => by
    rw [mfderiv_comp x ((hs (g x)).mdifferentiableAt (by simp))
      ((hgs.differentiable (by simp) x).mdifferentiableAt), mfderiv_eq_fderiv]
    rfl
  have hk : ∀ x, Injective (fderiv ℝ g x) := fun x =>
    ((fderiv ℝ g x : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero (hgd x).ne').injective
  refine ⟨hp, hn, hs.comp hgs.contMDiff, hi.comp hgb.injective, fun x => ?_, ?_, fun x ν hν => ?_⟩
  · rw [hm x]
    exact (hd (g x)).comp (hk x)
  · rw [hgb.surjective.range_comp]
    exact hr
  · have := IsPositiveFrame.cons_map (ho (g x) ν hν) (hgd x)
    obtain ⟨b, hb, hbo⟩ := this
    refine ⟨b, fun i => (hb i).trans ?_, hbo⟩
    congr 1
    funext j
    exact (DFunLike.congr_fun (hm x) _).symm

/-- A positive diffeomorphism of space is joined to the identity by a smooth path of them, resting
near both ends. -/
theorem exists_motion_to_id {g : E₃ → E₃} (hg : IsPositiveDiffeo g) :
    ∃ H : ℝ → E₃ → E₃, ContDiff ℝ ∞ (fun q : ℝ × E₃ => H q.1 q.2) ∧
      (∀ t, IsPositiveDiffeo (H t)) ∧ (∀ t ≤ 1 / 6, H t = id) ∧ ∀ t, 5 / 6 ≤ t → H t = g := by
  obtain ⟨hgs, hgb, hgd⟩ := hg
  obtain ⟨γ, hγs, hγd, hγ0, hγ1⟩ := FloerAnalysis.exists_smooth_path_of_det_pos
    (A := linearEntries (fderiv ℝ g 0)) (by rw [linearEntries_det]; exact hgd 0)
  have hof : ∀ t, 0 < LinearMap.det (ofEntries (γ t) : E₃ →ₗ[ℝ] E₃) := fun t => by
    rw [← linearEntries_det, linearEntries_ofEntries]
    exact hγd t
  let A : Lasagna.SpaceMotion (ℝ × ℝ) := Lasagna.SpaceMotion.linear (fun q => ofEntries (γ q.2))
    (ContDiff.sum fun i _ => ContDiff.sum fun r _ =>
      ((hγs r i).comp contDiff_snd).smul contDiff_const)
    fun q => ((ofEntries (γ q.2) : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero (hof q.2).ne').injective
  let G : Lasagna.SpaceMotion ℝ :=
    { toFun := fun _ => g
      contDiff' := hgs.comp contDiff_snd
      injective' := fun _ => hgb.injective
      fderiv_injective' := fun _ x =>
        ((fderiv ℝ g x : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero (hgd x).ne').injective }
  let B : Lasagna.SpaceMotion (ℝ × ℝ) := G.shrink.reparam (fun q => (q.2, q.1))
    (contDiff_snd.prodMk contDiff_fst)
  have hlin : ofEntries (γ 1) = fderiv ℝ g 0 :=
    linearEntries_injective ((linearEntries_ofEntries _).trans (hγ1 1 le_rfl))
  have h : ∀ p x, A.toFun (p, 1) x = B.toFun (p, 0) x := fun p x => by
    show ofEntries (γ 1) x = G.shrinkFun (0, p) x
    rw [G.shrinkFun_zero, hlin]
  refine ⟨fun t => (A.concat B h).toFun (0, t),
    (A.concat B h).contDiff'.comp (f := fun q : ℝ × E₃ => (((0 : ℝ), q.1), q.2))
      (((contDiff_const.prodMk contDiff_fst)).prodMk contDiff_snd), fun t => ?_, fun t ht => ?_,
    fun t ht => ?_⟩
  · show IsPositiveDiffeo ((A.concat B h).toFun (0, t))
    by_cases ht : t ≤ 1 / 2
    · rw [show (A.concat B h).toFun (0, t) =
        ofEntries (γ (profile (2 * t))) from funext (A.concat_of_le B h (q := (0, t)) ht)]
      refine ⟨(ofEntries _).contDiff, ((ofEntries (γ (profile (2 * t))) :
        E₃ →ₗ[ℝ] E₃).equivOfDetNeZero (hof _).ne').bijective, fun x => ?_⟩
      rw [ContinuousLinearMap.fderiv]
      exact hof _
    · rw [show (A.concat B h).toFun (0, t) = G.shrinkFun (profile (2 * t - 1), 0) from
        funext (A.concat_of_ge B h (q := (0, t)) (not_le.1 ht).le)]
      set s := profile (2 * t - 1)
      refine ⟨G.shrink.contDiff_apply (s, 0), ⟨G.shrink.injective' (s, 0), fun y => ?_⟩,
        fun x => ?_⟩
      · by_cases hs : s = 0
        · obtain ⟨u, hu⟩ := ((fderiv ℝ g 0 : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero
            (hgd 0).ne').surjective y
          exact ⟨u, by rw [hs, G.shrinkFun_zero]; exact hu⟩
        · obtain ⟨v, hv⟩ := hgb.surjective (s • (y - s • g 0) + g 0)
          exact ⟨s⁻¹ • v, by
            rw [G.shrinkFun_of_ne_zero hs]
            show s • g 0 + s⁻¹ • (g (s • s⁻¹ • v) - g 0) = y
            rw [smul_inv_smul₀ hs, hv, add_sub_cancel_right, inv_smul_smul₀ hs, add_sub_cancel]⟩
      · rw [(G.hasFDerivAt_shrinkFun s 0 x).fderiv]
        exact hgd _
  · funext x
    show (A.concat B h).toFun (0, t) x = x
    rw [A.concat_of_le B h (q := (0, t)) (by simpa using le_trans ht (by norm_num)),
      profile_of_le (by linarith)]
    show ofEntries (γ 0) x = x
    rw [linearEntries_injective (a₁ := ofEntries (γ 0)) (a₂ := ContinuousLinearMap.id ℝ E₃)]
    · rfl
    · rw [linearEntries_ofEntries, hγ0 0 le_rfl]
      ext r i
      simp [linearEntries, Matrix.one_apply]
  · funext x
    show (A.concat B h).toFun (0, t) x = g x
    rw [A.concat_of_ge B h (q := (0, t)) (by simpa using le_trans (by norm_num) ht),
      profile_of_ge (by linarith)]
    exact G.shrink_one 0 x

/-- The derivatives of a positive diffeomorphism are invertible. -/
def IsPositiveDiffeo.derivEquiv {g : E₃ → E₃} (hg : IsPositiveDiffeo g) (x : E₃) : E₃ ≃L[ℝ] E₃ :=
  ((fderiv ℝ g x : E₃ →ₗ[ℝ] E₃).equivOfDetNeZero (hg.2.2 x).ne').toContinuousLinearEquiv

/-- A positive diffeomorphism of space carries some link onto any given one. -/
theorem IsPositiveDiffeo.exists_preimage_link {g : E₃ → E₃} (hg : IsPositiveDiffeo g) {n : ℕ}
    (L : Knot.Link (𝓡 3) E₃ n) : ∃ K : Knot.Link (𝓡 3) E₃ n, ∀ i t, g (K i t) = L i t := by
  have hcoe : ∀ x, (hg.derivEquiv x : E₃ →L[ℝ] E₃) = fderiv ℝ g x := fun x => by
    ext v
    rfl
  have hd : ∀ x, HasFDerivAt g (hg.derivEquiv x : E₃ →L[ℝ] E₃) x := fun x => by
    rw [hcoe]
    exact (hg.1.differentiable (by simp) x).hasFDerivAt
  have ho : IsOpenMap g := isOpenMap_iff_nhds_le.2 fun x => by
    have := (hg.1.contDiffAt.hasStrictFDerivAt' (hd x) (by simp)).map_nhds_eq_of_equiv
    exact this.ge
  let e : E₃ ≃ₜ E₃ :=
    (Equiv.ofBijective g hg.2.1).toHomeomorphOfContinuousOpen hg.1.continuous ho
  have he : ContDiff ℝ ∞ e.symm := e.contDiff_symm (f₀' := hg.derivEquiv) hd hg.1
  refine ⟨L.map e.symm he.contMDiff e.symm.injective fun x => ?_, fun i t => ?_⟩
  · rw [mfderiv_eq_fderiv]
    refine Function.LeftInverse.injective (g := fderiv ℝ g (e.symm x)) fun v => ?_
    have h := fderiv_comp x (hg.1.differentiable (by simp) (e.symm x))
      (he.differentiable (by simp) x)
    rw [show g ∘ e.symm = id from funext e.apply_symm_apply, fderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  · exact e.apply_symm_apply (L i t)

end FoamCat

end
