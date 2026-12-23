/-
The orientation that the coframe of a link cobordism gives to its surface.
-/
import Canon.Lemmas.Knot.Cobordism.ChartOrientation
import Canon.Lemmas.Manifold.Orientation.OfForm

/-!
# Surfaces oriented by a coframe

Let `F` be a surface with boundary, smoothly immersed in a set that is covered by parametrizations
on which a pair `c` of forms is positive.  Then the exterior product of `c` restricted to the
tangent planes of `F` is nowhere zero, and its sign is locally constant in charts, whether or not
`c` depends continuously on the point.  So it orients `F`, without any hypothesis of connectedness
or of orientability.

## Main results

* `Knot.exists_orientation_of_wedge_neg`: the orientation whose bases have negative product.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module Function

noncomputable section

namespace Knot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Set E}
  {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)} {F : Set E}
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]

/-- The determinant of the two components of the images of two vectors of the plane. -/
def pairForm (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ) :
    EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ :=
  (Basis.finTwoProd ℝ).det.compLinearMap P

theorem pairForm_apply (P : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ)
    (v : Fin 2 → EuclideanSpace ℝ (Fin 2)) :
    pairForm P v = (P (v 0)).1 * (P (v 1)).2 - (P (v 1)).1 * (P (v 0)).2 := by
  simp [pairForm, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply]

/-- **The orientation given by a coframe.**  A surface immersed in a set covered by positive
parametrizations has an orientation whose positive bases are those on whose images the exterior
product of the coframe is negative. -/
theorem exists_orientation_of_wedge_neg (hFS : F ⊆ S)
    (hι : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ (Subtype.val : F → E))
    (hinj : ∀ x : F, Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x))
    (hcov : ∀ x : F, ∃ V χ, IsPositiveChart S c V χ ∧ (x : E) ∈ χ '' V) :
    ∃ o : Manifold.Orientation (𝓡∂ 2) F, ∀ (x : F) (b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) x)),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) x)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (o.toFun x) ↔
        wedge (c x) (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x (b 0))
          (mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x (b 1)) < 0 := by
  classical
  let dv : ∀ x : F, EuclideanSpace ℝ (Fin 2) →L[ℝ] E := fun x =>
    mfderiv (𝓡∂ 2) 𝓘(ℝ, E) (Subtype.val : F → E) x
  have hinj' : ∀ x, Injective (dv x) := hinj
  let ω₂ : ∀ x : F, EuclideanSpace ℝ (Fin 2) [⋀^Fin 2]→ₗ[ℝ] ℝ := fun x =>
    -pairForm (((c x).1.prod (c x).2).comp (dv x) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ)
  have hω₂ : ∀ x v, ω₂ x v = -wedge (c x) (dv x (v 0)) (dv x (v 1)) := fun x v => by
    simp [ω₂, pairForm_apply, wedge]
  let D : (F → ℂ) → F → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ := fun g x =>
    (Complex.equivRealProdCLM : ℂ →L[ℝ] ℝ × ℝ).comp
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) g x : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)
  -- in a positive parametrization the form is a negative multiple of the determinant
  have hloc : ∀ x₀ : F, ∃ g : F → ℂ, ∀ᶠ x in 𝓝 x₀, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ g x ∧
      Injective (D g x) ∧ ∃ w : ℝ, 0 < w ∧ ∀ v,
        ω₂ x v = -w * pairForm (D g x : _ →ₗ[ℝ] ℝ × ℝ) v := by
    intro x₀
    obtain ⟨V, χ, hχ, hx₀⟩ := hcov x₀
    obtain ⟨g, hg⟩ := hχ.exists_coordinate hFS hι hx₀
    refine ⟨g, ?_⟩
    filter_upwards [hg, hg.eventually_nhds] with x hx hx'
    set r := Complex.equivRealProdCLM (g x) with hr
    have hd : ∀ u, dv x u = (D g x u).1 • fderiv ℝ χ r (1, 0) + (D g x u).2 • fderiv ℝ χ r (0, 1) :=
      fun u => (mfderiv_val_eq_of_coordinate (hx.1.mdifferentiableAt (by simp))
        (hχ.differentiableAt hx.2.1) (hx'.mono fun y hy => hy.2.2) u).trans
        (continuousLinearMap_apply_prodMk (fderiv ℝ χ r) _ _)
    refine ⟨hx.1, fun u u' h => hinj' x (Eq.trans ((hd u).trans (congrArg (fun p : ℝ × ℝ =>
      p.1 • fderiv ℝ χ r (1, 0) + p.2 • fderiv ℝ χ r (0, 1)) h)) (hd u').symm),
      _, hχ.wedge_pos hx.2.1, fun v => ?_⟩
    rw [hω₂, ← hx.2.2, hd, hd, pairForm_apply]
    simp only [wedge, map_add, map_smul, smul_eq_mul, ContinuousLinearMap.coe_coe]
    ring
  have hne₂ : ∀ x, ω₂ x ≠ 0 := by
    intro x h0
    obtain ⟨g, hg⟩ := hloc x
    obtain ⟨-, hd, w, hw, hv⟩ := hg.self_of_nhds
    have hs : Surjective (D g x : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℝ × ℝ) :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (finrank_euclideanSpace_fin.trans (by simp))).1 hd
    obtain ⟨u₀, hu₀⟩ := hs (1, 0)
    obtain ⟨u₁, hu₁⟩ := hs (0, 1)
    have h1 := hv ![u₀, u₁]
    rw [h0, AlternatingMap.zero_apply, pairForm_apply] at h1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hu₀, hu₁] at h1
    linarith
  -- the form on the model indices
  let σ := (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))).symm
  let θ : ∀ x : F, TangentSpace (𝓡∂ 2) x [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))]→ₗ[ℝ] ℝ :=
    fun x => (ω₂ x).domDomCongr σ
  have hω : ∀ x, θ x ≠ 0 := fun x h =>
    hne₂ x ((AlternatingMap.domDomCongr_eq_zero_iff σ (ω₂ x)).1 h)
  refine ⟨⟨fun x => rayOfNeZero ℝ (θ x) (hω x), fun x₀ => ?_⟩, fun x b => ?_⟩
  · obtain ⟨g, hg⟩ := hloc x₀
    obtain ⟨hg₀, -, w₀, hw₀, hv₀⟩ := hg.self_of_nhds
    let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) :=
      Module.finBasis ℝ (EuclideanSpace ℝ (Fin 2))
    let J : F → EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ := fun x =>
      (mvfderiv (𝓡∂ 2) g x).comp (tangentCoordChange (𝓡∂ 2) x₀ x x)
    have hJ : ContinuousAt J x₀ :=
      Manifold.continuousAt_mvfderiv_comp_tangentCoordChange (hg₀.of_le (by simp))
    let δ : F → ℝ := fun x => pairForm (D g x : _ →ₗ[ℝ] ℝ × ℝ)
      fun j => tangentCoordChange (𝓡∂ 2) x₀ x x (e (σ j))
    have hδc : ContinuousAt δ x₀ := by
      have hj : ∀ j, ContinuousAt (fun x => Complex.equivRealProdCLM (J x (e (σ j)))) x₀ :=
        fun j => Complex.equivRealProdCLM.continuous.continuousAt.comp
          (hJ.clm_apply continuousAt_const)
      exact (((hj 0).fst.mul (hj 1).snd).sub ((hj 1).fst.mul (hj 0).snd)).congr
        (Eventually.of_forall fun x => (pairForm_apply (D g x : _ →ₗ[ℝ] ℝ × ℝ)
          fun j => tangentCoordChange (𝓡∂ 2) x₀ x x (e (σ j))).symm)
    have hδ₀ : θ x₀ e = -w₀ * δ x₀ := by
      refine (hv₀ fun j => e (σ j)).trans ?_
      exact congrArg (fun v => -w₀ * pairForm (D g x₀ : _ →ₗ[ℝ] ℝ × ℝ) v)
        (funext fun j => (tangentCoordChange_self (mem_extChartAt_source x₀)).symm)
    have hne : δ x₀ ≠ 0 := fun h => AlternatingMap.apply_basis_ne_zero (R := ℝ)
      (e : Basis _ ℝ (TangentSpace (𝓡∂ 2) x₀)) (θ x₀) (hω x₀)
      (hδ₀.trans (by rw [h, mul_zero]))
    filter_upwards [hg, extChartAt_source_mem_nhds (I := 𝓡∂ 2) x₀,
      (hδc.mul continuousAt_const).eventually (lt_mem_nhds (mul_self_pos.2 hne))]
      with x hx hxs hpos
    obtain ⟨-, -, w, hw, hv⟩ := hx
    have hin : ∀ v, tangentCoordChange (𝓡∂ 2) x x₀ x (tangentCoordChange (𝓡∂ 2) x₀ x x v) = v :=
      fun v => (tangentCoordChange_comp ⟨⟨hxs, mem_extChartAt_source x⟩, hxs⟩).trans
        (tangentCoordChange_self hxs)
    have hout : ∀ v, tangentCoordChange (𝓡∂ 2) x₀ x x (tangentCoordChange (𝓡∂ 2) x x₀ x v) = v :=
      fun v => (tangentCoordChange_comp
        ⟨⟨mem_extChartAt_source x, hxs⟩, mem_extChartAt_source x⟩).trans
        (tangentCoordChange_self (mem_extChartAt_source x))
    let A₀ : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      LinearEquiv.ofLinearMap (f := (tangentCoordChange (𝓡∂ 2) x x₀ x : _ →ₗ[ℝ] _))
        (g := (tangentCoordChange (𝓡∂ 2) x₀ x x : _ →ₗ[ℝ] _))
        (LinearMap.ext hin) (LinearMap.ext hout)
    let A : TangentSpace (𝓡∂ 2) x ≃ₗ[ℝ] TangentSpace (𝓡∂ 2) x₀ := A₀
    refine ⟨A, fun v => rfl, ?_⟩
    rw [_root_.Orientation.map_apply]
    refine (AlternatingMap.rayOfNeZero_eq_iff_mul_pos e _ _ _ _).2 ?_
    show 0 < (θ x fun i => tangentCoordChange (𝓡∂ 2) x₀ x x (e i)) * θ x₀ e
    rw [hδ₀, show (θ x fun i => tangentCoordChange (𝓡∂ 2) x₀ x x (e i)) = -w * δ x from hv _]
    have hp : 0 < δ x * δ x₀ := hpos
    have := mul_pos (mul_pos hw hw₀) hp
    linarith
  · have hb : ω₂ x b = -wedge (c x) (dv x (b 0)) (dv x (b 1)) := hω₂ x b
    rw [_root_.Orientation.reindex_apply, Basis.orientation]
    refine (AlternatingMap.rayOfNeZero_eq_iff_mul_pos b _ _ _ _).trans ?_
    rw [Basis.det_self, one_mul]
    show 0 < ω₂ x b ↔ wedge (c x) (dv x (b 0)) (dv x (b 1)) < 0
    rw [hb, neg_pos]

end Knot

end
