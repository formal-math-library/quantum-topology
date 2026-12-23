/-
Tubes around knots in closed oriented three-manifolds.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.SmoothRetraction
import Canon.Lemmas.Skein.CoreTube
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Tubes around knots in compact three-manifolds

A compact three-manifold is a smooth retract of an open subset of a Euclidean space.  For all
vectors outside a set of Hausdorff dimension less than that of the space, the projection of the
vector to the tangent spaces along a closed curve is nowhere a multiple of the velocity, so the
curve is the core of a band; the band gives an orientation-preserving tube.

## Main results

* `Knot.exists_forall_apply_ne_zero`: a one-parameter family of linear maps of rank at least two
  has a vector which is in none of the kernels.
* `Knot.Link.exists_tube_of_compactSpace`: the tube.
* `Knot.Link.nonempty_tube_of_compactSpace`: tubes of links.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace Knot

/-- A smooth one-parameter family of linear maps of rank at least two has a vector which lies in
none of the kernels. -/
theorem exists_forall_apply_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {Q : ℝ → E →L[ℝ] F} (hQ : ContDiff ℝ ∞ Q)
    (hrank : ∀ s, 2 ≤ finrank ℝ (LinearMap.range (Q s : E →ₗ[ℝ] F))) :
    ∃ c : E, ∀ s, Q s c ≠ 0 := by
  have key : ∀ s₀, ∃ t ∈ 𝓝 s₀, dimH {c : E | ∃ s ∈ t, Q s c = 0} ≤
      ((finrank ℝ E - 1 : ℕ) : ENNReal) := by
    intro s₀
    set L : E →ₗ[ℝ] F := (Q s₀ : E →ₗ[ℝ] F)
    obtain ⟨V, hV⟩ := Submodule.exists_isCompl (LinearMap.ker L)
    obtain ⟨π, hπ⟩ := (L.comp V.subtype).exists_leftInverse_of_injective (by
      rw [LinearMap.ker_comp, ← Submodule.disjoint_iff_comap_eq_bot]
      exact hV.disjoint.symm)
    let π' : F →L[ℝ] V := LinearMap.toContinuousLinearMap π
    let A : ℝ → V →L[ℝ] V := fun s => π'.comp ((Q s).comp V.subtypeL)
    have hA : ContDiff ℝ ∞ A := by fun_prop
    have hA₀ : A s₀ = 1 := ContinuousLinearMap.ext fun v => congr($hπ v)
    have hone : IsUnit (A s₀) := hA₀ ▸ isUnit_one
    have hu : A ⁻¹' {a | IsUnit a} ∈ 𝓝 s₀ :=
      hA.continuous.continuousAt.preimage_mem_nhds ((Units.isOpen (R := V →L[ℝ] V)).mem_nhds hone)
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
    refine ⟨Metric.ball s₀ ε, Metric.ball_mem_nhds _ hε, ?_⟩
    set W := LinearMap.ker L
    let G : ℝ × W → E := fun x =>
      (x.2 : E) - (Ring.inverse (A x.1) (π' (Q x.1 x.2)) : E)
    have hG : ContDiffOn ℝ 1 G (Metric.ball s₀ ε ×ˢ univ) := fun x hx => by
      obtain ⟨u, hu'⟩ := hball hx.1
      have h1 : ContDiffAt ℝ ∞ (fun y : ℝ × W => Ring.inverse (A y.1)) x := by
        have h : ContDiffAt ℝ ∞ (Ring.inverse : (V →L[ℝ] V) → V →L[ℝ] V) (A x.1) :=
          hu' ▸ contDiffAt_ringInverse ℝ (R := V →L[ℝ] V) u
        exact h.comp x (hA.comp contDiff_fst).contDiffAt
      have h2 : ContDiff ℝ ∞ fun y : ℝ × W => π' (Q y.1 (W.subtypeL y.2)) :=
        π'.contDiff.comp ((hQ.comp contDiff_fst).clm_apply
          (W.subtypeL.contDiff.comp contDiff_snd))
      have h3 : ContDiffAt ℝ ∞ G x :=
        (W.subtypeL.contDiff.comp contDiff_snd).contDiffAt.sub
          (V.subtypeL.contDiff.contDiffAt.comp x (h1.clm_apply h2.contDiffAt))
      exact (h3.of_le (WithTop.coe_le_coe.2 le_top)).contDiffWithinAt
    have hsub : {c : E | ∃ s ∈ Metric.ball s₀ ε, Q s c = 0} ⊆
        G '' (Metric.ball s₀ ε ×ˢ univ) := by
      rintro c ⟨s, hs, hc⟩
      obtain ⟨w', hw', v', hv', rfl⟩ :=
        Submodule.mem_sup.1 (hV.sup_eq_top ▸ Submodule.mem_top : c ∈ W ⊔ V)
      let w : W := ⟨w', hw'⟩
      let v : V := ⟨v', hv'⟩
      refine ⟨(s, w), ⟨hs, mem_univ _⟩, ?_⟩
      have h1 : π' (Q s w) = -A s v := by
        rw [eq_neg_iff_add_eq_zero]
        change π' (Q s w) + π' (Q s v) = 0
        rw [← map_add, ← map_add, hc, map_zero]
      have h2 : Ring.inverse (A s) (A s v) = v := by
        exact DFunLike.congr_fun (Ring.inverse_mul_cancel (A s) (hball hs)) v
      show (w : E) - (Ring.inverse (A s) (π' (Q s w)) : E) = w' + v'
      rw [h1, map_neg, h2]
      simp [w, v]
    have hdim : finrank ℝ (ℝ × W) ≤ finrank ℝ E - 1 := by
      have h1 := L.finrank_range_add_finrank_ker
      have h2 := hrank s₀
      rw [Module.finrank_prod, Module.finrank_self]
      change 1 + finrank ℝ (LinearMap.ker L) ≤ _
      change 2 ≤ finrank ℝ (LinearMap.range L) at h2
      omega
    calc dimH {c : E | ∃ s ∈ Metric.ball s₀ ε, Q s c = 0}
        ≤ dimH (G '' (Metric.ball s₀ ε ×ˢ univ)) := dimH_mono hsub
      _ ≤ dimH (Metric.ball s₀ ε ×ˢ (univ : Set W)) :=
        hG.dimH_image_le ((convex_ball _ _).prod convex_univ) subset_rfl
      _ ≤ dimH (univ : Set (ℝ × W)) := dimH_mono (subset_univ _)
      _ = finrank ℝ (ℝ × W) := Real.dimH_univ_eq_finrank _
      _ ≤ ((finrank ℝ E - 1 : ℕ) : ENNReal) := Nat.cast_le.2 hdim
  choose t ht hdim using key
  obtain ⟨S, hS, hcover⟩ := countable_cover_nhds ht
  have := hS.to_subtype
  set B : Set E := ⋃ s₀ : S, {c | ∃ s ∈ t s₀, Q s c = 0}
  have hpos : 0 < finrank ℝ E :=
    lt_of_lt_of_le two_pos ((hrank 0).trans (LinearMap.finrank_range_le _))
  have hB : dimH B < finrank ℝ E := by
    rw [dimH_iUnion]
    refine lt_of_le_of_lt (iSup_le fun i => hdim i) ?_
    exact_mod_cast Nat.sub_lt hpos one_pos
  obtain ⟨c, hc⟩ := (dense_compl_of_dimH_lt_finrank hB).nonempty
  refine ⟨c, fun s hs => hc ?_⟩
  have hmem := eq_univ_iff_forall.1 hcover s
  simp only [mem_iUnion] at hmem
  obtain ⟨i, hi, hsi⟩ := hmem
  exact mem_iUnion.2 ⟨⟨i, hi⟩, s, hsi, hs⟩

namespace Tube

/-- The coordinates `q ↦ (2π q₀, q₁ + q₂ i)` of `ℝ × ℂ` on `ℝ³`. -/
def periodCoord : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] ℝ × ℂ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q => (2 * Real.pi * q 0, ⟨q 1, q 2⟩)
      map_add' := fun q q' => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [mul_add]
      map_smul' := fun c q => by
        refine Prod.ext ?_ (Complex.ext ?_ ?_) <;> simp [mul_left_comm]
      invFun := fun p => !₂[p.1 / (2 * Real.pi), p.2.re, p.2.im]
      left_inv := fun q => by
        have hpi := Real.pi_ne_zero
        ext i
        fin_cases i <;> simp
      right_inv := fun p => by
        have hpi := Real.pi_ne_zero
        ext <;> simp
        field_simp }

/-- The inverse of the coordinate map. -/
theorem periodCoord_symm_apply (t : ℝ) (w : ℂ) :
    periodCoord.symm (t, w) = !₂[t / (2 * Real.pi), w.re, w.im] := rfl

/-- The coordinates preserve orientation. -/
theorem preserves_periodCoord :
    (Manifold.Orientation.euclidean 3).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) Manifold3.stdOrientationRealComplex) periodCoord := by
  intro x
  refine ⟨periodCoord.toLinearEquiv, fun v => ?_, ?_⟩
  · rw [mfderiv_eq_fderiv, periodCoord.fderiv]
    rfl
  · change _root_.Orientation.reindex ℝ (ℝ × ℂ) (finCongr periodCoord.toLinearEquiv.finrank_eq)
        (_root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3))))
          periodCoord.toLinearEquiv
          (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
            (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
            (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation)) =
      Manifold3.stdOrientationRealComplex
    rw [← Basis.orientation_reindex, ← Basis.orientation_map, ← Basis.orientation_reindex,
      Manifold3.stdOrientationRealComplex_eq]
    refine Eq.symm ((Basis.orientation_eq_iff_det_pos _ _).2 ?_)
    rw [Basis.det_reindex]
    have e : (⇑((((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)).map
            periodCoord.toLinearEquiv).reindex (finCongr periodCoord.toLinearEquiv.finrank_eq)) ∘
        finCongr Manifold3.finrank_real_prod_complex.symm) =
        fun j : Fin 3 => periodCoord (EuclideanSpace.single j (1 : ℝ)) := by
      funext j
      simp [Basis.reindex_apply, Fin.cast]
    rw [e, Basis.det_apply, Matrix.det_fin_three]
    simp [periodCoord, Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two]
    positivity

end Tube

namespace Link

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M]

/-- A knot in a compact three-manifold is the core of a band. -/
theorem exists_band_of_compactSpace (L : Link (𝓡 3) M 1) :
    ∃ b : ℝ × ℝ → M, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b ∧ (∀ s t, b (s + 1, t) = b (s, t)) ∧
      (∀ s, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (s, 0))) ∧
      ∀ s, b (s, 0) = L 0 (2 * Real.pi * s) := by
  have : Nonempty M := ⟨L 0 0⟩
  obtain ⟨N, ι, U, r, hι, hU, hr, hmem, hri⟩ := Manifold.exists_smooth_retraction (n := 3) (M := M)
  let γ : ℝ → M := fun s => L 0 (2 * Real.pi * s)
  have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    (L.contMDiff 0).comp (contDiff_const.mul contDiff_id).contMDiff
  let c₀ : ℝ → EuclideanSpace ℝ (Fin N) := ι ∘ γ
  have hc₀ : ContDiff ℝ ∞ c₀ := contMDiff_iff_contDiff.1 (hι.comp hγ)
  have hρ : ContDiffOn ℝ ∞ (ι ∘ r) U := contMDiffOn_iff_contDiffOn.1 (hι.comp_contMDiffOn hr)
  let P : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun s =>
    fderiv ℝ (ι ∘ r) (c₀ s)
  have hρd : ∀ v ∈ U, HasFDerivAt (ι ∘ r) (fderiv ℝ (ι ∘ r) v) v := fun v hv =>
    ((hρ.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hv)).hasFDerivAt
  have hP : ContDiff ℝ ∞ P :=
    contDiffOn_univ.1 ((hρ.fderiv_of_isOpen hU (by simp)).comp hc₀.contDiffOn fun s _ => hmem _)
  set w : ℝ → EuclideanSpace ℝ (Fin N) := deriv c₀
  have hw : ContDiff ℝ ∞ w := (contDiff_infty_iff_deriv.1 hc₀).2
  have hPw : ∀ s, P s (w s) = w s := fun s => by
    have h1 := (hρd _ (hmem (γ s))).comp_hasDerivAt s
      ((hc₀.differentiable (by simp)) s).hasDerivAt
    have h2 : (ι ∘ r) ∘ c₀ = c₀ := funext fun x => congrArg ι (hri _)
    rw [h2] at h1
    exact h1.unique ((hc₀.differentiable (by simp)) s).hasDerivAt
  let A : ∀ x : M, EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun x =>
    mfderiv (𝓡 3) (𝓡 N) ι x
  have hAinj : ∀ x, Function.Injective (A x) := fun x => by
    have h1 : mfderiv (𝓡 3) (𝓡 3) (r ∘ ι) x =
        (mfderiv (𝓡 N) (𝓡 3) r (ι x)).comp (mfderiv (𝓡 3) (𝓡 N) ι x) :=
      mfderiv_comp x ((hr.contMDiffAt (hU.mem_nhds (hmem x))).mdifferentiableAt (by simp))
        (hι.mdifferentiableAt (by simp))
    rw [show r ∘ ι = id from funext hri, mfderiv_id] at h1
    exact fun u v huv => (DFunLike.congr_fun h1 u).trans
      ((congrArg (mfderiv (𝓡 N) (𝓡 3) r (ι x)) huv).trans (DFunLike.congr_fun h1 v).symm)
  have hPA : ∀ s v, P s (A (γ s) v) = A (γ s) v := fun s v => by
    have h1 : mfderiv (𝓡 3) (𝓡 N) ((ι ∘ r) ∘ ι) (γ s) =
        (mfderiv (𝓡 N) (𝓡 N) (ι ∘ r) (c₀ s)).comp (mfderiv (𝓡 3) (𝓡 N) ι (γ s)) :=
      mfderiv_comp (γ s) ((hρd _ (hmem (γ s))).differentiableAt.mdifferentiableAt)
        (hι.mdifferentiableAt (by simp))
    rw [show (ι ∘ r) ∘ ι = ι from funext fun x => congrArg ι (hri x), mfderiv_eq_fderiv] at h1
    exact (DFunLike.congr_fun h1 v).symm
  have hw0 : ∀ s, w s ≠ 0 := fun s hs => by
    have hLd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (L 0) (2 * Real.pi * s) :=
      (L.contMDiff 0).mdifferentiableAt (by simp)
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 N) (ι ∘ L 0) (2 * Real.pi * s) =
        (mfderiv (𝓡 3) (𝓡 N) ι (γ s)).comp (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (L 0) (2 * Real.pi * s)) :=
      mfderiv_comp _ (hι.mdifferentiableAt (by simp)) hLd
    rw [mfderiv_eq_fderiv] at h1
    have hL : ContDiff ℝ ∞ (ι ∘ L 0) := contMDiff_iff_contDiff.1 (hι.comp (L.contMDiff 0))
    have h2 : HasDerivAt c₀ (((2 * Real.pi)) • deriv (ι ∘ L 0) (2 * Real.pi * s)) s :=
      ((hL.differentiable (by simp)) _).hasDerivAt.scomp s
        (by simpa using (hasDerivAt_id s).const_mul (2 * Real.pi))
    have h3 : deriv (ι ∘ L 0) (2 * Real.pi * s) = 0 := by
      have h4 : w s = _ := h2.deriv
      rw [hs] at h4
      exact (smul_eq_zero.1 h4.symm).resolve_left (by positivity)
    refine L.mfderiv_ne_zero 0 (2 * Real.pi * s) (ContinuousLinearMap.ext_ring (hAinj (γ s) ?_))
    rw [← fderiv_apply_one_eq_deriv, h1] at h3
    exact h3.trans (map_zero (A (γ s))).symm
  -- the projection off the velocity
  let Q : ℝ → EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) := fun s =>
    (ContinuousLinearMap.id ℝ _ -
      (⟪w s, w s⟫_ℝ)⁻¹ • (innerSL ℝ (w s)).smulRight (w s)).comp (P s)
  have hQ : ContDiff ℝ ∞ Q := by
    refine ContDiff.clm_comp (contDiff_const.sub ?_) hP
    refine ContDiff.smul (((hw.inner ℝ hw)).inv fun s => ?_) ?_
    · exact fun h => hw0 s (inner_self_eq_zero.1 h)
    · exact ((ContinuousLinearMap.smulRightL ℝ _ _).contDiff.comp
        ((innerSL ℝ).contDiff.comp hw)).clm_apply hw
  have hQker : ∀ s u, Q s u = 0 ↔ ∃ a : ℝ, P s u = a • w s := by
    intro s u
    change P s u - (⟪w s, w s⟫_ℝ)⁻¹ • (⟪w s, P s u⟫_ℝ • w s) = 0 ↔ _
    refine ⟨fun h => ⟨_, (sub_eq_zero.1 h).trans (smul_smul _ _ _)⟩, ?_⟩
    rintro ⟨a, ha⟩
    rw [ha, inner_smul_right, smul_smul, sub_eq_zero]
    congr 1
    have hne : ⟪w s, w s⟫_ℝ ≠ 0 := fun h => hw0 s (inner_self_eq_zero.1 h)
    rw [mul_comm, mul_assoc, mul_inv_cancel₀ hne, mul_one]
  have hrank : ∀ s, 2 ≤ finrank ℝ (LinearMap.range (Q s).toLinearMap) := fun s => by
    have h1 := ((Q s).toLinearMap.comp (A (γ s)).toLinearMap).finrank_range_add_finrank_ker
    have h2 : finrank ℝ (LinearMap.range ((Q s).toLinearMap.comp (A (γ s)).toLinearMap)) ≤
        finrank ℝ (LinearMap.range (Q s).toLinearMap) :=
      Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
    have h3 : finrank ℝ (LinearMap.ker ((Q s).toLinearMap.comp (A (γ s)).toLinearMap)) ≤ 1 := by
      rw [(Submodule.equivMapOfInjective (A (γ s)).toLinearMap (hAinj _) _).finrank_eq]
      refine le_trans (Submodule.finrank_mono ?_) (finrank_span_singleton (hw0 s)).le
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨a, ha⟩ := (hQker s _).1 hv
      exact Submodule.mem_span_singleton.2 ⟨a, ha.symm.trans (hPA s v)⟩
    rw [finrank_euclideanSpace_fin] at h1
    omega
  obtain ⟨c, hc⟩ := exists_forall_apply_ne_zero hQ hrank
  have hc_per : Function.Periodic c₀ 1 := fun s => by
    show ι (L 0 _) = ι (L 0 _)
    rw [mul_add, mul_one, L.periodic 0]
  obtain ⟨δ, hδ, hδU⟩ := (hc_per.compact_of_continuous one_ne_zero hc₀.continuous
    ).exists_thickening_subset_open hU (by rintro _ ⟨s, rfl⟩; exact hmem _)
  let ε : ℝ := δ / (2 * (‖c‖ + 1))
  have hε : 0 < ε := by positivity
  let v : ℝ × ℝ → EuclideanSpace ℝ (Fin N) := fun q => c₀ q.1 + (ε * Real.arctan q.2) • c
  have hv : ContDiff ℝ ∞ v := (hc₀.comp contDiff_fst).add
    ((contDiff_const.mul (Real.contDiff_arctan.comp contDiff_snd)).smul contDiff_const)
  have hvU : ∀ q, v q ∈ U := fun q => hδU (Metric.mem_thickening_iff.2 ⟨c₀ q.1, ⟨q.1, rfl⟩, by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    have h1 : |Real.arctan q.2| < 2 := by
      rw [abs_lt]
      constructor <;>
        linarith [Real.neg_pi_div_two_lt_arctan q.2, Real.arctan_lt_pi_div_two q.2,
          Real.pi_le_four]
    calc ε * |Real.arctan q.2| * ‖c‖ ≤ ε * 2 * ‖c‖ := by gcongr
      _ < δ := by
        have : 0 ≤ ‖c‖ := norm_nonneg c
        simp only [ε]
        field_simp
        linarith⟩)
  refine ⟨r ∘ v, hr.comp_contMDiff hv.contMDiff hvU, fun s t => ?_, fun s => ?_, fun s => ?_⟩
  · exact congrArg (fun x => r (x + (ε * Real.arctan t) • c)) (hc_per s)
  · have hv' : HasFDerivAt v ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w s) +
        (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ε • c)) (s, 0) := by
      have h1 : HasFDerivAt (fun q : ℝ × ℝ => c₀ q.1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (w s)) (s, 0) := by
        have h := ((hc₀.differentiable (by simp)) (s, (0 : ℝ)).1).hasDerivAt.hasFDerivAt
        exact (h.comp (s, (0 : ℝ)) (hasFDerivAt_fst (p := (s, (0 : ℝ))))).congr_fderiv
          (ContinuousLinearMap.ext fun x => by simp [w])
      have h2 : HasFDerivAt (fun q : ℝ × ℝ => (ε * Real.arctan q.2) • c)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (ε • c)) (s, 0) := by
        have h3 : HasDerivAt (fun t => (ε * Real.arctan t) • c) (ε • c) 0 := by
          simpa using ((Real.hasDerivAt_arctan 0).const_mul ε).smul_const c
        have h4 : HasDerivAt (fun t => (ε * Real.arctan t) • c) (ε • c) (s, (0 : ℝ)).2 := h3
        exact (h4.hasFDerivAt.comp (s, (0 : ℝ)) (hasFDerivAt_snd (p := (s, (0 : ℝ))))).congr_fderiv
          (ContinuousLinearMap.ext fun x => by simp)
      exact h1.add h2
    have hv0 : v (s, 0) = c₀ s := by simp [v]
    have hcomp := (hρd _ (hvU (s, 0))).comp (s, (0 : ℝ)) hv'
    have h4 : mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 N) (ι ∘ (r ∘ v)) (s, 0) =
        (mfderiv (𝓡 3) (𝓡 N) ι ((r ∘ v) (s, 0))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (r ∘ v) (s, 0)) :=
      mfderiv_comp _ (hι.mdifferentiableAt (by simp))
        ((hr.comp_contMDiff hv.contMDiff hvU).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv, show ι ∘ r ∘ v = (ι ∘ r) ∘ v from rfl, hcomp.fderiv, hv0] at h4
    refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
    have h5 := (DFunLike.congr_fun h4 x).trans
      ((congrArg (A ((r ∘ v) (s, 0))) hx).trans (map_zero _))
    change P s (x.1 • w s + x.2 • ε • c) = 0 at h5
    rw [map_add, map_smul, map_smul, map_smul, hPw, smul_smul] at h5
    have hx2 : x.2 = 0 := by
      by_contra hne
      refine hc s ((hQker s c).2 ⟨-(x.1 / (x.2 * ε)), ?_⟩)
      refine smul_right_injective _ (mul_ne_zero hne hε.ne') ?_
      simp only
      rw [eq_neg_of_add_eq_zero_right h5, smul_smul, ← neg_smul]
      congr 1
      field_simp
    rw [hx2, zero_mul, zero_smul, add_zero, smul_eq_zero] at h5
    exact Prod.ext (h5.resolve_right (hw0 s)) hx2
  · show r (v (s, 0)) = _
    simp [v, c₀, γ, hri]

/-- A knot in a closed oriented three-manifold has a tube inside any open set containing it. -/
theorem exists_tube_subset_of_compactSpace (L : Link (𝓡 3) M 1)
    (o : Manifold.Orientation (𝓡 3) M) {V : Set M} (hV : IsOpen V) (hLV : range (L 0) ⊆ V) :
    ∃ T : Tube L, (∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o (T i)) ∧ ∀ i p, T i p ∈ V := by
  obtain ⟨b, hb, hper, hinj, hcore⟩ := L.exists_band_of_compactSpace
  have hcore' : ∀ s s', b (s, 0) = b (s', 0) → ∃ k : ℤ, s' = s + k := fun s s' h => by
    rw [hcore, hcore] at h
    obtain ⟨k, hk⟩ := (L.injective h).2
    refine ⟨-k, ?_⟩
    have : (0 : ℝ) < 2 * Real.pi := by positivity
    push_cast
    nlinarith
  obtain ⟨π, hπ, ho, hax, hπV⟩ := Skein.CoreTube.exists_isLatticeCover_tube o
    finrank_euclideanSpace_fin hb hper hinj hcore'
    (fun _ => BoundarylessManifold.isInteriorPoint) hV fun s => hLV ⟨_, (hcore s).symm⟩
  obtain ⟨hπs, hπd, -, hπfib⟩ := hπ
  let e := Knot.Tube.periodCoord.symm
  have he : ∀ (t : ℝ) (w : ℂ), e (t, w) = !₂[t / (2 * Real.pi), w.re, w.im] :=
    Knot.Tube.periodCoord_symm_apply
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (π ∘ e) := hπs.comp e.contDiff.contMDiff
  have hd : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (π ∘ e) p) := fun p => by
    have h1 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (π ∘ e) p =
        (mfderiv (𝓡 3) (𝓡 3) π (e p)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) e p) :=
      mfderiv_comp p (hπs.mdifferentiableAt (by simp))
        e.differentiableAt.mdifferentiableAt
    have h2 : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) e p = (e : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) := by
      rw [mfderiv_eq_fderiv]
      exact e.fderiv
    rw [h1, h2]
    exact (hπd (e p)).comp e.injective
  refine ⟨{ toFun := fun _ => π ∘ e
            contMDiff' := fun _ => by
              rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
              exact hs
            periodic' := fun _ t w => ?_
            mfderiv_injective' := fun _ p => by
              rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
              exact hd p
            injective' := fun i j s t w w' h => ?_
            core' := fun i t => ?_ }, fun i q => ?_, fun _ p => hπV (mem_range_self (e p))⟩
  · show π (e _) = π (e _)
    refine (hπfib _ _).2 (AddSubgroup.mem_zmultiples_iff.2 ⟨1, ?_⟩)
    rw [he, he]
    have := Real.pi_ne_zero
    ext k
    fin_cases k <;> simp
    field_simp
    ring
  · obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 ((hπfib _ _).1 h)
    rw [he, he] at hk
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) hk
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) hk
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hk
    simp at h0 h1 h2
    refine ⟨Subsingleton.elim i j, Complex.ext ?_ ?_, k, ?_⟩
    · linarith
    · linarith
    · have := Real.pi_ne_zero
      field_simp at h0
      linarith
  · show π (e (t, 0)) = L i t
    have hpi := Real.pi_ne_zero
    rw [he, Subsingleton.elim i 0, show (!₂[t / (2 * Real.pi), (0 : ℂ).re, (0 : ℂ).im] :
      EuclideanSpace ℝ (Fin 3)) = !₂[t / (2 * Real.pi), 0, 0] by simp, hax, hcore]
    congr 1
    field_simp
  · have h1 : (Manifold.Orientation.euclidean 3).PreservesAt o ((π ∘ e) ∘ Knot.Tube.periodCoord)
        (e q) := by
      rw [Function.comp_assoc, show (⇑e ∘ ⇑Knot.Tube.periodCoord) = id from
        funext fun x => Knot.Tube.periodCoord.symm_apply_apply x]
      exact ho (e q)
    have hq : Knot.Tube.periodCoord (e q) = q := Knot.Tube.periodCoord.apply_symm_apply q
    have h2 := Knot.Tube.preserves_periodCoord (e q)
    rw [← hq]
    exact Manifold.Orientation.PreservesAt.of_comp_right (j := Knot.Tube.periodCoord) h2 h1
      (hs.mdifferentiableAt (by simp)) Knot.Tube.periodCoord.differentiableAt.mdifferentiableAt

/-- **Tubes around knots in closed oriented three-manifolds.** -/
theorem exists_tube_of_compactSpace (L : Link (𝓡 3) M 1) (o : Manifold.Orientation (𝓡 3) M) :
    ∃ T : Tube L, ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ)
      Manifold3.stdOrientationRealComplex).Preserves o (T i) := by
  obtain ⟨T, hT, -⟩ := L.exists_tube_subset_of_compactSpace o isOpen_univ (subset_univ _)
  exact ⟨T, hT⟩

/-- **Tubes around links in closed oriented three-manifolds.** -/
theorem nonempty_tube_of_compactSpace {n : ℕ} (L : Link (𝓡 3) M n)
    (o : Manifold.Orientation (𝓡 3) M) : Nonempty (Tube L) := by
  classical
  have hcpt : ∀ i, IsCompact (range (L i)) := fun i =>
    Function.Periodic.compact_of_continuous (c := 2 * Real.pi) (L.periodic i) (by positivity)
      (L.contMDiff i).continuous
  have hsep : ∀ i, ∃ A B : Set M, IsOpen A ∧ IsOpen B ∧ range (L i) ⊆ A ∧
      (⋃ j ∈ ({i}ᶜ : Set (Fin n)), range (L j)) ⊆ B ∧ Disjoint A B := fun i =>
    SeparatedNhds.of_isCompact_isCompact (hcpt i)
      ((toFinite _).isCompact_biUnion fun j _ => hcpt j)
      (disjoint_iUnion₂_right.2 fun j hj => disjoint_left.2 fun x ⟨s, hs⟩ ⟨t, ht⟩ =>
        hj (L.injective (ht.trans hs.symm)).1)
  choose A B hA hB hLA hLB hAB using hsep
  let V : Fin n → Set M := fun i => A i ∩ ⋂ j ∈ ({i}ᶜ : Set (Fin n)), B j
  have hV : ∀ i, IsOpen (V i) := fun i =>
    (hA i).inter ((toFinite _).isOpen_biInter fun j _ => hB j)
  have hLV : ∀ i, range (L i) ⊆ V i := fun i => subset_inter (hLA i)
    (subset_iInter₂ fun j hj => fun x hx => hLB j (mem_biUnion (x := i) (Ne.symm hj) hx))
  choose T _ hTV using fun i =>
    (L.component i).exists_tube_subset_of_compactSpace o (hV i) (hLV i)
  exact ⟨{ toFun := fun i => T i 0
           contMDiff' := fun i => (T i).contMDiff 0
           periodic' := fun i => (T i).periodic 0
           mfderiv_injective' := fun i => (T i).mfderiv_injective 0
           injective' := fun i j s t w w' h => by
             obtain rfl : i = j := by
               by_contra hne
               exact disjoint_left.1 (hAB i) (hTV i 0 (s, w)).1
                 (mem_iInter₂.1 (h ▸ hTV j 0 (t, w')).2 i hne)
             obtain ⟨-, hw, hk⟩ := (T i).injective h
             exact ⟨rfl, hw, hk⟩
           core' := fun i t => (T i).core 0 t }⟩

end Link

end Knot
