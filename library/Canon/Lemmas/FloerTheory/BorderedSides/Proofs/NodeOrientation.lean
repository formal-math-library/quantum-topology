/-
The orientation of the start along the chart at the puncture of a middle level.
-/
import Canon.Lemmas.BorderedFloer.DiagramExistence.Proofs.CentreOrientation
import Canon.Lemmas.BorderedFloer.Gluing.Conjugation
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.ShadowMap
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables

/-!
# The orientation along the chart at the puncture

A diagram is a positively embedded middle level.  A parametrisation of the start whose disc is
the conjugated chart at the puncture seen down the columns gives, with the field, the frames of
the level: positive at the middle height, so also in the collar.  A parametrisation which reversed
the boundary orientation would, composed with the conjugation of the surface of the circle, give
the opposite frames there, so this one preserves it.

## Main results

* `FloerTheory.BorderedSides.orientation_of_chartGerm`: both positivities.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Function Filter Metric BorderedFloer Canon

noncomputable section

namespace FloerTheory.BorderedSides

private abbrev E2 := EuclideanSpace ℝ (Fin 2)
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {M N : BordismB.ClosedOrientedManifold 2} {W : BordismB M N} [IsEmpty N.carrier]
  {f : W.carrier → ℝ} {v v' : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q} {δ low high c : ℝ}
  {top : W.carrier} {Θ : ℝ → W.carrier → W.carrier} {e : H.Surface → W.carrier}
  {sh : H.Surface → M.carrier}

/-- The field and two directions of the disc at a height over the centre. -/
private def IsPositiveOver (W : BordismB M N) (f : W.carrier → ℝ)
    (v : ∀ q : W.carrier, TangentSpace (𝓡∂ 3) q) (δ c : ℝ) (Θ : ℝ → W.carrier → W.carrier)
    (ψ : Z.Surface ≃ₜ M.carrier) (w w' : ℂ) (t : ℝ) : Prop :=
  Sutured.IsPositiveFrame W.orientation (landedPoint W f δ c Θ ψ (t, 0))
    ![v (landedPoint W f δ c Θ ψ (t, 0)),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (t, 0) ((0 : ℝ), w),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (t, 0) ((0 : ℝ), w')]

/-- Over a disc which is regular and misses the feet, positivity over the centre does not depend
on the height. -/
private theorem isPositiveOver_of_isPositiveOver (F : IsMiddleFlow W f v δ low high top c v' Θ)
    (ψ : Z.Surface ≃ₜ M.carrier) {r : ℝ} (hr : 0 < r)
    (hd : ∀ z : ℂ, ‖z‖ < r →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z)
    (hfeet : ∀ z : ℂ, ‖z‖ < r → ψ (Z.planePoint z) ∉ columnFeet W f δ low Θ)
    {a b : ℝ} (ha : a ∈ Ioo 0 high) (hb : b ∈ Ioo 0 high)
    (h : IsPositiveOver W f v δ c Θ ψ 1 Complex.I a) :
    IsPositiveOver W f v δ c Θ ψ 1 Complex.I b := by
  set P := landedPoint W f δ c Θ ψ
  set U : Set (ℝ × ℂ) := Ioo 0 high ×ˢ ball (0 : ℂ) r
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_ball
  set q : ℂ → M.carrier := fun z => ψ (Z.planePoint (conj z))
  set C : ℝ × M.carrier → W.carrier := fun x => column W f δ c Θ x.1 x.2
  set g : ℝ × ℂ → ℝ × M.carrier := fun y => (y.1, q y.2)
  have hq : ∀ {z : ℂ}, ‖z‖ < r → IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ q z := fun {z} hz =>
    (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := M.carrier)
      (hd _ (show ‖conj z‖ < r by rwa [Complex.norm_conj]))
  have hdom : ∀ {y : ℝ × ℂ}, y ∈ U → g y ∈ columnDomain W f δ low high Θ := fun hy =>
    .inr ⟨Ioo_subset_Ico_self hy.1,
      hfeet _ (by rw [Complex.norm_conj]; exact mem_ball_zero_iff.1 hy.2)⟩
  have hfst : ∀ y : ℝ × ℂ, HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ) Prod.fst y
      (ContinuousLinearMap.fst ℝ ℝ ℂ) := fun y => hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_fst
  have hg : ∀ y ∈ U, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞ g y := fun y hy =>
    (contDiff_fst.contMDiff y).prodMk
      ((hq (mem_ball_zero_iff.1 hy.2)).contMDiffAt.comp y (contDiff_snd.contMDiff y))
  have hC : ∀ y ∈ U, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) ∞ C (g y) := fun y hy =>
    F.contMDiffAt_column (hdom hy) hy.1.1
  have hP : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) ∞ P U := fun y hy =>
    ((hC y hy).comp y (hg y hy)).contMDiffWithinAt
  have hline : ∀ t ∈ Ioo (0 : ℝ) high, ((t, 0) : ℝ × ℂ) ∈ U := fun t ht =>
    ⟨ht, mem_ball_self hr⟩
  -- no frame degenerates
  have hne : ∀ t ∈ Ioo (0 : ℝ) high, Sutured.frameDet ![v (P (t, 0)),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (t, 0) ((0 : ℝ), (1 : ℂ)),
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (t, 0) ((0 : ℝ), Complex.I)] ≠ 0 := fun t ht => by
    have hy := hline t ht
    have hq0 := hq (z := 0) (by rwa [norm_zero])
    have hdg : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 2)) g (t, 0)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((mfderiv 𝓘(ℝ, ℂ) (𝓡 2) q 0).comp (ContinuousLinearMap.snd ℝ ℝ ℂ))) :=
      (hfst _).prodMk ((hq0.mdifferentiableAt (by simp)).hasMFDerivAt.comp
        (f := (Prod.snd : ℝ × ℂ → ℂ)) ((t, 0) : ℝ × ℂ)
        (hasMFDerivAt_iff_hasFDerivAt.2 hasFDerivAt_snd))
    let A : ℝ × ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (t, 0)
    let B : ℝ × E2 →L[ℝ] E3 := mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ 3) C (g (t, 0))
    let Q : ℂ →L[ℝ] E2 := mfderiv 𝓘(ℝ, ℂ) (𝓡 2) q 0
    have hA : ∀ y, A y = B (y.1, Q y.2) := fun y =>
      DFunLike.congr_fun (((hC _ hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp _ hdg).mfderiv y
    have hBinj : Injective B := (F.bijective_mfderiv_column (hdom hy) ht.1).1
    have hQinj : Injective Q := (hq0.mfderivToContinuousLinearEquiv (by simp)).injective
    obtain ⟨s, hs, hsd⟩ := F.exists_hasMFDerivAt_column (hdom hy) ht.1
    have hv : (v (P (t, 0)) : E3) = A (s⁻¹, 0) := by
      have hi : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun a : ℝ => (a, q 0)) t
          ((ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] E2)) :=
        (hasMFDerivAt_id t).prodMk (hasMFDerivAt_const (q 0) t)
      have h1 := DFunLike.congr_fun
        ((((hC _ hy).mdifferentiableAt (by simp)).hasMFDerivAt.comp t hi).mfderiv.symm.trans
          hsd.mfderiv) (s⁻¹ : ℝ)
      have h2 : B (s⁻¹, 0) = s⁻¹ • s • (v (P (t, 0)) : E3) := h1
      rw [hA, map_zero, h2, smul_smul, inv_mul_cancel₀ hs.ne', one_smul]
    have hli : LinearIndependent ℝ (![A (s⁻¹, 0), A ((0 : ℝ), (1 : ℂ)),
        A ((0 : ℝ), Complex.I)] : Fin 3 → E3) := by
      refine Fintype.linearIndependent_iff.2 fun x hx => ?_
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] at hx
      rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add, hA] at hx
      have h0 := hBinj (hx.trans (map_zero B).symm)
      simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_zero, mul_zero, add_zero,
        zero_add, Prod.mk_eq_zero] at h0
      have h2 : x 1 • (1 : ℂ) + x 2 • Complex.I = 0 := hQinj (h0.2.trans (map_zero Q).symm)
      intro l
      fin_cases l
      · simpa [hs.ne'] using h0.1
      · simpa using congrArg Complex.re h2
      · simpa using congrArg Complex.im h2
    have hu := ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.is_basis_iff_det).1
      ⟨hli, hli.span_eq_top_of_card_eq_finrank (by simp)⟩
    rw [← hv] at hu
    exact hu.ne_zero
  -- continuity along the segment
  have hdir : ∀ w : ℂ, ∀ t ∈ Ioo (0 : ℝ) high, ContinuousAt (fun t : ℝ =>
      (⟨P (t, 0), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (t, 0) ((0 : ℝ), w)⟩ :
        TangentBundle (𝓡∂ 3) W.carrier)) t := fun w t ht => by
    have h1 := (hP.contMDiffOn_tangentMapWithin (m := 0) (by simp) hU.uniqueMDiffOn).continuousOn
    have h2 : Continuous fun t : ℝ =>
        (⟨(t, 0), ((0 : ℝ), w)⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℂ)).symm.continuous.comp
        ((continuous_id.prodMk continuous_const).prodMk continuous_const)
    refine ((h1.comp h2.continuousOn fun t ht => hline t ht).congr fun t ht => ?_).continuousAt
      (isOpen_Ioo.mem_nhds ht)
    simp only [comp_apply, tangentMapWithin, mfderivWithin_of_isOpen hU (hline t ht)]
  have hopen : ∀ w w' : ℂ, IsOpen {t ∈ Ioo (0 : ℝ) high | IsPositiveOver W f v δ c Θ ψ w w' t} :=
    fun w w' => isOpen_iff_mem_nhds.2 fun t ht => by
      refine Filter.inter_mem (isOpen_Ioo.mem_nhds ht.1) ?_
      refine Sutured.eventually_isPositiveFrame (v := fun t =>
        ![v (P (t, 0)), mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (t, 0) ((0 : ℝ), w),
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (t, 0) ((0 : ℝ), w')]) (fun i => ?_) ht.2
      fin_cases i
      · exact F.height.contMDiff_field.continuous.continuousAt.comp
          (f := fun t : ℝ => P (t, 0)) ((hP.continuousOn.continuousAt
            (hU.mem_nhds (hline t ht.1))).comp (f := fun t : ℝ => ((t, 0) : ℝ × ℂ))
              (continuous_id.prodMk continuous_const).continuousAt)
      · exact hdir w t ht.1
      · exact hdir w' t ht.1
  have hswap : ∀ {p : W.carrier} {u x y : TangentSpace (𝓡∂ 3) p},
      Sutured.IsPositiveFrame W.orientation p ![u, x, y] →
        ¬Sutured.IsPositiveFrame W.orientation p ![u, y, x] := fun {p u x y} h1 h2 => by
    have h3 := (Sutured.isPositiveFrame_combine_iff h1 (a := 0) (b := 1) (c := 1) (d := 0)).1
      (by simpa only [zero_smul, one_smul, zero_add, add_zero] using h2)
    norm_num at h3
  refine ((isPreconnected_Ioo (a := (0 : ℝ)) (b := high)).subset_left_of_subset_union
    (hopen 1 Complex.I) (hopen Complex.I 1)
    (disjoint_left.2 fun t h1 h2 => hswap h1.2 h2.2) (fun t ht => ?_) ⟨a, ha, ha, h⟩ hb).2
  by_cases hp : IsPositiveOver W f v δ c Θ ψ 1 Complex.I t
  · exact .inl ⟨ht, hp⟩
  refine .inr ⟨ht, ?_⟩
  have h1 := (Sutured.isPositiveFrame_or_neg (o := W.orientation) (hne t ht)).resolve_left hp
  have h2 := (Sutured.isPositiveFrame_combine_iff h1 (a := 0) (b := -1) (c := 1) (d := 0)).2
    (by norm_num)
  unfold IsPositiveOver
  simpa only [zero_smul, one_smul, zero_add, add_zero, neg_smul, neg_neg, P] using h2

/-- **The orientation of the start along the chart at the puncture.**  If a parametrisation of the
start is, on the disc, the conjugated chart at the puncture seen down the columns of a positively
embedded middle level, the frames over its centre are positive and it preserves the boundary
orientation. -/
theorem orientation_of_chartGerm [ConnectedSpace M.carrier]
    (F : IsMiddleFlow W f v δ low high top c v' Θ)
    (hsh : IsShadow H W f δ low c Θ e sh)
    (hes : ContMDiff 𝓘(ℝ, ℂ) (𝓡∂ 3) ∞ e)
    (hframe : ∀ x, Sutured.IsPositiveFrame W.orientation (e x)
      ![v (e x), mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x (1 : ℂ),
        mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e x Complex.I])
    (ψ : Z.Surface ≃ₜ M.carrier) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1)
    (hψ : ∀ z : ℂ, ‖z‖ ≤ 9 / 10 →
      ψ (Z.planePoint z) = sh (H.endChart.symm ((ε : ℂ) * conj z)))
    (hd : ∀ z : ℂ, ‖z‖ < 9 / 10 →
      IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => ψ (Z.planePoint z)) z) :
    Sutured.IsPositiveFrame W.orientation (landedPoint W f δ c Θ ψ (δ / 2, 0))
      ![v (landedPoint W f δ c Θ ψ (δ / 2, 0)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0) ((0 : ℝ), (1 : ℂ)),
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) (landedPoint W f δ c Θ ψ) (δ / 2, 0)
          ((0 : ℝ), Complex.I)] ∧
      PreservesBoundaryOrientation Z W.orientation
        (fun x => W.inCollar (Manifold.halfLineMk 0, ψ x)) := by
  obtain ⟨-, -, htgt, hE1, hE2⟩ := H.endChart_spec
  set E := H.endChart.symm
  have hmem : ∀ z : ℂ, ‖z‖ ≤ 9 / 10 → (ε : ℂ) * z ∈ H.endChart.target := fun z hz => by
    rw [htgt, mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hε.1.le]
    nlinarith [hε.2, hε.1, norm_nonneg z]
  have hnα : ∀ z : ℂ, ‖z‖ ≤ 9 / 10 → E ((ε : ℂ) * z) ∉ ⋃ i, range (H.alpha i) := fun z hz hx => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact disjoint_left.1 (H.circle_spec.2.1 i).2 hi (H.endChart.map_target (hmem z hz))
  have hfeet : ∀ z : ℂ, ‖z‖ < 9 / 10 → ψ (Z.planePoint z) ∉ columnFeet W f δ low Θ := fun z hz => by
    rw [hψ z hz.le]
    exact (hsh _ (hnα _ (by rw [Complex.norm_conj]; exact hz.le))).1
  set P := landedPoint W f δ c Θ ψ
  have hc : c ∈ Ioo 0 high := ⟨F.middle_pos, F.mem.2⟩
  have hδ2 : δ / 2 ∈ Ioo 0 high :=
    ⟨half_pos F.height.pos, by linarith [F.height.pos, F.lt_middle, F.mem.2]⟩
  have hPd : ∀ t ∈ Ioo (0 : ℝ) high, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (t, 0) := fun t ht => by
    have hdom : (t, ψ (Z.planePoint (conj (0 : ℂ)))) ∈ columnDomain W f δ low high Θ :=
      .inr ⟨Ioo_subset_Ico_self ht, hfeet _ (by simp)⟩
    exact ((F.contMDiffAt_column hdom ht.1).comp
      (f := fun y : ℝ × ℂ => (y.1, ψ (Z.planePoint (conj y.2)))) ((t, 0) : ℝ × ℂ)
      ((contDiff_fst.contMDiff _).prodMk
        ((hd (conj (0 : ℂ)) (by simp)).contMDiffAt.comp (f := fun y : ℝ × ℂ => conj y.2)
          ((t, 0) : ℝ × ℂ)
          ((Complex.conjCLE.contDiff.comp contDiff_snd).contMDiff _)))).mdifferentiableAt (by simp)
  -- positive at the middle height
  have hlev : ∀ z : ℂ, ‖z‖ ≤ 9 / 10 → P (c, z) = e (E ((ε : ℂ) * z)) := fun z hz => by
    show column W f δ c Θ c (ψ (Z.planePoint (conj z))) = _
    rw [hψ _ (by rw [Complex.norm_conj]; exact hz), Complex.conj_conj]
    exact (hsh _ (hnα z hz)).2
  have hmid : IsPositiveOver W f v δ c Θ ψ 1 Complex.I c := by
    have h0 : ((ε : ℂ) * 0) ∈ H.endChart.target := hmem 0 (by norm_num)
    have hdet : 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E ((ε : ℂ) * 0) : ℂ →L[ℝ] ℂ).det :=
      FloerAnalysis.BP.det_mfderiv_pos_of_complex
        (hE2.mdifferentiableAt (H.endChart.open_target.mem_nhds h0))
        ((OpenPartialHomeomorph.MDifferentiable.symm (I := 𝓘(ℂ)) (I' := 𝓘(ℂ))
          (e := H.endChart) ⟨hE1, hE2⟩).mfderiv_injective h0)
    have hEs : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E ((ε : ℂ) * 0) :=
      ((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn H.endChart.open_target
        hE2).contMDiffAt (H.endChart.open_target.mem_nhds h0)).mdifferentiableAt (by simp)
    set L : ℂ →L[ℝ] ℂ := ε • ContinuousLinearMap.id ℝ ℂ
    have hL : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (ε : ℂ) * z) 0 L := by
      refine hasMFDerivAt_iff_hasFDerivAt.2 (L.hasFDerivAt.congr_of_eventuallyEq
        (Eventually.of_forall fun z => ?_))
      simp [L]
    have hi : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℂ) (fun z : ℂ => (c, z)) 0
        (ContinuousLinearMap.inr ℝ ℝ ℂ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _))
    have hev : (fun z => P (c, z)) =ᶠ[𝓝 0] e ∘ (E ∘ fun z : ℂ => (ε : ℂ) * z) := by
      filter_upwards [closedBall_mem_nhds (0 : ℂ) (show (0 : ℝ) < 9 / 10 by norm_num)] with z hz
      exact hlev z (mem_closedBall_zero_iff.1 hz)
    let T : ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 3) e (E ((ε : ℂ) * 0))
    let E' : ℂ →L[ℝ] ℂ := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) E ((ε : ℂ) * 0)
    set D : ℂ →L[ℝ] ℂ := E'.comp L
    have hw : ∀ w : ℂ,
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (c, 0) ((0 : ℝ), w) : E3) = T (D w) := fun w =>
      DFunLike.congr_fun
        (((hPd c hc).hasMFDerivAt.comp (f := fun z : ℂ => (c, z)) 0 hi).mfderiv.symm.trans
        ((((hes.mdifferentiableAt (by simp)).hasMFDerivAt.comp (f := E ∘ fun z : ℂ => (ε : ℂ) * z) 0
          (hEs.hasMFDerivAt.comp 0 hL)).congr_of_eventuallyEq hev).mfderiv)) w
    have hD : 0 < D.det := by
      show 0 < LinearMap.det ((E' : ℂ →ₗ[ℝ] ℂ) ∘ₗ (L : ℂ →ₗ[ℝ] ℂ))
      rw [LinearMap.det_comp]
      refine mul_pos hdet ?_
      simp [L, LinearMap.det_smul, Complex.finrank_real_complex, pow_pos hε.1]
    have hfr := (Sutured.isPositiveFrame_map_iff (T := T) (hframe _) D).2 hD
    show Sutured.IsPositiveFrame W.orientation (P (c, 0)) (![(v (P (c, 0)) : E3),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (c, 0) ((0 : ℝ), (1 : ℂ)) : E3),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (c, 0) ((0 : ℝ), Complex.I) : E3)] : Fin 3 → E3)
    rw [hw, hw, hlev 0 (by norm_num)]
    exact hfr
  have hfirst := isPositiveOver_of_isPositiveOver F ψ (by norm_num) hd hfeet hc hδ2 hmid
  refine ⟨hfirst, ?_⟩
  -- the boundary orientation
  let cs : ChartedSpace E2 ((𝓡∂ 3).boundary W.carrier) :=
    Manifold.BoundaryChart.boundaryChartedSpace 3 W.carrier
  have hcs := Manifold.BoundaryChart.chartsRestrict_boundaryChartedSpace 3 W.carrier
  have : IsManifold (𝓡 2) ∞ ((𝓡∂ 3).boundary W.carrier) :=
    Manifold.BoundaryChart.isManifold_boundary 3 W.carrier
  obtain ⟨oB, hoB⟩ := Manifold.Orientation.exists_isBoundary_subtypeVal (m := 2) hcs W.orientation
  obtain ⟨β, hβ⟩ := W.exists_homeomorph_boundary
  obtain ⟨κ, hκ⟩ := Gluing.conj_homeomorph Z
  have hκψ : ∀ w : ℂ, κ.symm.trans ψ (Z.reverse.planePoint w) = ψ (Z.planePoint (conj w)) :=
    fun w => by
    refine congrArg ψ (κ.symm_apply_eq.2 ?_)
    rw [hκ]
    by_cases hw : ‖w‖ ≤ 1
    · rw [Z.planePoint_of_le (by rwa [Complex.norm_conj]), Z.reverse.planePoint_of_le hw]
      exact congrArg PointedMatchedCircle.Surface.mk (Subtype.ext (Complex.conj_conj w).symm)
    · rw [PointedMatchedCircle.planePoint, PointedMatchedCircle.planePoint, dif_neg hw,
        dif_neg (by rwa [Complex.norm_conj])]
      exact congrArg PointedMatchedCircle.Surface.mk (Subtype.ext (map_zero _).symm)
  by_contra hno
  have hgc : ContinuousOn (fun w => β (ψ (Z.planePoint w))) (ball (0 : ℂ) 1) :=
    β.continuous.comp_continuousOn (ψ.continuous.comp_continuousOn
      (Z.continuousOn_planePoint.mono ball_subset_closedBall))
  have hgi : InjOn (fun w => β (ψ (Z.planePoint w))) (ball (0 : ℂ) 1) := fun a ha b hb h =>
    Z.eq_of_planePoint_eq (mem_ball_zero_iff.1 ha) (mem_ball_zero_iff.1 hb).le
      (ψ.injective (β.injective h))
  have hconj := (BordismPresentation.preservesOrientationAt_or_conj finrank_euclideanSpace_fin oB
    isOpen_ball hgc hgi (mem_ball_self one_pos)).resolve_left fun h => hno (by
      have h1 := (preservesBoundaryOrientation_iff hcs hoB (ψ.trans β)).2 h
      simpa only [Homeomorph.trans_apply, hβ] using h1)
  have hor : PreservesBoundaryOrientation Z.reverse W.orientation
      (fun x => W.inCollar (Manifold.halfLineMk 0, κ.symm.trans ψ x)) := by
    have h1 := (preservesBoundaryOrientation_iff hcs hoB ((κ.symm.trans ψ).trans β)).2 (by
      rw [map_zero] at hconj
      convert hconj using 1
      funext w
      exact congrArg β (hκψ w))
    simpa only [Homeomorph.trans_apply, hβ] using h1
  have hd' : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞
      (fun w => κ.symm.trans ψ (Z.reverse.planePoint w)) 0 := by
    rw [funext hκψ]
    exact (Complex.conjCLE.toDiffeomorph.isLocalDiffeomorph 0).comp (K := 𝓡 2) (P := M.carrier)
      (hd _ (show ‖conj (0 : ℂ)‖ < 9 / 10 by norm_num))
  have hsecond := F.isPositiveFrame_centre (κ.symm.trans ψ) hd' hor
  set P' := landedPoint W f δ c Θ (κ.symm.trans ψ)
  set J : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ).prod ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp
      (ContinuousLinearMap.snd ℝ ℝ ℂ))
  have hPP : P' = P ∘ J := funext fun y => by
    show column W f δ c Θ y.1 (κ.symm.trans ψ (Z.reverse.planePoint (conj y.2))) =
      column W f δ c Θ y.1 (ψ (Z.planePoint (conj (conj y.2))))
    rw [hκψ]
  have hJ0 : J (δ / 2, 0) = (δ / 2, 0) := by simp [J]
  have hP' : P' (δ / 2, 0) = P (δ / 2, 0) := by rw [hPP, comp_apply, hJ0]
  have hdP : ∀ w : ℂ, (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P' (δ / 2, 0) ((0 : ℝ), w) : E3) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0) ((0 : ℝ), conj w) := fun w => by
    rw [hPP]
    have h1 := (hJ0.symm ▸ (hPd _ hδ2).hasMFDerivAt :
        HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (J (δ / 2, 0))
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0))).comp ((δ / 2, 0) : ℝ × ℂ)
      (hasMFDerivAt_iff_hasFDerivAt.2 J.hasFDerivAt)
    exact DFunLike.congr_fun h1.mfderiv ((0 : ℝ), w)
  have h2 : Sutured.IsPositiveFrame W.orientation (P (δ / 2, 0)) (![(v (P (δ / 2, 0)) : E3),
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0) ((0 : ℝ), (1 : ℂ)) : E3),
      -(mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0) ((0 : ℝ), Complex.I) : E3)] : Fin 3 → E3) := by
    have hs : Sutured.IsPositiveFrame W.orientation (P' (δ / 2, 0))
        (![(v (P' (δ / 2, 0)) : E3),
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P' (δ / 2, 0) ((0 : ℝ), (1 : ℂ)) : E3),
          (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P' (δ / 2, 0) ((0 : ℝ), Complex.I) : E3)] : Fin 3 → E3) :=
      hsecond
    let A : ℝ × ℂ →L[ℝ] E3 := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡∂ 3) P (δ / 2, 0)
    have hA : A ((0 : ℝ), -Complex.I) = -A ((0 : ℝ), Complex.I) := by
      rw [← map_neg, Prod.neg_mk, neg_zero]
    rw [hdP, hdP, map_one, Complex.conj_I, hP'] at hs
    exact (congrArg (fun r : E3 => Sutured.IsPositiveFrame W.orientation (P (δ / 2, 0))
      (![(v (P (δ / 2, 0)) : E3), A ((0 : ℝ), (1 : ℂ)), r] : Fin 3 → E3)) hA).mp hs
  have h3 := (Sutured.isPositiveFrame_combine_iff hfirst (a := 1) (b := 0) (c := 0) (d := -1)).1
    (by simp only [zero_smul, one_smul, zero_add, add_zero, neg_smul]; exact h2)
  norm_num at h3

end FloerTheory.BorderedSides

end
