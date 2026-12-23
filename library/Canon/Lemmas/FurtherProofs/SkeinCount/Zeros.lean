/-
The class of a function with simple zeros, relative to the complement of zero.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.BorderedOrientation
import Canon.Lemmas.Bordism.FundamentalCycleCollar
import Canon.Lemmas.Lasagna.HandleClass.Degree
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.RiemannSurface.CayleyDisc
import Canon.Lemmas.SpineCalculus.OrientationModel
import Canon.Lemmas.Symplectic.GromovCompactness.Homology.DiscSimplex

/-!
# Zeros of functions and classes of chains

A function on a compact Riemann surface with boundary whose zeros are interior and simple sends a
fundamental cycle of the surface to a chain of the plane whose class relative to the complement of
zero is the number of the zeros times the class of the unit disc.

## Main results

* `SkeinCount.relChainClass_push_zeros`: the class of the chain.
* `SkeinCount.exists_hasDerivAt_chart`: simple zeros on the closed disc.
-/

open AlgebraicTopology CategoryTheory EuclideanHalfSpace Filter Metric Module Opposite Set
open Canon.Models.CayleyDisc JHolomorphic
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

/-- The complex orientation of the plane. -/
def planeOrientation : Manifold.Orientation 𝓘(ℝ, ℂ) ℂ :=
  Manifold.Orientation.ofModel 𝓘(ℝ, ℂ)
    (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation

/-- The corners of the triangle in the disc. -/
def corner (k : ℕ) : ℂ := Complex.exp (2 * Real.pi * (k : ℂ) / 3 * Complex.I)

/-- The edges of the triangle at its first corner form a positive basis. -/
theorem det_corner_pos :
    0 < Complex.basisOneI.det ![corner 1 - corner 0, corner 2 - corner 0] := by
  have hk : ∀ k : ℕ, corner k =
      ⟨Real.cos (2 * Real.pi / 3 * k), Real.sin (2 * Real.pi / 3 * k)⟩ := fun k => by
    have h : 2 * Real.pi * (k : ℂ) / 3 * Complex.I =
        ((2 * Real.pi / 3 * k : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [corner, h]
    exact Complex.ext (Complex.exp_ofReal_mul_I_re _) (Complex.exp_ofReal_mul_I_im _)
  have hs : 0 < Real.sin (2 * Real.pi / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  have hc : 0 < 1 - Real.cos (2 * Real.pi / 3) := by
    nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi / 3), Real.cos_le_one (2 * Real.pi / 3)]
  have h2 := Real.sin_sq_add_cos_sq (2 * Real.pi / 3)
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, hk]
  rw [mul_comm (2 * Real.pi / 3), Real.sin_two_mul, Real.cos_two_mul]
  nlinarith [mul_pos hs hc]

/-- The map of the simplex to the triangle is continuous. -/
theorem continuous_trianglePoint : Continuous trianglePoint :=
  continuous_finsetSum _ fun k _ => (Complex.continuous_ofReal.comp
    ((continuous_apply k).comp continuous_subtype_val)).mul continuous_const

/-- The triangle in the disc represents the complex orientation at zero. -/
theorem isLocalCycleAt_trianglePoint : Manifold.IsLocalCycleAt planeOrientation (Finsupp.single
    (SingularSimplex.ofMap ⟨trianglePoint, continuous_trianglePoint⟩) 1) (0 : ℂ) := by
  let v : Fin 2 → ℂ := ![corner 1 - corner 0, corner 2 - corner 0]
  obtain ⟨h1, h2⟩ := (Basis.is_basis_iff_det Complex.basisOneI).2 det_corner_pos.ne'.isUnit
  let b := (Basis.mk h1 h2.ge).reindex (finCongr Complex.finrank_real_complex.symm)
  have hb : ∀ (i : Fin (finrank ℝ ℂ)) (k : Fin 3), (k : ℕ) = i + 1 →
      b i = corner k - corner (0 : Fin 3) := by
    have hv : ∀ (j : Fin 2) (k : Fin 3), (k : ℕ) = j + 1 → v j = corner k - corner (0 : Fin 3) := by
      intro j k hk
      fin_cases j <;> fin_cases k <;> simp_all [v]
    intro i k hk
    rw [Basis.reindex_apply, Basis.mk_apply]
    exact hv _ k hk
  have hbo : b.orientation =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation := by
    rw [Basis.orientation_reindex, Basis.orientation_reindex,
      (Basis.orientation_eq_iff_det_pos Complex.basisOneI (Basis.mk h1 h2.ge)).2 (by
        rw [Basis.coe_mk]
        exact det_corner_pos)]
  have hs : ∀ t : stdSimplex ℝ (Fin 3), ∑ k, t.1 k • corner k = trianglePoint t := fun t =>
    Finset.sum_congr rfl fun k _ => Complex.real_smul
  let t₀ : stdSimplex ℝ (Fin 3) := ⟨fun _ => 1 / 3, fun _ => by norm_num, by simp⟩
  exact ⟨fun k => corner k, b, t₀, SingularSimplex.ofMap ⟨_, continuous_trianglePoint⟩, 0, 0, 1, hb,
    Or.inl ⟨hbo, rfl⟩, fun k => one_div_pos.2 three_pos,
    (hs t₀).trans (trianglePoint_eq_zero_iff.2 ⟨rfl, rfl⟩), fun t => ⟨by
      rw [extChartAt_model_space_eq_id]
      exact mem_univ _, (hs t).symm⟩, Submodule.zero_mem _, by simp⟩

/-- A point with a vanishing coordinate goes to the circle. -/
theorem norm_discSimplex_eq_one {t : stdSimplex ℝ (Fin 3)} (ht : ∃ i, t i = 0) :
    ‖discSimplex t‖ = 1 := by
  obtain ⟨i, hi⟩ := ht
  have h : min (t.1 0) (min (t.1 1) (t.1 2)) ≤ t.1 i := by
    fin_cases i
    exacts [min_le_left _ _, (min_le_right _ _).trans (min_le_left _ _),
      (min_le_right _ _).trans (min_le_right _ _)]
  rw [show t.1 i = 0 from hi] at h
  rw [norm_discSimplex, le_antisymm h (le_min (t.2.1 0) (le_min (t.2.1 1) (t.2.1 2))), mul_zero,
    sub_zero]

/-- The triangle and the simplex over the disc are homologous away from zero. -/
theorem homologousRel_trianglePoint : HomologousRel ({0}ᶜ : Set ℂ)
    (Finsupp.single (SingularSimplex.ofMap ⟨trianglePoint, continuous_trianglePoint⟩) 1)
    (Finsupp.single (SingularSimplex.ofMap ⟨discSimplex, continuous_discSimplex⟩) 1) := by
  let H : C(stdSimplex ℝ (Fin 3) × unitInterval, ℂ) :=
    ⟨fun p => (1 - (p.2 : ℝ)) • trianglePoint p.1 + (p.2 : ℝ) • discSimplex p.1, by
      have := continuous_discSimplex
      have := continuous_trianglePoint
      fun_prop⟩
  refine Manifold.homologousRel_single_ofMap_of_homotopy {0}ᶜ H (fun t ht s h => ?_) (fun t => ?_)
    fun t => ?_
  · have h1 := norm_discSimplex_eq_one ht
    have h2 : discSimplex t = (1 / ‖trianglePoint t‖) • trianglePoint t := by
      show ((1 - 3 * min (t.1 0) (min (t.1 1) (t.1 2))) / ‖trianglePoint t‖) • trianglePoint t = _
      rw [← norm_discSimplex, h1]
    have hb : trianglePoint t ≠ 0 := fun h0 => by
      rw [h2, h0, smul_zero, norm_zero] at h1
      exact zero_ne_one h1
    have h' : (1 - (s : ℝ) + s * (1 / ‖trianglePoint t‖)) • trianglePoint t = 0 := by
      rw [add_smul, mul_smul, ← h2]
      exact h
    refine (smul_ne_zero (ne_of_gt ?_) hb) h'
    rcases s.2.1.lt_or_eq with h0 | h0
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 s.2.2)
        (mul_pos h0 (one_div_pos.2 (norm_pos_iff.2 hb)))
    · rw [← h0]
      norm_num
  · show trianglePoint t = (1 - ((0 : unitInterval) : ℝ)) • trianglePoint t +
      ((0 : unitInterval) : ℝ) • discSimplex t
    simp
  · show discSimplex t = (1 - ((1 : unitInterval) : ℝ)) • trianglePoint t +
      ((1 : unitInterval) : ℝ) • discSimplex t
    simp

/-- **The simplex over the disc** represents the complex orientation at zero. -/
theorem isLocalCycleAt_discSimplex : Manifold.IsLocalCycleAt planeOrientation
    (Finsupp.single (SingularSimplex.ofMap ⟨discSimplex, continuous_discSimplex⟩) 1) (0 : ℂ) :=
  isLocalCycleAt_trianglePoint.of_homologousRel homologousRel_trianglePoint

/-- The boundary of this simplex misses zero. -/
theorem singularChainBoundary_discSimplex : singularChainBoundary ℂ 2
    (Finsupp.single (SingularSimplex.ofMap ⟨discSimplex, continuous_discSimplex⟩) 1) ∈
      singularChainsIn ℂ {0}ᶜ 1 := by
  refine singularChainsIn_mono ?_ 1 (singularChainBoundary_single_mem (n := 2) _ 1)
  rintro _ ⟨t, ht, rfl⟩
  exact norm_ne_zero_iff.1 ((norm_discSimplex_eq_one ht).trans_ne one_ne_zero)

/-- The class of the disc by the simplex over it. -/
theorem discClass_eq : discClass ({0}ᶜ : Set ℂ) (fun z => z) = relChainClass {0}ᶜ 2
    (Finsupp.single (SingularSimplex.ofMap ⟨discSimplex, continuous_discSimplex⟩) 1) := by
  rw [discClass, dif_pos ⟨continuous_discSimplex, fun w hw => ne_of_mem_sphere hw one_ne_zero⟩,
    SpineCalculus.ofSimplex_univ_eq_relChainClass]

/-- No multiple of this class is zero. -/
theorem zsmul_discClass_ne_zero {n : ℤ} (hn : n ≠ 0) :
    n • discClass ({0}ᶜ : Set ℂ) (fun z => z) ≠ 0 := by
  rw [discClass_eq]
  intro h
  have hb := singularChainBoundary_discSimplex
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero Complex.finrank_real_complex
    BoundarylessManifold.isInteriorPoint isLocalCycleAt_discSimplex hn
    (homologousRel_of_relChainClass_eq (by rw [map_zsmul]; exact Submodule.smul_mem _ n hb)
      (by simp) ?_)
  rw [relChainClass_zero]
  exact (relChainClass_zsmul (n := 2) hb n).trans h

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] {h : S → ℂ}

omit [BorderedRiemannSurface S] in
/-- The differential of a function with a complex derivative at an interior point. -/
theorem hasMFDerivAt_of_hasDerivAt {p : S} (hh : ContinuousAt h p) {c : ℂ}
    (hc : HasDerivAt (h ∘ (chartAt (EuclideanHalfSpace 2) p).symm ∘ ofComplex) c
      (toComplex (chartAt (EuclideanHalfSpace 2) p p))) :
    HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℂ) h p
      ((ContinuousLinearMap.mul ℝ ℂ c).comp (planeEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) := by
  refine ⟨hh, ?_⟩
  set w : EuclideanSpace ℝ (Fin 2) := extChartAt (𝓡∂ 2) p p
  have hw : planeEquiv w = toComplex (chartAt (EuclideanHalfSpace 2) p p) := rfl
  have h1 := (hw ▸ hc).hasFDerivAt.restrictScalars ℝ |>.comp w planeEquiv.hasFDerivAt
  have h2 : writtenInExtChartAt (𝓡∂ 2) 𝓘(ℝ, ℂ) p h =
      (h ∘ (chartAt (EuclideanHalfSpace 2) p).symm ∘ ofComplex) ∘ planeEquiv := funext fun v =>
    congrArg (h ∘ (chartAt (EuclideanHalfSpace 2) p).symm) (ofComplex_planeEquiv v).symm
  rw [h2]
  refine (h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)).hasFDerivWithinAt
  exact mul_comm _ _

/-- A function with a derivative other than zero at a point preserves the complex orientation. -/
theorem preservesAt_planeOrientation {p : S} (hh : ContinuousAt h p) {c : ℂ} (h0 : c ≠ 0)
    (hc : HasDerivAt (h ∘ (chartAt (EuclideanHalfSpace 2) p).symm ∘ ofComplex) c
      (toComplex (chartAt (EuclideanHalfSpace 2) p p))) :
    (BorderedRiemannSurface.orientation S).PreservesAt planeOrientation h p := by
  have hb : planeBasis = ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (Equiv.swap 0 1)).reindex (finCongr finrank_euclideanSpace_fin.symm) :=
    Basis.eq_of_apply_eq fun i => by simp only [planeBasis, Basis.reindex_apply]; rfl
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    Complex.finrank_real_complex ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (Equiv.swap 0 1)) Complex.basisOneI (congrArg Basis.orientation hb) rfl ?_
  rw [(hasMFDerivAt_of_hasDerivAt hh hc).mfderiv]
  have e : ∀ i : Fin 2, planeEquiv (((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.reindex
      (Equiv.swap 0 1)) i) = ![1, Complex.I] i := fun i => by
    fin_cases i <;> exact Complex.ext (by simp [planeEquiv_apply]) (by simp [planeEquiv_apply])
  have hn := Complex.normSq_pos.2 h0
  rw [Complex.normSq_apply] at hn
  refine lt_of_lt_of_eq hn (Eq.symm ((congrArg Complex.basisOneI.det
    (funext fun i => congrArg (c * ·) (e i))).trans ?_))
  rw [Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply]

/-- **The number of zeros.** -/
theorem relChainClass_push_zeros (hh : Continuous h) {P : Finset S} (hP : ∀ p, h p = 0 ↔ p ∈ P)
    (hi : ∀ p ∈ P, (𝓡∂ 2).IsInteriorPoint p)
    (hd : ∀ p ∈ P, ∃ c ≠ 0, HasDerivAt (h ∘ (chartAt (EuclideanHalfSpace 2) p).symm ∘ ofComplex) c
      (toComplex (chartAt (EuclideanHalfSpace 2) p p)))
    {z : singularChain S 2}
    (hz : Manifold.IsFundamentalCycle (BorderedRiemannSurface.orientation S) z) :
    relChainClass ({0}ᶜ : Set ℂ) 2 (singularChainPush 2 ⟨h, hh⟩ z) =
      (P.card : ℤ) • discClass ({0}ᶜ : Set ℂ) fun z => z := by
  choose! c hc0 hc using hd
  have hμ := isLocalCycleAt_discSimplex
  have key := Manifold.homologousRel_push_sum_signs (o := BorderedRiemannSurface.orientation S)
    (o' := planeOrientation) hz.1 Complex.finrank_real_complex (ι := P) (x := Subtype.val)
    Subtype.val_injective (fun p => hi p p.2) (z := z) ?_ (fun p => hz.2.2 p (hi p p.2)) ⟨h, hh⟩
    (q := 0) BoundarylessManifold.isInteriorPoint (fun p => (hP p).2 p.2)
    (fun p hp => ⟨⟨p, (hP p).1 hp⟩, rfl⟩)
    (fun p => (hasMFDerivAt_of_hasDerivAt hh.continuousAt (hc p p.2)).mdifferentiableAt)
    (ε := fun _ => 1) (fun p => Or.inl ⟨rfl, preservesAt_planeOrientation hh.continuousAt
      (hc0 p p.2) (hc p p.2)⟩) hμ
  · refine (relChainClass_eq_of_homologousRel (n := 2) ?_ key).trans ?_
    · rw [singularChainBoundary_singularChainPush]
      exact singularChainPush_mem_singularChainsIn _ (⟨h, hh⟩ : C(S, ℂ)) (T := {0}ᶜ)
        (fun p hp hp0 => ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p).1
          (hi p ((hP p).1 hp0)) hp) hz.2.1
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_one, discClass_eq]
    exact relChainClass_zsmul (n := 2) singularChainBoundary_discSimplex _
  · refine singularChainsIn_mono ?_ 1 hz.2.1
    rintro p hp ⟨⟨p', hp'⟩, rfl⟩
    exact ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p').1 (hi p' hp') hp

/-- The derivative in the chart at an interior point of the disc. -/
theorem exists_hasDerivAt_chart {f : ℂ → ℂ} {c : ℂ} {p : Surface} (hp : ‖val p‖ < 1)
    (hf : HasDerivAt f c (val p)) (hc : c ≠ 0) : ∃ c' ≠ 0, HasDerivAt
      ((fun q => f (val q)) ∘ (chartAt (EuclideanHalfSpace 2) p).symm ∘ ofComplex) c'
      (toComplex (chartAt (EuclideanHalfSpace 2) p p)) := by
  classical
  set b := decide (val p ≠ 1)
  have hb : chartAt (EuclideanHalfSpace 2) p = chart b := rfl
  have hpb : val p ≠ centre b := mem_chart_source (EuclideanHalfSpace 2) p
  set w := cayley b (val p) with hw
  have hw0 : 0 < w.im := by
    rw [hw, im_cayley]
    exact div_pos (by nlinarith [norm_nonneg (val p)])
      (pow_pos (norm_pos_iff.2 (sub_ne_zero.2 hpb.symm)) 2)
  have hwI : w + Complex.I ≠ 0 := add_I_ne_zero hw0.le
  have hd : HasDerivAt (invCayley b) (centre b * (2 * Complex.I) / (w + Complex.I) ^ 2) w := by
    have h := (((hasDerivAt_id w).sub_const Complex.I).const_mul (centre b)).div
      ((hasDerivAt_id w).add_const Complex.I) hwI
    refine h.congr_deriv ?_
    congr 1
    simp only [id]
    ring
  have hfw : HasDerivAt f c (invCayley b w) := by rwa [hw, invCayley_cayley hpb]
  refine ⟨c * (centre b * (2 * Complex.I) / (w + Complex.I) ^ 2), ?_, ?_⟩
  · exact mul_ne_zero hc (div_ne_zero (mul_ne_zero (centre_ne_zero b) (by simp))
      (pow_ne_zero 2 hwI))
  · rw [hb, toComplex_chart, ← hw]
    refine (hfw.comp w hd).congr_of_eventuallyEq ?_
    filter_upwards [Complex.continuous_im.continuousAt.eventually (lt_mem_nhds hw0)] with v hv
    show f (val ((chart b).symm (ofComplex v))) = _
    rw [val_chart_symm, toComplex_ofComplex (le_of_lt hv)]
    rfl

end SkeinCount
