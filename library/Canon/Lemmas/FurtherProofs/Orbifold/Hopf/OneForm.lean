/-
One-forms without zeros over the orbifolds of two complex functions.
-/
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Regular
import Canon.Lemmas.FurtherProofs.Orbifold.OneForm.Exists

/-!
# One-forms without zeros over Hopf spaces

The singular points of the orbifold of two complex functions `ψ` on an oriented manifold of
dimension three are the simple zeros of the product of the functions: a link with a direction.  Near
each of its points there is a function which increases in this direction.  The derivatives of these
functions, cut off and added, are a smooth one-form on the orbifold which is not zero at the
singular points.  So there is one without zeros.

## Main result

* `FurtherProofs.Orbifold.IsHopfSpace.exists_isSmooth_ne_zero`
-/

open scoped Manifold ContDiff Topology
open Set Function Module Manifold
open Manifold3 (realComplexBasis finrank_real_prod_complex)
open FurtherProofs.InstantonKnot (exists_basis_of_frameSign_eq_one)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- The determinants of the bases of one orientation have one sign. -/
private theorem exists_sign (w : _root_.Orientation ℝ (ℝ × ℂ) (Fin (finrank ℝ (ℝ × ℂ)))) :
    ∃ s : ℝ, ∀ v, frameSign w v = 1 →
      0 < s * realComplexBasis.det fun i => v (Fin.cast finrank_real_prod_complex.symm i) := by
  let B := realComplexBasis.reindex (finCongr finrank_real_prod_complex.symm)
  have h1 (v) : B.det v =
      realComplexBasis.det fun i => v (Fin.cast finrank_real_prod_complex.symm i) :=
    Basis.det_reindex _ _ _
  by_cases hw : B.orientation = w
  · refine ⟨1, fun v hv => ?_⟩
    obtain ⟨b, rfl, hb⟩ := exists_basis_of_frameSign_eq_one hv
    rw [one_mul, ← h1, ← Basis.orientation_eq_iff_det_pos, hb, hw]
  · refine ⟨-1, fun v hv => ?_⟩
    obtain ⟨b, rfl, hb⟩ := exists_basis_of_frameSign_eq_one hv
    rw [neg_one_mul, neg_pos, ← h1]
    exact (not_lt.1 fun h => hw (((Basis.orientation_eq_iff_det_pos _ _).2 h).trans hb)).lt_of_ne
      (B.isUnit_det b).ne_zero

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The projection to the orbifold of two complex functions is nowhere constant to first order, and
over the zeros of the product of the functions its derivative has values along them. -/
private theorem IsHopfSpace.exists_mfderiv_proj_ne_zero [OrbifoldSpace I M] {ψ : M → ℂ × ℂ}
    (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ) (hE : finrank ℝ E = 3) {y : Cover I M}
    (hy : (ψ (proj y)).1 * (ψ (proj y)).2 = 0) :
    ∃ v : E, (mfderiv I I (proj : Cover I M → M) y v : E) ≠ 0 ∧
      (mfderiv I 𝓘(ℝ, ℂ) (fun x => (ψ x).1 * (ψ x).2) (proj y) : E →L[ℝ] ℂ)
        (mfderiv I I (proj : Cover I M → M) y v) = 0 := by
  obtain ⟨W, r, hW, hr, hi⟩ := h.exists_isRoot y
  let P : E →L[ℝ] E := mfderiv I I (proj : Cover I M → M) y
  let R : E →L[ℝ] ℂ × ℂ := mfderiv I 𝓘(ℝ, ℂ × ℂ) r y
  let D : E →L[ℝ] ℂ × ℂ := mfderiv I 𝓘(ℝ, ℂ × ℂ) ψ (proj y)
  have hp := h.contMDiff_proj.mdifferentiableAt (x := y) (by simp)
  have hd := hψ.contMDiff.mdifferentiableAt (x := proj y) (by simp)
  have h1 (v : E) : (2 * (r y).1 * (R v).1, 2 * (r y).2 * (R v).2) = D (P v) :=
    (hr.mfderiv_mul hW v).trans (mfderiv_comp_apply y hd hp v)
  have h2 := hr.sq_eq hW
  have h3 : (r y).1 * (r y).2 = 0 := by
    rw [← h2, ← mul_pow] at hy
    exact (pow_eq_zero_iff two_ne_zero).1 hy
  have h4 (v : E) : (ψ (proj y)).1 * (D (P v)).2 + (ψ (proj y)).2 * (D (P v)).1 = 0 := by
    rw [← h1, ← h2]
    linear_combination 2 * ((r y).1 * (R v).2 + (r y).2 * (R v).1) * h3
  suffices h5 : ∃ v, P v ≠ 0 from h5.imp fun v hv => ⟨hv, (congrArg (fun L : E →L[ℝ] ℂ => L (P v))
    (((hasFDerivAt_fst (𝕜 := ℝ) (p := ψ (proj y))).mul hasFDerivAt_snd).hasMFDerivAt.comp (proj y)
      hd.hasMFDerivAt).mfderiv).trans (h4 v)⟩
  by_contra! h5
  have h6 : Injective ((ContinuousLinearMap.fst ℝ ℂ ℂ + ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      R).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => hi y hW ?_
    have h7 : (R v).1 + (R v).2 = 0 := hv
    have h8 := h1 v
    rw [h5, map_zero, Prod.mk_eq_zero] at h8
    have h9 : R v = 0 := by
      by_cases hr1 : (r y).1 = 0
      · have hr2 : (r y).2 ≠ 0 := fun hr2 => hψ.ne_zero (proj y) (by simp [← h2, hr1, hr2])
        have h10 : (R v).2 = 0 := by simpa [hr2] using h8.2
        exact Prod.ext (by simpa [h10] using h7) h10
      · have h10 : (R v).1 = 0 := by simpa [hr1] using h8.1
        exact Prod.ext h10 (by simpa [h10] using h7)
    rw [mfderiv_prodMk hp ((hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hW)).mdifferentiableAt
      (by simp))]
    exact Prod.ext ((h5 v).trans (map_zero P).symm) (h9.trans (map_zero R).symm)
  have h7 := LinearMap.finrank_le_finrank_of_injective h6
  rw [hE, Complex.finrank_real_complex] at h7
  omega

variable [IsManifold I ∞ M] [T2Space M]

/-- **The direction of the zeros** of a complex function on an oriented manifold of dimension three,
and functions which increase in this direction. -/
private theorem exists_tangent (hE : finrank ℝ E = 3) (o : Manifold.Orientation I M) {f : M → ℂ}
    (hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f) : ∃ u : M → E,
      (∀ x (α : E →L[ℝ] ℝ) (v : E), v ≠ 0 → α v = 0 → mfderiv I 𝓘(ℝ, ℂ) f x v = 0 →
        α (u x) = 0) ∧
      ∀ c, Surjective (mfderiv I 𝓘(ℝ, ℂ) f c) → ∃ g : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ g ∧
        ∀ᶠ x in 𝓝 c, (0 : ℝ) < mfderiv I 𝓘(ℝ) g x (u x) := by
  have : Nonempty (Fin (finrank ℝ E)) := ⟨⟨0, by omega⟩⟩
  let b (x : M) : Basis (Fin (finrank ℝ E)) ℝ E :=
    Basis.adjustToOrientation (finBasis ℝ E) (o.toFun x)
  have hb (x : M) : frameSign (o.toFun x) (b x) = 1 :=
    frameSign_basis_of_eq (Basis.orientation_adjustToOrientation _ _)
  let e (x : M) : Basis (Fin 3) ℝ E := (b x).reindex (finCongr hE)
  let L (x : M) : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) f x
  have hu (x : M) : ∃ u : E, ∀ α : E →L[ℝ] ℝ,
      α u = realComplexBasis.det fun i => (α (e x i), L x (e x i)) := by
    refine ⟨((L x (e x 1)).re * (L x (e x 2)).im - (L x (e x 1)).im * (L x (e x 2)).re) • e x 0 +
      ((L x (e x 2)).re * (L x (e x 0)).im - (L x (e x 2)).im * (L x (e x 0)).re) • e x 1 +
      ((L x (e x 0)).re * (L x (e x 1)).im - (L x (e x 0)).im * (L x (e x 1)).re) • e x 2,
      fun α => ?_⟩
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp only [Basis.toMatrix_apply, Manifold3.realComplexBasis_repr_zero,
      Manifold3.realComplexBasis_repr_one, Manifold3.realComplexBasis_repr_two, map_add, map_smul,
      smul_eq_mul]
    ring
  choose u hu using hu
  refine ⟨u, fun x α v hv hαv hLv => ?_, fun c hc => ?_⟩
  · -- the determinant of a map which is not injective
    by_contra h
    rw [hu] at h
    have h1 := (realComplexBasis.is_basis_iff_det.2 (isUnit_iff_ne_zero.2 h)).1
    have h2 : ∑ i, (e x).repr v i • (α.prod (L x)) (e x i) = 0 := by
      simp only [← map_smul, ← map_sum, (e x).sum_repr]
      exact Prod.ext hαv hLv
    refine hv ((e x).ext_elem_iff.2 fun i => ?_)
    rw [Fintype.linearIndependent_iff.1 h1 _ h2 i, map_zero, Finsupp.zero_apply]
  -- a function with a derivative along the zeros
  obtain ⟨k, hk, hk0⟩ : ∃ k : E, L c k = 0 ∧ k ≠ 0 := by
    by_contra! h
    have h1 := LinearMap.finrank_le_finrank_of_injective (f := (L c).toLinearMap)
      ((injective_iff_map_eq_zero _).2 h)
    rw [hE, Complex.finrank_real_complex] at h1
    omega
  obtain ⟨β⟩ : Nonempty (SmoothBumpFunction I c) := inferInstance
  have hφ := isInvertible_mfderiv_extChartAt (I := I) (mem_extChartAt_source (I := I) c)
  obtain ⟨l, hl⟩ : ∃ l : E →L[ℝ] ℝ, l (mfderiv I 𝓘(ℝ, E) (extChartAt I c) c k) = 1 :=
    SeparatingDual.exists_eq_one fun h => hk0 (hφ.injective (h.trans (map_zero _).symm))
  let g (x : M) : ℝ := β x • l (extChartAt I c x)
  have hg : ContMDiff I 𝓘(ℝ) ∞ g := β.contMDiff_smul
    (l.contMDiff.comp_contMDiffOn (contMDiffOn_extChartAt (x := c)))
  let G (x : M) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) g x
  have hgk : G c k = 1 := by
    have h1 : g =ᶠ[𝓝 c] l ∘ extChartAt I c := by
      filter_upwards [β.eventuallyEq_one] with x hx
      simp [g, hx]
    exact (DFunLike.congr_fun h1.mfderiv_eq k).trans (((mfderiv_comp_apply c l.mdifferentiableAt
      (mdifferentiableAt_extChartAt (mem_chart_source H c)) k).trans
        (DFunLike.congr_fun l.mfderiv_eq _)).trans hl)
  -- together with `f` it is a map which keeps or reverses the orientation
  let F (x : M) : ℝ × ℂ := (g x, f x)
  have hF : ContMDiff I 𝓘(ℝ, ℝ × ℂ) ∞ F := hg.prodMk_space hf
  have hD (x : M) : mfderiv I 𝓘(ℝ, ℝ × ℂ) F x = (G x).prod (L x) := by
    have h1 := hF.mdifferentiableAt (x := x) (by simp)
    refine ContinuousLinearMap.ext fun v => ?_
    exact Prod.ext ((mfderiv_comp_apply x (ContinuousLinearMap.fst ℝ ℝ ℂ).mdifferentiableAt h1
      v).trans (DFunLike.congr_fun (ContinuousLinearMap.fst ℝ ℝ ℂ).mfderiv_eq _)).symm
      ((mfderiv_comp_apply x (ContinuousLinearMap.snd ℝ ℝ ℂ).mdifferentiableAt h1
      v).trans (DFunLike.congr_fun (ContinuousLinearMap.snd ℝ ℝ ℂ).mfderiv_eq _)).symm
  have hs : Surjective ((G c).prod (L c)) := fun p => by
    obtain ⟨v, hv⟩ : ∃ v, L c v = p.2 := hc p.2
    exact ⟨v + (p.1 - G c v) • k, Prod.ext (by simp [hgk]) (by simp [hk, hv])⟩
  let A : E ≃ₗ[ℝ] ℝ × ℂ := .ofBijective ((G c).prod (L c)).toLinearMap
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (hE.trans finrank_real_prod_complex.symm)).2 hs, hs⟩
  have hA : o.PreservesAt (.ofModel 𝓘(ℝ, ℝ × ℂ) (.reindex ℝ _ (finCongr A.finrank_eq)
    (.map _ A (o.toFun c)))) F c := ⟨A, fun v => (DFunLike.congr_fun (hD c) v).symm, rfl⟩
  obtain ⟨s, hs⟩ := exists_sign (.reindex ℝ _ (finCongr A.finrank_eq) (.map _ A (o.toFun c)))
  refine ⟨s • g, contMDiff_const.mul hg, ?_⟩
  filter_upwards [hA.eventually (hF.of_le (by simp) c)] with x hx
  rw [const_smul_mfderiv (hg.mdifferentiableAt (by simp))]
  refine (hs _ ((frameSign_mfderiv_of_preservesAt hx A.finrank_eq.symm (b x)).trans
    (hb x))).trans_eq (congrArg (s * ·) (.trans ?_ (hu x (G x)).symm))
  refine congrArg _ (funext fun i => ?_)
  rw [hD, Basis.reindex_apply]
  rfl

variable [OrbifoldSpace I M] {ψ : M → ℂ × ℂ} [I.Boundaryless] [LocallyConnectedSpace H]
  [CompactSpace M] [PreconnectedSpace M] [IsNearlyDouble I M] {T : MetricFrame I M 3}
  {o : Manifold.Orientation I M}

/-- **One-forms without zeros** over the orbifold of two complex functions on a closed manifold of
dimension three. -/
theorem IsHopfSpace.exists_isSmooth_ne_zero (h : IsHopfSpace I ψ) (hψ : IsHopfMap I ψ)
    (hT : T.IsOver o) : ∃ w : M → PiLp 2 fun _ : Fin 3 => ℝ,
      (MetricBundle.trivial T ℝ).forms.IsSmooth w ∧ ∀ x, w x ≠ 0 := by
  obtain ⟨hE, -⟩ := hT
  let f (x : M) : ℂ := (ψ x).1 * (ψ x).2
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ f :=
    (contDiff_fst.mul contDiff_snd).contMDiff.comp hψ.contMDiff
  have hfs (c : M) (hc : f c = 0) : Surjective (mfderiv I 𝓘(ℝ, ℂ) f c) := by
    have h1 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (ψ x).1 := contDiff_fst.contMDiff.comp hψ.contMDiff
    have h2 : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (ψ x).2 := contDiff_snd.contMDiff.comp hψ.contMDiff
    let D : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (fun x => (ψ x).1) c
    let D' : E →L[ℝ] ℂ := mfderiv I 𝓘(ℝ, ℂ) (fun x => (ψ x).2) c
    have h3 : mfderiv I 𝓘(ℝ, ℂ) f c = (ψ c).1 • D' + (ψ c).2 • D :=
      ((h1.mdifferentiableAt (x := c) (by simp)).hasMFDerivAt.mul
        (h2.mdifferentiableAt (x := c) (by simp)).hasMFDerivAt).mfderiv
    suffices h4 : Surjective ((ψ c).1 • D' + (ψ c).2 • D) by rwa [h3]
    intro z
    by_cases h0 : (ψ c).1 = 0
    · have h4 : (ψ c).2 ≠ 0 := fun h4 => hψ.ne_zero c (Prod.ext h0 h4)
      obtain ⟨v, hv⟩ : ∃ v, D v = z / (ψ c).2 := hψ.surjective_fst h0 _
      exact ⟨v, by simp [h0, hv, mul_div_cancel₀ _ h4]⟩
    · have h4 := (mul_eq_zero.1 hc).resolve_left h0
      obtain ⟨v, hv⟩ : ∃ v, D' v = z / (ψ c).1 := hψ.surjective_snd h4 _
      exact ⟨v, by simp [h4, hv, mul_div_cancel₀ _ h0]⟩
  obtain ⟨u, hu, hg⟩ := exists_tangent hE o hf
  let P (x : M) : E →L[ℝ] E := mfderiv I I (proj : Cover I M → M) (lift x)
  -- a form which is positive on the direction of the zeros
  obtain ⟨w, hw, hw'⟩ : ∃ w, (MetricBundle.trivial T ℝ).forms.IsSmooth w ∧ ∀ x, f x = 0 →
      ∃ α : E →L[ℝ] ℝ, (∀ i, w x i = α (P x (T.cover.frame i (lift x)))) ∧ 0 ≤ α (u x) ∧
        (x ∈ (univ : Set M) → 0 < α (u x)) := by
    refine isCompact_univ.induction_on (p := fun s => ∃ w,
      (MetricBundle.trivial T ℝ).forms.IsSmooth w ∧ ∀ x, f x = 0 → ∃ α : E →L[ℝ] ℝ,
        (∀ i, w x i = α (P x (T.cover.frame i (lift x)))) ∧ 0 ≤ α (u x) ∧ (x ∈ s → 0 < α (u x)))
      ⟨0, MetricBundle.isSmooth_zero, fun x _ => ⟨0, by simp⟩⟩ ?_ ?_ fun c _ => ?_
    · rintro s t hst ⟨w, hw, h1⟩
      exact ⟨w, hw, fun x hx => (h1 x hx).imp fun α hα => ⟨hα.1, hα.2.1, fun h => hα.2.2 (hst h)⟩⟩
    · rintro s t ⟨w, hw, h1⟩ ⟨w', hw', h2⟩
      refine ⟨_, hw.add hw', fun x hx => ?_⟩
      obtain ⟨α, hα, hα0, hαs⟩ := h1 x hx
      obtain ⟨β, hβ, hβ0, hβs⟩ := h2 x hx
      refine ⟨α + β, fun i => congrArg₂ (· + ·) (hα i) (hβ i), add_nonneg hα0 hβ0, ?_⟩
      rintro (h | h)
      exacts [add_pos_of_pos_of_nonneg (hαs h) hβ0, add_pos_of_nonneg_of_pos hα0 (hβs h)]
    · rw [nhdsWithin_univ]
      by_cases hc : f c = 0
      · obtain ⟨g, hg, hgu⟩ := hg c (hfs c hc)
        obtain ⟨β, -, hβ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := I) c).mem_iff.1 hgu
        let G (x : M) : E →L[ℝ] ℝ := mfderiv I 𝓘(ℝ) g x
        have hβ0 (x : M) (hx : x ∈ support β) : 0 < β x * G x (u x) :=
          mul_pos (β.nonneg.lt_of_ne' hx) (hβ (subset_tsupport _ hx))
        refine ⟨support β, β.support_mem_nhds, _, (MetricBundle.isSmooth_gradient
          (MetricBundle.isSmooth_trivial.2 (hg.comp h.contMDiff_proj))).smul
            (β.contMDiff.comp h.contMDiff_proj), fun x _ => ⟨β x • G x, fun i => ?_, ?_, hβ0 x⟩⟩
        · refine congrArg (β x * ·) ((MetricBundle.deriv_trivial i g x).trans ?_)
          refine (mfderiv_comp_apply (lift x) (hg.mdifferentiableAt (by simp))
            (h.contMDiff_proj.mdifferentiableAt (by simp)) _).trans ?_
          exact congrArg (fun z => G z (P x (T.cover.frame i (lift x)))) (proj_lift x)
        · by_cases hx : β x = 0
          · simp [hx]
          · exact (hβ0 x hx).le
      · exact ⟨{x | f x ≠ 0}, hf.continuous.continuousAt.eventually_ne hc, 0,
          MetricBundle.isSmooth_zero, fun x hx => ⟨0, by simp, le_rfl, fun h => absurd hx h⟩⟩
  refine T.exists_isSmooth_ne_zero hE hw fun x hx h0 => ?_
  have hfx : f x = 0 := by
    by_contra h1
    exact hx (h.mem_regular_iff.2 (by rwa [proj_lift, ← mul_ne_zero_iff]))
  obtain ⟨α, hα, -, hα'⟩ := hw' x hfx
  obtain ⟨v, hv, hv'⟩ := h.exists_mfderiv_proj_ne_zero hψ hE (y := lift x) (by rwa [proj_lift])
  rw [proj_lift] at hv'
  refine (hα' (mem_univ x)).ne' (hu x α _ hv ?_ hv')
  obtain ⟨b, hb⟩ := T.cover.exists_basis_eq_frame (lift x)
  have h1 : (α.comp (P x)).toLinearMap = 0 := b.ext fun i => by
    rw [hb]
    exact (hα i).symm.trans (by rw [h0]; rfl)
  exact DFunLike.congr_fun h1 v

end FurtherProofs.Orbifold
