import Canon.Lemmas.Links2.Analysis.CubicChart
import Canon.Lemmas.Links2.Analysis.SignedSquares
import Canon.Lemmas.Links2.Morse.Singularity

/-!
# The normal form at a birth–death singularity

A smooth function has a birth–death singularity at an interior critical point if and only if the
kernel of its Hessian is a line along which its third derivative does not vanish.
-/

open Filter Topology Set Module
open scoped Manifold ContDiff

namespace Published2.BirthDeath

section VectorSpace

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The second differential in linear coordinates. -/
theorem fderiv_fderiv_comp_equiv {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {G : V → ℝ}
    (hG : ContDiff ℝ ∞ G) (L : W ≃L[ℝ] V) (x u w : W) :
    fderiv ℝ (fderiv ℝ fun y => G (L y)) x u w = fderiv ℝ (fderiv ℝ G) (L x) (L u) (L w) := by
  have h1 : fderiv ℝ (fun y => G (L y)) = fun y => (fderiv ℝ G (L y)).comp (L : W →L[ℝ] V) :=
    funext fun y => ((hG.differentiable (by simp) _).hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have h2 := ((hG.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
    (L x)).hasFDerivAt.comp x L.hasFDerivAt
  rw [h1]
  refine (DFunLike.congr_fun (DFunLike.congr_fun
    (h2.clm_comp (hasFDerivAt_const (L : W →L[ℝ] V) x)).fderiv u) w).trans ?_
  simp

/-- **The normal form on a vector space.** -/
theorem exists_unfolding_chart [FiniteDimensional ℝ V] {g : V → ℝ}
    (hg : ∀ᶠ y in 𝓝 (0 : V), ContDiffAt ℝ ∞ g y) (h0 : fderiv ℝ g 0 = 0) {v : V} (hv : v ≠ 0)
    (hker : LinearMap.ker (fderiv ℝ (fderiv ℝ g) 0 : V →ₗ[ℝ] V →L[ℝ] ℝ) = ℝ ∙ v)
    (h3 : iteratedDeriv 3 (fun r : ℝ => g (r • v)) 0 ≠ 0) :
    ∃ (n m : ℕ) (φ : OpenPartialHomeomorph V (EuclideanSpace ℝ (Fin (n + 1)))), m ≤ n ∧
      0 ∈ φ.source ∧ φ 0 = 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ x ∈ φ.source, g x = g 0 + unfolding n m 0 (φ x) := by
  obtain ⟨G, hG, hGg⟩ := MorseLemma.exists_contDiff_eventuallyEq hg
  -- a complement of the line
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl (ℝ ∙ v)
  set L : (ℝ × W) ≃L[ℝ] V := (((LinearEquiv.toSpanNonzeroSingleton ℝ V v hv).prodCongr
    (LinearEquiv.refl ℝ W)).trans (Submodule.prodEquivOfIsCompl _ _ hW)).toContinuousLinearEquiv
    with hL
  have hLa (p : ℝ × W) : L p = p.1 • v + p.2 := by simp [hL]
  set B : V →L[ℝ] V →L[ℝ] ℝ := fderiv ℝ (fderiv ℝ G) 0 with hB
  have hBs (u w : V) : B u w = B w u := (hG.contDiffAt.isSymmSndFDerivAt
    (by simp only [minSmoothness_of_isRCLikeNormedField]; norm_cast)).eq u w
  rw [← hGg.fderiv.fderiv_eq, ← hB] at hker
  have hBv : B v = 0 := by
    have h1 : v ∈ LinearMap.ker (B : V →ₗ[ℝ] V →L[ℝ] ℝ) := by
      rw [hker]
      exact Submodule.mem_span_singleton_self v
    exact h1
  have hBW {u : V} (hu : u ∈ W) (h : ∀ w ∈ W, B u w = 0) : u = 0 := by
    refine (Submodule.disjoint_def.1 hW.disjoint) u ?_ hu
    rw [← hker]
    refine ContinuousLinearMap.ext fun x => ?_
    obtain ⟨p, rfl⟩ := L.surjective x
    have h1 : B u v = 0 := by rw [hBs, hBv]; rfl
    simpa [hLa, h1] using h p.2 p.2.2
  -- the function in the coordinates of the line and the complement
  have hF : ContDiff ℝ ∞ fun p : ℝ × W => G (L p) := hG.comp L.contDiff
  have hFB (u w : ℝ × W) : fderiv ℝ (fderiv ℝ fun p : ℝ × W => G (L p)) 0 u w = B (L u) (L w) := by
    rw [fderiv_fderiv_comp_equiv hG, map_zero]
  obtain ⟨φ, h0φ, hφ0, hφs, hφt, hφ⟩ := Morse.exists_cubic_chart hF
    (by
      refine ((hG.differentiable (by simp) _).hasFDerivAt.comp (0 : ℝ × W)
        L.hasFDerivAt).fderiv.trans ?_
      rw [map_zero, hGg.fderiv_eq, h0]
      rfl)
    (ContinuousLinearMap.ext fun w => by rw [hFB, hLa]; simp [hBv])
    (fun u hu => Subtype.ext (hBW u.2 fun w hw => by
      have h1 := hu ⟨w, hw⟩
      rw [hFB, hLa, hLa] at h1
      simpa using h1))
    (by
      have h1 : (fun t : ℝ => G (L (t, 0))) =ᶠ[𝓝 0] fun t => g (t • v) := by
        have h2 : ContinuousAt (fun t : ℝ => t • v) 0 := by fun_prop
        rw [ContinuousAt, zero_smul] at h2
        filter_upwards [h2.eventually hGg] with t ht
        rw [hLa, ← ht]
        simp
      rwa [h1.iteratedDeriv_eq])
  obtain ⟨m, A, hm, hA⟩ := Morse.exists_equiv_eq_sum_sq
    (B := B.bilinearComp W.subtypeL W.subtypeL) (fun u w => hBs _ _)
    (fun u hu => Subtype.ext (hBW u.2 fun w hw => by simpa using hu ⟨w, hw⟩))
  set K : (ℝ × W) ≃L[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ W + 1)) :=
    (((ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (A.trans (EuclideanSpace.equiv _ ℝ))).trans
      (Fin.consEquivL ℝ fun _ => ℝ)).trans (EuclideanSpace.equiv _ ℝ).symm with hK
  have hK0 (p : ℝ × W) : K p 0 = p.1 := rfl
  have hKs (p : ℝ × W) (i : Fin (finrank ℝ W)) : K p i.succ = A p.2 i := rfl
  obtain ⟨O, hO, hOo, h0O⟩ := _root_.eventually_nhds_iff.1 hGg
  refine ⟨finrank ℝ W, m, ((L.symm.toHomeomorph.toOpenPartialHomeomorph.trans φ).trans
    K.toHomeomorph.toOpenPartialHomeomorph).restrOpen O hOo, hm, ⟨by simpa using h0φ, h0O⟩,
    by simp [hφ0], ?_, ?_, fun x hx => ?_⟩
  · refine K.contDiff.comp_contDiffOn (hφs.comp L.symm.contDiff.contDiffOn fun x hx => ?_)
    simpa using hx.1
  · refine L.contDiff.comp_contDiffOn (hφt.comp K.symm.contDiff.contDiffOn fun x hx => ?_)
    simpa using hx.1
  · have h1 : L.symm x ∈ φ.source := by simpa using hx.1
    have h2 := hφ _ h1
    have h3 := hA (φ (L.symm x)).2
    have h4 : L (0, (φ (L.symm x)).2) = (φ (L.symm x)).2 := by simp [hLa]
    have h5 : unfolding (finrank ℝ W) m 0 (K (φ (L.symm x))) = (φ (L.symm x)).1 ^ 3 +
        1 / 2 * B (φ (L.symm x)).2 (φ (L.symm x)).2 := by
      rw [unfolding, zero_mul, add_zero, hK0]
      exact congrArg _ h3.symm
    rw [hFB, h4, L.apply_symm_apply, map_zero, hO x hx.2, hGg.self_of_nhds, add_assoc, ← h5] at h2
    exact h2

end VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {f : M → ℝ} {p : M}

/-- **The normal form at a birth–death singularity.**  At an interior critical point the kernel of
the Hessian is a line along which the third derivative does not vanish. -/
theorem exists_isSingularity (hf : ∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y)
    (hp : I.IsInteriorPoint p) (h0 : Manifold.IsCriticalPoint I f p) {v : E} (hv : v ≠ 0)
    (hker : LinearMap.ker (Manifold.chartHessianB I f p : E →ₗ[ℝ] E →L[ℝ] ℝ) = ℝ ∙ v)
    (h3 : iteratedDeriv 3
      (fun r : ℝ => f ((extChartAt I p).symm (extChartAt I p p + r • v))) 0 ≠ 0) :
    ∃ m, IsSingularity I f p m := by
  set x₀ := extChartAt I p p with hx₀
  set T := interior (extChartAt I p).target with hT
  have hxT : x₀ ∈ T := ModelWithCorners.isInteriorPoint_iff.1 hp
  have hs {z : E} (hz : z ∈ T) : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm z :=
    (contMDiffOn_extChartAt_symm p).contMDiffAt
      (mem_of_superset (isOpen_interior.mem_nhds hz) interior_subset)
  have hadd : Continuous fun y : E => x₀ + y := by fun_prop
  have h0T : ∀ᶠ y in 𝓝 (0 : E), x₀ + y ∈ T :=
    hadd.continuousAt.eventually (isOpen_interior.mem_nhds (by simpa only [add_zero] using hxT))
  -- the function in the chart
  set h : E → ℝ := f ∘ (extChartAt I p).symm with hh
  have hr : range I ∈ 𝓝 x₀ := range_mem_nhds_isInteriorPoint hp
  have hd0 : fderiv ℝ h x₀ = 0 := by
    rw [← fderivWithin_of_mem_nhds hr]
    exact h0.1.mfderiv.symm.trans h0.2
  have hd1 : fderiv ℝ (fderiv ℝ h) x₀ = Manifold.chartHessianB I f p := by
    rw [Manifold.chartHessianB, fderivWithin_of_mem_nhds hr]
    exact (EventuallyEq.fderiv_eq
      ((eventually_mem_nhds_iff.2 hr).mono fun _ hy => fderivWithin_of_mem_nhds hy)).symm
  have hd2 : (fderiv ℝ fun y => h (x₀ + y)) = fun y => fderiv ℝ h (x₀ + y) :=
    funext fun y => fderiv_comp_add_left x₀
  obtain ⟨n, m, φ, hm, h0φ, hφ0, hφs, hφt, hφ⟩ := exists_unfolding_chart (g := fun y => h (x₀ + y))
    (by
      have h1 := (hs hxT).continuousAt.comp_of_eq hadd.continuousAt (add_zero x₀)
      have h2 : ∀ᶠ y in 𝓝 (0 : E), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f ((extChartAt I p).symm (x₀ + y)) :=
        h1.eventually (by simpa [hx₀] using hf)
      filter_upwards [h0T, h2] with y hy hy'
      exact (hy'.comp y ((hs hy).comp y
        (contDiff_const.add contDiff_id).contMDiff.contMDiffAt)).contDiffAt)
    (by simp only [hd2, add_zero, hd0]) hv
    (by rw [hd2, fderiv_comp_add_left (f := fderiv ℝ h), add_zero, hd1, hker]) h3
  -- the coordinates near `p`
  set ψ := φ.restrOpen ((fun y => x₀ + y) ⁻¹' T) (isOpen_interior.preimage hadd) with hψ
  have hc : ContinuousOn (fun y => extChartAt I p y - x₀) (extChartAt I p).source :=
    (continuousOn_extChartAt p).sub continuousOn_const
  have hT' {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ ψ.target) :
      x₀ + ψ.symm z ∈ (extChartAt I p).target := interior_subset (ψ.map_target hz).2
  have hinv {z : EuclideanSpace ℝ (Fin (n + 1))} (hz : z ∈ ψ.target) :
      extChartAt I p ((extChartAt I p).symm (x₀ + ψ.symm z)) - x₀ = ψ.symm z := by
    rw [(extChartAt I p).right_inv (hT' hz), add_sub_cancel_left]
  refine ⟨m, n, {
    toFun := fun y => ψ (extChartAt I p y - x₀)
    invFun := fun z => (extChartAt I p).symm (x₀ + ψ.symm z)
    source := (extChartAt I p).source ∩ (fun y => extChartAt I p y - x₀) ⁻¹' ψ.source
    target := ψ.target
    map_source' := fun y hy => ψ.map_source hy.2
    map_target' := fun z hz => ⟨(extChartAt I p).map_target (hT' hz), by
      rw [mem_preimage, hinv hz]
      exact ψ.map_target hz⟩
    left_inv' := fun y hy => by
      rw [ψ.left_inv hy.2, add_sub_cancel, (extChartAt I p).left_inv hy.1]
    right_inv' := fun z hz => by rw [hinv hz, ψ.right_inv hz]
    open_source := hc.isOpen_inter_preimage (isOpen_extChartAt_source p) ψ.open_source
    open_target := ψ.open_target
    contMDiffOn_toFun := ?_
    contMDiffOn_invFun := fun z hz => ?_ }, hm, ?_, ?_, fun y hy => ?_⟩
  · have h1 : ContMDiffOn I 𝓘(ℝ, E) ∞ (fun y => extChartAt I p y - x₀) (extChartAt I p).source := by
      rw [extChartAt_source]
      exact (contDiff_id.sub contDiff_const).contMDiff.comp_contMDiffOn contMDiffOn_extChartAt
    exact (hφs.mono inter_subset_left).contMDiffOn.comp (h1.mono inter_subset_left)
      fun y hy => hy.2
  · have h1 : ContDiffAt ℝ ∞ (fun z => x₀ + ψ.symm z) z :=
      contDiffAt_const.add (hφt.contDiffAt (φ.open_target.mem_nhds hz.1))
    exact ((hs (ψ.map_target hz).2).comp z h1.contMDiffAt).contMDiffWithinAt
  · refine ⟨mem_extChartAt_source p, ?_⟩
    rw [mem_preimage, ← hx₀, sub_self]
    exact ⟨h0φ, by simpa using hxT⟩
  · show φ (x₀ - x₀) = 0
    rw [sub_self, hφ0]
  · have h1 := hφ _ hy.2.1
    simp only [add_sub_cancel, add_zero, hh, Function.comp_apply, (extChartAt I p).left_inv hy.1,
      hx₀, extChartAt_to_inv] at h1
    exact h1

/-- **Birth–death singularities through the derivatives.**  A smooth function has a birth–death
singularity of the index `m` at an interior point exactly if the point is critical, the kernel of
the Hessian is a line along which the third derivative does not vanish, and the Hessian has the
index `m`. -/
theorem isSingularity_iff (hf : ∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f y)
    (hp : I.IsInteriorPoint p) {m : ℕ} : IsSingularity I f p m ↔
      Manifold.IsCriticalPoint I f p ∧ Manifold.morseIndexB I f p = m ∧ ∃ v : E, v ≠ 0 ∧
        LinearMap.ker (Manifold.chartHessianB I f p : E →ₗ[ℝ] E →L[ℝ] ℝ) = ℝ ∙ v ∧
        iteratedDeriv 3
          (fun r : ℝ => f ((extChartAt I p).symm (extChartAt I p p + r • v))) 0 ≠ 0 := by
  refine ⟨fun h => ⟨h.exists_ker_eq_span.1, h.morseIndexB_eq, h.exists_ker_eq_span.2⟩, ?_⟩
  rintro ⟨h0, rfl, v, hv, h1, h2⟩
  obtain ⟨m, h⟩ := exists_isSingularity hf hp h0 hv h1 h2
  exact h.morseIndexB_eq ▸ h

/-- A member of a family of functions has a singularity at a birth–death point of the family. -/
theorem IsBirthDeathPoint.isSingularity {F : ℝ → M → ℝ} {s : ℝ} (h : IsBirthDeathPoint I F s p)
    (hf : ∀ᶠ y in 𝓝 p, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (F s) y) :
    IsSingularity I (F s) p (Manifold.morseIndexB I (F s) p) := by
  obtain ⟨-, hp, h0, v, hv, h1, h2, -⟩ := h
  exact (isSingularity_iff hf hp).2 ⟨h0, rfl, v, hv, h1, h2⟩

end Published2.BirthDeath
