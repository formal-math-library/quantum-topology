import Canon.Lemmas.Links2.Morse.ThirdDerivative
import Canon.Lemmas.Manifold.Morse
import Canon.Published2.BirthDeath.Point

/-!
# Birth–death points in coordinates

The notion of a birth–death point of a family of functions does not depend on the coordinates, and
on a vector space it is a condition on the derivatives.
-/

open Filter Topology Set
open scoped Manifold ContDiff

namespace Published2.BirthDeath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Near a time of smoothness the members of a family are differentiable. -/
theorem eventually_differentiableAt {G : ℝ → V → ℝ} {s : ℝ} {p : V}
    (hG : ContDiffAt ℝ ∞ (fun q : ℝ × V => G q.1 q.2) (s, p)) :
    ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ (G t) p := by
  have h1 : ContinuousAt (fun t : ℝ => (t, p)) s := by fun_prop
  have h2 := h1.eventually ((hG.of_le (m := 1) (by simp)).eventually (by simp))
  filter_upwards [h2] with t ht
  exact (ht.differentiableAt (by simp)).comp p (f := fun y => (t, y)) (by fun_prop)

variable [FiniteDimensional ℝ V] [FiniteDimensional ℝ E] [IsManifold I ∞ M]

/-- **Birth–death points do not depend on the coordinates.**  If a family of functions near the
interior point `x` is a family `G` of functions on a vector space composed with a map `ι` with
bijective differential, then `x` is a birth–death point exactly if `ι x` is one of `G`. -/
theorem isBirthDeathPoint_comp_iff {F : ℝ → M → ℝ} {G : ℝ → V → ℝ} {ι : M → V} {s : ℝ} {x : M}
    (hx : I.IsInteriorPoint x) (hι : ContMDiffAt I 𝓘(ℝ, V) ∞ ι x)
    (hb : Function.Bijective (mfderiv I 𝓘(ℝ, V) ι x))
    (hG : ContDiffAt ℝ ∞ (fun q : ℝ × V => G q.1 q.2) (s, ι x))
    (h : ∀ᶠ q : ℝ × M in 𝓝 (s, x), F q.1 q.2 = G q.1 (ι q.2)) :
    IsBirthDeathPoint I F s x ↔ IsBirthDeathPoint 𝓘(ℝ, V) G s (ι x) := by
  have hF : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => F q.1 q.2) (s, x) := by
    refine ContMDiffAt.congr_of_eventuallyEq ?_ h
    exact ContMDiffAt.comp (s, x) (I' := 𝓘(ℝ, ℝ × V)) (g := fun q : ℝ × V => G q.1 q.2)
      (f := fun q : ℝ × M => (q.1, ι q.2)) hG.contMDiffAt
      (contMDiffAt_fst.prodMk_space (hι.comp (s, x) contMDiffAt_snd))
  have hG' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × V => G q.1 q.2)
      (s, ι x) := by
    have := hG.contMDiffAt
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at this
  have ht : ∀ᶠ t in 𝓝 s, F t =ᶠ[𝓝 x] G t ∘ ι := h.curry_nhds
  have hs := ht.self_of_nhds
  have hgs : ContDiffAt ℝ ∞ (G s) (ι x) :=
    hG.comp (ι x) (f := fun y => (s, y)) (contDiffAt_const.prodMk contDiffAt_id)
  set D : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ι x with hD
  have hi : Function.Injective (D : E →ₗ[ℝ] V) := hb.1
  have hj : Function.Surjective (D : E →ₗ[ℝ] V) := hb.2
  have hd : ∀ᶠ t in 𝓝 s, MDifferentiableAt I 𝓘(ℝ, ℝ) (F t) x ∧
      ∀ w : E, (mfderiv I 𝓘(ℝ, ℝ) (F t) x w : ℝ) = fderiv ℝ (G t) (ι x) (D w) := by
    filter_upwards [ht, eventually_differentiableAt hG] with t h1 h2
    have h3 : MDifferentiableAt I 𝓘(ℝ, V) ι x := hι.mdifferentiableAt (by simp)
    refine ⟨(h2.mdifferentiableAt.comp x h3).congr_of_eventuallyEq h1, fun w => ?_⟩
    rw [h1.mfderiv_eq, mfderiv_comp x h2.mdifferentiableAt h3, mfderiv_eq_fderiv]
    rfl
  have hc : Manifold.IsCriticalPoint I (F s) x ↔ fderiv ℝ (G s) (ι x) = 0 := by
    refine ⟨fun h0 => ?_, fun h0 => ⟨hd.self_of_nhds.1, ?_⟩⟩
    · ext v
      obtain ⟨w, rfl⟩ := hb.2 v
      exact (hd.self_of_nhds.2 w).symm.trans (DFunLike.congr_fun h0.2 w)
    · ext w
      exact (hd.self_of_nhds.2 w).trans (DFunLike.congr_fun h0 _)
  unfold IsBirthDeathPoint
  refine (and_iff_right hF).trans ((and_iff_right hx).trans (Iff.trans ?_
    ((and_iff_right hG').trans (and_iff_right BoundarylessManifold.isInteriorPoint)).symm))
  rw [hc, Manifold.isCriticalPoint_iff_fderiv, and_iff_right (hgs.differentiableAt (by simp))]
  refine and_congr_right fun h0 => (exists_congr fun w => ?_).trans hj.exists.symm
  have hι2 : ContMDiffAt I 𝓘(ℝ, V) 2 ι x := hι.of_le (by norm_cast)
  have hg2 : ContDiffAt ℝ 2 (G s) (ι x) := hgs.of_le (by norm_cast)
  have hH (u u' : E) : Manifold.chartHessianB I (F s) x u u' =
      fderiv ℝ (fderiv ℝ (G s)) (ι x) (D u) (D u') :=
    Manifold.chartHessian_of_eventuallyEq_comp hx hι2 hg2 h0 hs u u'
  have hk : LinearMap.ker (Manifold.chartHessianB I (F s) x : E →ₗ[ℝ] E →L[ℝ] ℝ) =
      (LinearMap.ker (fderiv ℝ (fderiv ℝ (G s)) (ι x) : V →ₗ[ℝ] V →L[ℝ] ℝ)).comap
        (D : E →ₗ[ℝ] V) := by
    ext u
    simp only [LinearMap.mem_ker, Submodule.mem_comap, ContinuousLinearMap.coe_coe]
    refine ⟨fun hu => ?_, fun hu => ?_⟩
    · ext v
      obtain ⟨u', rfl⟩ := hj v
      exact (hH u u').symm.trans (DFunLike.congr_fun hu u')
    · ext u'
      exact (hH u u').trans (DFunLike.congr_fun hu _)
  have hl : ℝ ∙ w = (ℝ ∙ D w).comap (D : E →ₗ[ℝ] V) := by
    have := Submodule.map_span (D : E →ₗ[ℝ] V) {w}
    rw [Set.image_singleton] at this
    exact (Submodule.comap_map_eq_of_injective hi _).symm.trans (congrArg _ this)
  refine and_congr (map_ne_zero_iff (D : E →ₗ[ℝ] V) hi).symm ?_
  rw [hk, hl, (Submodule.comap_injective_of_surjective hj).eq_iff,
    Manifold.chartHessian_eq_fderiv_fderiv]
  refine and_congr_right fun hw => and_congr (not_congr (iff_of_eq (congrArg (· = 0) ?_)))
    (not_congr (iff_of_eq (congrArg (· = 0) (Filter.EventuallyEq.deriv_eq ?_))))
  · have hw0 : fderiv ℝ (fderiv ℝ (G s)) (ι x) (D w) = 0 := by
      have : D w ∈ ℝ ∙ D w := Submodule.mem_span_singleton_self _
      rw [← hw] at this
      exact this
    set φ := extChartAt I x with hφ
    have hp : range I ∈ 𝓝 (φ x) := mem_interior_iff_mem_nhds.1 hx
    have h1 : φ.symm (φ x) = x := extChartAt_to_inv (I := I) x
    have hψ : ContDiffAt ℝ ∞ (ι ∘ φ.symm) (φ x) := by
      have h := (contMDiffAt_iff.1 hι).2
      simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
      exact h.contDiffAt hp
    have hψ' : fderiv ℝ (ι ∘ φ.symm) (φ x) = D := by
      rw [hD, (hι.mdifferentiableAt (by simp)).mfderiv, Manifold.writtenInExtChartAt_vectorSpace,
        fderivWithin_of_mem_nhds hp]
    have hψ0 : (ι ∘ φ.symm) (φ x) = ι x := congrArg ι h1
    have hl : HasDerivAt (fun r : ℝ => φ x + r • w) w 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (φ x)
    have hc0 : φ x + (0 : ℝ) • w = φ x := by simp
    have hc : ContDiffAt ℝ 3 (fun r : ℝ => (ι ∘ φ.symm) (φ x + r • w)) 0 :=
      ContDiffAt.comp (0 : ℝ) (g := ι ∘ φ.symm) (hc0.symm ▸ hψ.of_le (by norm_cast))
        (by fun_prop)
    have hc1 : deriv (fun r : ℝ => (ι ∘ φ.symm) (φ x + r • w)) 0 = D w := by
      have := (hψ.differentiableAt (by simp)).hasFDerivAt
      rw [← hc0] at this
      exact (this.comp_hasDerivAt (0 : ℝ) hl).deriv.trans (by rw [hc0, hψ'])
    have hcv : deriv (fun r : ℝ => ι x + r • D w) 0 = D w := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (D w)).const_add (ι x)).deriv
    have hcι : (ι ∘ φ.symm) (φ x + (0 : ℝ) • w) = ι x := by rw [hc0, hψ0]
    have e1 : (fun r : ℝ => F s (φ.symm (φ x + r • w))) =ᶠ[𝓝 0]
        G s ∘ fun r : ℝ => (ι ∘ φ.symm) (φ x + r • w) := by
      have h2 : ContinuousAt (φ.symm ∘ fun r : ℝ => φ x + r • w) 0 :=
        (continuousAt_extChartAt_symm (I := I) x).comp_of_eq (by fun_prop) hc0
      have h3 : (φ.symm ∘ fun r : ℝ => φ x + r • w) 0 = x := (congrArg φ.symm hc0).trans h1
      rw [ContinuousAt, h3] at h2
      exact h2.eventually hs
    refine (e1.iteratedDeriv_eq 3).trans ((Morse.iteratedDeriv_three_comp_congr
      (d := fun r : ℝ => ι x + r • D w) ?_ hc (by fun_prop) (hcι.trans (by simp))
      (hc1.trans hcv.symm) ?_ ?_).trans ?_)
    · rw [hcι]
      exact hgs.of_le (by norm_cast)
    · rw [hcι, h0]
    · rw [hc1, hcι, hw0]
    · simp [Function.comp_def, chartAt_self_eq]
  · filter_upwards [hd] with t ht
    rw [ht.2, mfderiv_eq_fderiv]
    rfl

/-- Birth–death points of a family of functions on a vector space. -/
theorem isBirthDeathPoint_iff_fderiv {G : ℝ → V → ℝ} {s : ℝ} {p : V} :
    IsBirthDeathPoint 𝓘(ℝ, V) G s p ↔ ContDiffAt ℝ ∞ (fun q : ℝ × V => G q.1 q.2) (s, p) ∧
      fderiv ℝ (G s) p = 0 ∧ ∃ v : V, v ≠ 0 ∧
        LinearMap.ker (fderiv ℝ (fderiv ℝ (G s)) p : V →ₗ[ℝ] V →L[ℝ] ℝ) = ℝ ∙ v ∧
        iteratedDeriv 3 (fun r : ℝ => G s (p + r • v)) 0 ≠ 0 ∧
        deriv (fun t => fderiv ℝ (G t) p v) s ≠ 0 := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, V)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × V => G q.1 q.2) (s, p) ↔
      ContDiffAt ℝ ∞ (fun q : ℝ × V => G q.1 q.2) (s, p) := by
    rw [← contMDiffAt_iff_contDiffAt, modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
  rw [IsBirthDeathPoint, h1, Manifold.isCriticalPoint_iff_fderiv]
  refine and_congr_right fun h2 => ?_
  have h3 := (eventually_differentiableAt h2).self_of_nhds
  rw [and_iff_right BoundarylessManifold.isInteriorPoint, and_iff_right h3,
    Manifold.chartHessian_eq_fderiv_fderiv]
  simp only [mfderiv_eq_fderiv, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
    PartialEquiv.refl_symm, id]
  rfl

end Published2.BirthDeath
