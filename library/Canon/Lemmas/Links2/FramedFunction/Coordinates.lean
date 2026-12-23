import Canon.Lemmas.Links2.Morse.Coordinates
import Canon.Lemmas.Links2.Morse.Singularity
import Canon.Lemmas.Links2.Morse.ThirdDerivative
import Canon.Published2.FramedFunction.Point

/-!
# Framed critical points in coordinates

Which vectors frame a critical point may be read in any coordinates with values in a vector space.
-/

open Filter Topology Set
open scoped Manifold ContDiff

namespace Published2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {φ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞} {p : M} {f : M → ℝ} {g : V → ℝ}

/-- Birth–death singularities in coordinates. -/
theorem BirthDeath.isSingularity_coord_iff [IsManifold I ∞ M] (hp : p ∈ φ.source)
    (hf : ∀ x ∈ φ.source, f x = g (φ x)) {m : ℕ} :
    IsSingularity I f p m ↔ IsSingularity 𝓘(ℝ, V) g (φ p) m := by
  constructor
  · rintro ⟨n, ψ, hm, h1, h2, h3⟩
    have h4 : φ.symm (φ p) = p := φ.left_inv hp
    refine ⟨n, φ.symm.trans ψ, hm, ⟨φ.map_source hp, ?_⟩, ?_, fun y hy => ?_⟩
    · change φ.symm (φ p) ∈ ψ.source
      rwa [h4]
    · exact (congrArg ψ h4).trans h2
    · have h5 : φ.symm y ∈ φ.source := φ.map_target hy.1
      have h6 : φ (φ.symm y) = y := φ.right_inv hy.1
      rw [← hf p hp, ← h6, ← hf _ h5, h6]
      exact h3 _ hy.2
  · rintro ⟨n, ψ, hm, h1, h2, h3⟩
    exact ⟨n, φ.trans ψ, hm, ⟨hp, h1⟩, h2, fun x hx =>
      (hf x hx.1).trans ((h3 _ hx.2).trans (by rw [hf p hp]; rfl))⟩

namespace FramedFunction

/-- The third derivative in coordinates, in a direction of the kernel of the Hessian. -/
theorem thirdDerivative_coord (hp : p ∈ φ.source) (hf : ∀ x ∈ φ.source, f x = g (φ x))
    (hg : ContDiffAt ℝ ∞ g (φ p)) (h0 : fderiv ℝ g (φ p) = 0) {w : E}
    (hw : fderiv ℝ (fderiv ℝ g) (φ p) (mfderiv I 𝓘(ℝ, V) φ p w) = 0) :
    thirdDerivative I f p w = thirdDerivative 𝓘(ℝ, V) g (φ p) (mfderiv I 𝓘(ℝ, V) φ p w) := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hp
  have hx : I.IsInteriorPoint p :=
    (h1.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint
  have hi := h1.contMDiffAt
  set D : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) φ p with hD
  set χ := extChartAt I p with hχ
  have hr : range I ∈ 𝓝 (χ p) := mem_interior_iff_mem_nhds.1 hx
  have h2 : χ.symm (χ p) = p := extChartAt_to_inv (I := I) p
  have hψ : ContDiffAt ℝ ∞ (φ ∘ χ.symm) (χ p) := by
    have h := (contMDiffAt_iff.1 hi).2
    simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_coe, Function.id_comp] at h
    exact h.contDiffAt hr
  have hψ' : fderiv ℝ (φ ∘ χ.symm) (χ p) = D := by
    rw [hD, (hi.mdifferentiableAt (by simp)).mfderiv, Manifold.writtenInExtChartAt_vectorSpace,
      fderivWithin_of_mem_nhds hr]
  have hc0 : χ p + (0 : ℝ) • w = χ p := by simp
  have hl : HasDerivAt (fun r : ℝ => χ p + r • w) w 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add (χ p)
  have hc : ContDiffAt ℝ 3 (fun r : ℝ => (φ ∘ χ.symm) (χ p + r • w)) 0 :=
    ContDiffAt.comp (0 : ℝ) (g := φ ∘ χ.symm) (hc0.symm ▸ hψ.of_le (by norm_cast)) (by fun_prop)
  have hc1 : deriv (fun r : ℝ => (φ ∘ χ.symm) (χ p + r • w)) 0 = D w := by
    have := (hψ.differentiableAt (by simp)).hasFDerivAt
    rw [← hc0] at this
    exact (this.comp_hasDerivAt (0 : ℝ) hl).deriv.trans (by rw [hc0, hψ'])
  have hcv : deriv (fun r : ℝ => φ p + r • D w) 0 = D w := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).smul_const (D w)).const_add (φ p)).deriv
  have hcι : (φ ∘ χ.symm) (χ p + (0 : ℝ) • w) = φ p := by rw [hc0]; exact congrArg φ h2
  have e1 : (fun r : ℝ => f (χ.symm (χ p + r • w))) =ᶠ[𝓝 0]
      g ∘ fun r : ℝ => (φ ∘ χ.symm) (χ p + r • w) := by
    have h4 : ContinuousAt (χ.symm ∘ fun r : ℝ => χ p + r • w) 0 :=
      (continuousAt_extChartAt_symm (I := I) p).comp_of_eq (by fun_prop) hc0
    have h3 : (χ.symm ∘ fun r : ℝ => χ p + r • w) 0 = p := (congrArg χ.symm hc0).trans h2
    rw [ContinuousAt, h3] at h4
    exact h4.eventually (eventually_of_mem (φ.open_source.mem_nhds hp) hf)
  refine (e1.iteratedDeriv_eq 3).trans ((Morse.iteratedDeriv_three_comp_congr
    (d := fun r : ℝ => φ p + r • D w) ?_ hc (by fun_prop) (hcι.trans (by simp))
    (hc1.trans hcv.symm) ?_ ?_).trans ?_)
  · rw [hcι]
    exact hg.of_le (by norm_cast)
  · rw [hcι, h0]
  · rw [hc1, hcι]
    exact hw
  · simp only [thirdDerivative, extChartAt_model_space_eq_id, PartialEquiv.refl_coe,
      PartialEquiv.refl_symm, id]
    rfl

/-- The Hessian at a critical point in coordinates. -/
theorem chartHessianB_coord (hp : p ∈ φ.source) (hf : ∀ x ∈ φ.source, f x = g (φ x))
    (hg : ContDiffAt ℝ ∞ g (φ p)) (h0 : fderiv ℝ g (φ p) = 0) (u v : E) :
    Manifold.chartHessianB I f p u v = Manifold.chartHessianB 𝓘(ℝ, V) g (φ p)
      (mfderiv I 𝓘(ℝ, V) φ p u) (mfderiv I 𝓘(ℝ, V) φ p v) := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hp
  rw [Manifold.chartHessian_eq_fderiv_fderiv]
  exact Manifold.chartHessian_of_eventuallyEq_comp
    ((h1.isInteriorPoint_iff (by simp)).2 BoundarylessManifold.isInteriorPoint)
    (h1.contMDiffAt.of_le (by norm_cast)) (hg.of_le (by norm_cast)) h0
    (eventually_of_mem (φ.open_source.mem_nhds hp) hf) u v

variable [IsManifold I ∞ M] [FiniteDimensional ℝ V] {k m : ℕ}

/-- Framed birth–death singularities in coordinates. -/
theorem isFramedBirthDeathPoint_coord_iff (hp : p ∈ φ.source)
    (hf : ∀ x ∈ φ.source, f x = g (φ x)) (hg : ContDiffAt ℝ ∞ g (φ p))
    (v : Fin (m + 1) → TangentSpace I p) :
    IsFramedBirthDeathPoint I f p v ↔
      IsFramedBirthDeathPoint 𝓘(ℝ, V) g (φ p) fun i => mfderiv I 𝓘(ℝ, V) φ p (v i) := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hp
  have h5 := (h1.mfderivToContinuousLinearEquiv (by simp)).bijective
  unfold IsFramedBirthDeathPoint
  rw [BirthDeath.isSingularity_coord_iff hp hf]
  refine and_congr_right fun h => ?_
  have h4 := (Manifold.isCriticalPoint_iff_fderiv.1 h.exists_ker_eq_span.1).2
  have h6 := chartHessianB_coord hp hf hg h4
  refine and_congr (forall₂_congr fun i j => iff_of_eq (congrArg (· = _) (h6 _ _))) ?_
  have h7 : (∀ w : E, Manifold.chartHessianB I f p (v (Fin.last m)) w = 0) ↔
      ∀ w : V, Manifold.chartHessianB 𝓘(ℝ, V) g (φ p)
        (mfderiv I 𝓘(ℝ, V) φ p (v (Fin.last m))) w = 0 := by
    refine ⟨fun h w => ?_, fun h w => (h6 _ w).trans (h _)⟩
    obtain ⟨w, rfl⟩ := h5.2 w
    exact (h6 _ w).symm.trans (h w)
  rw [h7]
  refine and_congr_right fun h => ?_
  refine iff_of_eq (congrArg (0 < ·) (thirdDerivative_coord hp hf hg h4 ?_))
  rw [← Manifold.chartHessian_eq_fderiv_fderiv]
  exact ContinuousLinearMap.ext h

variable [FiniteDimensional ℝ E]

/-- Framed non-degenerate critical points in coordinates. -/
theorem isFramedMorsePoint_coord_iff (hp : p ∈ φ.source) (hf : ∀ x ∈ φ.source, f x = g (φ x))
    (hg : ContDiffAt ℝ ∞ g (φ p)) (v : Fin k → TangentSpace I p) :
    IsFramedMorsePoint I f p v ↔
      IsFramedMorsePoint 𝓘(ℝ, V) g (φ p) fun i => mfderiv I 𝓘(ℝ, V) φ p (v i) := by
  have h1 := φ.isLocalDiffeomorphAt _ _ _ hp
  have h2 : f =ᶠ[𝓝 p] g ∘ φ := eventually_of_mem (φ.open_source.mem_nhds hp) hf
  have hc := Morse.isCriticalPoint_coord_iff hp (hg.differentiableAt (by simp)) h2
  by_cases h3 : Manifold.IsCriticalPoint 𝓘(ℝ, V) g (φ p)
  · have h4 := (Manifold.isCriticalPoint_iff_fderiv.1 h3).2
    have h5 := (h1.mfderivToContinuousLinearEquiv (by simp)).bijective
    refine and_congr ⟨fun h => ?_, fun h => Morse.isNondegenerateCriticalPointB_coord hp
      (hg.of_le (by norm_cast)) h2 h⟩ (and_congr ?_ (forall₂_congr fun i j => ?_))
    · refine ⟨BoundarylessManifold.isInteriorPoint, h3, fun u hu => ?_⟩
      obtain ⟨u, rfl⟩ := h5.2 u
      obtain ⟨w, hw⟩ := h.2.2 u fun h => hu (by rw [h]; exact map_zero _)
      exact ⟨_, fun h => hw ((chartHessianB_coord hp hf hg h4 u w).trans h)⟩
    · rw [Morse.morseIndexB_coord hp (hg.of_le (by norm_cast)) h2 h3]
    · exact iff_of_eq (congrArg (· = _) (chartHessianB_coord hp hf hg h4 _ _))
  · exact iff_of_false (fun h => h3 (hc.1 h.1.2.1)) fun h => h3 h.1.2.1

/-- Framed critical points in coordinates. -/
theorem isFramedPoint_coord_iff (hp : p ∈ φ.source) (hf : ∀ x ∈ φ.source, f x = g (φ x))
    (hg : ContDiffAt ℝ ∞ g (φ p)) (v : Fin k → TangentSpace I p) :
    IsFramedPoint I f p v ↔
      IsFramedPoint 𝓘(ℝ, V) g (φ p) fun i => mfderiv I 𝓘(ℝ, V) φ p (v i) := by
  cases k with
  | zero => exact isFramedMorsePoint_coord_iff hp hf hg v
  | succ k =>
    exact or_congr (isFramedMorsePoint_coord_iff hp hf hg v)
      (isFramedBirthDeathPoint_coord_iff hp hf hg v)

end FramedFunction

end Published2
