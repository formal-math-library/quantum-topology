/-
The lemma of Morse in every dimension.
-/
import Canon.Lemmas.Analysis.MorseLemma
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart

/-!
# The lemma of Morse

Near a non-degenerate critical point a smooth function is its value there plus a signed sum of
squares in a suitable smooth chart.  On a Banach space the second derivative takes the place of the
sum of squares.

## Main results

* `Published2.Links.Morse.exists_chart_of_fderiv_fderiv`: the lemma of Morse and Palais.
* `Published2.Links.Morse.exists_hasMorseIndex`: the lemma of Morse on manifolds of any dimension.
-/

noncomputable section

open Set Filter ContinuousLinearMap
open scoped Topology ContDiff Manifold

namespace Published2.Links.Morse

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Squaring is a smooth chart near the unit of a Banach algebra. -/
theorem exists_sqChart (R : Type*) [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R] :
    ∃ φ : OpenPartialHomeomorph R R, 1 ∈ φ.source ∧ (∀ y, φ y = y * y) ∧
      ContDiffOn ℝ ∞ φ.symm φ.target := by
  have hd : HasFDerivAt (fun y : R => y * y)
      ((ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero) : R ≃L[ℝ] R) : R →L[ℝ] R)
      1 := by
    refine ((hasFDerivAt_id (𝕜 := ℝ) (1 : R)).mul' (hasFDerivAt_id 1)).congr_fderiv ?_
    ext y
    simp [two_smul]
  obtain ⟨φ, h1, -, hφ, -, hs⟩ := MorseLemma.exists_openPartialHomeomorph isOpen_univ (mem_univ _)
    (contDiff_id.mul contDiff_id).contDiffOn hd
  exact ⟨φ, h1, hφ, hs⟩

/-- **The lemma of Morse and Palais.**  A smooth function on a Banach space whose second derivative
at the critical point `0` is an isomorphism onto the dual space is half of this quadratic form in a
smooth chart centred at `0`. -/
theorem exists_chart_of_fderiv_fderiv {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : f 0 = 0)
    (h1 : fderiv ℝ f 0 = 0) {H : E ≃L[ℝ] E →L[ℝ] ℝ}
    (hH : ∀ u v, H u v = fderiv ℝ (fderiv ℝ f) 0 u v) :
    ∃ φ : OpenPartialHomeomorph E E, 0 ∈ φ.source ∧ φ 0 = 0 ∧
      ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ x ∈ φ.source, f x = 2⁻¹ * H (φ x) (φ x) := by
  have hsymm : ∀ u v, H u v = H v u := fun u v => by
    rw [hH, hH]
    refine (hf.contDiffAt.isSymmSndFDerivAt ?_).eq u v
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  have hinj : ∀ {C D : E →L[ℝ] E}, (∀ w v, H (C w) v = H (D w) v) → C = D := fun h =>
    ContinuousLinearMap.ext fun w => H.injective (ContinuousLinearMap.ext (h w))
  -- the function as a quadratic form with smooth coefficients
  have hM : ContDiff ℝ ∞ (Hadamard.meanFDeriv f) := Hadamard.contDiff_meanFDeriv hf
  let B : E → E →L[ℝ] E →L[ℝ] ℝ := Hadamard.meanFDeriv (Hadamard.meanFDeriv f)
  have hB : ContDiff ℝ ∞ B := Hadamard.contDiff_meanFDeriv hM
  have hB0 : ∀ u v, B 0 u v = 2⁻¹ * H u v := fun u v => by
    rw [hH, show B 0 = (1 / 2 : ℝ) • fderiv ℝ (fderiv ℝ f) 0 from
      (Hadamard.meanFDeriv_zero _).trans (MorseLemma.fderiv_meanFDeriv_zero hf)]
    simp
  have hfB : ∀ x, f x = B x x x := fun x => by
    rw [Hadamard.meanFDeriv_apply hM, Hadamard.meanFDeriv_zero, h1, sub_zero,
      Hadamard.meanFDeriv_apply hf, h0, sub_zero]
  let A : E → E →L[ℝ] E := fun x => (H.symm : (E →L[ℝ] ℝ) →L[ℝ] E).comp (B x + (B x).flip)
  have hflip : ContDiff ℝ ∞ fun C : E →L[ℝ] E →L[ℝ] ℝ => C.flip := IsBoundedLinearMap.contDiff
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, 1, one_pos, fun C => by rw [opNorm_flip, one_mul]⟩
  have hA : ContDiff ℝ ∞ A := contDiff_const.clm_comp (hB.add (hflip.comp hB))
  have hHA : ∀ x u v, H (A x u) v = B x u v + B x v u := fun x u v => by simp [A]
  have hA0 : A 0 = 1 := hinj fun w v => by
    rw [hHA, hB0, hB0, hsymm v w, one_apply_eq_self]
    ring
  -- the transpose for the second derivative
  let T : (E →L[ℝ] E) → E →L[ℝ] E := fun C =>
    (H.symm : (E →L[ℝ] ℝ) →L[ℝ] E).comp (((compL ℝ E E ℝ).flip C).comp (H : E →L[ℝ] E →L[ℝ] ℝ))
  have hHT : ∀ C w v, H (T C w) v = H w (C v) := fun C w v => by simp [T]
  have hTc : Continuous T :=
    continuous_const.clm_comp ((compL ℝ E E ℝ).flip.continuous.clm_comp continuous_const)
  have hTT : ∀ C, T (C * C) = T C * T C := fun C => hinj fun w v =>
    (hHT _ _ _).trans ((hHT C (T C w) v).trans (hHT C w (C v))).symm
  -- the square root of the coefficients
  obtain ⟨ψ, hψ1, hψ, hψs⟩ := exists_sqChart (E →L[ℝ] E)
  have hψ1' : ψ.symm 1 = 1 := by
    have := ψ.left_inv hψ1
    rwa [hψ, one_mul] at this
  have h1t : (1 : E →L[ℝ] E) ∈ ψ.target := by
    have := ψ.map_source hψ1
    rwa [hψ, one_mul] at this
  let C : E → E →L[ℝ] E := fun x => ψ.symm (A x)
  have hC : ContDiffOn ℝ ∞ C (A ⁻¹' ψ.target) := hψs.comp hA.contDiffOn fun _ h => h
  have hV : IsOpen (A ⁻¹' ψ.target) := ψ.open_target.preimage hA.continuous
  let U : Set E := A ⁻¹' ψ.target ∩ (fun x => T (C x)) ⁻¹' ψ.source
  have hU : IsOpen U :=
    (hTc.comp_continuousOn hC.continuousOn).isOpen_inter_preimage hV ψ.open_source
  have h0U : (0 : E) ∈ U := by
    refine ⟨by rwa [mem_preimage, hA0], ?_⟩
    have : T 1 = 1 := hinj fun w v => by rw [hHT]; rfl
    rwa [mem_preimage, show C 0 = 1 from (congrArg ψ.symm hA0).trans hψ1', this]
  have hCC : ∀ x ∈ U, C x * C x = A x := fun x hx => by rw [← hψ]; exact ψ.right_inv hx.1
  have hTC : ∀ x ∈ U, T (C x) = C x := fun x hx => by
    refine ψ.injOn hx.2 (ψ.map_target hx.1) ?_
    rw [hψ, hψ, ← hTT, hCC x hx]
    exact hinj fun w v => by rw [hHT, hsymm, hHA, hHA, add_comm]
  -- the chart
  have hd : HasFDerivAt (fun x => C x x) ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      0 := by
    have hC0 : HasFDerivAt C (fderiv ℝ C 0) 0 :=
      ((hC.contDiffAt (hV.mem_nhds h0U.1)).differentiableAt (by simp)).hasFDerivAt
    refine (hC0.clm_apply (hasFDerivAt_id 0)).congr_fderiv ?_
    ext v
    simp [show C 0 = 1 from (congrArg ψ.symm hA0).trans hψ1']
  obtain ⟨φ, h0φ, hφU, hφ, hs, ht⟩ := MorseLemma.exists_openPartialHomeomorph
    (Φ := fun x => C x x) hU h0U ((hC.mono inter_subset_left).clm_apply contDiffOn_id) hd
  refine ⟨φ, h0φ, (hφ 0).trans (map_zero _), hs, ht, fun x hx => ?_⟩
  have h : H (C x x) (C x x) = B x x x + B x x x := by
    rw [← hHA, ← hCC x (hφU hx), ← hHT, hTC x (hφU hx)]
    rfl
  rw [hφ, h, hfB]
  ring

/-- A function on Euclidean space whose second derivative at the critical point `0` is twice the
standard form of index `i` is its value there plus this form in a smooth chart centred at `0`. -/
theorem exists_chart_morseForm {n i : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ ∞ f)
    (h1 : fderiv ℝ f 0 = 0)
    (h2 : ∀ v, fderiv ℝ (fderiv ℝ f) 0 v v = 2 * Canon.morseForm i v) :
    ∃ φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)),
      0 ∈ φ.source ∧ φ 0 = 0 ∧ ContDiffOn ℝ ∞ φ φ.source ∧ ContDiffOn ℝ ∞ φ.symm φ.target ∧
      ∀ x ∈ φ.source, f x = f 0 + Canon.morseForm i (φ x) := by
  have hs : ∀ u v, fderiv ℝ (fderiv ℝ f) 0 u v = fderiv ℝ (fderiv ℝ f) 0 v u := by
    refine (hf.contDiffAt.isSymmSndFDerivAt ?_).eq
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.2 le_top
  have hinj : Function.Injective (fderiv ℝ (fderiv ℝ f) 0) :=
    (injective_iff_map_eq_zero _).2 fun u hu => by
      have h := Canon.apply_linField_self hs h2 u
      rw [hu, zero_apply] at h
      simpa using h.symm
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) :=
    Subspace.dual_finrank_eq.symm.trans LinearMap.toContinuousLinearMap.finrank_eq
  let H := (LinearMap.linearEquivOfInjective
    (fderiv ℝ (fderiv ℝ f) 0 : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    hinj hdim).toContinuousLinearEquiv
  have hd : fderiv ℝ (fun x => f x - f 0) = fderiv ℝ f := funext fun x => fderiv_sub_const (f 0)
  obtain ⟨φ, h0, hφ0, hφ, hφ', h⟩ := exists_chart_of_fderiv_fderiv (f := fun x => f x - f 0)
    (hf.sub contDiff_const) (sub_self _) (by rwa [hd]) (H := H) fun u v => by rw [hd]; rfl
  refine ⟨φ, h0, hφ0, hφ, hφ', fun x hx => ?_⟩
  have h' := h x hx
  rw [show H (φ x) (φ x) = 2 * Canon.morseForm i (φ x) from h2 _] at h'
  linarith

/-- **The lemma of Morse.**  At a non-degenerate critical point of a smooth function on a manifold
of any dimension there is a smooth chart in which the function is its value at the point minus the
squares of the first `i` coordinates plus the squares of the others. -/
theorem exists_hasMorseIndex {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] {f : M → ℝ} {p : M}
    (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f) (hp : Canon.IsNondegenerateCriticalPoint (𝓡 n) f p) :
    ∃ i, Canon.HasMorseIndex n f p i := by
  obtain ⟨i, e, he⟩ := HandleCalculus.exists_isAdaptedChart_of_nondegenerate hf hp hp.2.2.1
  have h0t : (0 : EuclideanSpace ℝ (Fin n)) ∈ e.target := he.map_center ▸ e.map_source he.mem_source
  have hsymm := contMDiffOn_symm_of_mem_maximalAtlas he.mem_atlas
  have hg : ContDiffOn ℝ ∞ (f ∘ e.symm) e.target := (hf.comp_contMDiffOn hsymm).contDiffOn
  obtain ⟨G, hG, hGg⟩ := MorseLemma.exists_contDiff_eventuallyEq
    (eventually_of_mem (e.open_target.mem_nhds h0t) fun y hy =>
      hg.contDiffAt (e.open_target.mem_nhds hy))
  have hG1 : fderiv ℝ G 0 = 0 := by
    rw [hGg.fderiv_eq, ← he.map_center]
    exact (HandleCalculus.fderiv_comp_symm_eq_zero_iff he.mem_atlas hf he.mem_source).1 hp.2.2.1
  obtain ⟨φ, h0, hφ0, hφ, hφ', h⟩ := exists_chart_morseForm (i := i) hG hG1 fun v => by
    rw [hGg.fderiv.fderiv_eq]
    exact he.hessian v
  obtain ⟨W, hWG, hW, h0W⟩ := eventually_nhds_iff.1 hGg
  have hs : ∀ x, x ∈ (e.trans (φ.restrOpen W hW)).source ↔
      x ∈ e.source ∧ e x ∈ φ.source ∧ e x ∈ W := fun x => Iff.rfl
  refine ⟨i, he.le, e.trans (φ.restrOpen W hW), ?_, ?_, ?_, fun x hx => ?_⟩
  · refine OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_
    · exact hφ.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas he.mem_atlas).mono
        fun x hx => ((hs x).1 hx).1) fun x hx => ((hs x).1 hx).2.1
    · exact hsymm.comp (hφ'.contMDiffOn.mono fun y hy => hy.1.1) fun y hy => hy.2
  · exact (hs p).2 ⟨he.mem_source, he.map_center.symm ▸ h0, he.map_center.symm ▸ h0W⟩
  · exact (congrArg φ he.map_center).trans hφ0
  · obtain ⟨hxe, hxφ, hxW⟩ := (hs x).1 hx
    have h' := h (e x) hxφ
    rw [hWG _ hxW, hWG _ h0W, Function.comp_apply, Function.comp_apply, e.left_inv hxe,
      ← he.map_center, e.left_inv he.mem_source] at h'
    exact h'

end Published2.Links.Morse
