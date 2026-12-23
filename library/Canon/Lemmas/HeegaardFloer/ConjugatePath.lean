/-
Conjugating a path of almost complex structures on a vector space by a linear automorphism.
-/
import Canon.HeegaardFloer.Holomorphic.GenericPath
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# Conjugate paths of almost complex structures

On a vector space `E`, a linear automorphism `S` of `E` conjugates a path `J_s` of endomorphisms
of the tangent spaces to the path `S ∘ J_s(x) ∘ S⁻¹`.  The conjugate of a smooth path of almost
complex structures is one.  When the automorphisms tend to the identity, with their inverses, the
conjugates of a smooth function with values in the endomorphisms of `E` converge to it with all
their derivatives, uniformly on compact sets.  On the plane the shears
`x + i y ↦ (x + t y) + i y` are such automorphisms.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer

section Analysis

variable {P F : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup F]
  [NormedSpace ℝ F]

/-- Composing a function of class `C^k` with continuous linear maps that tend to the identity:
the derivatives of order `k` of the composites converge to those of the function, uniformly on
every compact subset of the domain. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_clm_comp {ι : Type*} {l : Filter ι}
    {Φ : ι → F →L[ℝ] F} (hΦ : Filter.Tendsto Φ l (𝓝 (ContinuousLinearMap.id ℝ F)))
    {f : P → F} {s : Set P} (hs : UniqueDiffOn ℝ s) {k : ℕ} (hf : ContDiffOn ℝ k f s)
    {K : Set P} (hK : IsCompact K) (hKs : K ⊆ s) :
    TendstoUniformlyOn (fun i => iteratedFDerivWithin ℝ k (Φ i ∘ f) s)
      (iteratedFDerivWithin ℝ k f s) l K := by
  have hcont : ContinuousOn (iteratedFDerivWithin ℝ k f s) K :=
    (hf.continuousOn_iteratedFDerivWithin le_rfl hs).mono hKs
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hcont
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hC' : 0 < max C 0 + 1 := by positivity
  have h1 : ∀ᶠ i in l, ‖Φ i - ContinuousLinearMap.id ℝ F‖ < ε / (max C 0 + 1) :=
    (tendsto_iff_norm_sub_tendsto_zero.mp hΦ).eventually (gt_mem_nhds (div_pos hε hC'))
  filter_upwards [h1] with i hi z hz
  rw [(Φ i).iteratedFDerivWithin_comp_left (hf.contDiffWithinAt (hKs hz)) hs (hKs hz) le_rfl,
    dist_eq_norm]
  have h2 : iteratedFDerivWithin ℝ k f s z -
        (Φ i).compContinuousMultilinearMap (iteratedFDerivWithin ℝ k f s z) =
      (ContinuousLinearMap.id ℝ F - Φ i).compContinuousMultilinearMap
        (iteratedFDerivWithin ℝ k f s z) := by
    ext m
    simp
  rw [h2]
  calc ‖(ContinuousLinearMap.id ℝ F - Φ i).compContinuousMultilinearMap
        (iteratedFDerivWithin ℝ k f s z)‖
      ≤ ‖ContinuousLinearMap.id ℝ F - Φ i‖ * ‖iteratedFDerivWithin ℝ k f s z‖ :=
        ContinuousLinearMap.norm_compContinuousMultilinearMap_le _ _
    _ ≤ ‖Φ i - ContinuousLinearMap.id ℝ F‖ * (max C 0 + 1) := by
        rw [norm_sub_rev]
        gcongr
        exact (hC z hz).trans (by linarith [le_max_left C 0])
    _ < ε := (lt_div_iff₀ hC').mp hi

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Conjugating a function of class `C^k` with values in the endomorphisms of `E` by linear
automorphisms of `E` that tend to the identity, with their inverses: the derivatives of order
`k` of the conjugates converge to those of the function, uniformly on every compact subset of
the domain. -/
theorem tendstoUniformlyOn_iteratedFDerivWithin_conj {ι : Type*} {l : Filter ι}
    {S : ι → E ≃L[ℝ] E}
    (hS : Filter.Tendsto (fun i => (S i : E →L[ℝ] E)) l (𝓝 (ContinuousLinearMap.id ℝ E)))
    (hS' : Filter.Tendsto (fun i => ((S i).symm : E →L[ℝ] E)) l
      (𝓝 (ContinuousLinearMap.id ℝ E)))
    {f : P → E →L[ℝ] E} {s : Set P} (hs : UniqueDiffOn ℝ s) {k : ℕ} (hf : ContDiffOn ℝ k f s)
    {K : Set P} (hK : IsCompact K) (hKs : K ⊆ s) :
    TendstoUniformlyOn
      (fun i => iteratedFDerivWithin ℝ k
        (fun p => (S i : E →L[ℝ] E).comp ((f p).comp ((S i).symm : E →L[ℝ] E))) s)
      (iteratedFDerivWithin ℝ k f s) l K := by
  have hΦ : Filter.Tendsto (fun i => (ContinuousLinearMap.compL ℝ E E E (S i : E →L[ℝ] E)).comp
      ((ContinuousLinearMap.compL ℝ E E E).flip ((S i).symm : E →L[ℝ] E))) l
      (𝓝 (ContinuousLinearMap.id ℝ (E →L[ℝ] E))) := by
    have h1 : Continuous (fun p : (E →L[ℝ] E) × (E →L[ℝ] E) =>
        (ContinuousLinearMap.compL ℝ E E E p.1).comp
          ((ContinuousLinearMap.compL ℝ E E E).flip p.2)) :=
      ((ContinuousLinearMap.compL ℝ E E E).continuous.comp continuous_fst).clm_comp
        ((ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp continuous_snd)
    have h2 := (h1.tendsto (ContinuousLinearMap.id ℝ E, ContinuousLinearMap.id ℝ E)).comp
      (hS.prodMk_nhds hS')
    have h3 : (ContinuousLinearMap.compL ℝ E E E (ContinuousLinearMap.id ℝ E)).comp
        ((ContinuousLinearMap.compL ℝ E E E).flip (ContinuousLinearMap.id ℝ E)) =
        ContinuousLinearMap.id ℝ (E →L[ℝ] E) := by
      ext L v
      rfl
    rw [h3] at h2
    exact h2
  exact tendstoUniformlyOn_iteratedFDerivWithin_clm_comp hΦ hs hf hK hKs

end Analysis

section Conjugate

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The conjugate `S ∘ J_s(x) ∘ S⁻¹` of a path `J` of endomorphisms of the tangent spaces of a
vector space by a linear automorphism `S` of the space. -/
noncomputable def conjugatePath (S : E ≃L[ℝ] E) (J : EndomorphismPath 𝓘(ℝ, E) E) :
    EndomorphismPath 𝓘(ℝ, E) E :=
  fun s x => (S : E →L[ℝ] E).comp ((J s x : E →L[ℝ] E).comp (S.symm : E →L[ℝ] E))

/-- The value of the conjugate path on a vector. -/
theorem conjugatePath_apply (S : E ≃L[ℝ] E) (J : EndomorphismPath 𝓘(ℝ, E) E) (s : ℝ) (x v : E) :
    (conjugatePath S J s x : E →L[ℝ] E) v = S ((J s x : E →L[ℝ] E) (S.symm v)) :=
  rfl

/-- A continuous linear map acts smoothly on the tangent vectors of a vector space. -/
theorem contMDiff_tangentBundle_map (L : E →L[ℝ] E) :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun b : TangentBundle 𝓘(ℝ, E) E => (⟨b.1, L b.2⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
  intro b
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).contMDiffAt, ?_⟩
  simp only [trivializationAt_model_space_apply]
  exact (L.contMDiff.comp (contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E))).contMDiffAt

/-- The conjugate of a smooth path of almost complex structures on a vector space by a linear
automorphism is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_conjugatePath {J : EndomorphismPath 𝓘(ℝ, E) E}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J) (S : E ≃L[ℝ] E) :
    IsAlmostComplexPath 𝓘(ℝ, E) (conjugatePath S J) := by
  have hsq : ∀ L : E →L[ℝ] E, (∀ w, L (L w) = -w) →
      ∀ v, S (L (S.symm (S (L (S.symm v))))) = -v := by
    intro L hL v
    rw [S.symm_apply_apply, hL, map_neg, S.apply_symm_apply]
  refine ⟨fun s hs p v => hsq (J s p) (fun w => hJ.1 s hs p w) v, ?_⟩
  have hφ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) ∞
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E =>
        (a.1, (⟨a.2.1, (S.symm : E →L[ℝ] E) a.2.2⟩ : TangentBundle 𝓘(ℝ, E) E))) :=
    contMDiff_fst.prodMk ((contMDiff_tangentBundle_map (S.symm : E →L[ℝ] E)).comp contMDiff_snd)
  have hmaps : Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set (TangentBundle 𝓘(ℝ, E) E)) ⊆
      (fun a : ℝ × TangentBundle 𝓘(ℝ, E) E =>
        (a.1, (⟨a.2.1, (S.symm : E →L[ℝ] E) a.2.2⟩ : TangentBundle 𝓘(ℝ, E) E))) ⁻¹'
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    fun a ha => ⟨ha.1, Set.mem_univ _⟩
  exact (contMDiff_tangentBundle_map (S : E →L[ℝ] E)).comp_contMDiffOn
    (hJ.2.comp hφ.contMDiffOn hmaps)

/-- On a finite dimensional vector space, the coefficients `J_s(x)` of a smooth path of almost
complex structures are a smooth function of `s ∈ [0, 1]` and `x`. -/
theorem contDiffOn_of_isAlmostComplexPath [FiniteDimensional ℝ E] {J : ℝ → E → E →L[ℝ] E}
    (hJ : IsAlmostComplexPath 𝓘(ℝ, E) (X := E) J) :
    ContDiffOn ℝ ∞ (fun p : ℝ × E => J p.1 p.2) (Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E)) := by
  rw [contDiffOn_clm_apply]
  intro v
  have hsec : ContMDiff 𝓘(ℝ, ℝ × E) 𝓘(ℝ, E).tangent ∞
      (fun p : ℝ × E => (⟨p.2, v⟩ : TangentBundle 𝓘(ℝ, E) E)) := by
    intro p
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contDiff_snd.contMDiff.contMDiffAt, ?_⟩
    simp only [trivializationAt_model_space_apply]
    exact contMDiffAt_const
  have h1 : ContMDiff 𝓘(ℝ, ℝ × E) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E).tangent) ∞
      (fun p : ℝ × E => (p.1, (⟨p.2, v⟩ : TangentBundle 𝓘(ℝ, E) E))) :=
    contDiff_fst.contMDiff.prodMk hsec
  have hmaps : Set.Icc (0 : ℝ) 1 ×ˢ (Set.univ : Set E) ⊆
      (fun p : ℝ × E => (p.1, (⟨p.2, v⟩ : TangentBundle 𝓘(ℝ, E) E))) ⁻¹'
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) :=
    fun p hp => ⟨hp.1, Set.mem_univ _⟩
  exact contMDiffOn_iff_contDiffOn.mp
    ((contMDiff_snd_tangentBundle_modelSpace E 𝓘(ℝ, E)).comp_contMDiffOn
      (hJ.2.comp h1.contMDiffOn hmaps))

end Conjugate

section Shear

/-- The real linear map `x + i y ↦ (x + t y) + i y` of the plane. -/
noncomputable def shearMap (t : ℝ) : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearMap.id ℝ (Fin 1 → ℂ) + t • ContinuousLinearMap.pi fun _ =>
    Complex.ofRealCLM.comp (Complex.imCLM.comp (ContinuousLinearMap.proj 0))

/-- The value of the linear map `x + i y ↦ (x + t y) + i y`. -/
theorem shearMap_apply (t : ℝ) (v : Fin 1 → ℂ) (k : Fin 1) :
    shearMap t v k = ⟨(v 0).re + t * (v 0).im, (v 0).im⟩ := by
  rw [Subsingleton.elim k 0]
  apply Complex.ext <;> simp [shearMap]

/-- For `t = 0` the linear map `x + i y ↦ (x + t y) + i y` is the identity. -/
theorem shearMap_zero : shearMap 0 = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) :=
  ContinuousLinearMap.ext fun v => funext fun k => by
    rw [shearMap_apply, Subsingleton.elim k 0]
    apply Complex.ext <;> simp

/-- The shear `x + i y ↦ (x + t y) + i y` of the plane, a real linear automorphism: its inverse
is the shear `x + i y ↦ (x - t y) + i y`. -/
noncomputable def shear (t : ℝ) : (Fin 1 → ℂ) ≃L[ℝ] (Fin 1 → ℂ) :=
  ContinuousLinearEquiv.equivOfInverse (shearMap t) (shearMap (-t))
    (fun v => funext fun k => by
      rw [Subsingleton.elim k 0]
      apply Complex.ext <;> simp [shearMap_apply])
    (fun v => funext fun k => by
      rw [Subsingleton.elim k 0]
      apply Complex.ext <;> simp [shearMap_apply])

/-- The value of the shear. -/
theorem shear_apply (t : ℝ) (v : Fin 1 → ℂ) (k : Fin 1) :
    shear t v k = ⟨(v 0).re + t * (v 0).im, (v 0).im⟩ :=
  shearMap_apply t v k

/-- The value of the inverse of the shear. -/
theorem shear_symm_apply (t : ℝ) (v : Fin 1 → ℂ) (k : Fin 1) :
    (shear t).symm v k = ⟨(v 0).re + -t * (v 0).im, (v 0).im⟩ :=
  shearMap_apply (-t) v k

/-- The shears tend to the identity when `t` tends to `0`. -/
theorem tendsto_shear :
    Filter.Tendsto (fun t : ℝ => (shear t : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) (𝓝 0)
      (𝓝 (ContinuousLinearMap.id ℝ (Fin 1 → ℂ))) := by
  have h : Continuous shearMap := continuous_const.add (continuous_id.smul continuous_const)
  rw [← shearMap_zero]
  exact h.tendsto 0

/-- The inverses of the shears tend to the identity when `t` tends to `0`. -/
theorem tendsto_shear_symm :
    Filter.Tendsto (fun t : ℝ => ((shear t).symm : (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ))) (𝓝 0)
      (𝓝 (ContinuousLinearMap.id ℝ (Fin 1 → ℂ))) := by
  have h : Continuous fun t : ℝ => shearMap (-t) :=
    continuous_const.add (continuous_neg.smul continuous_const)
  have h0 : shearMap (-0) = ContinuousLinearMap.id ℝ (Fin 1 → ℂ) := by
    rw [neg_zero, shearMap_zero]
  rw [← h0]
  exact h.tendsto 0

end Shear

end HeegaardFloer
