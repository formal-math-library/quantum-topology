/-
Lagrangian submanifolds of Kähler submanifolds in the setting of holomorphic strips.
-/
import Canon.Geometry.Manifold.Symplectic.EmbeddedKahler.Floer
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Submanifold
import Canon.Lemmas.FurtherProofs.SeidelSmith.Transversality.Setting

/-!
# Lagrangian submanifolds as a pair for strips

Two transverse submanifolds of half the dimension inside a Kähler submanifold of a Hermitian vector
space are a straight pair, and when they are Lagrangian every admissible path of almost complex
structures is tamed for them, by the Kähler form.

## Main results

* `SeidelSmith.isStraightPair_preimage`
* `SeidelSmith.isTamedPath_of_isFloerPath`
-/

open Set Filter Function HeegaardFloer FloerAnalysis EmbeddedKahler
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E} {L L₀ L₁ : Set E}

/-- The derivatives of a Kähler embedding are injective. -/
theorem injective_mfderiv_of_isKahlerEmbedding (hι : IsKahlerEmbedding (d := d) ι) (x : M) :
    Injective (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x) :=
  hι.1.isImmersion.injective_mfderiv (by simp) x

/-- Multiplication by `i` in the Hermitian space is the complex structure of the submanifold. -/
theorem eq_complexStructure_iff (hι : IsKahlerEmbedding (d := d) ι) {x : M}
    {A : TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x} :
    A = complexStructure M x ↔
      ∀ v : Fin d → ℂ, differentialAt ι x (A v) = Complex.I • differentialAt ι x v :=
  ⟨fun h v => h ▸ hι.2.2 x v, fun h => ContinuousLinearMap.ext fun v =>
    injective_mfderiv_of_isKahlerEmbedding hι x ((h v).trans (hι.2.2 x v).symm)⟩

/-- An admissible path is the complex structure outside a compact set. -/
theorem exists_eq_complexStructure {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsFloerPath ι J) :
    ∃ K : Set M, IsCompact K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, J s x = complexStructure M x :=
  let ⟨K, hK, h⟩ := hJ.2.2.1
  ⟨K, hK, fun s hs x hx => (eq_complexStructure_iff hJ.2.2.2).2 (h s hs x hx)⟩

/-- **Transverse submanifolds are a straight pair.** -/
theorem isStraightPair_preimage [FiniteDimensional ℝ E] (hι : IsKahlerEmbedding (d := d) ι)
    (h₀ : HigherBord.IsSubmanifold d L₀) (h₁ : HigherBord.IsSubmanifold d L₁)
    (hL₀ : L₀ ⊆ range ι) (hL₁ : L₁ ⊆ range ι)
    (htr : ∀ y ∈ L₀ ∩ L₁, tangent L₀ y ⊓ tangent L₁ y = ⊥) :
    IsStraightPair (d := d) (ι ⁻¹' L₀) (ι ⁻¹' L₁) := by
  have hemb := hι.1.isEmbedding
  have hinj := injective_mfderiv_of_isKahlerEmbedding hι
  have hflat : ∀ {L : Set E}, HigherBord.IsSubmanifold d L → L ⊆ range ι →
      GLUB.IsFlattened (d := d) (ι ⁻¹' L) := fun {L} h hL x hx => by
    obtain ⟨P, A, hP, -⟩ := exists_isParametrised_preimage hemb hι.1.contMDiff hinj h hL hx
    obtain ⟨χ, hχ, hxχ, -, hT⟩ := hP.exists_chart
    exact ⟨χ, hχ, hxχ, hT⟩
  refine ⟨hflat h₀ hL₀, hflat h₁ hL₁, fun x hx => ?_⟩
  obtain ⟨P, A, hP, hA⟩ := exists_isParametrised_preimage hemb hι.1.contMDiff hinj h₀ hL₀ hx.1
  obtain ⟨Q, B, hQ, hB⟩ := exists_isParametrised_preimage hemb hι.1.contMDiff hinj h₁ hL₁ hx.2
  refine hP.exists_chart_pair hQ fun v w hvw => ?_
  set D : (Fin d → ℂ) →L[ℝ] E := mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι x
  have h1 : D (A v) = -D (B w) := by rw [eq_neg_iff_add_eq_zero, ← map_add, hvw, map_zero]
  have h2 : D (A v) ∈ tangent L₀ (ι x) ⊓ tangent L₁ (ι x) :=
    ⟨Submodule.subset_span (hA v), h1 ▸ neg_mem (Submodule.subset_span (hB w))⟩
  rw [htr _ hx, Submodule.mem_bot] at h2
  have h3 : A v = 0 := hinj x (h2.trans (map_zero D).symm)
  rw [h3, zero_add] at hvw
  exact ⟨hP.injective (h3.trans (map_zero A).symm), hQ.injective (hvw.trans (map_zero B).symm)⟩

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- The derivative of the embedding sends the tangent vectors of the preimage of a subset to its
tangent vectors. -/
theorem differentialAt_mem_tangent (hι : IsKahlerEmbedding (d := d) ι) {x : M} {v : Fin d → ℂ}
    (hv : v ∈ tangentVectors (ι ⁻¹' L) x) : differentialAt ι x v ∈ tangent L (ι x) := by
  obtain ⟨c, hc, hcL, rfl, rfl⟩ := hv
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 := hc.mdifferentiable (by simp) 0
  have h2 : MDifferentiableAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ι (c 0) :=
    (hι.1.contMDiff _).mdifferentiableAt (by simp)
  have h3 : HasDerivAt (ι ∘ c) (differentialAt ι (c 0)
      (show Fin d → ℂ from mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) c 0 (1 : ℝ))) 0 := by
    have h4 : DifferentiableAt ℝ (ι ∘ c) 0 := mdifferentiableAt_iff_differentiableAt.1
      (h2.comp (0 : ℝ) h1)
    have h5 := h4.hasDerivAt
    rw [← fderiv_apply_one_eq_deriv, ← mfderiv_eq_fderiv, mfderiv_comp (0 : ℝ) h2 h1] at h5
    exact h5
  exact Submodule.subset_span (mem_tangentConeAt_of_hasDerivAt h3
    (Eventually.of_forall fun t => hcL (mem_range_self t)))

/-- The Kähler form at a point as a continuous bilinear form. -/
def kahlerForm (ι : M → E) (x : M) : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap ((LinearMap.toContinuousLinearMap (E := Fin d → ℂ)
    (F' := ℝ)).toLinearMap ∘ₗ LinearMap.mk₂ ℝ (inducedForm ι x)
      (fun v v' w => by simp [inducedForm, symplecticForm, inner_add_left])
      (fun r v w => by
        rw [inducedForm, map_smul, symplecticForm, ← Complex.coe_smul, inner_smul_left,
          Complex.conj_ofReal, Complex.im_ofReal_mul]
        rfl)
      (fun v w w' => by simp [inducedForm, symplecticForm, inner_add_right])
      (fun r v w => by
        rw [inducedForm, map_smul, symplecticForm, ← Complex.coe_smul, inner_smul_right,
          Complex.im_ofReal_mul]
        rfl))

/-- The Kähler form tames multiplication by `i`. -/
theorem isTamingForm_kahlerForm (hι : IsKahlerEmbedding (d := d) ι) (x : M) :
    Orientation.IsTamingForm (kahlerForm (d := d) ι x) := by
  refine ⟨fun v w => ?_, fun v w => ?_, fun v hv => ?_⟩
  · show (⟪differentialAt ι x v, differentialAt ι x w⟫_ℂ).im =
      -(⟪differentialAt ι x w, differentialAt ι x v⟫_ℂ).im
    rw [← inner_conj_symm, Complex.conj_im]
  · show (⟪differentialAt ι x (Complex.I • v), differentialAt ι x (Complex.I • w)⟫_ℂ).im =
      (⟪differentialAt ι x v, differentialAt ι x w⟫_ℂ).im
    rw [hι.2.2, hι.2.2, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_I,
      neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  · show 0 < (⟪differentialAt ι x v, differentialAt ι x (Complex.I • v)⟫_ℂ).im
    have h1 : differentialAt ι x v ≠ 0 := fun h => hv
      (injective_mfderiv_of_isKahlerEmbedding hι x (h.trans (map_zero (differentialAt ι x)).symm))
    rw [hι.2.2, inner_smul_right, inner_self_eq_norm_sq_to_K]
    have h2 : 0 < ‖differentialAt ι x v‖ := norm_pos_iff.2 h1
    have h3 : (Complex.I * ((‖differentialAt ι x v‖ : ℂ)) ^ 2).im = ‖differentialAt ι x v‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.I_mul_im, Complex.ofReal_re]
    exact h3 ▸ by positivity

/-- **Admissible paths are tamed by the Kähler form.** -/
theorem isTamedPath_of_isFloerPath (hι : IsKahlerEmbedding (d := d) ι)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} (hJ : IsFloerPath ι J)
    (h₀ : ∀ y ∈ L₀, ∀ v ∈ tangent L₀ y, ∀ w ∈ tangent L₀ y, symplecticForm v w = 0)
    (h₁ : ∀ y ∈ L₁, ∀ v ∈ tangent L₁ y, ∀ w ∈ tangent L₁ y, symplecticForm v w = 0) :
    Orientation.IsTamedPath (ι ⁻¹' L₀) (ι ⁻¹' L₁) J :=
  ⟨hJ.1, fun x => ⟨kahlerForm ι x, isTamingForm_kahlerForm hι x,
    fun s hs v hv => (hJ.2.1 s hs x v v).2 hv,
    fun hx _ hv _ hw => h₀ _ hx _ (differentialAt_mem_tangent hι hv) _
      (differentialAt_mem_tangent hι hw),
    fun hx _ hv _ hw => h₁ _ hx _ (differentialAt_mem_tangent hι hv) _
      (differentialAt_mem_tangent hι hw)⟩⟩

end SeidelSmith
