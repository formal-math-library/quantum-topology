/-
Two diagrams on one Riemann surface.
-/
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.GenericSurface
import Canon.Lemmas.FloerTheory.GradingDefect.Proofs.Relocation
import Canon.Lemmas.FloerAnalysis.BP.DiscCarry
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.FloerAnalysis.HAT.Generators

/-!
# A common surface

Two diagrams whose surfaces correspond by an orientation preserving diffeomorphism, which need not
be holomorphic, move to diagrams of the same manifolds with biholomorphic surfaces: both are read
on one complex structure that is generic for the crossings of both pairs of circles.

## Main results

* `FloerTheory.GradingDefect.exists_commonSurface`: the two diagrams.
-/

open scoped Manifold ContDiff Topology
open Set Function HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.GradingDefect

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}
  {Y' : Type} [TopologicalSpace Y'] [T2Space Y']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {o' : Manifold.Orientation (𝓡 3) Y'}

/-- **A common surface.**  Two diagrams whose surfaces an orientation preserving diffeomorphism
`e` identifies, with the basepoints, have diagrams `D₁`, `D₁'` of the same manifolds and a
biholomorphism `e₁` of their surfaces, the first carrying exactly the circles of the first
diagram by `φ`, the second, by `e₁ ∘ φ`, those of the second read through `e`. -/
theorem exists_commonSurface (D : AnalyticDiagram o) (D' : AnalyticDiagram o')
    (hg : D'.genus = D.genus) (e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D'.Surface)
    (he : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e x : ℂ →L[ℝ] ℂ).det)
    (hz : e D.basepoint = D'.basepoint) :
    ∃ (D₁ : AnalyticDiagram o) (D₁' : AnalyticDiagram o') (h : D₁.genus = D.genus)
      (h' : D₁'.genus = D'.genus) (φ : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₁.Surface)
      (e₁ : D₁.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₁'.Surface),
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) e₁ ∧
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x : ℂ →L[ℝ] ℂ).det) ∧
      (∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) e₁ x : ℂ →L[ℝ] ℂ).det) ∧
      φ D.basepoint = D₁.basepoint ∧ e₁ D₁.basepoint = D₁'.basepoint ∧
      (∀ i, D₁.lower i = φ ∘ D.lower (Fin.cast (by omega) i)) ∧
      (∀ i, D₁.upper i = φ ∘ D.upper (Fin.cast (by omega) i)) ∧
      (∀ i, D₁'.lower i = e₁ ∘ φ ∘ e.symm ∘ D'.lower (Fin.cast (by omega) i)) ∧
      ∀ i, D₁'.upper i = e₁ ∘ φ ∘ e.symm ∘ D'.upper (Fin.cast (by omega) i) := by
  obtain ⟨hA, hB, hAB⟩ := DiagramClasses.isCurveFamily_and_crosses D.isDiagram
    (a := D.lower) (b := D.upper) fun _ _ => ⟨rfl, rfl⟩
  obtain ⟨hA', hB', hAB'⟩ := DiagramClasses.isCurveFamily_and_crosses D'.isDiagram
    (a := D'.lower) (b := D'.upper) fun _ _ => ⟨rfl, rfl⟩
  -- the complex structure, generic for both sets of crossings
  set P : Set D.Surface := ((⋃ i, range (D.lower i)) ∩ ⋃ j, range (D.upper j)) ∪
    e ⁻¹' ((⋃ i, range (D'.lower i)) ∩ ⋃ j, range (D'.upper j)) with hP
  obtain ⟨T, tT, cT, rT, nT, φ, hφ, hgen⟩ := exists_diffeomorph_generic D (P := P)
    ((finite_curves_inter hA hB hAB).union
      ((finite_curves_inter hA' hB' hAB').preimage e.injective.injOn))
  have hφ' := BP.det_mfderiv_symm_pos φ hφ
  have hes := BP.det_mfderiv_symm_pos e he
  have hψ : ∀ x, 0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (φ.symm.trans e) x : ℂ →L[ℝ] ℂ).det := fun x =>
    BP.det_mfderiv_comp_pos (f := φ.symm) (g := e) (φ.symm.mdifferentiable (by simp) x)
      (e.mdifferentiable (by simp) _) (hφ' x) (he _)
  have hsm : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.lower i) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D.upper i) := fun i =>
    ⟨PointedDiagram.isSmoothEmbedding_lift D.isDiagram.complexStructure (fun _ => rfl)
      (D.isDiagram.lower_isSmoothEmbedding i),
    PointedDiagram.isSmoothEmbedding_lift D.isDiagram.complexStructure (fun _ => rfl)
      (D.isDiagram.upper_isSmoothEmbedding i)⟩
  have hsm' : ∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D'.lower i) ∧
      Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (D'.upper i) := fun i =>
    ⟨PointedDiagram.isSmoothEmbedding_lift D'.isDiagram.complexStructure (fun _ => rfl)
      (D'.isDiagram.lower_isSmoothEmbedding i),
    PointedDiagram.isSmoothEmbedding_lift D'.isDiagram.complexStructure (fun _ => rfl)
      (D'.isDiagram.upper_isSmoothEmbedding i)⟩
  have h₁ : IsRelocation (g := D.genus) D φ.symm (fun i => φ ∘ D.lower i)
      (fun i => φ ∘ D.upper i) (φ D.basepoint) :=
    { genus_eq := rfl
      det_pos := hφ'
      lower_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (hsm i).1
      upper_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ (hsm i).2
      lower_range := by simp [comp_def]
      upper_range := by simp [comp_def]
      basepoint_eq := φ.symm_apply_apply _
      sphere_eq_const := hgen D.lower D.upper hA.disjoint fun i j x hx =>
        Or.inl ⟨mem_iUnion.2 ⟨i, hx.1⟩, mem_iUnion.2 ⟨j, hx.2⟩⟩ }
  set a' : Fin (D.genus + 1 - 1) → Circle → D.Surface :=
    fun i => e.symm ∘ D'.lower (Fin.cast (by omega) i) with ha'
  set b' : Fin (D.genus + 1 - 1) → Circle → D.Surface :=
    fun i => e.symm ∘ D'.upper (Fin.cast (by omega) i) with hb'
  have hdis : Pairwise (Disjoint on (range ∘ a')) := fun i j hij => by
    simp only [onFun, comp_apply, ha', range_comp]
    exact (disjoint_image_iff e.symm.injective).2
      (hA'.disjoint ((Fin.cast_injective _).ne hij))
  have hrange : ∀ (γ : Fin (D'.genus + 1 - 1) → Circle → D'.Surface),
      range (fun i : Fin (D.genus + 1 - 1) =>
        range ((φ.symm.trans e) ∘ φ ∘ e.symm ∘ γ (Fin.cast (by omega) i))) = range (range ∘ γ) :=
    fun γ => by
      have : (fun i : Fin (D.genus + 1 - 1) =>
          range ((φ.symm.trans e) ∘ φ ∘ e.symm ∘ γ (Fin.cast (by omega) i))) =
          (range ∘ γ) ∘ finCongr (by omega) :=
        funext fun i => congrArg range (funext fun u => by simp)
      rw [this, (finCongr _).surjective.range_comp]
  have h₂ : IsRelocation (g := D.genus) D' (φ.symm.trans e) (fun i => φ ∘ a' i)
      (fun i => φ ∘ b' i) (φ D.basepoint) :=
    { genus_eq := hg
      det_pos := hψ
      lower_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ
        (isSmoothEmbedding_comp_surfaceDiffeomorph e.symm (hsm' _).1)
      upper_isSmoothEmbedding := fun i => isSmoothEmbedding_comp_surfaceDiffeomorph φ
        (isSmoothEmbedding_comp_surfaceDiffeomorph e.symm (hsm' _).2)
      lower_range := hrange D'.lower
      upper_range := hrange D'.upper
      basepoint_eq := by simp [hz]
      sphere_eq_const := hgen a' b' hdis fun i j x hx => by
        obtain ⟨⟨s, hs⟩, t, ht⟩ := hx
        refine Or.inr ⟨mem_iUnion.2 ⟨Fin.cast (by omega) i, s, ?_⟩,
          mem_iUnion.2 ⟨Fin.cast (by omega) j, t, ?_⟩⟩
        · exact (e.apply_symm_apply _).symm.trans (congrArg e hs)
        · exact (e.apply_symm_apply _).symm.trans (congrArg e ht) }
  refine ⟨h₁.diagram, h₂.diagram, rfl, hg.symm, φ, Diffeomorph.refl _ T ∞, mdifferentiable_id,
    hφ, fun x => ?_, rfl, rfl, fun i => rfl, fun i => rfl, fun i => rfl, fun i => rfl⟩
  simp [mfderiv_id, ContinuousLinearMap.det]

end FloerTheory.GradingDefect

end
