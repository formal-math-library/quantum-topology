/-
The complex structure of a Kähler submanifold as a smooth path of almost complex structures.
-/
import Canon.Lemmas.FloerAnalysis.CONT.PathCoefficients
import Canon.Lemmas.FloerAnalysis.Stab.CayleyTransform
import Canon.Lemmas.FloerAnalysis.TR.Perturbation
import Canon.Lemmas.FurtherProofs.SeidelSmith.Gluing.Kahler

/-!
# The complex structure of a Kähler submanifold

The charts of a Kähler submanifold of a Hermitian vector space need not be holomorphic, and
multiplication by `i` is taken in the chart at each point.  In one chart it becomes a family of
endomorphisms, which the derivative of the embedding carries to multiplication by `i`, so it is
smooth.

## Main results

* `SeidelSmith.contDiffAt_coefficients_complexStructurePath`: the case of a local map.
* `SeidelSmith.isAlmostComplexPath_complexStructurePath`
-/

open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Scaling EmbeddedKahler
open HeegaardFloer.PathCoefficients
open scoped Manifold ContDiff Topology

namespace SeidelSmith

section LeftInverse

variable {V E : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An injective linear map of a finite-dimensional space has a continuous left inverse. -/
theorem exists_comp_eq_id {L : V →L[ℝ] E} (hL : Injective L) :
    ∃ R : E →L[ℝ] V, R.comp L = ContinuousLinearMap.id ℝ V := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional
    (LinearMap.range (L : V →ₗ[ℝ] E))
  let e := LinearEquiv.ofInjective (L : V →ₗ[ℝ] E) hL
  refine ⟨(LinearMap.toContinuousLinearMap (e.symm : _ →ₗ[ℝ] V)).comp p,
    ContinuousLinearMap.ext fun v => ?_⟩
  exact (congrArg e.symm (hp (e v))).trans (e.symm_apply_apply v)

/-- A family of endomorphisms that smooth injective maps carry to a fixed endomorphism is smooth. -/
theorem contDiffAt_of_comp_eq {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {L : A → V →L[ℝ] E} {C : A → V →L[ℝ] V} {T : E →L[ℝ] E} {a : A} (hL : ContDiffAt ℝ ∞ L a)
    (ha : Injective (L a)) (h : ∀ᶠ b in 𝓝 a, (L b).comp (C b) = T.comp (L b)) :
    ContDiffAt ℝ ∞ C a := by
  have : CompleteSpace V := FiniteDimensional.complete ℝ V
  obtain ⟨R, hR⟩ := exists_comp_eq_id ha
  have h1 : ContDiffAt ℝ ∞ (fun b => R.comp (L b)) a := contDiffAt_const.clm_comp hL
  have h2 : IsUnit (R.comp (L a)) := by
    rw [hR]
    exact isUnit_one
  have h3 : ContDiffAt ℝ ∞ (fun b => Ring.inverse (R.comp (L b))) a := by
    obtain ⟨u, hu⟩ := h2
    have h4 := contDiffAt_ringInverse ℝ u (n := (∞ : ℕ∞ω))
    rw [hu] at h4
    exact h4.comp a h1
  refine (h3.mul (contDiffAt_const.clm_comp (contDiffAt_const.clm_comp hL) :
    ContDiffAt ℝ ∞ (fun b => R.comp (T.comp (L b))) a)).congr_of_eventuallyEq ?_
  filter_upwards [h, h1.continuousAt.preimage_mem_nhds (Units.isOpen.mem_nhds h2)] with b hb hu
  rw [← hb, ← ContinuousLinearMap.comp_assoc]
  exact (Ring.inverse_mul_cancel_left _ _ hu).symm

end LeftInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] {ι : M → E}

/-- The coefficients of the complex structure are smooth near a point with a smooth map near it
whose derivatives commute with multiplication by `i` and are injective at the point. -/
theorem contDiffAt_coefficients_complexStructurePath (x₀ : M) (s : ℝ) {y : Fin d → ℂ}
    (hy : y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target) {g : M → E}
    (hg : ∀ᶠ x in 𝓝 ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y),
      ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ g x ∧
        ∀ v : Fin d → ℂ, differentialAt g x (Complex.I • v) = Complex.I • differentialAt g x v)
    (hinj : Injective (differentialAt (d := d) g ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm y))) :
    ContDiffAt ℝ ∞ (coefficients (complexStructurePath M) x₀) (s, y) := by
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) x₀ with hφ
  have hsym : ∀ {y}, y ∈ φ.target → ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ φ.symm y :=
    fun {y} hy => (contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)
  have hL : ∀ {y}, y ∈ φ.target → ContMDiffAt 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ g (φ.symm y) →
      ∀ v : Fin d → ℂ, fderiv ℝ (g ∘ φ.symm) y v =
        differentialAt g (φ.symm y) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ.symm y v) := by
    intro y hy hg v
    rw [← mfderiv_eq_fderiv, mfderiv_comp y (hg.mdifferentiableAt (by simp))
      ((hsym hy).mdifferentiableAt (by simp))]
    rfl
  have hx : ∀ {y}, y ∈ φ.target → φ.symm y ∈ (chartAt (Fin d → ℂ) x₀).source := fun {y} hy => by
    rw [← extChartAt_source 𝓘(ℝ, Fin d → ℂ)]
    exact φ.map_target hy
  have hgy := hg.self_of_nhds.1
  have hinj' : Injective (fderiv ℝ (g ∘ φ.symm) y) := fun v w hvw => by
    have h1 := mfderiv_extChartAt_comp_symm (hx hy)
    rw [φ.right_inv hy] at h1
    have h2 := congrArg (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) φ (φ.symm y))
      (hinj (((hL hy hgy v).symm.trans hvw).trans (hL hy hgy w)))
    exact ((ContinuousLinearMap.ext_iff.1 h1 v).symm.trans h2).trans
      (ContinuousLinearMap.ext_iff.1 h1 w)
  refine contDiffAt_of_comp_eq (L := fun p : ℝ × (Fin d → ℂ) => fderiv ℝ (g ∘ φ.symm) p.2)
    (T := mulI E) (((hgy.comp y (hsym hy)).contDiffAt.fderiv_right (m := ∞) (by simp)).comp (s, y)
      contDiffAt_snd) hinj' ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
    ((isOpen_extChartAt_target x₀).mem_nhds hy), continuous_snd.continuousAt.eventually
      ((hsym hy).continuousAt.eventually hg)] with p hp hgp
  refine ContinuousLinearMap.ext fun v => ?_
  have h1 := mfderiv_extChartAt_symm_comp (hx hp)
  rw [φ.right_inv hp] at h1
  refine (hL hp hgp.1 _).trans ?_
  refine ((congrArg (differentialAt g (φ.symm p.2)) (ContinuousLinearMap.ext_iff.1 h1 _)).trans
    (hgp.2 _)).trans (congrArg (Complex.I • ·) (hL hp hgp.1 v).symm)

/-- The complex structure is a smooth path when its coefficients are smooth. -/
theorem isAlmostComplexPath_complexStructurePath_of_contDiffAt
    (h : ∀ (x₀ : M) (s : ℝ), ∀ y ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target,
      ContDiffAt ℝ ∞ (coefficients (complexStructurePath M) x₀) (s, y)) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath M) :=
  isAlmostComplexPath_of_contDiffOn_coefficients
    (fun _ _ _ v => ContinuousLinearMap.ext_iff.1 (mulI_mul_mulI (E := Fin d → ℂ)) v)
    fun x₀ q hq => (h x₀ q.1 q.2 hq.2).contDiffWithinAt

/-- **The complex structure of a Kähler submanifold is smooth.** -/
theorem isAlmostComplexPath_complexStructurePath (hι : IsKahlerEmbedding (d := d) ι) :
    IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) (complexStructurePath M) :=
  isAlmostComplexPath_complexStructurePath_of_contDiffAt fun x₀ s _ hy =>
    contDiffAt_coefficients_complexStructurePath x₀ s hy
      (Eventually.of_forall fun x => ⟨hι.1.contMDiff x, hι.2.2 x⟩)
      (injective_mfderiv_of_isKahlerEmbedding hι _)

end SeidelSmith
