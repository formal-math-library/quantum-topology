/-
The split path of a stabilised surface in product coordinates.
-/
import Canon.Lemmas.FloerAnalysis.GLUB.ChartEquation
import Canon.Lemmas.FloerAnalysis.Stab.ModelData

/-!
# The split path in product coordinates

Near a tuple with a simple point the unordered tuples are the pairs of a tuple of the other points
and a point of the surface.  In coordinates of a tuple of the old surface and of a point of the new
piece the split path of a stabilised surface is the product of the path of the old surface, scaled
towards `i`, with `i`.

## Main results

* `FurtherProofs.FloerNaturality.splitPath_flatDeriv_appendPoint`: the split path in product
  coordinates.
* `FurtherProofs.FloerNaturality.contDiffOn_scaleToI_coefficients`: its first factor is smooth.
* `FurtherProofs.FloerNaturality.flatDeriv_appendPoint_I_smul`: in holomorphic coordinates the
  derivative of adding a point commutes with `i`.
-/

open scoped Manifold ContDiff Topology
open Set HeegaardFloer SymmetricProductSpace
open FloerAnalysis FloerAnalysis.Stab FloerAnalysis.GLUB
open Scaling (modelMap mulI deviation scaleToI)
open HeegaardFloer.PathCoefficients (coefficients)

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- The derivative, read in charts, of a map of a product of two manifolds after a map of each
factor. -/
theorem flatDeriv_comp_prod {E F H A B : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup A] [NormedSpace ℝ A] [NormedAddCommGroup B] [NormedSpace ℝ B]
    {X Y Z : Type*} [TopologicalSpace X] [ChartedSpace E X] [TopologicalSpace Y] [ChartedSpace F Y]
    [TopologicalSpace Z] [ChartedSpace H Z] {g : A → X} {h : B → Y} {G : X × Y → Z} {q : A × B}
    (hG : MDifferentiableAt ((𝓘(ℝ, E)).prod 𝓘(ℝ, F)) 𝓘(ℝ, H) G (g q.1, h q.2))
    (hg : MDifferentiableAt 𝓘(ℝ, A) 𝓘(ℝ, E) g q.1) (hh : MDifferentiableAt 𝓘(ℝ, B) 𝓘(ℝ, F) h q.2)
    (v : A) (τ : B) :
    flatDeriv (fun q : A × B => G (g q.1, h q.2)) q (v, τ) =
      (show H from mfderiv ((𝓘(ℝ, E)).prod 𝓘(ℝ, F)) 𝓘(ℝ, H) G (g q.1, h q.2)
        ((flatDeriv g q.1 v, flatDeriv h q.2 τ) : E × F)) := by
  have h1 : HasMFDerivAt 𝓘(ℝ, A × B) 𝓘(ℝ, A) (Prod.fst : A × B → A) q
      (ContinuousLinearMap.fst ℝ A B) := hasFDerivAt_fst.hasMFDerivAt
  have h2 : HasMFDerivAt 𝓘(ℝ, A × B) 𝓘(ℝ, B) (Prod.snd : A × B → B) q
      (ContinuousLinearMap.snd ℝ A B) := hasFDerivAt_snd.hasMFDerivAt
  have h3 := hG.hasMFDerivAt.comp q
    ((hg.hasMFDerivAt.comp q h1).prodMk (hh.hasMFDerivAt.comp q h2))
  rw [flatDeriv, show (fun q : A × B => G (g q.1, h q.2)) =
    G ∘ fun q => ((g ∘ Prod.fst) q, (h ∘ Prod.snd) q) from rfl, h3.mfderiv]
  rfl

/-- The derivative of an inverse chart intertwines the scaled coefficients of a path with its scaled
structures. -/
theorem scaleToI_flatDeriv_symm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*}
    [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X] [IsManifold 𝓘(ℝ, E) ∞ X]
    {J : ℝ → ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} (x₀ : X) {s t : ℝ}
    {y : E} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).target)
    (h1 : IsUnit (modelMap (J s ((extChartAt 𝓘(ℝ, E) x₀).symm y)) + mulI E))
    (h2 : IsUnit (1 + t • deviation (modelMap (J s ((extChartAt 𝓘(ℝ, E) x₀).symm y))))) (v : E) :
    scaleToI t (modelMap (J s ((extChartAt 𝓘(ℝ, E) x₀).symm y)))
        (flatDeriv (extChartAt 𝓘(ℝ, E) x₀).symm y v) =
      flatDeriv (extChartAt 𝓘(ℝ, E) x₀).symm y (scaleToI t (coefficients J x₀ (s, y)) v) := by
  have : IsManifold 𝓘(ℝ, E) 1 X := IsManifold.of_le (n := ∞) (by exact_mod_cast le_top)
  rw [← (Scaling.coefficients_scaledPath (ρ := fun _ _ => t) (J := J) x₀ hy h1 h2).2.2]
  have h := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt (I := 𝓘(ℝ, E)) hy
  rw [modelWithCornersSelf_coe, range_id, mfderivWithin_univ] at h
  exact (ContinuousLinearMap.ext_iff.1 h _).symm

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] {d : ℕ} {ψ : OpenPartialHomeomorph S' ℂ}

/-- The derivative of the inverse of a holomorphic chart of a surface commutes with `i`. -/
theorem flatDeriv_symm_I_mul (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') {z : ℂ}
    (hz : z ∈ ψ.target) (τ : ℂ) :
    flatDeriv ψ.symm z (Complex.I * τ) = Complex.I * flatDeriv ψ.symm z τ :=
  HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
    (((contMDiffOn_symm_of_mem_maximalAtlas hψ).contMDiffAt
      (ψ.open_target.mem_nhds hz)).mdifferentiableAt (by simp)) τ

variable {χ : S' → ℝ}
  {J : ℝ → ∀ x : SymmetricProductSpace S d,
    TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}

/-- The scaled structure in product coordinates is smooth. -/
theorem contDiffOn_scaleToI_coefficients (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ x,
      IsUnit (modelMap (J s x) + mulI (Fin d → ℂ)) ∧ IsUnit (1 + t • deviation (modelMap (J s x))))
    (x₀ : SymmetricProductSpace S d) (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') :
    ContDiffOn ℝ ∞ (fun p : ℝ × (Fin d → ℂ) × ℂ =>
        scaleToI (χ (ψ.symm p.2.2)) (coefficients J x₀ (p.1, p.2.1)))
      (Icc (0 : ℝ) 1 ×ˢ (chartAt (Fin d → ℂ) x₀).target ×ˢ ψ.target) := by
  have hy : ∀ {a}, a ∈ (chartAt (Fin d → ℂ) x₀).target →
      a ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := fun ha => by
    rw [extChartAt_target]
    exact ⟨ha, mem_range_self _⟩
  rintro ⟨s, a, z⟩ ⟨hs, ha, hz⟩
  have hu' := hu s hs (χ (ψ.symm z)) (hχI _) ((extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm a)
  obtain ⟨h1, h2, -⟩ := Scaling.coefficients_scaledPath (ρ := fun _ _ => χ (ψ.symm z)) (J := J) x₀
    (hy ha) hu'.1 hu'.2
  have hz' : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ψ.symm z :=
    (contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hψ)).contMDiffAt
      (ψ.open_target.mem_nhds hz)
  have hχψ : ContDiffAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) × ℂ => χ (ψ.symm p.2.2)) (s, a, z) :=
    ContDiffAt.comp (g := χ ∘ ψ.symm) (f := fun p : ℝ × (Fin d → ℂ) × ℂ => p.2.2) (s, a, z)
      (contMDiffAt_iff_contDiffAt.1 (hχ.contMDiffAt.comp z hz'))
      (contDiff_snd.comp contDiff_snd).contDiffAt
  have hc : ContDiffWithinAt ℝ ∞ (fun p : ℝ × (Fin d → ℂ) × ℂ => coefficients J x₀ (p.1, p.2.1))
      (Icc (0 : ℝ) 1 ×ˢ (chartAt (Fin d → ℂ) x₀).target ×ˢ ψ.target) (s, a, z) :=
    ContDiffWithinAt.comp (g := coefficients J x₀)
      (f := fun p : ℝ × (Fin d → ℂ) × ℂ => (p.1, p.2.1)) (s, a, z)
      (HeegaardFloer.PathCoefficients.contDiffOn_coefficients hJ.2 x₀ (s, a) ⟨hs, hy ha⟩)
      (contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)).contDiffWithinAt
      fun p hp => ⟨hp.1, hy hp.2.1⟩
  exact ContDiffAt.comp_contDiffWithinAt
    (g := fun w : ℝ × ((Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) => scaleToI w.1 w.2)
    (f := fun p : ℝ × (Fin d → ℂ) × ℂ => (χ (ψ.symm p.2.2), coefficients J x₀ (p.1, p.2.1)))
    (s, a, z) (Scaling.contDiffAt_scaleToI h1 h2) (hχψ.contDiffWithinAt.prodMk hc)

variable [RiemannSurface S'] [Nonempty S']

/-- The derivative of adding a point, in holomorphic coordinates, commutes with `i`. -/
theorem flatDeriv_appendPoint_I_smul
    {φ : OpenPartialHomeomorph (SymmetricProductSpace S' d) (Fin d → ℂ)}
    (hφ : φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (SymmetricProductSpace S' d))
    (hφ' : φ ∈ IsManifold.maximalAtlas 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S' d))
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') {q : (Fin d → ℂ) × ℂ} (hq : q.1 ∈ φ.target)
    (hq' : q.2 ∈ ψ.target) (v : Fin d → ℂ) (τ : ℂ) :
    flatDeriv (E := Fin (d + 1) → ℂ)
        (fun q : (Fin d → ℂ) × ℂ => appendPoint (φ.symm q.1, ψ.symm q.2)) q
        (Complex.I • v, Complex.I * τ) =
      Complex.I • flatDeriv (fun q : (Fin d → ℂ) × ℂ => appendPoint (φ.symm q.1, ψ.symm q.2)) q
        (v, τ) := by
  have key := fun v τ => flatDeriv_comp_prod (q := q)
    ((contMDiffAt_appendPoint_real (φ.symm q.1, ψ.symm q.2)).mdifferentiableAt (by simp))
    (((contMDiffOn_symm_of_mem_maximalAtlas hφ').contMDiffAt
      (φ.open_target.mem_nhds hq)).mdifferentiableAt (by simp))
    (((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hψ)).contMDiffAt
      (ψ.open_target.mem_nhds hq')).mdifferentiableAt (by simp)) v τ
  have hI : flatDeriv (E := Fin d → ℂ) φ.symm q.1 (Complex.I • v) =
      Complex.I • flatDeriv (E := Fin d → ℂ) φ.symm q.1 v :=
    HeegaardFloer.ModuliTransport.mfderiv_real_smul_I
      (((contMDiffOn_symm_of_mem_maximalAtlas hφ).contMDiffAt
        (φ.open_target.mem_nhds hq)).mdifferentiableAt (by simp)) v
  rw [key, key, hI, flatDeriv_symm_I_mul hψ hq']
  exact mfderiv_appendPoint_real_smul_I _ _ _

/-- **The split path in product coordinates.**  In the coordinates of a tuple of points of the
domain of `f` and of a point of `W` it is the product of the scaled structure and `i`. -/
theorem splitPath_flatDeriv_appendPoint {f : OpenPartialHomeomorph S S'} {W : Set S'}
    (hW : IsOpen W) (hd : Disjoint f.target W) (hf : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f f.source)
    (hf' : ContMDiffOn 𝓘(ℂ) 𝓘(ℂ) ω f.symm f.target) {s : ℝ} (x₀ : SymmetricProductSpace S d)
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S') (hψW : ψ.source ⊆ W) {q : (Fin d → ℂ) × ℂ}
    (hq : q.1 ∈ ((mapPoints d f).symm ≫ₕ chartAt (Fin d → ℂ) x₀).target) (hq' : q.2 ∈ ψ.target)
    (hu : IsUnit (modelMap (J s ((chartAt (Fin d → ℂ) x₀).symm q.1)) + mulI (Fin d → ℂ)) ∧
      IsUnit (1 + χ (ψ.symm q.2) •
        deviation (modelMap (J s ((chartAt (Fin d → ℂ) x₀).symm q.1))))) (v : Fin d → ℂ) (τ : ℂ) :
    flatPath (splitPath f hW hd χ J) s
        (appendPoint (((mapPoints d f).symm ≫ₕ chartAt (Fin d → ℂ) x₀).symm q.1, ψ.symm q.2))
        (flatDeriv (fun q : (Fin d → ℂ) × ℂ => appendPoint
          (((mapPoints d f).symm ≫ₕ chartAt (Fin d → ℂ) x₀).symm q.1, ψ.symm q.2)) q (v, τ)) =
      flatDeriv (fun q : (Fin d → ℂ) × ℂ => appendPoint
        (((mapPoints d f).symm ≫ₕ chartAt (Fin d → ℂ) x₀).symm q.1, ψ.symm q.2)) q
        (scaleToI (χ (ψ.symm q.2)) (coefficients J x₀ (s, q.1)) v, Complex.I * τ) := by
  set g := (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).symm
  have hy : q.1 ∈ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target := by
    rw [extChartAt_target]
    exact ⟨hq.1, mem_range_self _⟩
  have hp : (g q.1, ψ.symm q.2) ∈ (splitChart (d := d) f hW hd).source :=
    (mem_splitChart_source f hW hd).2 ⟨hq.2, hψW (ψ.map_target hq')⟩
  have key := fun v τ => flatDeriv_comp_prod (q := q)
    (((contMDiffOn_splitChart f hW hd hf hf').contMDiffAt
      ((splitChart f hW hd).open_source.mem_nhds hp)).mdifferentiableAt (by simp))
    (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp))
    (((contMDiffOn_symm_of_mem_maximalAtlas (mem_maximalAtlas_real hψ)).contMDiffAt
      (ψ.open_target.mem_nhds hq')).mdifferentiableAt (by simp)) v τ
  refine (congrArg (flatPath (splitPath f hW hd χ J) s (splitChart f hW hd (g q.1, ψ.symm q.2)))
    (key v τ)).trans ((splitPath_apply f hW hd hf hf' (χ := χ) (J := J) s hp (flatDeriv g q.1 v)
      (flatDeriv ψ.symm q.2 τ)).trans (Eq.trans ?_ (key _ _).symm))
  rw [flatDeriv_symm_I_mul hψ hq']
  exact congrArg (fun w => splitDeriv f hW hd (g q.1, ψ.symm q.2) (w, _))
    (scaleToI_flatDeriv_symm x₀ hy hu.1 hu.2 v)

end FurtherProofs.FloerNaturality
