/-
The complex structure of the symmetric product of a Riemann surface is a path of nearly symmetric
almost complex structures.
-/
import Canon.HeegaardFloer.Holomorphic.SymmetricProduct
import Canon.Lemmas.SymmetricProduct.Atlas
import Canon.Lemmas.SymmetricProduct.Holomorphic
import Mathlib.Tactic

/-!
# The complex structure as a nearly symmetric path

A complex manifold is a smooth real manifold for the same charts, and multiplication by `i` on
its tangent spaces is an almost complex structure: it is a smooth map of the tangent bundle,
because the changes of coordinates are holomorphic, so that their real derivatives commute with
multiplication by `i`.  For the symmetric product of a Riemann surface this constant path of
structures is nearly symmetric for every set `V` that contains the diagonal and every metric on
the surface.  Off the diagonal the quotient map from the product is a local biholomorphism, so
the taming condition there is the positivity of the metric.

## Main results

* `HeegaardFloer.ComplexStructurePath.isAlmostComplexPath_smul_I`: on a complex manifold,
  multiplication by `i` is a smooth path of almost complex structures.
* `HeegaardFloer.ComplexStructurePath.mfderiv_mk_real`: the real derivative of the quotient map
  of the symmetric product is its complex derivative.
* `HeegaardFloer.ComplexStructurePath.isNearlySymmetricPathFor_smul_I`: the complex structure of
  the symmetric product is a path of nearly symmetric almost complex structures.
-/

open scoped Manifold ContDiff Topology

namespace HeegaardFloer
namespace ComplexStructurePath

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℂ, E) ω X]

/-- The change of coordinates between two charts of a complex manifold is complex differentiable
at the image of every point of both domains. -/
theorem differentiableAt_chartAt_comp_symm {x₀ x : X} (hx : x ∈ (chartAt E x₀).source) :
    DifferentiableAt ℂ (chartAt E x₀ ∘ (chartAt E x).symm) (chartAt E x x) := by
  have hcomp := (contDiffGroupoid ω 𝓘(ℂ, E)).compatible (chart_mem_atlas E x)
    (chart_mem_atlas E x₀)
  rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
  have h1 : ContDiffOn ℂ ω (chartAt E x₀ ∘ (chartAt E x).symm)
      ((chartAt E x).symm ≫ₕ chartAt E x₀).source := by
    have := hcomp.1
    simpa [contDiffPregroupoid, Function.comp_def] using this
  have hmem : chartAt E x x ∈ ((chartAt E x).symm ≫ₕ chartAt E x₀).source := by
    rw [OpenPartialHomeomorph.trans_source]
    refine ⟨(chartAt E x).map_source (mem_chart_source E x), ?_⟩
    rw [Set.mem_preimage, (chartAt E x).left_inv (mem_chart_source E x)]
    exact hx
  exact (h1.differentiableOn (by simp)).differentiableAt
    (((chartAt E x).symm ≫ₕ chartAt E x₀).open_source.mem_nhds hmem)

variable [IsManifold 𝓘(ℝ, E) ∞ X]

/-- On a complex manifold, regarded as a smooth real manifold, the changes of coordinates of the
tangent bundle commute with multiplication by `i`: the changes of coordinates of the manifold
are holomorphic. -/
theorem trivializationAt_smul_I {x₀ x : X} (hx : x ∈ (chartAt E x₀).source) (v : E) :
    (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
        (⟨x, (Complex.I • v : E)⟩ : TangentBundle 𝓘(ℝ, E) X)).2 =
      Complex.I • (trivializationAt E (TangentSpace 𝓘(ℝ, E)) x₀
        (⟨x, v⟩ : TangentBundle 𝓘(ℝ, E) X)).2 := by
  rw [TangentBundle.trivializationAt_apply, TangentBundle.trivializationAt_apply]
  simp only [OpenPartialHomeomorph.extend, modelWithCornersSelf_coe, Set.range_id,
    fderivWithin_univ]
  have hd := differentiableAt_chartAt_comp_symm hx
  change fderiv ℝ (chartAt E x₀ ∘ (chartAt E x).symm) (chartAt E x x) (Complex.I • v) =
    Complex.I • fderiv ℝ (chartAt E x₀ ∘ (chartAt E x).symm) (chartAt E x x) v
  rw [hd.fderiv_restrictScalars ℝ, ContinuousLinearMap.coe_restrictScalars', map_smul]

/-- On a complex manifold, regarded as a smooth real manifold, multiplication by `i` on the
tangent spaces is a smooth map of the tangent bundle. -/
theorem contMDiff_tangent_smul_I :
    ContMDiff 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞
      (fun z : TangentBundle 𝓘(ℝ, E) X =>
        (⟨z.1, ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ : E →L[ℝ] E) z.2⟩ :
          TangentBundle 𝓘(ℝ, E) X)) := by
  intro z₀
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨(Bundle.contMDiff_proj (TangentSpace 𝓘(ℝ, E))).contMDiffAt, ?_⟩
  have hid : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E) ∞
      (fun z : TangentBundle 𝓘(ℝ, E) X =>
        (trivializationAt E (TangentSpace 𝓘(ℝ, E)) z₀.proj z).2) z₀ :=
    (Bundle.contMDiffAt_totalSpace.1
      (contMDiffAt_id : ContMDiffAt 𝓘(ℝ, E).tangent 𝓘(ℝ, E).tangent ∞ id z₀)).2
  have hL : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞
      ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ : E →L[ℝ] E) :=
    ContinuousLinearMap.contMDiff _
  refine (hL.contMDiffAt.comp z₀ hid).congr_of_eventuallyEq ?_
  have hopen : IsOpen ((Bundle.TotalSpace.proj : TangentBundle 𝓘(ℝ, E) X → X) ⁻¹'
      (chartAt E z₀.proj).source) :=
    (chartAt E z₀.proj).open_source.preimage (FiberBundle.continuous_proj E _)
  filter_upwards [hopen.mem_nhds (mem_chart_source E z₀.proj)] with z hz
  exact trivializationAt_smul_I hz z.2

/-- On a complex manifold, regarded as a smooth real manifold, multiplication by `i` on the
tangent spaces, the same for all parameters, is a smooth path of almost complex structures. -/
theorem isAlmostComplexPath_smul_I :
    IsAlmostComplexPath 𝓘(ℝ, E) (X := X)
      (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ : E →L[ℝ] E)) := by
  refine ⟨fun s _ p v => ?_, ?_⟩
  · have h : ∀ w : E, Complex.I • Complex.I • w = -w := fun w => by
      rw [smul_smul, Complex.I_mul_I, neg_one_smul]
    exact h v
  · exact (contMDiff_tangent_smul_I.comp contMDiff_snd).contMDiffOn

end General

section SymmetricProduct

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

/-- The derivative of the quotient map of the symmetric product for the underlying smooth real
structures is its complex derivative: the quotient map is holomorphic. -/
theorem mfderiv_mk_real (p : Fin d → S) (v : Fin d → ℂ) :
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v =
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p v := by
  have hc := (SymmetricProductSpace.mdifferentiable_mk (S := S) (d := d) p).hasMFDerivAt
  set D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hD
  have h2 : HasFDerivWithinAt
      (writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d)) D
      (Set.range (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)))
      (extChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) p p) := hc.2
  have hr : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p
      (D.restrictScalars ℝ) := ⟨hc.1, h2.restrictScalars ℝ⟩
  rw [hr.mfderiv]
  rfl

/-- **The complex structure of the symmetric product is nearly symmetric.**  On the symmetric
product of a Riemann surface, multiplication by `i` on the tangent spaces, the same for all
parameters, is a path of nearly symmetric almost complex structures for every set `V` that
contains the diagonal and every Riemannian metric `g` on the surface: off the diagonal the
quotient map is a local biholomorphism, so a vector `w` that the derivative of the quotient map
sends to `i` times the image of `v` is `i v`, and the sum of the `g(i v_k, i v_k)` is
positive. -/
theorem isNearlySymmetricPathFor_smul_I {V : Set (SymmetricProductSpace S d)}
    (hV : SymmetricProductSpace.mk '' {p : Fin d → S | ¬ Function.Injective p} ⊆ V)
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p) :
    IsNearlySymmetricPathFor
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) V g
      (fun _ _ => ((Complex.I • ContinuousLinearMap.id ℂ (Fin d → ℂ)).restrictScalars ℝ :
        (Fin d → ℂ) →L[ℝ] (Fin d → ℂ))) := by
  refine ⟨isAlmostComplexPath_smul_I, fun s _ x _ v => rfl, fun s _ p hp v w hv hw => ?_⟩
  have hinj : Function.Injective p := by
    by_contra h
    exact hp (hV ⟨p, h, rfl⟩)
  set D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p with hD
  have hr : ∀ u : Fin d → ℂ,
      mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
        (SymmetricProductSpace.mk : (Fin d → S) → SymmetricProductSpace S d) p u = D u :=
    mfderiv_mk_real p
  have hw' : D w = Complex.I • D v := by
    rw [← hr w, ← hr v]
    exact hw
  have hwv : w = Complex.I • v := by
    refine (SymmetricProductSpace.bijective_mfderiv_mk hinj).1 ?_
    change D w = D (Complex.I • v)
    rw [hw', map_smul]
  subst hwv
  have key : ∀ (x : S) (u : ℂ), u ≠ 0 → 0 < g.inner x u u := fun x u hu => g.pos x u hu
  have key0 : ∀ x : S, g.inner x (0 : ℂ) (0 : ℂ) = 0 := fun x => map_zero _
  have key' : ∀ (x : S) (u : ℂ), 0 ≤ g.inner x u u := fun x u => by
    by_cases hu : u = 0
    · subst hu
      exact (key0 x).ge
    · exact (key x u hu).le
  obtain ⟨k₀, hk₀⟩ : ∃ k, v k ≠ 0 := by
    by_contra h
    push Not at h
    exact hv (funext h)
  exact Finset.sum_pos' (fun k _ => key' (p k) (Complex.I * v k))
    ⟨k₀, Finset.mem_univ _, key (p k₀) (Complex.I * v k₀) (mul_ne_zero Complex.I_ne_zero hk₀)⟩

end SymmetricProduct

end ComplexStructurePath
end HeegaardFloer
