/-
The tori of a Heegaard diagram are totally real in the symmetric product of the surface.
-/
import Canon.FloerAnalysis.Diagram
import Canon.FloerAnalysis.TotallyReal
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.SymmetricProduct.ContinuouslyDifferentiable

/-!
# Totally real tori in the symmetric product

Let `c_1, …, c_d` be pairwise disjoint smoothly embedded circles on a Riemann surface `S`.  The map
`(θ_1, …, θ_d) ↦ {c_1(θ_1), …, c_d(θ_d)}` embeds the `d`-dimensional torus in the symmetric product
`Sym^d(S)`, with image the torus of the family of circles.  At a tuple of distinct points the
quotient map from the product is a local biholomorphism, so it carries the product of the tangent
lines of the circles, a totally real subspace, to a totally real subspace.

## Main results

* `SymmetricProductSpace.isClosedEmbedding_mk_circles`,
  `SymmetricProductSpace.contMDiff_mk_circles`: the map from the torus is a smooth embedding.
* `SymmetricProductSpace.exists_hasMFDerivAt_mk_circles_isTotallyReal`: its derivative is injective
  and has a totally real range.
* `FloerAnalysis.PointedDiagram.exists_hasMFDerivAt_lower_isTotallyReal`,
  `FloerAnalysis.PointedDiagram.exists_hasMFDerivAt_upper_isTotallyReal`: the two tori of a pointed
  Heegaard diagram.
-/

open Function Module Polynomial Set Topology
open scoped Manifold ContDiff

/-- The image of a product of `d` real lines in `ℂ` under an injective complex linear map is
totally real. -/
theorem FloerAnalysis.isTotallyReal_range_of_eq_comp {d : ℕ} {V : Type*} [AddCommGroup V]
    [Module ℝ V] (hV : finrank ℝ V = 1) {A : Fin d → V →ₗ[ℝ] ℂ} (hA : ∀ k, Injective (A k))
    {D : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ)} (hD : Injective D) {L : (Fin d → V) →ₗ[ℝ] (Fin d → ℂ)}
    (hL : ∀ v, L v = D fun k => A k (v k)) : IsTotallyReal (LinearMap.range L) := by
  have hinj : Injective L := fun v v' h => by
    rw [hL, hL] at h
    exact funext fun k => hA k (congrFun (hD h) k)
  have : Module.Finite ℝ V := Module.finite_of_finrank_pos (by omega)
  refine ⟨by simp [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype, hV], ?_⟩
  rintro _ ⟨v, rfl⟩ ⟨v', hv'⟩
  obtain ⟨x, hx, hspan⟩ := finrank_eq_one_iff'.1 hV
  rw [hL, hL, ← map_smul] at hv'
  have h0 : v = 0 := by
    funext k
    obtain ⟨r, hr⟩ := hspan (v k)
    obtain ⟨s, hs⟩ := hspan (v' k)
    have h1 : A k (v' k) = Complex.I • A k (v k) := congrFun (hD hv') k
    have hx' : A k x ≠ 0 := fun h => hx (hA k (h.trans (map_zero _).symm))
    rw [← hr, ← hs, map_smul, map_smul, Complex.real_smul, Complex.real_smul, smul_eq_mul,
      ← mul_assoc] at h1
    have h2 := congrArg Complex.im (mul_right_cancel₀ hx' h1)
    have h3 : r = 0 := by simpa using h2.symm
    rw [← hr, h3, zero_smul, Pi.zero_apply]
  rw [h0, map_zero]

namespace SymmetricProductSpace

variable {S : Type*} [TopologicalSpace S] {d : ℕ}

/-! ### The torus of a family of circles -/

/-- The unordered tuples with one point on each circle of a family form the torus of the
family. -/
theorem range_mk_circles (c : Fin d → Circle → S) :
    range (fun θ : Fin d → Circle => (mk fun k => c k (θ k) : SymmetricProductSpace S d)) =
      HeegaardFloer.torus (range ∘ c) := by
  ext x
  constructor
  · rintro ⟨θ, rfl⟩
    exact ⟨fun k => c k (θ k), fun k => ⟨θ k, rfl⟩, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    choose θ hθ using hp
    exact ⟨θ, congrArg mk (funext hθ)⟩

/-- Pairwise disjoint simple closed curves on a Hausdorff space embed the torus in the symmetric
product. -/
theorem isClosedEmbedding_mk_circles [T2Space S] {c : Fin d → Circle → S}
    (hc : ∀ k, Continuous (c k)) (hinj : ∀ k, Injective (c k))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) :
    IsClosedEmbedding fun θ : Fin d → Circle =>
      (mk fun k => c k (θ k) : SymmetricProductSpace S d) := by
  refine Continuous.isClosedEmbedding
    (mk.continuous.comp (continuous_pi fun k => (hc k).comp (continuous_apply k))) ?_
  intro θ θ' h
  obtain ⟨σ, hσ⟩ := (mk_eq_mk_iff _ _).1 h
  funext k
  have hk : c k (θ' k) = c (σ k) (θ (σ k)) := congrFun hσ k
  have hσk : σ k = k := by
    by_contra hne
    exact disjoint_left.1 (hdis hne) ⟨_, rfl⟩ ⟨_, hk⟩
  rw [hσk] at hk
  exact (hinj k hk).symm

/-! ### Products of maps of circles -/

section Product

variable [ChartedSpace ℂ S]

/-- A product of smooth maps of circles is smooth. -/
theorem contMDiff_pi_circles {n : ℕ∞ω} {c : Fin d → Circle → S}
    (hc : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) n (c k)) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓡 1)
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) n
      fun (θ : Fin d → Circle) k => c k (θ k) := by
  intro θ
  refine contMDiffAt_iff.2 ⟨(continuous_pi fun k =>
    (hc k).continuous.comp (continuous_apply k)).continuousAt, ?_⟩
  have h1 : ∀ k, ContDiffAt ℝ n
      (extChartAt 𝓘(ℝ, ℂ) (c k (θ k)) ∘ c k ∘ (extChartAt (𝓡 1) (θ k)).symm)
      (extChartAt (𝓡 1) (θ k) (θ k)) := fun k =>
    contDiffWithinAt_univ.1
      (ModelWithCorners.range_eq_univ (𝓡 1) ▸ (contMDiffAt_iff.1 (hc k (θ k))).2)
  have h2 : ContDiffAt ℝ n (fun (z : Fin d → EuclideanSpace ℝ (Fin 1)) k =>
      (extChartAt 𝓘(ℝ, ℂ) (c k (θ k)) ∘ c k ∘ (extChartAt (𝓡 1) (θ k)).symm) (z k))
      fun k => extChartAt (𝓡 1) (θ k) (θ k) :=
    contDiffAt_pi.2 fun k =>
      ContDiffAt.comp (f := fun z : Fin d → EuclideanSpace ℝ (Fin 1) => z k)
        (fun k => extChartAt (𝓡 1) (θ k) (θ k)) (h1 k)
        (contDiffAt_apply (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 1)) k _)
  exact h2.contDiffWithinAt

/-- The derivative of a product of maps of circles is the product of their derivatives. -/
theorem hasMFDerivAt_pi_circles {c : Fin d → Circle → S} {θ : Fin d → Circle}
    {A : Fin d → EuclideanSpace ℝ (Fin 1) →L[ℝ] ℂ}
    (hc : ∀ k, HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (c k) (θ k) (A k)) :
    HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓡 1)
      (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ))
      (fun (θ : Fin d → Circle) k => c k (θ k)) θ
      (ContinuousLinearMap.pi fun k => (A k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => EuclideanSpace ℝ (Fin 1))
          k)) := by
  have h0 : ContinuousAt (fun (θ : Fin d → Circle) k => c k (θ k)) θ :=
    continuousAt_pi.2 fun k =>
      ContinuousAt.comp (g := c k) (f := fun θ : Fin d → Circle => θ k) (hc k).1
        (continuous_apply k).continuousAt
  have h1 : ∀ k, HasFDerivAt (writtenInExtChartAt (𝓡 1) 𝓘(ℝ, ℂ) (θ k) (c k)) (A k)
      (extChartAt (𝓡 1) (θ k) (θ k)) := fun k =>
    hasFDerivWithinAt_univ.1 (ModelWithCorners.range_eq_univ (𝓡 1) ▸ (hc k).2)
  have h2 : HasFDerivAt (fun (z : Fin d → EuclideanSpace ℝ (Fin 1)) k =>
        writtenInExtChartAt (𝓡 1) 𝓘(ℝ, ℂ) (θ k) (c k) (z k))
      (ContinuousLinearMap.pi fun k => (A k).comp
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => EuclideanSpace ℝ (Fin 1)) k))
      fun k => extChartAt (𝓡 1) (θ k) (θ k) :=
    hasFDerivAt_pi.2 fun k =>
      HasFDerivAt.comp (f := fun z : Fin d → EuclideanSpace ℝ (Fin 1) => z k)
        (fun k => extChartAt (𝓡 1) (θ k) (θ k)) (h1 k) (hasFDerivAt_apply k _)
  exact ⟨h0, h2.hasFDerivWithinAt⟩

end Product

/-! ### The torus in the symmetric product of a Riemann surface -/

variable [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]

/-- The quotient map onto the symmetric product of a Riemann surface is smooth for the underlying
real structures. -/
theorem contMDiff_mk_real :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ) ∞
      (mk : (Fin d → S) → SymmetricProductSpace S d) := by
  intro p
  refine contMDiffAt_iff.2 ⟨mk.continuous.continuousAt, ?_⟩
  suffices h : ContDiffAt ℂ ω
      (writtenInExtChartAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ) p
        (mk : (Fin d → S) → SymmetricProductSpace S d)) fun k => chartAt ℂ (p k) (p k) from
    ((h.restrict_scalars ℝ).of_le le_top).contDiffWithinAt
  rw [writtenInExtChartAt_mk]
  obtain ⟨hφ, hsrc⟩ := Classical.choose_spec (exists_mem_maximalAtlas_forall_mem_source (mk p))
  set φ := Classical.choose (exists_mem_maximalAtlas_forall_mem_source (mk p))
  refine contDiffAt_pi.2 fun i => ?_
  simp only [coefficients_mk]
  refine Polynomial.contDiffAt_coeff_prod _ _ (fun k _ m => ?_) _
  simp only [coeff_sub, coeff_X, coeff_C]
  refine contDiffAt_const.sub ?_
  by_cases hm : m = 0
  · simp only [hm, if_true]
    have hcomp := (contDiffGroupoid ω 𝓘(ℂ)).compatible_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) (p k)) hφ
    rw [contDiffGroupoid, mem_groupoid_of_pregroupoid] at hcomp
    have h1 : ContDiffOn ℂ ω (φ ∘ (chartAt ℂ (p k)).symm)
        ((chartAt ℂ (p k)).symm ≫ₕ φ).source := by
      simpa [contDiffPregroupoid, Function.comp_def] using hcomp.1
    have hmem : chartAt ℂ (p k) (p k) ∈ ((chartAt ℂ (p k)).symm ≫ₕ φ).source := by
      refine ⟨(chartAt ℂ (p k)).map_source (mem_chart_source ℂ (p k)), ?_⟩
      show (chartAt ℂ (p k)).symm (chartAt ℂ (p k) (p k)) ∈ φ.source
      rw [(chartAt ℂ (p k)).left_inv (mem_chart_source ℂ (p k))]
      exact hsrc (p k) (mem_points_mk.2 ⟨k, rfl⟩)
    exact ContDiffAt.comp (g := φ ∘ (chartAt ℂ (p k)).symm) (f := fun z : Fin d → ℂ => z k) _
      (h1.contDiffAt (((chartAt ℂ (p k)).symm ≫ₕ φ).open_source.mem_nhds hmem))
      (contDiffAt_apply (𝕜 := ℂ) (E := ℂ) k _)
  · simp only [hm, if_false]
    exact contDiffAt_const

/-- Smooth circles on a Riemann surface give a smooth map of the torus into the symmetric
product. -/
theorem contMDiff_mk_circles {c : Fin d → Circle → S}
    (hc : ∀ k, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k)) :
    ContMDiff (ModelWithCorners.pi fun _ : Fin d => 𝓡 1) 𝓘(ℝ, Fin d → ℂ) ∞
      fun θ : Fin d → Circle => (mk fun k => c k (θ k) : SymmetricProductSpace S d) :=
  contMDiff_mk_real.comp (contMDiff_pi_circles hc)

/-- The torus of a family of pairwise disjoint smoothly embedded circles on a Riemann surface is
totally real in the symmetric product: its parametrisation by the product of the circles has an
injective derivative, whose range has dimension `d` and contains no complex line. -/
theorem exists_hasMFDerivAt_mk_circles_isTotallyReal {c : Fin d → Circle → S}
    (hc : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
    (hdis : Pairwise fun i j => Disjoint (range (c i)) (range (c j))) (θ : Fin d → Circle) :
    ∃ A : (Fin d → EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin d → ℂ),
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓡 1) 𝓘(ℝ, Fin d → ℂ)
        (fun θ : Fin d → Circle => (mk fun k => c k (θ k) : SymmetricProductSpace S d)) θ A ∧
      Injective A ∧ FloerAnalysis.IsTotallyReal A.range := by
  have : IsManifold (𝓡 1) ∞ Circle := IsManifold.of_le (n := ω) le_top
  have hd : ∀ k, HasMFDerivAt (𝓡 1) 𝓘(ℝ, ℂ) (c k) (θ k) (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (c k) (θ k)) :=
    fun k => ((hc k).contMDiff.mdifferentiable (by simp) (θ k)).hasMFDerivAt
  have hi : ∀ k, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℂ) (c k) (θ k)) := fun k =>
    (hc k).isImmersion.injective_mfderiv (by simp) (θ k)
  have hp : Injective fun k => c k (θ k) := fun i j hij => by
    by_contra hne
    exact disjoint_left.1 (hdis hne) ⟨θ i, rfl⟩ ⟨θ j, hij.symm⟩
  have hmk := (mdifferentiable_mk (S := S) (d := d) fun k => c k (θ k)).hasMFDerivAt
  set D : (Fin d → ℂ) →L[ℂ] (Fin d → ℂ) :=
    mfderiv (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℂ)) 𝓘(ℂ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) fun k => c k (θ k)
  have hD : Injective D := (bijective_mfderiv_mk hp).1
  have hmk' : HasMFDerivAt (ModelWithCorners.pi fun _ : Fin d => 𝓘(ℝ, ℂ)) 𝓘(ℝ, Fin d → ℂ)
      (mk : (Fin d → S) → SymmetricProductSpace S d) (fun k => c k (θ k))
      (D.restrictScalars ℝ) := ⟨hmk.1, hmk.2.restrictScalars ℝ⟩
  refine ⟨_, hmk'.comp θ (hasMFDerivAt_pi_circles hd), ?_, ?_⟩
  · exact hD.comp fun v v' h => funext fun k => hi k (congrFun h k)
  · exact FloerAnalysis.isTotallyReal_range_of_eq_comp (by simp) hi hD fun v => rfl

end SymmetricProductSpace

namespace FloerAnalysis.PointedDiagram

variable (D : PointedDiagram) (θ : Fin D.d → Circle)

/-- The torus `T_α` of a pointed Heegaard diagram is totally real in the symmetric product of its
surface. -/
theorem exists_hasMFDerivAt_lower_isTotallyReal :
    ∃ A : (Fin D.d → EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin D.d → ℂ),
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin D.d => 𝓡 1) 𝓘(ℝ, Fin D.d → ℂ)
        (fun θ : Fin D.d → Circle => SymmetricProductSpace.mk fun k => D.lower k (θ k)) θ A ∧
      Injective A ∧ IsTotallyReal A.range :=
  SymmetricProductSpace.exists_hasMFDerivAt_mk_circles_isTotallyReal D.lower_isSmoothEmbedding
    D.lower_disjoint θ

/-- The torus `T_β` of a pointed Heegaard diagram is totally real in the symmetric product of its
surface. -/
theorem exists_hasMFDerivAt_upper_isTotallyReal :
    ∃ A : (Fin D.d → EuclideanSpace ℝ (Fin 1)) →L[ℝ] (Fin D.d → ℂ),
      HasMFDerivAt (ModelWithCorners.pi fun _ : Fin D.d => 𝓡 1) 𝓘(ℝ, Fin D.d → ℂ)
        (fun θ : Fin D.d → Circle => SymmetricProductSpace.mk fun k => D.upper k (θ k)) θ A ∧
      Injective A ∧ IsTotallyReal A.range :=
  SymmetricProductSpace.exists_hasMFDerivAt_mk_circles_isTotallyReal D.upper_isSmoothEmbedding
    D.upper_disjoint θ

end FloerAnalysis.PointedDiagram
