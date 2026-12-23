/-
The pairing of a periodic domain with a Spin^c structure is a value of the first Chern class.
-/
import Canon.Lemmas.ComplementaryLemmas.Springer.SphereMaps
import Canon.Lemmas.FloerAnalysis.Orientation.Torsor.Proofs.Duality
import Canon.Lemmas.FloerAnalysis.SpinAdmissible.ChernExists
import Canon.Lemmas.HeegaardFloer.DomainClass.Unique
import Canon.Lemmas.FurtherNotions.DirectionClass.Closed

/-!
# The pairing with the first Chern class and the class of a periodic domain

Let `φ` be a periodic domain of a pointed Heegaard diagram of a closed oriented three-manifold and
let `s` be the `Spin^c` structure of a vector field `u`.  In Ozsváth and Szabó, *Holomorphic disks
and topological invariants for closed three-manifolds*, Sections 2.5 and 2.6, the class `H(φ)` is
that of the domain capped by attaching discs, and `c₁(s)` is the difference of `s` and its
conjugate, that is `n^* μ - (-n)^* μ` for the direction `n` of `u` in a positive frame and the
generator `μ` of the second cohomology of the sphere.  The value of `c₁(s)` on `H(φ)` is the number
of `HeegaardFloer.HasChernPairing`.

## Main results

* `HeegaardFloer.hasChernPairing_iff_cappedDomain`: the last statement.
-/

open CategoryTheory Simplicial Opposite Set SingularSimplex AlgebraicTopology Manifold3
open Manifold HeegaardFloer.HasChernPairing FloerAnalysis.SpinAdmissible Metric
open scoped Manifold ContDiff

noncomputable section

namespace HeegaardFloer

/-- A cocycle of the two-sphere takes opposite values on the images of a cycle under a map and
under its composite with the antipode. -/
theorem linearCombination_singularCochainMap_neg {X : Type} [TopologicalSpace X]
    (n : C(X, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {μ : singularCochain (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hμ : singularCoboundary ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2 μ = 0)
    {z : singularChain X 2} (hz : singularChainBoundary X 2 z = 0) :
    Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 2 (-n) μ) z =
      -Finsupp.linearCombination ℤ (singularCochainMap ℤ ℤ 2 n μ) z := by
  let φ := (singularHomologyFunctor (ModuleCat.{0} ℤ) 2).mapIso
    (ULift.moduleEquiv (R := ℤ) (M := ℤ)).toModuleIso
  let x := cycleClass ℤ (singularChainComplexB ℤ X) 2
    ((singularChainLinearEquivFinsupp ℤ X 2).symm z)
  have h1 : ∀ f : C(X, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1),
      (TopCat.singularHomology ℤ 2).map (TopCat.ofHom f) (φ.hom.app _ x) =
        φ.hom.app _ ((HomologicalComplex.homologyMap (singularChainMap ℤ f) 2).hom x) := fun f =>
    (congrArg (fun ψ => ψ x) (φ.hom.naturality (TopCat.ofHom f))).symm
  have h2 := ComplementaryLemmas.Springer.map_sphere_of_ne n (-n)
    (fun y hy => ne_neg_of_mem_unit_sphere ℝ (n y) hy) (φ.hom.app _ x)
  have h3 : (HomologicalComplex.homologyMap (singularChainMap ℤ (-n)) 2).hom x =
      -(HomologicalComplex.homologyMap (singularChainMap ℤ n) 2).hom x :=
    (φ.app (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))).toLinearEquiv.injective
      ((h1 (-n)).symm.trans (h2.trans ((congrArg Neg.neg (h1 n)).trans (map_neg _ _).symm)))
  have h4 : ∀ f : C(X, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1), singularChainBoundary _ 2
      (singularChainPush 2 f z) = 0 := fun f => by
    rw [singularChainBoundary_singularChainPush, hz, map_zero]
  rw [homologyMap_cycleClass_symm _ _ hz, homologyMap_cycleClass_symm _ _ hz] at h3
  have h5 := (congrArg (singularCohomologyB.kronecker ℤ _ ℤ 2 (Submodule.Quotient.mk ⟨μ, hμ⟩))
    h3).trans (map_neg _ _)
  rw [kronecker_mk_cycleClass_symm _ _ (h4 _), kronecker_mk_cycleClass_symm _ _ (h4 _)] at h5
  rw [linearCombination_singularCochainMap_eq, linearCombination_singularCochainMap_eq]
  exact h5

/-- The turns of a map to the circle are its cochain relative to the argument. -/
theorem isLiftCochain_factorCochain {X : Type} [TopologicalSpace X] {θ : X → ℂ} (hθ : Continuous θ)
    (h1 : ∀ x, ‖θ x‖ = 1) : IsLiftCochain θ (fun x => Complex.arg (θ x) / (2 * Real.pi))
      (SpinorCocycle.factorCochain θ) := fun σ F hF => by
  have h0 : ∀ x, θ x ≠ 0 := fun x h => by simpa [h] using h1 x
  have : PreconnectedSpace (stdSimplex ℝ (Fin 2)) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 2)).isPreconnected
  rw [SpinorCocycle.cast_factorCochain (hθ.comp (toMap σ).continuous) fun t => h0 _,
    SpinorCocycle.logTurn_eq (f := θ ∘ toMap σ)
      (l := fun t => ((2 * Real.pi * F t : ℝ) : ℂ) * Complex.I) (by fun_prop)
      fun t => (Circle.coe_exp _).symm.trans (hF t).symm]
  simp only [Complex.im_ofReal_mul, Complex.I_im, mul_one]
  field_simp
  ring

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {g : ℕ} {H₁ H₂ : Set M}
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α β : Fin g → Circle → M} {w : Fin 1 → M}
  {φ : M → ℤ}

/-- **The pairing is the value of the first Chern class on the capped domain.**  Let `φ` be a
periodic domain of a pointed Heegaard diagram.  The surface is oriented as the boundary of `H₁`: the
part `m₁` in `H₁` of a fundamental cycle of the manifold has a fundamental cycle of the surface as
its boundary.  The chain `c` of the surface has the multiplicity `φ p` at every point `p` off the
circles, and the chains `d₁` and `d₂` on attaching discs close it, so `H(φ)` is the class of the
cycle `c + d₁ + d₂`.  The map `n` to the sphere is the direction of the vector field `u` in a
positive frame `e`, and `μ` has the value one on the fundamental class of the sphere, so
`n^* μ - (-n)^* μ` is the difference of the `Spin^c` structure `s` of `u` and its conjugate, which
is `c₁(s)`.  Then `⟨c₁(s), H(φ)⟩ = k` holds exactly when `k` is the value of this class on this
cycle. -/
theorem hasChernPairing_iff_cappedDomain
    (hD : IsPointedHeegaardDiagram g 1 H₁ H₂ α β w)
    (hφ : IsPeriodicDomain (H₁ ∩ H₂) (circleSet α) (circleSet β) (range w) φ)
    {m₁ m₂ : singularChain M 3} (hm₁ : m₁ ∈ singularChainsIn M H₁ 3)
    (hm₂ : m₂ ∈ singularChainsIn M H₂ 3) (hm : IsFundamentalCycle o (m₁ + m₂))
    {c d₁ d₂ : singularChain M 2} (hc : c ∈ singularChainsIn M (H₁ ∩ H₂) 2)
    (hcφ : ∀ p ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β),
      ∃ v ∈ singularChainsIn M (H₁ ∩ H₂) 3, ∃ r ∈ singularChainsIn M ((H₁ ∩ H₂) \ {p}) 2,
        c = φ p • singularChainBoundary M 3 m₁ + singularChainBoundary M 3 v + r)
    {F₁ F₂ : Fin g → closedBall (0 : ℂ) 1 → M} (hF₁ : IsDiscSystem H₁ H₂ α F₁)
    (hF₂ : IsDiscSystem H₂ H₁ β F₂) (hd₁ : d₁ ∈ singularChainsIn M (⋃ i, range (F₁ i)) 2)
    (hd₂ : d₂ ∈ singularChainsIn M (⋃ i, range (F₂ i)) 2)
    (h₀ : singularChainBoundary M 2 (c + d₁ + d₂) = 0)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace (𝓡 3) x} (hu : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) u)
    (hus : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M)))
    {n : C(M, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)}
    (hn : ∀ x, ∃ r : ℝ, 0 < r ∧ u x = r • ∑ i, (n x : EuclideanSpace ℝ (Fin 3)) i • e i x)
    {μ : singularCochain (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hμ : singularCoboundary ℤ (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2 μ = 0)
    (hμ₁ : ∀ ζ, IsFundamentalCycle (sphereOrientation 2) ζ → Finsupp.linearCombination ℤ μ ζ = 1)
    {k : ℤ} :
    HasChernPairing o H₁ H₂ α β φ (VectorFieldClass.mk u hu) k ↔
      k = Finsupp.linearCombination ℤ
        (singularCochainMap ℤ ℤ 2 n μ - singularCochainMap ℤ ℤ 2 (-n) μ) (c + d₁ + d₂) := by
  obtain ⟨θ₀, hθ₀⟩ := FloerAnalysis.Orientation.exists_isDual_of_isPeriodicDomain o hD hφ
  obtain ⟨θ, hθ, hθ1, hdual⟩ := exists_contMDiff_isDual
    (continuous_subtype_val.comp θ₀.continuous) (fun x => Circle.norm_coe _) hθ₀
  obtain ⟨k₀, hk₀⟩ := exists_int_two_mul_degree o he ho hθ hθ1 hus hu.2.1
  have hC : HasChernPairing o H₁ H₂ α β φ (VectorFieldClass.mk u hu) k₀ :=
    ⟨e, he, u, hu, θ, ho, rfl, hus, hθ, hθ1, hdual, hk₀⟩
  suffices hval : k₀ = Finsupp.linearCombination ℤ
      (singularCochainMap ℤ ℤ 2 n μ - singularCochainMap ℤ ℤ 2 (-n) μ) (c + d₁ + d₂) by
    exact ⟨fun h => (hasChernPairing_unique hD h hC).trans hval, fun h => by rwa [h, ← hval]⟩
  -- the class of the domain is the cap product with the turns of the dual map
  have hf : ∀ x, θ x = Circle.exp (2 * Real.pi * (Complex.arg (θ x) / (2 * Real.pi))) := fun x => by
    rw [mul_div_cancel₀ _ (by positivity : (2 : ℝ) * Real.pi ≠ 0)]
    exact (congrArg Subtype.val (Circle.exp_arg ⟨θ x, mem_sphere_zero_iff_norm.2 (hθ1 x)⟩)).symm
  have ha := isLiftCochain_factorCochain hθ.continuous hθ1
  have hm₀ := IsFundamentalCycle.boundary_eq_zero hm
  have hh : IsDomainClass o H₁ H₂ α β φ (cycleClass ℤ (singularChainComplexB ℤ M) 2
      ((singularChainLinearEquivFinsupp ℤ M 2).symm (c + d₁ + d₂))) :=
    ⟨F₁, F₂, m₁, m₂, c, d₁, d₂, hF₁, hF₂, hm₁, hm₂, hm, hc, fun p hp => by
      obtain ⟨v, hv, r, hr, h⟩ := hcφ p hp
      exact ⟨v, hv, r, hr, by rw [h]; abel⟩, hd₁, hd₂, h₀, rfl⟩
  obtain ⟨v, hv⟩ := (cycleClass_symm_eq_iff _ _ h₀ (singularChainBoundary_capChain_eq_zero 2 1 3 rfl
    _ (ha.singularCoboundary_eq_zero hθ.continuous hθ1) _ hm₀)).1
    (hh.eq_cycleClass_capChain hD hθ.continuous hdual hf ha hm)
  -- the direction
  obtain rfl : n = FurtherNotions.DirectionClass.directionMap he hus.continuous hu.2.1 := by
    refine ContinuousMap.ext fun x => Subtype.ext (WithLp.ofLp_injective 2 ?_)
    obtain ⟨r, hr, hx⟩ := hn x
    have hc : ∀ i, he.coeff i x (u x) = r * (n x : EuclideanSpace ℝ (Fin 3)) i := fun i => by
      rw [hx, map_smul, he.coeff_sum_smul (mem_univ x), smul_eq_mul]
    have h1 : ∑ i, (n x : EuclideanSpace ℝ (Fin 3)) i ^ 2 = 1 := by
      rw [← EuclideanSpace.real_norm_sq_eq, norm_eq_of_mem_sphere, one_pow]
    rw [FurtherNotions.DirectionClass.ofLp_directionMap, SeibergWitten.direction]
    simp only [hc, mul_pow, ← Finset.mul_sum, h1, mul_one, Real.sqrt_sq hr.le]
    exact funext fun i => (inv_mul_cancel_left₀ hr.ne' _).symm
  have hd := FurtherNotions.DirectionClass.degree_eq_linearCombination_capChain he hus hu.2.1
    (FurtherNotions.DirectionClass.hasSmoothCycle hm) hm₀ (φ := ⟨μ, hμ⟩) (fun ζ hζ => ?_) hθ hθ1
    (b := SpinorCocycle.factorCochain θ) (by rw [sub_self]; exact Submodule.zero_mem _)
  · rw [linearCombination_sub_fun, linearCombination_singularCochainMap_neg _ hμ h₀,
      sub_neg_eq_add, ← two_mul]
    apply Int.cast_injective (α := ℝ)
    rw [hk₀, hd, Int.cast_mul, Int.cast_ofNat, ← sub_eq_zero, ← mul_sub, ← Int.cast_sub, ← map_sub,
      ← neg_sub, ← hv, map_neg, ← linearCombination_singularCoboundary_eq (R := ℤ),
      ← singularCochainMap_singularCoboundary, hμ, map_zero]
    simp
  · rw [kronecker_mk_cycleClass_symm _ _ (IsFundamentalCycle.boundary_eq_zero hζ)]
    exact hμ₁ ζ hζ

end HeegaardFloer
