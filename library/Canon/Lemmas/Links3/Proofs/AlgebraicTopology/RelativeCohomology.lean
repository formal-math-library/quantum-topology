import Canon.Bridge.Proofs.Spin.Signature
import Canon.Lemmas.SharedLemmasB.RelativeSingularCohomology
import Canon.Lemmas.FurtherTheory.RhoInvariant.OrdinarySignature
import Canon.Other.Proofs.Manifold.RelativeCohomology

/-!
# Relative cochains and the signature of a four-manifold

The cochains of a pair, the coboundaries of degree one and the real cocycles of degree two are
the official ones, read on continuous maps from the standard simplex instead of the singular
simplicial set. The signature of a compact oriented four-manifold with boundary, read on a space
of relative cocycles, is the official signature.
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite

noncomputable section

namespace Published3.Links.RelativeCohomology

variable {X : Type} [TopologicalSpace X] {A : Type} [AddCommGroup A] {s : Set X} {n : ℕ}

/-- Cochains on continuous maps from the standard simplex as cochains on the singular simplicial
set. -/
def cochainEquiv (X : Type) [TopologicalSpace X] (A : Type) [AddCommGroup A] (n : ℕ) :
    (Canon.SingularSimplex X n → A) ≃+ ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → A) where
  toFun f σ := f (SingularSimplex.toMap σ)
  invFun f σ := f (SingularSimplex.ofMap σ)
  map_add' _ _ := rfl
  left_inv f := funext fun σ => congrArg f (SingularSimplex.toMap_ofMap σ)
  right_inv f := funext fun σ => congrArg f (SingularSimplex.ofMap_toMap σ)

/-- The cochains that vanish on the simplices in `s` are the official relative cochains. -/
theorem mem_relativeCochains_iff (f : Canon.SingularSimplex X n → A) :
    f ∈ Canon.relativeCochains X A s n ↔
      cochainEquiv X A n f ∈ relativeSingularCochains ℤ A (TopCat.of X) {s} n := by
  rw [SharedLemmasB.relativeSingularCochains_eq, mem_relativeCochains_iff_forall]
  refine ⟨fun h σ hσ => h _ (Set.range_subset_iff.2 hσ), fun h σ hσ => ?_⟩
  have h' := h (SingularSimplex.ofMap σ) fun t => by
    rw [SingularSimplex.toMap_ofMap]
    exact hσ ⟨t, rfl⟩
  rwa [show cochainEquiv X A n f (SingularSimplex.ofMap σ) = f σ from
    congrArg f (SingularSimplex.toMap_ofMap σ)] at h'

/-- The coboundaries of cochains correspond. -/
theorem cochainEquiv_singularCoboundary (f : Canon.SingularSimplex X n → A) :
    cochainEquiv X A (n + 1) (Canon.singularCoboundary X A n f) =
      singularCoboundary ℤ X A n (cochainEquiv X A n f) := by
  funext τ
  obtain ⟨τ, rfl⟩ : ∃ σ, SingularSimplex.ofMap σ = τ := ⟨_, SingularSimplex.ofMap_toMap τ⟩
  rw [singularCoboundary_apply_eq_sum]
  simp only [cochainEquiv, AddEquiv.coe_mk, Equiv.coe_fn_mk, SingularSimplex.δ_ofMap,
    SingularSimplex.toMap_ofMap]
  rfl

/-- The coboundaries of the functions on points that vanish on `s` are the official relative
coboundaries of degree one. -/
theorem mem_relativeCoboundaries_iff (f : Canon.SingularSimplex X 1 → A) :
    f ∈ Canon.relativeCoboundaries X A s ↔
      cochainEquiv X A 1 f ∈ relativeSingularCoboundaries ℤ A (TopCat.of X) {s} 1 := by
  rw [SharedLemmasB.relativeSingularCoboundaries_eq, mem_relativeCoboundaries_succ_iff]
  simp only [← SharedLemmasB.relativeSingularCochains_eq]
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨_, (mem_relativeCochains_iff g).1 hg, (cochainEquiv_singularCoboundary g).symm⟩
  · rintro ⟨φ, hφ, h⟩
    obtain ⟨g, rfl⟩ := (cochainEquiv X A 0).surjective φ
    exact ⟨g, (mem_relativeCochains_iff g).2 hφ, (cochainEquiv X A 1).injective
      ((cochainEquiv_singularCoboundary g).trans h)⟩

/-- The real two-cocycles that vanish on the simplices in `s` are the official relative cocycles of
degree two. -/
theorem mem_relativeTwoCocycles_iff (f : Canon.SingularSimplex X 2 → ℝ) :
    f ∈ Canon.relativeTwoCocycles s ↔
      cochainEquiv X ℝ 2 f ∈ relativeSingularCocycles ℝ ℝ (TopCat.of X) {s} 2 := by
  rw [SharedLemmasB.relativeSingularCocycles_eq]
  exact (cochainOfOther_mem_relativeCocycles_iff f).symm

section Signature

open Module
open scoped Manifold ContDiff

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {W : Type} [TopologicalSpace W] [ChartedSpace H W]

/-- The signature of an oriented four-manifold whose real cohomology relative to the boundary has
finite dimension in degree two is the official one. -/
theorem hasSignature_iff [IsManifold J 1 W] (hE : finrank ℝ E = 4)
    [Module.Finite ℝ (relativeCohomology ℝ W ℝ (J.boundary W) 2)]
    (o : Canon.ManifoldOrientation J W) (k : ℤ) :
    Canon.HasSignature o k ↔ Manifold.IsSignature 1 (Manifold.Orientation.ofOther o) k := by
  rw [Manifold.isSignature_one_iff_other, Manifold.Orientation.toOther_ofOther]
  exact (and_iff_right hE).symm

/-- **The signature of a compact oriented four-manifold with boundary is the official one.** -/
theorem hasSignature_iff_of_compactSpace [ChartedSpace (EuclideanHalfSpace 4) W]
    [IsManifold (𝓡∂ 4) 1 W] [T2Space W] [CompactSpace W]
    (o : Canon.ManifoldOrientation (𝓡∂ 4) W) (k : ℤ) :
    Canon.HasSignature o k ↔ Manifold.IsSignature 1 (Manifold.Orientation.ofOther o) k := by
  have : SecondCountableTopology (EuclideanHalfSpace 4) :=
    inferInstanceAs (SecondCountableTopology {x : EuclideanSpace ℝ (Fin 4) // 0 ≤ x 0})
  have : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W
  have hfin := FurtherTheory.Rho.finiteDimensional_relativeCohomology_boundary
    (TopManifold.IsTopologicalManifold.of_chartedSpace (n := 4) (X := W)) 1
  rw [TopManifold.boundary_eq_modelBoundary] at hfin
  have := hfin
  exact hasSignature_iff (by simp) o k

end Signature

end Published3.Links.RelativeCohomology
