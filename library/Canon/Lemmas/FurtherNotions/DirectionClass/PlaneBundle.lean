/-
Half the first Chern class of a spin-c structure and the first Chern class of its plane bundle.
-/
import Canon.Lemmas.FurtherNotions.DirectionClass.ChernClass
import Canon.Lemmas.FurtherNotions.DirectionClass.Generator
import Canon.Lemmas.SeibergWitten.PlaneField.Tangent

/-!
# Half the first Chern class of the plane bundle

Let `u` be a vector field without zeros on a closed oriented three-manifold. The determinant line
of its spin-c structure is the bundle of the planes orthogonal to `u`, oriented by `u` and the
manifold.

## Main results

* `FurtherNotions.DirectionClass.isHalfChernClass_iff_isChernClass`: an element of the first homology
  modulo torsion is half the first Chern class of the structure exactly when twice it is the
  Poincaré dual of the first Chern class of this bundle.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Manifold Module Set
open scoped ContDiff
open Bundle hiding projection

noncomputable section

namespace FurtherNotions.DirectionClass

/-- **Half the first Chern class of the plane bundle.**  Let `S` be the spin-c structure of a smooth
vector field `u` without zeros on a closed oriented three-manifold with a positive frame, and let
the complex line bundle `V` be the bundle of the planes transverse to `u`, oriented so that `u` and
the plane give the orientation of the manifold.  Let `y` be the Poincaré dual of the first Chern
class of `V`.  Then `c` is half the first Chern class of `S` exactly when `2 c = y`, modulo
torsion. -/
theorem isHalfChernClass_iff_isChernClass
    {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [Nonempty M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] [BoundarylessManifold (𝓡∂ 3) M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {e : Fin 3 → (x : M) → TangentSpace (𝓡∂ 3) x}
    (he : IsLocalFrameOn (𝓡∂ 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {u : (x : M) → TangentSpace (𝓡∂ 3) x}
    (hu : ContMDiff (𝓡∂ 3) ((𝓡∂ 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      fun x => (⟨x, u x⟩ : TangentBundle (𝓡∂ 3) M))
    (hr : SmoothEulerStructure.IsRelativeVectorField (𝓡∂ 3) u) (hu0 : ∀ x, u x ≠ 0)
    {F : Type} [NormedAddCommGroup F] [NormedSpace ℂ F] [FiniteDimensional ℂ F]
    (hF : finrank ℂ F = 1) {V : M → Type} [∀ x, AddCommGroup (V x)] [∀ x, Module ℂ (V x)]
    [∀ x, TopologicalSpace (V x)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℂ F V] {J : ∀ x, V x →ₗ[ℝ] TangentSpace (𝓡∂ 3) x}
    (hJ : Continuous fun v : TotalSpace F V => (⟨v.1, J v.1 v.2⟩ : TangentBundle (𝓡∂ 3) M))
    (hV : ∀ x (v : V x), v ≠ 0 → ∃ b : Basis (Fin 3) ℝ (TangentSpace (𝓡∂ 3) x),
      ⇑b = ![u x, J x v, J x (Complex.I • v)] ∧
        (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {C : singularCohomologyB ℤ M ℤ 2} (hC : IsChernClass F V 1 C)
    {z : singularChain M 3} (hz : IsFundamentalCycle o z)
    {y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hy : IsCapProduct (p := 1) (q := 2) C
      (cycleClass ℤ (singularChainComplexB ℤ M) 3 ((singularChainLinearEquivFinsupp ℤ M 3).symm z))
      y)
    (c : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) ⧸
      AddCommGroup.torsion (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M))) :
    SeibergWitten.IsHalfChernClass o (SmoothEulerStructure.mk u hr) c ↔
      2 • c = QuotientAddGroup.mk y := by
  obtain ⟨μ, hμ⟩ := exists_isSphereGenerator
  have hn (x : M) := SeibergWitten.PlaneField.exists_eq_smul_direction he (hu0 x)
  have h1 := hC.unique (SeibergWitten.PlaneField.isChernClass_one_tangent hF he ho
    (n := directionMap he hu.continuous hu0) hn hJ hV (c := μ) fun m ζ hm hζ => by
      rw [← hm] at hμ
      exact hμ.linearCombination_eq_one hζ)
  have h2 : SeibergWitten.PlaneField.antipode.comp (directionMap he hu.continuous hu0) =
      directionMap he hu.neg_section.continuous (fun x => neg_ne_zero.2 (hu0 x)) :=
    ContinuousMap.ext fun x => Subtype.ext (WithLp.ofLp_injective 2
      (SeibergWitten.direction_neg_field he u x).symm)
  rw [h2] at h1
  subst h1
  exact isHalfChernClass_iff_dual he ho hu hr hu0 hμ hz hy c

end FurtherNotions.DirectionClass
