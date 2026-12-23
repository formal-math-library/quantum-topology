/-
The radical of the intersection form on second homology.
-/
import Canon.Lemmas.FurtherTheory.DefiniteForm.IntegralForm
import Canon.Lemmas.Manifold.CircleValuedRealisation
import Canon.Lemmas.Manifold.HomologyIntersectionForm
import Canon.Lemmas.RelativeCohomology.EvalChain

/-!
# Classes of infinite order and the intersection form

Let `X` be a compact oriented four-manifold for which `H²(X, ∂X; ℚ) → H²(X; ℚ)` is onto, as when the
boundary is a rational homology sphere.  Then the radical of the intersection form on `H₂(X; ℤ)`
consists of torsion classes.

## Main results

* `FurtherTheory.exists_apply_ne_zero_of_surjective`.
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology Manifold.IsHomologyIntersectionForm

noncomputable section

namespace FurtherTheory

/-- Let a multiple of the rational class of an integral cocycle `ψ` be the image of an integral
relative cocycle `β`.  Then `β` takes on every homology class that multiple of the value of `ψ`. -/
theorem singularCocycleEval_eq_of_relativeToAbsolute {X : Type} [TopologicalSpace X] {S : Set X}
    {k n : ℕ} {β : relativeCocycles ℤ X ℤ S k} {ψ : relativeCocycles ℤ X ℤ (∅ : Set X) k}
    (h : relativeToAbsolute ℚ X ℚ S k (Submodule.Quotient.mk (rationalCocycle β)) =
      (n : ℚ) • Submodule.Quotient.mk (rationalCocycle ψ)) (x) :
    singularCocycleEval ℤ k ⟨β.1, β.2.2⟩ x = n * singularCocycleEval ℤ k ⟨ψ.1, ψ.2.2⟩ x := by
  obtain ⟨⟨w, hw'⟩, rfl⟩ := intCycleClass_surjective x
  have hw : singularChainBoundary X k w = 0 :=
    singularChainBoundary_eq_zero_of_mem_relativeCycles_empty ⟨w, hw'⟩
  refine (kronecker_mk_cycleClass_symm ⟨β.1, β.2.2⟩ w hw).trans
    (Eq.trans ?_ (congrArg ((n : ℤ) * ·) (kronecker_mk_cycleClass_symm ⟨ψ.1, ψ.2.2⟩ w hw)).symm)
  have h1 := congrArg (relativeCohomology.evalChain ℚ ℚ w (mem_relativeCycles.1 hw')) h
  rw [relativeToAbsolute, relativeCohomology.map_mk, map_smul, relativeCohomology.evalChain_mk,
    relativeCohomology.evalChain_mk, linearCombination_rationalCocycle] at h1
  change Finsupp.linearCombination ℤ (singularCochainMap ℚ ℚ k (ContinuousMap.id X)
    (rationalCocycle β).1) w = _ at h1
  rw [singularCochainMap_id, LinearMap.id_apply, linearCombination_rationalCocycle,
    smul_eq_mul] at h1
  exact_mod_cast h1

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  {oX : Manifold.Orientation (𝓡∂ 4) X}

/-- **The radical is torsion.**  When all classes of `H²(X; ℚ)` come from relative classes, every
class of infinite order of `H₂(X; ℤ)` has a nonzero intersection number with some class. -/
theorem exists_apply_ne_zero_of_surjective {Q : LinearMap.BilinForm ℤ (((singularHomologyFunctor
      (ModuleCat.{0} ℤ) 2).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X))}
    (hQ : Manifold.IsHomologyIntersectionForm oX Q)
    (h : Function.Surjective (relativeToAbsolute ℚ X ℚ ((𝓡∂ 4).boundary X) 2)) {x}
    (hx : ¬ IsOfFinAddOrder x) : ∃ y, Q x y ≠ 0 := by
  obtain ⟨⟨N, hN⟩, N', hN'⟩ := exists_isHomologyFinite_boundary X
  have hfin : @Module.Finite ℤ (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) _ _ (AddCommGroup.toIntModule _) := by
    convert hN.1 2
    exact Subsingleton.elim _ _
  obtain ⟨g, hg⟩ : ∃ g : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 2).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ, g x ≠ 0 := by
    by_contra! hall
    exact hx ((AddCommGroup.mem_torsion x).1 (AddCommGroup.mem_torsion_of_forall_eq_zero hall))
  obtain ⟨ψ, hψ⟩ := exists_singularCocycleEval_eq g.toIntLinear
  obtain ⟨a, ha⟩ := h (Submodule.Quotient.mk (rationalCocycle
    ⟨ψ.1, mem_relativeCochains_iff_forall.2 fun σ hσ => (hσ (stdSimplex.vertex 0)).elim, ψ.2⟩))
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨n, β, hn, hβ⟩ := exists_smul_mk_eq_rationalCocycle hN hN' φ
  obtain ⟨⟨μ, hμ, hsurj⟩, hval⟩ := id hQ
  obtain ⟨γ, hγ⟩ := hsurj x
  obtain ⟨y, hy⟩ := exists_isCapClass β.2 hμ.2.1
  refine ⟨y, fun h0 => ?_⟩
  rw [hQ.apply_comm, hval μ β γ y x hμ hy hγ, hγ.eq_singularCocycleEval ⟨β.1, β.2.2⟩,
    singularCocycleEval_eq_of_relativeToAbsolute (n := n) (by
      rw [← hβ, (isLinearMap_relativeToAbsolute ℚ ℚ _ 2).map_smul, ha])] at h0
  refine mul_ne_zero (by norm_num) (mul_ne_zero (Nat.cast_ne_zero.2 hn) ?_) h0
  exact (LinearMap.congr_fun hψ x).trans_ne hg

end FurtherTheory

end
