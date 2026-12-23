/-
Reduced singular cochains modulo two as cochains relative to the base point.
-/
import Canon.AlgebraicTopology.SingularHomology.Cohomology
import Canon.Other.Proofs.LinkHomology.Spectrum.ModTwoCohomology

/-!
# Reduced cohomology modulo two as relative cohomology

The proofs about the Khovanov spectrum compute the reduced cohomology of a based space modulo two
from the functions on singular simplices that vanish on the constant simplices at the base point.
Officially these are the singular cochains relative to the base point,
`AlgebraicTopology.relativeSingularCochains`.

## Main results

* `Published2.Links.SingularCohomology.cochainEquiv`: the cochains in the two forms.
* `Published2.Links.SingularCohomology.map_modTwoCoboundaries`: the coboundaries agree.
* `Published2.Links.SingularCohomology.map_modTwoCocycles`: so do the cocycles.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Canon.LinkHomology

noncomputable section

namespace Published2.Links.SingularCohomology

variable (X : Type) [TopologicalSpace X]

/-- Singular cochains modulo two in the two forms: functions of the continuous maps from a standard
simplex, and functions on the simplices of the singular set. -/
def cochainEquiv (n : ℕ) : (Canon.SingularSimplex X n → ZMod 2) ≃ₗ[ZMod 2]
    ((TopCat.toSSet.obj (TopCat.of X)) _⦋n⦌ → ZMod 2) :=
  LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌))

/-- The coboundary maps agree. -/
theorem cochainEquiv_modTwoCoboundary (n : ℕ) (f : Canon.SingularSimplex X n → ZMod 2) :
    cochainEquiv X (n + 1) (modTwoCoboundary X n f) =
      singularCochainCoboundary (ZMod 2) (ZMod 2) (TopCat.of X) n (cochainEquiv X n f) := by
  have h2 : ∀ (k : ℕ) (a : ZMod 2), (-1 : ℤ) ^ k • a = a := fun k a => by
    rcases neg_one_pow_eq_or ℤ k with h | h
    · rw [h, one_smul]
    · rw [h, neg_smul, one_smul, ZMod.neg_eq_self_mod_two]
  funext σ
  simp only [singularCochainCoboundary, LinearMap.smul_apply, LinearMap.sum_apply, Pi.smul_apply,
    Finset.sum_apply, h2]
  exact modTwoCoboundary_apply X f _

variable (x₀ : X)

/-- The cochains that vanish on the constant simplex are those relative to the point. -/
theorem map_basedCochains (n : ℕ) :
    (basedCochains X x₀ n).map (cochainEquiv X n).toLinearMap =
      relativeSingularCochains (ZMod 2) (ZMod 2) (TopCat.of X) {{x₀}} n := by
  ext f
  obtain ⟨f, rfl⟩ := (cochainEquiv X n).surjective f
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, mem_basedCochains]
  simp only [relativeSingularCochains, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.proj_apply,
    Set.mem_singleton_iff, exists_eq_left]
  constructor
  · intro h σ hσ
    refine (congrArg f (ContinuousMap.ext fun t => ?_)).trans h
    exact hσ ⟨t, rfl⟩
  · intro h
    refine (congrArg f (Equiv.apply_symm_apply ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)) _)).symm.trans
      (h (((TopCat.of X).toSSetObjEquiv (op ⦋n⦌)).symm (ContinuousMap.const _ x₀)) ?_)
    rintro _ ⟨t, rfl⟩
    rfl

/-- The reduced cocycles modulo two are the cocycles relative to the base point. -/
theorem map_modTwoCocycles (n : ℕ) :
    (modTwoCocycles X x₀ n).map (cochainEquiv X n).toLinearMap =
      relativeSingularCocycles (ZMod 2) (ZMod 2) (TopCat.of X) {{x₀}} n := by
  rw [modTwoCocycles, relativeSingularCocycles, Submodule.map_inf _ (cochainEquiv X n).injective,
    map_basedCochains]
  congr 1
  ext f
  obtain ⟨f, rfl⟩ := (cochainEquiv X n).surjective f
  rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, LinearMap.mem_ker, singularCocycles,
    LinearMap.mem_ker, ← cochainEquiv_modTwoCoboundary, LinearEquiv.map_eq_zero_iff]

/-- **The coboundaries agree.**  The reduced coboundaries modulo two of a space with a base point
are the coboundaries relative to this point, in every degree. -/
theorem map_modTwoCoboundaries (n : ℕ) :
    (modTwoCoboundaries X x₀ n).map (cochainEquiv X n).toLinearMap =
      relativeSingularCoboundaries (ZMod 2) (ZMod 2) (TopCat.of X) {{x₀}} n := by
  cases n with
  | zero => exact Submodule.map_bot _
  | succ n =>
    show ((basedCochains X x₀ n).map (modTwoCoboundary X n)).map _ =
      (relativeSingularCochains (ZMod 2) (ZMod 2) (TopCat.of X) {{x₀}} n).map _
    rw [← map_basedCochains, ← Submodule.map_comp, ← Submodule.map_comp]
    exact congrArg (Submodule.map · _) (LinearMap.ext (cochainEquiv_modTwoCoboundary X n))

/-- The reduced cohomology modulo two is the cohomology relative to the base point. -/
def reducedCohomologyEquiv (n : ℕ) : reducedCohomologyModTwo X x₀ n ≃ₗ[ZMod 2]
    relativeSingularCohomology (ZMod 2) (ZMod 2) (TopCat.of X) {{x₀}} n :=
  Submodule.Quotient.equiv _ _
    ((cochainEquiv X n).submoduleMap (modTwoCocycles X x₀ n) ≪≫ₗ
      LinearEquiv.ofEq _ _ (map_modTwoCocycles X x₀ n)) (by
    ext c
    obtain ⟨c, rfl⟩ := ((cochainEquiv X n).submoduleMap (modTwoCocycles X x₀ n) ≪≫ₗ
      LinearEquiv.ofEq _ _ (map_modTwoCocycles X x₀ n)).surjective c
    rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply, Submodule.mem_comap,
      Submodule.mem_comap, ← map_modTwoCoboundaries]
    exact (cochainEquiv X n).injective.mem_set_image.symm)

end Published2.Links.SingularCohomology
