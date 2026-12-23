/-
The 3-sphere with cone angle π along the zeros of a function, and along those of local equations.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.ConeCylinder

/-!
# The 3-sphere with a function which is an equation everywhere

A function on the 3-sphere and local equations which differ from it by factors without zeros give
the same orbifold with cone angle `π`.

## Main result

* `FurtherProofs.Orbifold.ConeManifold.exists_isLift_coneSphere`
-/

open scoped Manifold ContDiff
open Set Metric SingularInstanton Manifold

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- **The orbifold of a function** is that of equivalent local equations. -/
theorem ConeManifold.exists_isLift_coneSphere {ζ : SimpleFunction}
    {C : ConeStructure (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hC : ∀ k, ∀ x ∈ C.source k,
      IsConformalAt (𝓡 3) (C.equation k) (fun y => ζ.toFun (toQuaternion y)) x) :
    ∃ j : OpenPartialHomeomorph (ConeSphere ζ) (ConeManifold C), j.source = univ ∧
      j.target = univ ∧ ⇑j = (toConeSphere ζ).symm ∧
      ∀ x, ∃ e, OrbifoldSpace.IsLift (I := 𝓡 3) (I' := 𝓡 3) j x e := by
  have : Nonempty (ConeSphere ζ) := ⟨⟨1, by simp⟩⟩
  let i : OpenPartialHomeomorph (ConeSphere ζ) (ConeManifold C) :=
    (toConeSphere ζ).symm.toOpenPartialHomeomorph
  obtain ⟨j, h1, h2, h3, h4⟩ := exists_openPartialHomeomorph_of_injOn (I := 𝓡 3) (J := 𝓡 3)
    isOpen_univ (f := i) (toConeSphere ζ).symm.injective.injOn fun x _ => by
      obtain ⟨k, hk⟩ := C.exists_mem_source ((toConeSphere ζ).symm x)
      let y : Cover (𝓡 3) (ConeSphere ζ) := lift x
      have hx : ((toConeSphere ζ).symm ∘ DoubleCover.proj) y = (toConeSphere ζ).symm x :=
        congrArg (toConeSphere ζ).symm (proj_lift (I := 𝓡 3) x)
      obtain ⟨w, hw⟩ := (DoubleCover.isRootAt y).exists_of_isConformalAt
        (g := C.equation k) (by
          rw [hx]
          exact hC k _ hk)
      exact C.isLocalDiffeomorphAt DoubleCover.isFiniteQuotient.isSharp isSharp (j := i)
        (mem_univ x) (π := (toConeSphere ζ).symm) (π' := id) (fun _ _ => rfl) (injOn_id _)
        ⟨k, w, (congrArg (· ∈ C.source k) hx).mpr hk, hw⟩ (isCoverAt _) rfl rfl
  exact ⟨j, h1, h2.trans (image_univ_of_surjective (toConeSphere ζ).symm.surjective), h3,
    fun x => h4 x (h1 ▸ mem_univ x)⟩

end FurtherProofs.Orbifold
