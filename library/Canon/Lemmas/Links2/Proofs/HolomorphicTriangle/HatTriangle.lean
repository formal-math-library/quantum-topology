import Canon.Lemmas.FloerApplications.Based.Signs.HatTriangleMap
import Canon.Published2.HatTriangle

/-!
# The hat triangle map of a based multi-diagram

`FarFloer.Based.hatTriangleMap` counts the holomorphic triangles of index zero through a fixed
generator `θ` of the middle pair of a based multi-diagram. It is the official hat triangle map at
the tensor products with `θ`.

## Main results

* `Published2.Links.HolomorphicTriangle.isHatTriangle_iff`: the same classes are counted.
* `Published2.Links.HolomorphicTriangle.hatTriangleMap_eq`: the maps agree.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence
open scoped Manifold ContDiff TensorProduct

namespace Published2.Links.HolomorphicTriangle

variable {n : ℕ} {D : FarFloer.Based.MultiDiagram n} {i j l : Fin n}

/-- **The classes of triangles that are counted** are the official ones. -/
theorem isHatTriangle_iff {x θ v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))
      (torus (range ∘ D.curve l)) x θ v) :
    FarFloer.Based.IsHatTriangle D i j l ψ ↔ HatTriangle.IsHatClass (range ∘ D.curve i)
      (range ∘ D.curve j) (range ∘ D.curve l) D.w ψ :=
  Iff.rfl

variable
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set (D.Generator i j)}

/-- **The hat triangle map** through a generator `θ` is the official one at the tensor products with
`θ`. -/
theorem hatTriangleMap_eq (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (θ : D.Generator j l) (f : ↥(univ : Set (D.Generator i j)) →₀ ℤ) :
    Finsupp.domCongr (Equiv.Set.univ _) (FarFloer.Based.hatTriangleMap o K θ f) =
      HatTriangle.hatTriangleMap ℤ o D.w K
        (Finsupp.domCongr (Equiv.Set.univ _) f ⊗ₜ[ℤ] Finsupp.single θ 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, TensorProduct.add_tmul, map_add, hf, hg]
  | single x r =>
    have h : HatTriangle.hatTriangleMap ℤ o D.w K (Finsupp.single (x : D.Generator i j) r ⊗ₜ[ℤ]
        Finsupp.single θ 1) = r • ∑ᶠ v : D.Generator i l, Finsupp.single v (o.signedCount K x θ v
          (FarFloer.Based.IsHatTriangle D i j l)) := by
      refine (congrArg (Finsupp.linearCombination ℤ _)
        (finsuppTensorFinsupp'_single_tmul_single ..)).trans ?_
      rw [mul_one, Finsupp.linearCombination_single]
      rfl
    have h1 : Finsupp.domCongr (Equiv.Set.univ (D.Generator i j)) (Finsupp.single x r) =
        Finsupp.single (x : D.Generator i j) r := Finsupp.equivMapDomain_single _ _ _
    rw [h1, h, FarFloer.Based.hatTriangleMap, Finsupp.linearCombination_single, map_zsmul,
      AddEquiv.map_finsum]
    refine congrArg (r • ·) (finsum_eq_of_bijective _ (Equiv.Set.univ _).bijective fun v => ?_)
    exact Finsupp.equivMapDomain_single _ _ _

end Published2.Links.HolomorphicTriangle
