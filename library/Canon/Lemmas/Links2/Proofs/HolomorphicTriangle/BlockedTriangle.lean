import Canon.Lemmas.FloerApplications.Signs.Triangle.BlockedCount
import Canon.Published2.HatTriangle

/-!
# The triangle map of a marked move

`FarFloer.Signs.blockedTriangleMap` counts the holomorphic triangles of index zero through a fixed
generator `θ` of the middle pair that avoid the basepoints and a finite set of further points. It is
the official hat triangle map at the tensor products with `θ`, where all these points are
basepoints.

## Main results

* `Published2.Links.HolomorphicTriangle.isBlockedTriangle_iff`: the same classes are counted.
* `Published2.Links.HolomorphicTriangle.blockedTriangleMap_eq`: the maps agree.
-/

open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence
open scoped Manifold ContDiff TensorProduct

namespace Published2.Links.HolomorphicTriangle

variable {D : PointedDiagram} {z : Finset D.Surface} {a b c : Fin D.d → Circle → D.Surface}

variable (z) in
/-- The basepoints of the diagram and the further points `z`. -/
noncomputable def markedPoints : Fin (D.k + z.card) → D.Surface :=
  Fin.append D.w fun i => z.equivFin.symm i

/-- **The classes of triangles that are counted** are the official ones. -/
theorem isBlockedTriangle_iff {x θ v : SymmetricProductSpace D.Surface D.d}
    (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x θ v) :
    FarFloer.Signs.IsBlockedTriangle D z a b c ψ ↔ HatTriangle.IsHatClass (range ∘ a) (range ∘ b)
      (range ∘ c) (markedPoints z) ψ := by
  refine and_comm.trans (and_congr_left fun _ => Iff.symm ?_)
  rw [IsWFreeTriangle, Fin.forall_fin_add]
  simp only [markedPoints, Fin.append_left, Fin.append_right]
  refine and_congr_right fun _ => ⟨fun h p hp => ?_, fun h i => h _ (z.equivFin.symm i).2⟩
  simpa using h (z.equivFin ⟨p, hp⟩)

variable
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ a)) (torus (range ∘ b))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ b)) (torus (range ∘ c))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ a)) (torus (range ∘ c))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {G : Set ↥(torus (range ∘ a) ∩ torus (range ∘ b))}

/-- **The triangle map** through a generator `θ` is the official hat triangle map at the tensor
products with `θ`. -/
theorem blockedTriangleMap_eq (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G)
    (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
    (θ : ↥(torus (range ∘ b) ∩ torus (range ∘ c)))
    (f : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) →₀ ℤ) :
    FarFloer.Signs.blockedTriangleMap z o K θ f =
      HatTriangle.hatTriangleMap ℤ o (markedPoints z) K (f ⊗ₜ[ℤ] Finsupp.single θ 1) := by
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, TensorProduct.add_tmul, map_add, hf, hg]
  | single x r =>
    refine (Finsupp.linearCombination_single ..).trans <| Eq.symm <|
      (congrArg (Finsupp.linearCombination ℤ _)
        (finsuppTensorFinsupp'_single_tmul_single ..)).trans ?_
    rw [mul_one, Finsupp.linearCombination_single]
    exact congrArg (r • ·) <| finsum_congr fun v => congrArg (fun P =>
      Finsupp.single v (o.signedCount K x θ v P)) (funext fun ψ =>
        propext (isBlockedTriangle_iff ψ).symm)

end Published2.Links.HolomorphicTriangle
