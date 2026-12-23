/-
The orbits of framed bordisms with frames, in the proofs and officially.
-/
import Canon.CobordismLow.Structured.Proofs.Mapping.FrameOrbits
import Canon.Published2.StructuredBordism.FramedOrbits

/-!
# The orbits of framed bordisms with frames

The proofs about field theories with a tangential structure use the diagram of the orbits of pairs
of a framed bordism and an orthonormal frame of a vector bundle.  It is the official diagram of the
orbits of framed bordisms with a point of a space, for the space of orthonormal frames.

## Main definitions and statements

* `Published2.Links.HigherBordism.frameOrbitsIso`: the isomorphism of the two diagrams.
* `Published2.Links.HigherBordism.frameOrbitsIso_mk`: it takes the orbit of a pair to its orbit.
-/

open CategoryTheory Opposite HigherBord HigherCat CobordismLow

noncomputable section

namespace Published2.Links.HigherBordism

variable {n : ℕ} {X : Type} [TopologicalSpace X] (E : X → Type)
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin n)) E)]
  [FiberBundle (EuclideanSpace ℝ (Fin n)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin n)) E]

/-- **Orbits of framed bordisms.**  The diagram of the orbits of pairs of a framed bordism and a
frame of the bundle `E` is isomorphic to the official diagram of orbits for the space of orthonormal
frames of `E`. -/
def frameOrbitsIso : frameOrbits E ≅ Functor.uncurry.obj
    (StructuredBordism.framedOrbits n n (Bundle.OrthonormalFrameB n E)) :=
  NatIso.ofComponents
    (fun d => NatIso.ofComponents
      (fun _ => (Quot.congrRight fun _ _ => exists_congr fun _ => eq_comm).toIso) (fun _ => by
        ext ⟨x⟩
        rfl)) (fun _ => by
      ext L ⟨x⟩
      rfl)

/-- The isomorphism takes the orbit of a framed bordism with a frame to the official orbit of the
same pair. -/
theorem frameOrbitsIso_mk {m : SegalGamma} {K : (Fin n → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordFrGamma n n).obj m).obj K).obj L)
    (β : C(ExtSimplex L.unop.len, Bundle.OrthonormalFrameB n E)) :
    ((frameOrbitsIso E).hom.app (m, K)).app L (Quot.mk _ (p, β)) =
      StructuredBordism.framedOrbits.mk p β :=
  rfl

end Published2.Links.HigherBordism

end
