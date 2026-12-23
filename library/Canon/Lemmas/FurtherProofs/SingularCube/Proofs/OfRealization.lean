/-
The reduced cube of a marked diagram, from the orbifold of all changes.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Proofs.ReducedCube
import Canon.Lemmas.FurtherProofs.SingularCube.RealizationEdges

/-!
# The reduced cube from the orbifold of all changes

Let the homology of the links of a cube be free on the labellings of the circles of a marked
diagram, and let the single changes induce Khovanov's maps, up to signs.  Then the numbers of
solutions on the orbifold of all changes give a reduced cube.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_reducedCube`
-/

open Diagram Finset Function GaugeAnalysis KhovanovB SingularInstanton

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {P : PD} {p : P.mirror.Edge} {X : SaddleCube (P.numCrossings + 1)}

/-- **The reduced cube from the orbifold of all changes.**  The first picture `1` is a resolution of
the diagram beside a Hopf link, and the picture `0` is the same without the marked circle. -/
theorem SaddleCube.Realization.exists_reducedCube (R : X.Realization 5)
    (φ : ∀ v, ((P.mirror.Circle (mirrorState v) → Bool) → ℤ) ≃+
      vertexHomology (fun v => (R.vertex v).boundary) 1 v)
    (φ' : ∀ v, (ReducedLabelling p v → ℤ) ≃+ vertexHomology (fun v => (R.vertex v).boundary) 0 v)
    (hφ : ∀ (u : Fin P.numCrossings → Fin 2) (i : Fin P.numCrossings), u i = 0 → ∀ F,
      R.IsEdge (embed (raise _ (Fin.cons 1 (update u i 1)))) (embed (raise _ (Fin.cons 1 u))) F →
        ∃ ε : ℤˣ, ∀ g, F (φ _ g) = (ε : ℤ) • φ u (edgeMap _ u i g))
    (hμ : ∀ v F, R.IsEdge (embed (raise _ (Fin.cons 1 v))) (embed (raise _ (Fin.cons 0 v))) F →
      ∃ ε : ℤˣ, ∀ g, F (φ v g) = (ε : ℤ) • φ' v fun y => g y.1)
    (h : Nonempty (R.vertex 0).Generator → ∃ f : ∀ v w, (R.vertex v).Chain →+ (R.vertex w).Chain,
      (∀ v, f v v = (-1 : ℤ) ^ (∑ k, (v k : ℕ)) • (R.vertex v).boundary) ∧
      (∀ v w, ¬w ≤ v → f v w = 0) ∧
      (∀ k : Fin (P.numCrossings + 1), IsComplexOn f (corner _ k ∪ corner _ (k + 1))) ∧
      (∀ k : Fin (P.numCrossings + 1), ∀ v ∈ corner _ k, IsExactOn f (line k v)) ∧
      ∀ (u : Fin (P.numCrossings + 1) → Fin 2) (i : Fin (P.numCrossings + 1)), u i = 0 →
        R.IsEdge (embed (raise _ (update u i 1))) (embed (raise _ u))
          (inducedHom _ _ (f (raise _ (update u i 1)) (raise _ u)))) :
    Nonempty (ReducedCube P p (R.vertex (consZero _ (Fin 3) fun _ => 2)).homology) := by
  obtain ⟨f, hD, hf, hc, hk, hs⟩ := h <| by
    by_contra h
    have h1 : raise (P.numCrossings + 1) (Fin.cons (α := fun _ => Fin 2) 0 0) = 0 :=
      funext (Fin.cases rfl fun _ => rfl)
    have h2 := not_nonempty_iff.1 h
    rw [← h1] at h2
    have h3 : Subsingleton (vertexHomology (fun v => (R.vertex v).boundary) 0 0) :=
      (CubePages.classOf_surjective _).subsingleton
    have h4 : Nonempty (ReducedLabelling p 0) := ⟨⟨fun _ => false, rfl⟩⟩
    exact not_subsingleton (ReducedLabelling p 0 → ℤ) (φ' 0).toEquiv.subsingleton
  refine SingularCube.exists_reducedCube hD hf hc hk φ φ' (fun u i hi => ?_) fun v => ?_
  · have h := hs (Fin.cons 1 u) i.succ hi
    rw [← Fin.cons_update] at h
    exact hφ u i hi _ h
  · have h := hs (Fin.cons 0 v) 0 rfl
    rw [Fin.update_cons_zero] at h
    exact hμ v _ h

end FurtherProofs.SingularCube
