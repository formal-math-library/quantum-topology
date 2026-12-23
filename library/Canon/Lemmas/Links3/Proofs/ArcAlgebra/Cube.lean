/-
The cube of circles of a closed up tangle diagram in the proofs gives the official cube of
bimodules.
-/
import Canon.Lemmas.Khovanov.ArcAlgebra.SaddleEdgeCoeff
import Canon.Published3.ArcAlgebra.BimoduleCube

/-!
# The cube of a closed up tangle diagram

The proofs carry the circles of the closures of a tangle diagram, with two marked points at every
crossing, and read the edges of Khovanov's cube off from them.  The official cube consists of the
bimodules of the resolutions and the maps of the saddles.  The bimodules are the functions on the
labellings of the same circles, for all closures, and the part of an official structure map on one
closure has the matrix of the edge.
-/

open KhovanovArc TangleB KhovanovB.CubeCommutes Published3.ArcAlgebra

namespace Published3.Links.ArcAlgebra

variable {m n : ℕ} (D : PD (2 * n) (2 * m)) (a : Matching n) (c : Matching m)

/-- The structure map of the official cube that adds the crossing `k` has, on the closure by `a` and
`c`, as its matrix the multiplication or comultiplication at the marked points of the cube of
circles of the proofs. -/
theorem bimoduleCube_map_single {L : Finset D.Crossing} {k : D.Crossing} (hk : k ∉ L)
    (ℓ : (arcCube D a c).Circle (resolutionAt D L) → Bool)
    (ℓ' : (arcCube D a c).Circle (resolutionAt D (insert k L)) → Bool) :
    ((bimoduleCube D).map L k hk).1 (Pi.single ⟨(a, c), ℓ⟩ 1) ⟨(a, c), ℓ'⟩ =
      edgeCoeff ((arcCube D a c).circ (resolutionAt D L))
        ((arcCube D a c).circ (resolutionAt D (insert k L))) ((arcCube D a c).p k)
        ((arcCube D a c).q k) mulCoeff comulCoeff ℓ ℓ' := by
  have key : ∀ t, t = Function.update (resolutionAt D L) k true → ∀ ℓ' : Circle D t a c → Bool,
      saddleSurfaceCoeff D (resolutionAt D L) t k a c ℓ ℓ' =
        edgeCoeff ((arcCube D a c).circ (resolutionAt D L)) ((arcCube D a c).circ t)
          ((arcCube D a c).p k) ((arcCube D a c).q k) mulCoeff comulCoeff ℓ ℓ' := by
    rintro _ rfl ℓ'
    exact saddleSurfaceCoeff_eq_edgeCoeff D _ (resolutionAt_eq_false D hk) a c ℓ ℓ'
  have h : ((bimoduleCube D).map L k hk).1 (Pi.single ⟨(a, c), ℓ⟩ 1) ⟨(a, c), ℓ'⟩ =
      if h : a = a ∧ c = c then saddleSurfaceCoeff D (resolutionAt D L) (resolutionAt D (insert k L))
        k a c ℓ (h.1 ▸ h.2 ▸ ℓ') else 0 := congrFun (Matrix.single_one_vecMul _ _) _
  exact (h.trans (dif_pos ⟨rfl, rfl⟩)).trans (key _ (resolutionAt_insert D L k) ℓ')

/-- The entries of the incidence matrix of the proofs are, up to the sign of the edge, those of the
structure maps of the official cube. -/
theorem mat_arcCube {L : Finset D.Crossing} {k : D.Crossing} (hk : k ∉ L)
    (ℓ : (arcCube D a c).Circle (resolutionAt D L) → Bool)
    (ℓ' : (arcCube D a c).Circle (resolutionAt D (insert k L)) → Bool) :
    (arcCube D a c).mat ⟨resolutionAt D L, ℓ⟩ ⟨resolutionAt D (insert k L), ℓ'⟩ =
      edgeSign (resolutionAt D L) k *
        ((bimoduleCube D).map L k hk).1 (Pi.single ⟨(a, c), ℓ⟩ 1) ⟨(a, c), ℓ'⟩ := by
  rw [bimoduleCube_map_single]
  refine (cubeIncidence_eq _ _ _ _ _ _ _).trans ((Fintype.sum_eq_single k fun j hj => ?_).trans ?_)
  · refine mul_eq_zero_of_right _ (if_neg fun h => hj ?_)
    have hj' : decide (j ∈ insert k L) = true :=
      (congrFun h.2 j).trans (Function.update_self j true (resolutionAt D L))
    exact (Finset.mem_insert.1 (of_decide_eq_true hj')).resolve_right (of_decide_eq_false h.1)
  · exact congrArg _ (if_pos ⟨resolutionAt_eq_false D hk, resolutionAt_insert D L k⟩)

/-- The other entries of the incidence matrix of the proofs are zero. -/
theorem mat_arcCube_eq_zero {x y : (arcCube D a c).Gen}
    (h : ∀ k, x.1 k = false → y.1 ≠ Function.update x.1 k true) : (arcCube D a c).mat x y = 0 :=
  (cubeIncidence_eq _ _ _ _ _ _ _).trans (Finset.sum_eq_zero fun k _ =>
    mul_eq_zero_of_right _ (if_neg fun h' => h k h'.1 h'.2))

end Published3.Links.ArcAlgebra
