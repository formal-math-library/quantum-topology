import Canon.Lemmas.Jacobi.Forest.Phi
import Canon.Lemmas.Jacobi.Forest.PolarTreeMap
import Canon.Lemmas.Jacobi.Forest.AttachStarFree

/-!
# The star functional on a new leg attached to a forest

Attach a new leg on the extra strand `*` to the edge at a leg `l`, of the colour `j`, of a
Jacobi diagram `D` with free legs. If `D` has no cycle, the new diagram has exactly one leg on
`*`, the Lie word read from it is the bracket of `A_j` with the word `T_l` that `D` reads from
`l`, and its star-free part is the part of `D` away from `l`. So the star functional `Phi` sends
it to `[A_j, T_l]` tensor the class of the rest of `D`, and the sum over the legs of the colour
`j` is the polarised tree map of `D` at `j` with the bracket with `A_j` applied to the words.
This is the computation of Habegger and Masbaum that turns the commutator of a diagram with the
chord from the strand `j` to `*` into a statement on its tree part.

## Main results

* `Jacobi.Forest.starLie_inlHom`: killing `*` in a Lie word in the colours gives it back.
* `Jacobi.Forest.Phi_of_attachStar`: the star functional on one new leg attached.
* `Jacobi.Forest.Phi_sum_attachStar`: the star functional on the sum over the legs of a colour.
-/

noncomputable section

open TensorProduct

namespace Jacobi

open TangleSpace TangleDiagram

namespace Forest

variable (k : Type*) [CommRing k] {m : ℕ}

/-- Reading a Lie word in the colours as a word in the colours and `*`, and then killing `*`,
gives the word back. -/
theorem starLie_inlHom (x : FreeLieAlgebra k (Fin m)) : starLie k m (inlHom k m x) = x := by
  have h : (starLie k m).comp (inlHom k m) = LieHom.id := by
    refine FreeLieAlgebra.hom_ext fun i => ?_
    rw [LieHom.comp_apply, inlHom_of, starLie_of_inl, LieHom.id_apply]
  exact LieHom.congr_fun h x

/-- The star functional on a forest `D` with a new leg on `*` attached to the edge at a leg `l`
of the colour `j`: the bracket of `A_j` with the word read from `l`, tensor the class of the
components of `D` that do not contain `l`. -/
theorem Phi_of_attachStar (D : TangleDiagram (Fin m)) {j : Fin m} {l : D.L}
    (hl : l ∈ D.legs j) (hD : ¬ D.graph.HasCycle) :
    Phi k m (of k (starMixedKinds m) (D.attachStar j l)) =
      FreeLieAlgebra.toFreeAlgebra k (Fin m)
          ⁅FreeLieAlgebra.of k j, D.graph.word k D.site (Sum.inr l)⁆ ⊗ₜ[k]
        (cyclePart k (fun _ : Fin m => SiteKind.asterisk)).mkQ
          (of k (fun _ : Fin m => SiteKind.asterisk) (D.without l)) := by
  rw [Phi_of_not_hasCycle k fun h => hD ((D.hasCycle_attachStar_iff j l).mp h)]
  unfold starProduct freeClass
  rw [attachStar_legs_inr, List.map_singleton, List.prod_singleton, starFactor,
    word_attachStar D j l hD hl, LieHom.map_lie, starLie_of_inl, starLie_inlHom]
  exact congrArg _ (congrArg _ (of_freePart_attachStar D j l (starMixedKinds m)))

/-- **The star functional on the new legs attached.** The star functional on the sum, over the
legs `l` of the colour `j` of a diagram `D` with free legs, of the diagrams with a new leg on
`*` attached to the edge at `l`, is the polarised tree map of `D` at the colour `j`, with the
bracket with `A_j` applied to the words. -/
theorem Phi_sum_attachStar (D : TangleDiagram (Fin m)) (j : Fin m) :
    Phi k m (((D.legs j).map fun l => of k (starMixedKinds m) (D.attachStar j l)).sum) =
      LinearMap.rTensor _ ((FreeLieAlgebra.toFreeAlgebra k (Fin m) : _ →ₗ[k] _) ∘ₗ
        (LieAlgebra.ad k _ (FreeLieAlgebra.of k j) : Module.End k _))
        (polarTreeMap k m j (of k _ D)) := by
  rw [map_list_sum, List.map_map, polarTreeMap_of]
  by_cases hD : D.graph.HasCycle
  · rw [if_pos hD, map_zero]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨l, -, rfl⟩ := List.mem_map.mp hx
    exact Phi_of_hasCycle k ((D.hasCycle_attachStar_iff j l).mpr hD)
  · rw [if_neg hD, map_list_sum, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun l hl => ?_)
    rw [Function.comp_apply, Function.comp_apply, Phi_of_attachStar k D hl hD,
      LinearMap.rTensor_tmul]
    rfl

end Forest

end Jacobi

end
