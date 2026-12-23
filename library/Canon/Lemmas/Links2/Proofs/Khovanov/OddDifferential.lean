/-
The differential of a cube of submodules and that of the odd Khovanov complex.
-/
import Canon.Lemmas.Khovanov.Odd.OrsComparison

/-!
# The odd Khovanov differential and cubes of submodules

A cube of submodules `KhovanovOdd.ModCube` has a differential, the sum of its edges.  The cube of a
diagram code in the point model, where all exterior algebras lie in one, is such a cube.  On it the
differential is the official one, `OddKhovanov.differential`.

## Main results

* `Published2.Links.Khovanov.orsChain_differential`: the two differentials agree.
* `Published2.Links.Khovanov.orsChain_injective`: they do so under an injective map.
* `Published2.Links.Khovanov.exists_modCube_diff`: every odd Khovanov complex is the complex of a
  cube of submodules.
-/

open Diagram KhovanovB KhovanovOdd Function
open OddKhovanov (Arrows Edge ChainGroup IsEdgeUnit IsAnticommuting cubeSign orsChain chainPiece)

noncomputable section

namespace Published2.Links.Khovanov

universe u

variable {R : Type u} [CommRing R] {D : PD} {k : D.Crossing → ZMod 4} {a : Arrows D}
  {κ ε : Edge D → ℤˣ}

/-- The chain group of the odd Khovanov complex embeds in the functions on the states with values in
one exterior algebra. -/
theorem orsChain_injective : Injective (orsChain R (D := D)) := fun _ _ h =>
  funext fun s => OddKhovanov.orsEmbed_injective s (congrFun h s)

/-- **The differentials agree.**  The embedding of the chain group in the point model carries the
official differential `OddKhovanov.differential` to the differential `KhovanovOdd.ModCube.diff` of
the cube of submodules of the diagram, for all arrows and all signs that make the squares of this
cube anticommute. -/
theorem orsChain_differential (hκ : IsEdgeUnit k a κ)
    (hε : IsOddSign R D.circleOf (tailMark D k) (headMark D k) (cubeSign (ε * κ))) (j : ℤ)
    (x : ChainGroup R D) :
    orsChain R (OddKhovanov.differential R a ε x) =
      (circleCube (isPointCube_marks D k) D.circleOf_surjective hε j).diff (orsChain R x) := by
  funext v
  rw [ModCube.diff_apply, OddKhovanov.differential]
  simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, Finset.sum_apply,
    Pi.smul_apply, hκ.orsChain_edgeHom]
  rw [← Finset.sum_filter_of_ne (p := fun e : Edge D => e.target = v) fun e _ hne => by
    by_contra hv
    exact hne (by rw [Pi.single_eq_of_ne (Ne.symm hv), smul_zero])]
  rw [← Finset.sum_filter]
  refine (Finset.sum_bij (fun c _ => (⟨(update v c false, c), by simp⟩ : Edge D))
    (fun c hc => ?_) (fun c₁ _ c₂ _ hcc => ?_) (fun e he => ?_) (fun c hc => ?_)).symm
  · simp [OddKhovanov.Edge.target, (Finset.mem_filter.1 hc).2.symm]
  · exact congrArg (fun e : Edge D => e.1.2) hcc
  · obtain ⟨⟨s, c⟩, hs⟩ := e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, OddKhovanov.Edge.target] at he
    subst he
    exact ⟨c, by simp, Subtype.ext (Prod.ext (by simp [hs.symm]) rfl)⟩
  · have hv : update (update v c false) c true = v := by
      rw [update_idem, update_eq_self_iff]
      exact (Finset.mem_filter.1 hc).2.symm
    simp only [OddKhovanov.Edge.target, OddKhovanov.Edge.source, OddKhovanov.Edge.crossing, hv,
      Pi.single_eq_same, Int.cast_smul_eq_zsmul, smul_smul, circleCube, cubeSign, update_self,
      dite_true, LinearMap.smul_apply, Pi.mul_apply, Units.val_mul]

variable (R) in
/-- Every odd Khovanov complex is the complex of cubes of submodules: for arrows and signs with
anticommuting squares there is for every quantum degree a cube `C`, whose chains are the images of
the official chains of that degree and whose differential `KhovanovOdd.ModCube.diff` is the image of
the official differential. -/
theorem exists_modCube_diff (o : D.Orientation) (hε : IsAnticommuting a ε) (j : ℤ) :
    ∃ C : ModCube R (ExteriorAlgebra R (D.Edge → R)) D.Crossing,
      (∀ x, orsChain R (OddKhovanov.differential R a ε x) = C.diff (orsChain R x)) ∧
      ∀ i, (chainPiece R D o i j).map (orsChain R) =
        C.chains (i + (Finset.univ.filter fun c => D.sign o c = -1).card) := by
  obtain ⟨κ, hκ⟩ := OddKhovanov.exists_isEdgeUnit (k := 0) a
  exact ⟨circleCube (isPointCube_marks D 0) D.circleOf_surjective (hκ.isOddSign hε) _,
    orsChain_differential hκ (hκ.isOddSign hε) _, fun i => OddKhovanov.map_orsChain_chainPiece o i j⟩

end Published2.Links.Khovanov
