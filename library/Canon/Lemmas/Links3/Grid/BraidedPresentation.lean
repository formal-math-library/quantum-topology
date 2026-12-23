import Canon.Lemmas.Braid.Basic
import Canon.Lemmas.Braid.ClosedBraid.Closure
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Grid.ClosedBraid

/-!
# Grid presentations of closed braids

The link of a grid diagram `G` is a closed braid of its braid word `G.braidWord`.  Hence a knot
that closes this word, or any conjugate braid, has the grid presentation `G`.

* `Published3.Grid.presents_toSphere_of_isConj`.
* `Published3.Grid.isConj_mk_append`: turning a word gives a conjugate braid.
-/

open scoped Manifold

namespace Published3.Grid

open Braid

/-- **A knot that closes the braid word of a grid diagram has this grid presentation**, and so has
a knot that closes a conjugate braid. -/
theorem presents_toSphere_of_isConj {n : ℕ} (G : _root_.Grid.Diagram n) (i : Fin n)
    (hi : ∀ j, G.next.SameCycle i j) {x : Σ m : ℕ, List (Fin (m - 1) × Bool)}
    (hx : ⟨G.braidStrands, G.braidWord⟩ = x) {β : BraidGroup x.1}
    (hβ : IsConj (BraidGroup.mk x.1 (FreeGroup.mk x.2)) β)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : IsClosure β K) : G.Presents K.toSphere := by
  subst hx
  have hstart : Function.Bijective (G.comp ∘ fun _ : Fin 1 => i) :=
    ⟨fun a b _ => Subsingleton.elim a b, fun c => ⟨0, by
      induction c using Quotient.inductionOn with
      | h j => exact Quotient.sound (hi j)⟩⟩
  have hL := G.isGridCurve_gridLink (fun _ : Fin 1 => i) hstart.1
  obtain ⟨C, hC, hiso⟩ := G.exists_isClosedBraid_isotopic _ _ ⟨hstart, hL⟩
  obtain ⟨γ, hγ⟩ := isConj_iff.1 hβ
  have hC' : IsClosure β C := hγ ▸ (ClosedBraid.isClosure_of_isClosedBraid hC).conj γ
  exact ⟨_, _, ⟨hstart, hL⟩,
    (hiso.trans (Knot.Link.equivalent_iff_isotopic.1 (hC'.equivalent hK))).toSphere⟩

/-- Moving the first letters of a word to its end gives a conjugate braid. -/
theorem isConj_mk_append {n : ℕ} (g w : List (Fin (n - 1) × Bool)) :
    IsConj (BraidGroup.mk n (FreeGroup.mk (w ++ g))) (BraidGroup.mk n (FreeGroup.mk (g ++ w))) := by
  refine isConj_iff.2 ⟨BraidGroup.mk n (FreeGroup.mk g), ?_⟩
  rw [← FreeGroup.mul_mk, ← FreeGroup.mul_mk, map_mul, map_mul]
  group

end Published3.Grid
