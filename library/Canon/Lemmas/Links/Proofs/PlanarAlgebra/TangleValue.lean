/-
Two definitions of the value of a planar tangle labelled by elements of a planar algebra.
-/
import Canon.Lemmas.PlanarAlgebra.SelfLabelled
import Canon.Published.PlanarAlgebra.TangleValue

/-!
# The value of a tangle labelled by elements of a planar algebra

The boxes of a planar tangle may carry elements of a planar algebra that is presented on other
labels.  One definition of the value of such a tangle writes each element as a combination of
tangles on the labels of the presentation and puts these into the boxes.  The other uses the
presentation of the planar algebra on its own elements.  They give the same value to every tangle.
-/

open PlanarAlgebraB

namespace Published.Links.PlanarAlgebra

universe u v w

variable {K : Type w} [CommRing K] {L : ℕ → Type u} {P : ℕ → Type v} [∀ k, Ring (P k)]
  [∀ k, Algebra K (P k)] {incl : ∀ k, P k →ₐ[K] P (k + 1)}

/-- Each presentation on the elements that defines the same planar algebra structure as `Φ` gives
to a tangle the value obtained by expanding the elements in its boxes. -/
theorem toFun_eq_expandTangle {Φ : Presentation K L P incl} {Ψ : Presentation K P P incl}
    (h : Φ.IsPlanarHom Ψ fun _ => LinearMap.id) (k : ℕ) (T : TangleB P false k k) :
    Ψ.toFun k (MonoidAlgebra.of K _ T) = Φ.expandTangle k T := by
  obtain ⟨w, hw, rfl⟩ := T.exists_ofWord
  have hid : (Slice.relabel fun j (x : P j) => (LinearMap.id : P j →ₗ[K] P j) x) = id :=
    funext Slice.relabel_id
  have h' := Φ.wordValue_map_eq_expand h.1 h.2 w (u := []) rfl hw
  rw [List.map_nil, List.nil_append, hid, List.map_id, Ψ.wordValue_of_valid hw] at h'
  exact h'

/-- The value `PlanarAlgebraB.Presentation.expandTangle` of the tangles labelled by elements of a
planar algebra is `Published.PlanarAlgebra.tangleValue`. -/
theorem expandTangle_eq_tangleValue (Φ : Presentation K L P incl) (k : ℕ) :
    Φ.expandTangle k = Published.PlanarAlgebra.tangleValue Φ k :=
  MonoidHom.ext fun T => (toFun_eq_expandTangle
    (Published.PlanarAlgebra.existsUnique_extension Φ).choose_spec.1.2 k T).symm

end Published.Links.PlanarAlgebra
