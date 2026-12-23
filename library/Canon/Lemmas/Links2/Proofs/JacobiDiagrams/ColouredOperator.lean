import Canon.Lemmas.Jacobi.GaussianParts.ColouredDiffOp
import Canon.Lemmas.Jacobi.Wheeling.SiteRestrict
import Canon.Lemmas.Jacobi.Wheeling.WheeledColours

/-!
# The operators of coloured diagrams and the official differential operators

The official differential operator `∂_C` glues all legs of an open diagram `C`, which have no
colours, to legs of one colour `s` of another diagram. In the proofs a diagram whose legs have
colours acts on coloured diagrams: every leg is glued to a leg of its own colour. The official
operator is the case in which all legs of the acting diagram have the colour `s`. When there is one
colour only, this is every case, and the two operators are the same.

## Main results

* `Published2.Links.JacobiDiagrams.colouredDiffOp_atColour`: acting diagrams of one colour.
* `Published2.Links.JacobiDiagrams.oneColour`: open diagrams are the diagrams with one colour.
* `Published2.Links.JacobiDiagrams.colouredDiffOp_oneColour`: the operators for one colour.
-/

noncomputable section

open Jacobi Jacobi.GaussianParts Jacobi.TangleSpace

namespace Published2.Links.JacobiDiagrams

variable (k : Type*) [CommRing k] [Invertible (2 : k)]

/-- **The official operator is the operator of the diagrams whose legs all have one colour**: an
open diagram `c`, its legs given the colour `s`, acts on every `p`-coloured diagram as `∂_c` at the
colour `s`. -/
theorem colouredDiffOp_atColour {p : ℕ} (s : Colour p) (c : OpenSpace k)
    (x : TangleSpace k (colourKinds p)) :
    colouredDiffOp k (atColour k s c) x = diffOp k s (Or.inl rfl) c x :=
  GaussianParts.colouredDiffOp_atColour k s c x

/-- Giving the one colour to all legs is a bijection from open diagrams to diagrams with one
colour. -/
theorem atColour_bijective : Function.Bijective (atColour k (0 : Colour 1)) := by
  constructor
  · intro x y h
    rw [atColour_eq_embedSites, atColour_eq_embedSites] at h
    exact embedSites_injective k _ _ _ _ h
  · intro x
    induction x using TangleSpace.induction_on with
    | h0 => exact ⟨0, map_zero _⟩
    | hof D =>
      refine ⟨of k (fun _ => SiteKind.asterisk) D.forgetColours, ?_⟩
      rw [atColour, AlgHom.ofLinearMap_apply, recolour_of, of_eq_openClass]
      exact congrArg (fun c => openClass k c (D.graph.cls k))
        (funext fun l => Subsingleton.elim _ _)
    | hadd x y hx hy =>
      obtain ⟨a, rfl⟩ := hx
      obtain ⟨b, rfl⟩ := hy
      exact ⟨a + b, map_add _ _ _⟩
    | hsmul r x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact ⟨r • a, map_smul _ _ _⟩

/-- The algebra of open diagrams is the algebra of coloured diagrams with one colour. -/
def oneColour : OpenSpace k ≃ₐ[k] TangleSpace k (colourKinds 1) :=
  AlgEquiv.ofBijective (atColour k (0 : Colour 1)) (atColour_bijective k)

/-- **For one colour the two operators are the same**, on the algebra of open diagrams. -/
theorem colouredDiffOp_oneColour (a b : OpenSpace k) :
    colouredDiffOp k (oneColour k a) (oneColour k b) =
      oneColour k (diffOp k () (Or.inl rfl) a b) := by
  refine (colouredDiffOp_atColour k 0 a _).trans ?_
  show diffOp k (0 : Colour 1) (Or.inl rfl) a (atColour k 0 b) = atColour k 0 _
  rw [atColour_eq_embedSites, atColour_eq_embedSites]
  exact (embedSites_diffOp k (fun _ : Unit => SiteKind.asterisk) (colourKinds 1)
    (isPartialInv_const_unit 0) (fun _ => colourKinds_eq 1 0) () (Or.inl rfl) (Or.inl rfl) a b).symm

end Published2.Links.JacobiDiagrams

end
