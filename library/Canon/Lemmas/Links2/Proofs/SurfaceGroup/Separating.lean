import Canon.Lemmas.Surface.FiniteOrderSimple.Separating
import Canon.Published2.SurfaceGroup.Handles
import Canon.Published2.SurfaceGroup.Homology

/-!
# Homology classes and separating curves in surface groups

The detection of separating curves by a finite group has its own presentation of the group of the
closed oriented surface of genus `g`, its own homology classes modulo `n` and its own words for the
separating curves. All of them agree with the official ones.

## Main results

* `Published2.Links.SurfaceGroup.ofSurfaceRelator`: the two presentations give one group.
* `Published2.Links.SurfaceGroup.homologyClass_ofSurfaceRelator`: the homology classes agree.
* `Published2.Links.SurfaceGroup.actionMatrix_eq_homologyMatrix`: the matrices of automorphisms
  agree.
* `Published2.Links.SurfaceGroup.ofSurfaceRelator_sepWord`: the separating curves agree.
-/

namespace Published2.Links.SurfaceGroup

open Surface.FiniteOrderSimple

variable {g : ℕ}

/-- The surface group with the relator written by products and inverses is the one with the relator
written by commutators. -/
def ofSurfaceRelator (g : ℕ) : Surface.FiniteOrderSimple.SurfaceGroup g ≃* _root_.SurfaceGroup g :=
  MulEquiv.refl _

/-- The isomorphism sends every generator to itself. -/
@[simp]
theorem ofSurfaceRelator_of (i : Fin g ⊕ Fin g) :
    ofSurfaceRelator g (PresentedGroup.of i) = PresentedGroup.of i :=
  rfl

/-- **The homology classes agree**: the classes modulo `n` are the official ones with coefficients
in `ℤ/n`. -/
theorem homologyClass_ofSurfaceRelator (n : ℕ) (x : Surface.FiniteOrderSimple.SurfaceGroup g) :
    Published2.SurfaceGroup.homologyClass (ZMod n) g (ofSurfaceRelator g x) =
      homologyClass g n x :=
  rfl

/-- **The matrices of automorphisms agree**: the matrix `actionMatrix n α` is the matrix of the
action of `α` on the first homology with coefficients in `ℤ/n`. -/
theorem actionMatrix_eq_homologyMatrix (n : ℕ)
    (α : Surface.FiniteOrderSimple.SurfaceGroup g ≃* Surface.FiniteOrderSimple.SurfaceGroup g) :
    actionMatrix n α =
      Published2.SurfaceGroup.homologyMatrix (ZMod n)
        (((ofSurfaceRelator g).symm.trans α).trans (ofSurfaceRelator g)).toMonoidHom :=
  rfl

/-- **The separating curves agree**: the standard separating curve of genus `h` in the surface group
is represented by the official word. -/
theorem ofSurfaceRelator_sepWord {h : ℕ} (hh : h ≤ g) :
    ofSurfaceRelator g (sepWord hh) =
      PresentedGroup.mk _ (Published2.SurfaceGroup.separatingWord g h) := by
  have h1 : (List.finRange g).take h = List.ofFn (Fin.castLE hh) :=
    List.ext_getElem (by simpa using hh) fun i _ _ => by simp
  rw [Published2.SurfaceGroup.separatingWord, Published2.SurfaceGroup.handleWord, h1, List.map_ofFn,
    map_list_prod, List.map_ofFn]
  rfl

end Published2.Links.SurfaceGroup
