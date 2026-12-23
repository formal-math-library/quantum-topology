/-
The changes of bundles at the vertices of a dual cellulation are unitary.
-/
import Canon.Lemmas.LatticeConjectures.CraneYetter.CornerShapes
import Canon.Lemmas.LatticeConjectures.CraneYetter.NetShapes
import Canon.Lemmas.LatticeConjectures.Modular.Rigid

/-!
# Unitary changes of bundles

The changes of bundles through which the open vertices of the nets are the local models consist
of unitors, products and identifications, so they are unitary: the mirrored vertex is the adjoint
model through the same changes.

## Main results

* `LatticeConjectures.isUnitaryIso_tensorIso`, `LatticeConjectures.isUnitaryIso_eqToIso`.
* `LatticeConjectures.Modular.isUnitaryIso_pairNetBundle`, `isUnitaryIso_noneNetBundle`,
  `isUnitaryIso_sheetsBundle`.
-/

open CategoryTheory MonoidalCategory FusionTheory CombinatorialMapB

universe u

namespace LatticeConjectures

variable {M : Type u} [Fintype M] [DecidableEq M] {T : FusionTheory M}

/-- A product of unitary isomorphisms is unitary. -/
theorem isUnitaryIso_tensorIso {X Y X' Y' : T.Obj} {e : X ≅ Y} {e' : X' ≅ Y'}
    (h : IsUnitaryIso e) (h' : IsUnitaryIso e') : IsUnitaryIso (e ⊗ᵢ e') := by
  unfold IsUnitaryIso at h h' ⊢
  rw [tensorIso_hom, adjointHom_tensorHom, h, h', tensorIso_inv]

/-- An identification of objects is unitary. -/
theorem isUnitaryIso_eqToIso {X Y : T.Obj} (h : X = Y) : IsUnitaryIso (eqToIso h) := by
  subst h
  exact adjointHom_id X

namespace Modular

/-- The bundle of two points below is changed unitarily to the two points. -/
theorem isUnitaryIso_pairBundle {α : Type*} {pt : α → M × Bool} {x y : α} {p q : M × Bool}
    (hx : pt x = p) (hy : pt y = q) : IsUnitaryIso (pairBundle (T := T) hx hy) :=
  IsUnitaryIso.trans (adjointHom_rightUnitor _) (isUnitaryIso_tensorIso (isUnitaryIso_eqToIso _)
    (IsUnitaryIso.trans (adjointHom_rightUnitor _) (isUnitaryIso_eqToIso _)))

/-- The bundle of one point in each sheet is changed unitarily to the two points. -/
theorem isUnitaryIso_sheetsBundle {α : Type*} {pt : α → M × Bool} {r z : α} {x y : M × Bool}
    (hr : pt r = x) (hz : pt z = y) : IsUnitaryIso (sheetsBundle (T := T) hr hz) :=
  isUnitaryIso_tensorIso (IsUnitaryIso.trans (adjointHom_rightUnitor _) (isUnitaryIso_eqToIso _))
    (IsUnitaryIso.trans (adjointHom_rightUnitor _) (isUnitaryIso_eqToIso _))

variable {D : Type u} {V E F : Type*} [Fintype D] [DecidableEq D] {Γ : CombinatorialMapB D V E F}
  {P : Type*} {L : PlaquetteCurves Γ P} {act : P → Bool} {dir : E → D} {lab : P → M} {e : E}

/-- The bundle of an edge with two selected points below is changed unitarily. -/
theorem isUnitaryIso_pairNetBundle {x₁ x₂ : Γ.SidePoint L.mid L.corner} {p q : M × Bool}
    (h : bundleWord L act dir e = below [x₁, x₂]) (hx : pointLabel L lab x₁ = p)
    (hy : pointLabel L lab x₂ = q) : IsUnitaryIso (pairNetBundle (T := T) h hx hy) :=
  (isUnitaryIso_eqToIso _).trans (isUnitaryIso_pairBundle hx hy)

/-- The bundle of an edge without selected points is changed unitarily. -/
theorem isUnitaryIso_noneNetBundle (h : bundleWord L act dir e = below []) :
    IsUnitaryIso (noneNetBundle T lab h) :=
  (isUnitaryIso_eqToIso _).trans (adjointHom_leftUnitor _)

end Modular

end LatticeConjectures
