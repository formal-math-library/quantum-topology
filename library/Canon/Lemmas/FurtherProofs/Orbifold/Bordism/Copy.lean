/-
Copies of slices with data of instanton homology.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Bordism.Slice

/-!
# Copies of slices

## Main definition

* `FurtherProofs.Orbifold.FloerSlice.copy`: the same data over a slice which is equal to the given
  one.
-/

open scoped Manifold

noncomputable section

namespace FurtherProofs.Orbifold

/-- Copy of a `FloerSlice` with a new `datum` equal to the old one.  Useful to fix definitional
equalities. -/
protected def FloerSlice.copy (M : FloerSlice) (N : SliceDatum (𝓡 3)) (h : N = M.datum) :
    FloerSlice where
  datum := N
  connectedSpace := h ▸ M.connectedSpace
  isLocallyDouble := by subst h; exact M.isLocallyDouble
  isSmoothTerm_term := h ▸ M.isSmoothTerm_term
  isRegular := h ▸ M.isRegular
  isRegularTo := h ▸ M.isRegularTo
  exists_isSmoothTerm_detects := h ▸ M.exists_isSmoothTerm_detects
  exists_isSmoothTerm_isClock := h ▸ M.exists_isSmoothTerm_isClock
  unitForm := h ▸ M.unitForm
  isSmooth_unitForm := by subst h; exact M.isSmooth_unitForm
  degree := h ▸ M.degree
  hasParity_cylinder := by subst h; exact M.hasParity_cylinder
  signs := h ▸ M.signs
  isNormal := by subst h; exact M.isNormal
  isCoherent := by subst h; exact M.isCoherent
  differential := h ▸ M.differential
  differential_self := by subst h; exact M.differential_self
  isCount := by subst h; exact M.isCount

theorem FloerSlice.copy_eq (M : FloerSlice) (N : SliceDatum (𝓡 3)) (h : N = M.datum) :
    M.copy N h = M := by
  subst h
  rfl

end FurtherProofs.Orbifold
