import Canon.HigherCat.DeloopingObjects
import Canon.PrTensor.FramedFieldTheory.Proofs.Part.CellPartMembership
import Canon.Published3.HigherCat.GlobularSpace

/-!
# Shapes of globular cells

The proofs on parts of an n-fold Segal space `X` name the shape of the cells of dimension `j`, the
degeneracies of cells and their two faces. The level of `X` at the shape is the official space of
`j`-morphisms, and the maps of `X` along the degeneracies and the faces are the official identities,
sources and targets.

## Main results

* `Published3.Links.GlobularShape.deloopingObjects_eq`: the shape of cells.
* `Published3.Links.GlobularShape.identity_eq`: degenerate cells.
* `Published3.Links.GlobularShape.source_eq`, `Published3.Links.GlobularShape.target_eq`: faces.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.CubeBoundary
open BraidedDualizability.FramedPart

namespace Published3.Links.GlobularShape

variable {n : ℕ} (X : NUpleSimplicialSpace.{u} n)

/-- **The shape of cells.** The level of an n-uple simplicial space at the shape of the cells of
dimension `k` is its space of `k`-morphisms. -/
theorem deloopingObjects_eq (k : ℕ) : deloopingObjects k X = X.obj (op (globularShape n k)) :=
  rfl

/-- An identification of simplices keeps the numbers of the vertices. -/
theorem eqToHom_val {a b : SimplexCategory} (h : a = b) (t : Fin (a.len + 1)) :
    ((eqToHom h).toOrderHom t : ℕ) = t := by
  subst h
  rfl

/-- The degeneracy of shapes forgets the last direction. -/
theorem projIndex_eq (p : Fin n) : projIndex (p : ℕ) = globularProj p := by
  funext l
  ext t
  change (if (l : ℕ) = p then 0 else (t : ℕ)) = ((globularProj p l).toOrderHom t : ℕ)
  unfold globularProj
  split_ifs with h h' h'
  · rfl
  · exact absurd (Fin.ext h) h'
  · exact absurd (congrArg Fin.val h') h
  · exact (eqToHom_val _ t).symm

/-- The faces of shapes are the sides in the last direction. -/
theorem sideIndex_eq (p : Fin n) (e : Fin 2) : sideIndex (p : ℕ) e = globularFace p e := by
  funext l
  ext t
  change (if (l : ℕ) = p then (e : ℕ) else (t : ℕ)) = ((globularFace p e l).toOrderHom t : ℕ)
  unfold globularFace
  split_ifs with h h' h'
  · exact (eqToHom_val _ e).symm
  · exact absurd (Fin.ext h) h'
  · exact absurd (congrArg Fin.val h') h
  · exact (eqToHom_val _ t).symm

/-- **Degenerate cells.** The degeneracies of cells are the identities. -/
theorem identity_eq (p : Fin n) : GlobularSpace.identity X p = X.map (globularProj p).op :=
  congrArg (fun f => X.map (Quiver.Hom.op f)) (projIndex_eq p)

/-- **First faces.** The face at the vertex `0` is the source. -/
theorem source_eq (p : Fin n) : GlobularSpace.source X p = X.map (globularFace p 0).op :=
  congrArg (fun f => X.map (Quiver.Hom.op f)) (sideIndex_eq p 0)

/-- **Second faces.** The face at the vertex `1` is the target. -/
theorem target_eq (p : Fin n) : GlobularSpace.target X p = X.map (globularFace p 1).op :=
  congrArg (fun f => X.map (Quiver.Hom.op f)) (sideIndex_eq p 1)

end Published3.Links.GlobularShape
