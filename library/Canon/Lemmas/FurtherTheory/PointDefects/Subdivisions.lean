import Canon.Lemmas.DefectTQFT.Bord.LinearCharts
import Canon.Lemmas.FurtherTheory.PointDefects.MappingCylinder

/-!
# Subdivided bordisms

* `FurtherTheory.IsSubdivision P' P C g a b`: the bordism `P'` is `P` with its complex subdivided.
* `FurtherTheory.IsSubdivision.isoHom_comp_toHom`: it represents the same morphism, up to the
  cylinders that change the triangulation of the ends.
-/

open CategoryTheory DefectTQFT DefectTQFT.StratifiedComplex FurtherTheory.RTDefect

universe u

namespace FurtherTheory

variable {n : ℕ} {D : DefectTQFT.DefectData.{u} n} {M M' N N' : DefectObj D}
  {P' : DefectBordism M' N'} {P Q : DefectBordism M N} {A : StratifiedComplex D.Label 0}
  {C : Iso A P.complex} {g g' : ℕ → ℕ → ℝ} {a : Iso M'.complex M.complex}
  {b : Iso N'.complex N.complex}

/-- The complex of the bordism `P'` is that of `P` subdivided by `C`, which is linear on simplices,
and on the ends `C` is `a` and `b`. -/
structure IsSubdivision (P' : DefectBordism M' N') (P : DefectBordism M N)
    (C : Iso A P.complex) (g : ℕ → ℕ → ℝ) (a : Iso M'.complex M.complex)
    (b : Iso N'.complex N.complex) : Prop where
  complex_eq : P'.complex = A
  isLinearChart : IsLinearChart A P.complex g C.toHomeomorph
  isAlong_in : IsAlong C P'.inMap P.inMap a.toHomeomorph
  isAlong_out : IsAlong C P'.outMap P.outMap b.toHomeomorph

namespace IsSubdivision

/-- A subdivided bordism is isomorphic to the old one along the changes of the ends. -/
theorem isoAlong (h : IsSubdivision P' P C g a b) :
    IsoAlong P'.toPrebordism P.toPrebordism a.toHomeomorph b.toHomeomorph := by
  obtain ⟨rfl, -, hi, ho⟩ := h
  exact ⟨C, hi, ho⟩

/-- A subdivided bordism represents the same morphism, up to the changes of the ends. -/
theorem isoHom_comp_toHom (h : IsSubdivision P' P C g a b) :
    PointDefects.isoHom a ≫ P.toHom = P'.toHom ≫ PointDefects.isoHom b :=
  PointDefects.isoHom_comp_toHom h.isoAlong

/-- A subdivision of a bordism is one of each isomorphic bordism, if the isomorphism is the
identity on the ends and linear on the simplices of the subdivision. -/
theorem trans (h : IsSubdivision P' P C g a b) {e : Iso P.complex Q.complex}
    (hi : IsAlong (R := M.complex) (R' := M.complex) e P.inMap Q.inMap id)
    (ho : IsAlong (R := N.complex) (R' := N.complex) e P.outMap Q.outMap id)
    (he : IsLinearChart A Q.complex g' (C.trans e).toHomeomorph) :
    IsSubdivision P' Q (C.trans e) g' a b where
  complex_eq := h.complex_eq
  isLinearChart := he
  isAlong_in x y hy := hi _ _ (h.isAlong_in x y hy)
  isAlong_out x y hy := ho _ _ (h.isAlong_out x y hy)

end IsSubdivision

end FurtherTheory
