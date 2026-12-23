/-
The pentagonator endomorphisms of a ribbon category are those of its delooping.
-/
import Canon.Lemmas.Links2.Proofs.DouglasReutter.Delooping

/-!
# The pentagonator endomorphism of a ribbon category

`DouglasReutter.ribbonPentagonPos` and `DouglasReutter.ribbonPentagonNeg` are composites of five
morphisms and a braiding in a ribbon category `C`: endomorphisms of a product of three objects.  The
official notion `DouglasReutter.State.tenJ`, the 10j symbol of a spherical prefusion 2-category, is
the trace of the pentagonator endomorphism of five 2-morphisms.  In a 2-category that deloops `C`
the endomorphisms agree, and so do their traces.

## Main results

* `Published2.Links.Delooping.tenJOfSign_eq_backTrace`: the official 10j symbol is the trace of the
  pentagonator endomorphism.
* `Published2.Links.Delooping.posEnd_eq_image`, `Published2.Links.Delooping.negEnd_eq_image`: the
  pentagonator endomorphism of the images of five morphisms of `C` is the image of their composite.
* `Published2.Links.Delooping.tenJ_eq_trace`: the official 10j symbol of a state that a labelling
  with objects of `C` describes is the trace of the composite.
-/

open CategoryTheory Bicategory SemistrictMonoidal MonoidalOpposite MonoidalCategory
open PreAbstractSimplicialComplex DouglasReutter

namespace Published2.Links.Delooping

universe w' w v u v₁ u₁ u₂

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B]
  [∀ a b : B, Preadditive (a ⟶ b)] {M : SemistrictMonoidal B}

section Pentagon

variable {V : Type u₂} [LinearOrder V] {K : PreAbstractSimplicialComplex V} (Γ : State M K)
  (ξ : K.OrdFourSimplex)

/-- The pentagonator endomorphism of five 2-morphisms of a state, at a 4-simplex of positive sign.
-/
abbrev posEnd (a₀ : Γ.AssocSpace true ξ.face0) (b₁ : Γ.AssocSpace false ξ.face1)
    (a₂ : Γ.AssocSpace true ξ.face2) (b₃ : Γ.AssocSpace false ξ.face3)
    (a₄ : Γ.AssocSpace true ξ.face4) :=
  pentagonPos M (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0)
    (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
    (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
    (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).hom a₄ a₂ a₀ b₃ b₁

/-- The pentagonator endomorphism of five 2-morphisms of a state, at a 4-simplex of negative sign.
-/
abbrev negEnd (b₀ : Γ.AssocSpace false ξ.face0) (a₁ : Γ.AssocSpace true ξ.face1)
    (b₂ : Γ.AssocSpace false ξ.face2) (a₃ : Γ.AssocSpace true ξ.face3)
    (b₄ : Γ.AssocSpace false ξ.face4) :=
  pentagonNeg M (Γ.hom ξ.face4.face3) (Γ.hom ξ.face4.face0) (Γ.hom ξ.face0.face0)
    (Γ.hom ξ.face4.face2) (Γ.hom ξ.face4.face1) (Γ.hom ξ.face0.face2) (Γ.hom ξ.face0.face1)
    (Γ.hom ξ.face2.face2) (Γ.hom ξ.face3.face1) (Γ.hom ξ.face1.face1)
    (M.interchange (Γ.hom ξ.face4.face3) (Γ.hom ξ.face0.face0)).inv a₁ a₃ b₀ b₂ b₄

/-- The official 10j symbol is the trace of the pentagonator endomorphism. -/
theorem tenJOfSign_eq_backTrace {k : Type w'} [Field k] [IsAlgClosed k]
    [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P) :
    (∀ a₀ b₁ a₂ b₃ a₄, Γ.tenJOfSign h S ξ true a₀ b₁ a₂ b₃ a₄ =
        h.endUnitEquiv (S.backTrace (posEnd Γ ξ a₀ b₁ a₂ b₃ a₄))) ∧
      ∀ b₀ a₁ b₂ a₃ b₄, Γ.tenJOfSign h S ξ false b₀ a₁ b₂ a₃ b₄ =
        h.endUnitEquiv (S.backTrace (negEnd Γ ξ b₀ a₁ b₂ a₃ b₄)) :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {F : C ⥤ EndUnit M}
  [@Functor.Braided C _ _ _ (EndUnit M) _ _ M.toGrayMonoid.endUnitBraided F]
  {a : K.OrdTriangle → C} {Y : K.OrdTriangle → EndUnit M}

/-- The image of a morphism between products of two objects, for objects that are isomorphic to the
images of the factors. -/
noncomputable abbrev image {a₁ a₂ b₁ b₂ : C} {Y₁ Y₂ Z₁ Z₂ : EndUnit M} (e₁ : F.obj a₁ ≅ Y₁)
    (e₂ : F.obj a₂ ≅ Y₂) (i₁ : F.obj b₁ ≅ Z₁) (i₂ : F.obj b₂ ≅ Z₂) (p : a₁ ⊗ a₂ ⟶ b₁ ⊗ b₂) :
    Y₁ ⊗ Y₂ ⟶ Z₁ ⊗ Z₂ :=
  let _ := M.toGrayMonoid.endUnitBraided
  (tensorImageIso F e₁ e₂).inv ≫ F.map p ≫ (tensorImageIso F i₁ i₂).hom

variable [Subsingleton B] {Γ ξ} (hY : ∀ t, HEq (Γ.hom t) (Y t).unmop) (e : ∀ t, F.obj (a t) ≅ Y t)

include hY

/-- The pentagonator endomorphism of the images of five morphisms of the ribbon category is the
image of their composite, at a 4-simplex of positive sign. -/
theorem posEnd_eq_image {a₀ : Γ.AssocSpace true ξ.face0} {b₁ : Γ.AssocSpace false ξ.face1}
    {a₂ : Γ.AssocSpace true ξ.face2} {b₃ : Γ.AssocSpace false ξ.face3}
    {a₄ : Γ.AssocSpace true ξ.face4}
    {p0123 : a ξ.face4.face1 ⊗ a ξ.face4.face3 ⟶ a ξ.face4.face2 ⊗ a ξ.face4.face0}
    {p0134 : a ξ.face2.face1 ⊗ a ξ.face2.face3 ⟶ a ξ.face2.face2 ⊗ a ξ.face2.face0}
    {p1234 : a ξ.face0.face1 ⊗ a ξ.face0.face3 ⟶ a ξ.face0.face2 ⊗ a ξ.face0.face0}
    {m0124 : a ξ.face3.face2 ⊗ a ξ.face3.face0 ⟶ a ξ.face3.face1 ⊗ a ξ.face3.face3}
    {m0234 : a ξ.face1.face2 ⊗ a ξ.face1.face0 ⟶ a ξ.face1.face1 ⊗ a ξ.face1.face3}
    (c₄ : CellEq a₄ (image (e _) (e _) (e _) (e _) p0123).unmop)
    (c₂ : CellEq a₂ (image (e _) (e _) (e _) (e _) p0134).unmop)
    (c₀ : CellEq a₀ (image (e _) (e _) (e _) (e _) p1234).unmop)
    (c₃ : CellEq b₃ (image (e _) (e _) (e _) (e _) m0124).unmop)
    (c₁ : CellEq b₁ (image (e _) (e _) (e _) (e _) m0234).unmop) :
    let _ := M.toGrayMonoid.endUnitBraided
    let i := tensorImageIso F (e ξ.face1.face1)
      (tensorImageIso F (e ξ.face4.face1) (e ξ.face4.face3))
    CellEq (posEnd Γ ξ a₀ b₁ a₂ b₃ a₄)
      (i.inv ≫ F.map (ribbonPentagonPos p0123 p0134 p1234 m0124 m0234) ≫ i.hom).unmop := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  have c := cellEq_pentagonPos (M := M) (hY ξ.face4.face3) (hY ξ.face4.face0) (hY ξ.face0.face0)
    (hY ξ.face2.face2) (hY ξ.face3.face1) (hY ξ.face1.face1) c₄ c₂ c₀ c₃ c₁
  have hm := map_ribbonPentagonPos F (e ξ.face4.face3) (e ξ.face4.face2) (e ξ.face2.face2)
    (e ξ.face4.face1) (e ξ.face3.face1) (e ξ.face1.face1) (e ξ.face4.face0) (e ξ.face0.face2)
    (e ξ.face0.face1) (e ξ.face0.face0) p0123 p0134 p1234 m0124 m0234
  exact c.trans (CellEq.of_eq (congrArg Quiver.Hom.unmop hm))

/-- The pentagonator endomorphism of the images of five morphisms of the ribbon category is the
image of their composite, at a 4-simplex of negative sign. -/
theorem negEnd_eq_image {b₀ : Γ.AssocSpace false ξ.face0} {a₁ : Γ.AssocSpace true ξ.face1}
    {b₂ : Γ.AssocSpace false ξ.face2} {a₃ : Γ.AssocSpace true ξ.face3}
    {b₄ : Γ.AssocSpace false ξ.face4}
    {p0234 : a ξ.face1.face1 ⊗ a ξ.face1.face3 ⟶ a ξ.face1.face2 ⊗ a ξ.face1.face0}
    {p0124 : a ξ.face3.face1 ⊗ a ξ.face3.face3 ⟶ a ξ.face3.face2 ⊗ a ξ.face3.face0}
    {m1234 : a ξ.face0.face2 ⊗ a ξ.face0.face0 ⟶ a ξ.face0.face1 ⊗ a ξ.face0.face3}
    {m0134 : a ξ.face2.face2 ⊗ a ξ.face2.face0 ⟶ a ξ.face2.face1 ⊗ a ξ.face2.face3}
    {m0123 : a ξ.face4.face2 ⊗ a ξ.face4.face0 ⟶ a ξ.face4.face1 ⊗ a ξ.face4.face3}
    (c₁ : CellEq a₁ (image (e _) (e _) (e _) (e _) p0234).unmop)
    (c₃ : CellEq a₃ (image (e _) (e _) (e _) (e _) p0124).unmop)
    (c₀ : CellEq b₀ (image (e _) (e _) (e _) (e _) m1234).unmop)
    (c₂ : CellEq b₂ (image (e _) (e _) (e _) (e _) m0134).unmop)
    (c₄ : CellEq b₄ (image (e _) (e _) (e _) (e _) m0123).unmop) :
    let _ := M.toGrayMonoid.endUnitBraided
    let i := tensorImageIso F (e ξ.face1.face1)
      (tensorImageIso F (e ξ.face4.face1) (e ξ.face4.face3))
    CellEq (negEnd Γ ξ b₀ a₁ b₂ a₃ b₄)
      (i.inv ≫ F.map (ribbonPentagonNeg p0234 p0124 m1234 m0134 m0123) ≫ i.hom).unmop := by
  let _ : BraidedCategory (EndUnit M) := M.toGrayMonoid.endUnitBraided
  have c := cellEq_pentagonNeg (M := M) (hY ξ.face4.face3) (hY ξ.face4.face0) (hY ξ.face0.face0)
    (hY ξ.face2.face2) (hY ξ.face3.face1) (hY ξ.face1.face1) c₁ c₃ c₀ c₂ c₄
  have hm := map_ribbonPentagonNeg F (e ξ.face4.face3) (e ξ.face4.face2) (e ξ.face2.face2)
    (e ξ.face4.face1) (e ξ.face3.face1) (e ξ.face1.face1) (e ξ.face4.face0) (e ξ.face0.face2)
    (e ξ.face0.face1) (e ξ.face0.face0) p0234 p0124 m1234 m0134 m0123
  exact c.trans (CellEq.of_eq (congrArg Quiver.Hom.unmop hm))

end Pentagon

section Trace

variable {k : Type w'} [Field k] [IsAlgClosed k] {C : Type u₁} [Category.{v₁} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [BraidedCategory C] [Canon.RibbonCategory C]
  [Canon.IsFiniteSemisimpleSpherical k C] [∀ a b : B, Linear k (a ⟶ b)] (h : M.IsPrefusion k)
  {P : M.PlanarPivotal} {S : Pivotal P} {X : Type u₂} [TopologicalSpace X] {T : TriangulationB X}

/-- At a 4-simplex of an oriented triangulation the official 10j symbol of a state that a labelling
describes is the trace of the composite of the five morphisms in the ribbon category: the positive
composite if the orientation agrees with the order of the vertices, and the negative one if not. -/
theorem tenJ_eq_trace {a : T.complex.toPreAbstractSimplicialComplex.OrdTriangle → C}
    {Γ : State M T.complex.toPreAbstractSimplicialComplex} (D : Description h S a Γ)
    (oT : T.Orientation 4) (ξ : T.complex.toPreAbstractSimplicialComplex.OrdFourSimplex)
    (p : ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      a κ.face1 ⊗ a κ.face3 ⟶ a κ.face2 ⊗ a κ.face0)
    (m : ∀ κ : T.complex.toPreAbstractSimplicialComplex.OrdTetrahedron,
      a κ.face2 ⊗ a κ.face0 ⟶ a κ.face1 ⊗ a κ.face3) :
    let x := fun s κ => Γ.assocVector (fun κ => D.pos κ (p κ)) (fun κ => D.neg κ (m κ)) s κ
    Γ.tenJ h S oT ξ (x _ ξ.face0) (x _ ξ.face1) (x _ ξ.face2) (x _ ξ.face3) (x _ ξ.face4) =
      Canon.endScalar k (Canon.catTrace (if agreesWithOrder oT ξ then
        ribbonPentagonPos (p ξ.face4) (p ξ.face2) (p ξ.face0) (m ξ.face3) (m ξ.face1)
      else
        ribbonPentagonNeg (p ξ.face1) (p ξ.face3) (m ξ.face0) (m ξ.face2) (m ξ.face4))) := by
  refine (tenJ_eq h S D oT ξ p m).trans ?_
  split_ifs <;> rfl

end Trace

end Published2.Links.Delooping
