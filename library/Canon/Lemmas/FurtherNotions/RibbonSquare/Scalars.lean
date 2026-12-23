/-
Values of the evaluation functor of Reshetikhin and Turaev on coloured ribbon diagrams over the
square, for colours in a pointed category.
-/
import Canon.Lemmas.FurtherNotions.RibbonIsotopy.Evaluation
import Canon.Lemmas.Tangle.LinkingScalar
import Canon.Lemmas.TensorCat.PointedSymmetric

/-!
# Scalars of ribbon diagrams over the square

The colours are the objects of the pointed ribbon category of the bicharacter
`((a, b), (c, d)) ↦ 2 ^ (a d)` on `ℤ × ℤ`, with rational scalars. The evaluation functor sends every
morphism of ribbon diagrams with these colours to a morphism with a scalar. The scalars tell the
structure morphisms of the ribbon diagrams over the square from one another: full turns in the two
senses differ, and so do crossings in the two senses, while associators and unitors do not turn.

## Main definitions and results

* `FurtherNotions.RibbonSquare.scalar`: the scalar of a morphism.
* `FurtherNotions.RibbonSquare.scalar_twistHom`: the scalar of the full turn of one point.
* `FurtherNotions.RibbonSquare.scalar_tensorHom`: the scalar of a tensor product of endomorphisms.
* `FurtherNotions.RibbonSquare.scalar_braidHom_comp`: the scalar of the double crossing.
* `FurtherNotions.RibbonSquare.scalar_assocHom`, `FurtherNotions.RibbonSquare.scalar_leftUnitorHom`,
  `FurtherNotions.RibbonSquare.scalar_rightUnitorHom`: the scalars of the associator and the unitors.
-/

open CategoryTheory MonoidalCategory RibbonGraphB TensorCat

noncomputable section

namespace FurtherNotions.RibbonSquare

/-- The colours: the pointed category of the bicharacter `((a, b), (c, d)) ↦ 2 ^ (a d)`. -/
abbrev Degrees : Type := Pointed TangleB.FT.linkingBicharacter

/-- The object with one point at the centre of the square, of direction `+` and of the colour of
degree `(a, b)`. -/
def dot (a b : ℤ) : RibbonCat ℚ Degrees :=
  Boundary.point (1 / 2, 1 / 2) half_mem_openSquare ⟨(a, b)⟩ true

/-- The scalar of the value of a morphism of ribbon diagrams. -/
def scalar {A B : RibbonCat ℚ Degrees} (f : A ⟶ B) : ℚ :=
  Pointed.scalar ((RibbonIsotopy.evaluation ℚ TangleB.FT.isRibbon_linking).map f)

/-- The scalar of a composite is the product of the scalars. -/
theorem scalar_comp {A B D : RibbonCat ℚ Degrees} (f : A ⟶ B) (g : B ⟶ D) :
    scalar (f ≫ g) = scalar f * scalar g := by
  rw [scalar, Functor.map_comp, Pointed.scalar_comp]
  rfl

/-- The scalar of an identity is `1`. -/
theorem scalar_id (A : RibbonCat ℚ Degrees) : scalar (𝟙 A) = 1 := by
  rw [scalar, CategoryTheory.Functor.map_id, Pointed.scalar_id]

/-- The degree of the value of an object with one point is the degree of its colour. -/
theorem deg_evaluation_dot (a b : ℤ) :
    ((RibbonIsotopy.evaluation ℚ TangleB.FT.isRibbon_linking).obj (dot a b)).deg = (a, b) := by
  have h := (RibbonIsotopy.evaluation_obj ℚ TangleB.FT.isRibbon_linking (dot a b)).trans
    (Boundary.evalObj_of_pts_eq_singleton
      (a := ((1 / 2, 1 / 2), (1, 0), (⟨(a, b)⟩ : Degrees), true)) rfl rfl)
  rw [h]

/-- The scalar of the full turn of one point of degree `(a, b)` is `2 ^ (a b)`. -/
theorem scalar_twistHom (a b : ℤ) :
    scalar (A := dot a b) (B := dot a b) (RibbonCat.twistHom ℚ (dot a b)) = 2 ^ (a * b) := by
  have h := (RibbonIsotopy.isRibbonFunctor_evaluation ℚ TangleB.FT.isRibbon_linking).2.2 (dot a b)
  have h' := congrArg Pointed.scalar h
  rw [TangleB.FT.scalar_quadraticTwist_linking, deg_evaluation_dot] at h'
  exact h'

attribute [local instance] RibbonCat.monoidalCategory RibbonCat.braidedCategory
  RibbonCat.rightRigidCategory RibbonCat.centringFunctorBraided IsCentredEvaluation.functorBraided

/-- The scalar of the tensor product of two endomorphisms is the product of the scalars. -/
theorem scalar_tensorHom {A B : RibbonCat ℚ Degrees} (f : A ⟶ A) (g : B ⟶ B) :
    scalar (A := Boundary.tensor A B) (B := Boundary.tensor A B) (RibbonCat.tensorHom ℚ f g) =
      scalar f * scalar g := by
  let F := RibbonIsotopy.evaluation ℚ TangleB.FT.isRibbon_linking
  have h := congrArg Pointed.scalar (Functor.Monoidal.map_tensor F f g)
  rw [Pointed.scalar_comp, Pointed.scalar_comp, Pointed.scalar_tensorHom] at h
  have hi : Pointed.scalar (Functor.LaxMonoidal.μ F A B) *
      Pointed.scalar (Functor.OplaxMonoidal.δ F A B) = 1 := by
    rw [← Pointed.scalar_comp, Functor.Monoidal.μ_δ, Pointed.scalar_id]
  refine h.trans ?_
  change _ * ((scalar f * scalar g) * _) = _
  linear_combination (scalar f * scalar g) * hi

/-- The scalar of the crossing of two points followed by the crossing back. -/
theorem scalar_braidHom_comp (a b c d : ℤ) :
    scalar (A := Boundary.tensor (dot a b) (dot c d)) (B := Boundary.tensor (dot a b) (dot c d))
      (RibbonCat.stackHom ℚ (RibbonCat.braidHom ℚ (dot a b) (dot c d))
        (RibbonCat.braidHom ℚ (dot c d) (dot a b))) = 2 ^ (a * d) * 2 ^ (c * b) := by
  let F := RibbonIsotopy.evaluation ℚ TangleB.FT.isRibbon_linking
  have hb : ∀ A B : RibbonCat ℚ Degrees, scalar (β_ A B).hom =
      Pointed.scalar (Functor.OplaxMonoidal.δ F A B) *
        (TangleB.FT.linkingBicharacter.toFun (F.obj A).deg (F.obj B).deg *
          Pointed.scalar (Functor.LaxMonoidal.μ F B A)) := fun A B => by
    have h := congrArg Pointed.scalar (Functor.map_braiding F A B)
    rwa [Pointed.scalar_comp, Pointed.scalar_comp, Pointed.scalar_braiding_hom] at h
  have hi : ∀ A B : RibbonCat ℚ Degrees, Pointed.scalar (Functor.LaxMonoidal.μ F A B) *
      Pointed.scalar (Functor.OplaxMonoidal.δ F A B) = 1 := fun A B => by
    rw [← Pointed.scalar_comp, Functor.Monoidal.μ_δ, Pointed.scalar_id]
  have hx : (F.obj (dot a b)).deg = (a, b) := deg_evaluation_dot a b
  have hy : (F.obj (dot c d)).deg = (c, d) := deg_evaluation_dot c d
  refine (scalar_comp (β_ (dot a b) (dot c d)).hom (β_ (dot c d) (dot a b)).hom).trans ?_
  rw [hb, hb, hx, hy]
  have e1 := hi (dot a b) (dot c d)
  have e2 := hi (dot c d) (dot a b)
  have e3 : (TangleB.FT.linkingBicharacter.toFun (a, b) (c, d) : ℚ) = 2 ^ (a * d) := by
    simp [TangleB.FT.linkingBicharacter]
  have e4 : (TangleB.FT.linkingBicharacter.toFun (c, d) (a, b) : ℚ) = 2 ^ (c * b) := by
    simp [TangleB.FT.linkingBicharacter]
  rw [e3, e4]
  linear_combination (2 ^ (a * d) * 2 ^ (c * b) *
    (Pointed.scalar (Functor.LaxMonoidal.μ F (dot c d) (dot a b)) *
      Pointed.scalar (Functor.OplaxMonoidal.δ F (dot c d) (dot a b)))) * e1 +
    2 ^ (a * d) * 2 ^ (c * b) * e2

/-! ### Objects on the centre line -/

/-- The chosen centring of an object with points on the centre line is the identity. -/
theorem centring_eq {A : RibbonCat ℚ Degrees} (hA : Boundary.IsCentred A)
    (hne : (Boundary.pts A).Nonempty) : RibbonCat.centring ℚ A = ⟨A, hA, Iso.refl A, rfl⟩ := by
  have hf : Boundary.IsFlat A (1 / 2) := ⟨by norm_num, fun a ha => hA a ha⟩
  have e : hf.centre = A := by
    have h : ∀ a ∈ Boundary.pts A, Boundary.movePt (Block.recentre (1 / 2)) a = a := fun a ha => by
      rw [hf.movePt_recentre ha]
      exact Prod.ext (Prod.ext (hA a ha).1.symm rfl) (Prod.ext (hA a ha).2.symm rfl)
    exact Boundary.eq_of_pts_eq ((Set.image_congr h).trans (Set.image_id' _))
  have key : ∀ (B : Boundary Degrees) (hB : B.IsCentred)
      (h₁ : Boundary.pts A = ⋃ _ : Fin 1,
        Boundary.movePt (Block.slab (1 / 2) (1 / 2)) '' hf.model.pts)
      (h₂ : B.pts = ⋃ _ : Fin 1, Boundary.movePt (Block.slab (1 / 2) (1 / 2)) '' hf.model.pts)
      (i : A ≅ B) (_ : i.hom = RibbonCat.slideHom ℚ (fun _ : Fin 1 => hf.model)
        (Block.isStrip_single (Block.isRect_slab_self hf.1))
        (Block.isStrip_single (Block.isRect_slab_half hf.1)) h₁ h₂)
      (hp : (Boundary.pointList B).map Boundary.ptObj = (Boundary.pointList A).map Boundary.ptObj),
      B = A → (⟨B, hB, i, hp⟩ : RibbonCat.Centring ℚ A) = ⟨A, hA, Iso.refl A, rfl⟩ := by
    rintro B hB h₁ h₂ i hi hp rfl
    obtain rfl : i = Iso.refl _ := Iso.ext (hi.trans (RibbonCat.slideHom_self ℚ _ _))
    rfl
  rw [RibbonCat.centring_eq_flatCentring ℚ hf hne]
  exact key _ _ hf.pts_eq_iUnion hf.pts_centre_eq_iUnion _ rfl _ e

/-- Between objects with points on the centre line the scalar of a morphism is that of its value. -/
theorem scalar_eq_of_isCentred {A B : RibbonCat ℚ Degrees} (hA : Boundary.IsCentred A)
    (hB : Boundary.IsCentred B) (hA' : (Boundary.pts A).Nonempty)
    (hB' : (Boundary.pts B).Nonempty) (f : A ⟶ B) :
    scalar f = Pointed.scalar
      ((isCentredEvaluation_presentedVal TangleB.FT.isRibbon_linking).evalHom ℚ hA hB f) := by
  have key : ∀ (c : RibbonCat.Centring ℚ A) (d : RibbonCat.Centring ℚ B),
      c = ⟨A, hA, Iso.refl A, rfl⟩ → d = ⟨B, hB, Iso.refl B, rfl⟩ →
      Pointed.scalar ((isCentredEvaluation_presentedVal TangleB.FT.isRibbon_linking).evalHom ℚ
        c.centred d.centred (c.iso.inv ≫ f ≫ d.iso.hom)) = Pointed.scalar
      ((isCentredEvaluation_presentedVal TangleB.FT.isRibbon_linking).evalHom ℚ hA hB f) := by
    rintro _ _ rfl rfl
    simp only [Iso.refl_inv, Iso.refl_hom, Category.id_comp, Category.comp_id]
  exact key _ _ (centring_eq hA hA') (centring_eq hB hB')

/-- The unit object has no point off the centre line. -/
theorem isCentred_empty : Boundary.IsCentred (Boundary.empty (C := Degrees)) :=
  fun _ h => h.elim

/-- The point of an object with one point is on the centre line. -/
theorem isCentred_dot (a b : ℤ) : Boundary.IsCentred (dot a b) :=
  Boundary.isCentred_of_pts_eq_singleton rfl

/-- The scalar of the associator of three points is `1`. -/
theorem scalar_assocHom (a b c d e f : ℤ) :
    scalar (A := Boundary.tensor (Boundary.tensor (dot a b) (dot c d)) (dot e f))
      (B := Boundary.tensor (dot a b) (Boundary.tensor (dot c d) (dot e f)))
      (RibbonCat.assocHom ℚ (dot a b) (dot c d) (dot e f)) = 1 :=
  (scalar_eq_of_isCentred
    (((isCentred_dot a b).tensor (isCentred_dot c d)).tensor (isCentred_dot e f))
    ((isCentred_dot a b).tensor ((isCentred_dot c d).tensor (isCentred_dot e f)))
    ((Set.singleton_nonempty _).image _).inr ((Set.singleton_nonempty _).image _).inl _).trans
      ((congrArg Pointed.scalar (IsCentredEvaluation.evalHom_assocHom _ ℚ (isCentred_dot a b)
        (isCentred_dot c d) (isCentred_dot e f) _ _)).trans (Pointed.scalar_eqToHom _))

/-- The scalar of the left unitor of one point is `1`. -/
theorem scalar_leftUnitorHom (a b : ℤ) :
    scalar (A := Boundary.tensor Boundary.empty (dot a b)) (B := dot a b)
      (RibbonCat.leftUnitorHom ℚ (dot a b)) = 1 :=
  (scalar_eq_of_isCentred (isCentred_empty.tensor (isCentred_dot a b))
    (isCentred_dot a b) ((Set.singleton_nonempty _).image _).inr (Set.singleton_nonempty _)
    _).trans ((congrArg Pointed.scalar (IsCentredEvaluation.evalHom_leftUnitorHom _ ℚ _ _)).trans
      (Pointed.scalar_eqToHom _))

/-- The scalar of the right unitor of one point is `1`. -/
theorem scalar_rightUnitorHom (a b : ℤ) :
    scalar (A := Boundary.tensor (dot a b) Boundary.empty) (B := dot a b)
      (RibbonCat.rightUnitorHom ℚ (dot a b)) = 1 :=
  (scalar_eq_of_isCentred ((isCentred_dot a b).tensor isCentred_empty)
    (isCentred_dot a b) ((Set.singleton_nonempty _).image _).inl (Set.singleton_nonempty _)
    _).trans ((congrArg Pointed.scalar (IsCentredEvaluation.evalHom_rightUnitorHom _ ℚ _ _)).trans
      (Pointed.scalar_eqToHom _))

end FurtherNotions.RibbonSquare
