/-
Any two componentwise-signature bordism bicategories are equivalent.
-/
import Canon.Lemmas.BordismPresentation.Signature.Laws.SamePieces
import Canon.Lemmas.BordismPresentation.Signature.Locality.Gluing
import Canon.Lemmas.BordismPresentation.Signature.Monoidal.Segmented
import Canon.Lemmas.FurtherTheory.BordismCellsRecover
import Canon.Lemmas.FurtherTheory.SignatureBicategory.Existence

/-!
# Uniqueness of the componentwise-signature bordism bicategory

A bicategory whose cells are the manifolds with their bounding manifolds and whose compositions
glue them (`BordismB.CSig.BicategoryCells`) depends on choices of gluings.  Where signatures
determine bounding 4-manifolds up to bordism, these choices do not matter: reading each cell as
its manifolds is a pseudofunctor to the bicategory of any one system of choices, bijective on the
cells.  Its comparisons of composites and of identities are the mapping cylinders, of signature
weight zero, of the diffeomorphisms which respect the pieces.

## Main definitions

* `FurtherTheory.SignatureBicategory.toSigBicat K G hL`: the pseudofunctor.

## Main results

* `FurtherTheory.SignatureBicategory.exists_pseudofunctor_bijective`: one bicategory receives such
  a pseudofunctor from every componentwise-signature bordism bicategory.
-/

open CategoryTheory Bicategory Set Function

noncomputable section

namespace FurtherTheory.SignatureBicategory

open BordismB BordismB.CSig BordismB.TwoBordism BordismPresentation.Signature

/-- A vertical composite is determined where signatures determine the classes. -/
theorem eq_of_isVComp {A B : Obj} (hdet : WeightsDetermine A B) {f g h : CSig.Hom A B}
    {a : TwoClass f g} {b : TwoClass g h} {c c' : TwoClass f h} (hc : a.IsVComp b c)
    (hc' : a.IsVComp b c') : c = c' := by
  obtain ⟨x, y, z, hx, hy, rfl, hg⟩ := hc
  obtain ⟨x', y', z', hx', hy', rfl, hg'⟩ := hc'
  obtain ⟨j₁, j₂, i₁, i₂, hG⟩ := exists_isGluedBy hg
  obtain ⟨j₁', j₂', i₁', i₂', hG'⟩ := exists_isGluedBy hg'
  obtain ⟨φ₁, h₁⟩ := (isRelated_of_mk_eq_mk (hx.trans hx'.symm)).exists_shiftsBy
  obtain ⟨φ₂, h₂⟩ := (isRelated_of_mk_eq_mk (hy.trans hy'.symm)).exists_shiftsBy
  obtain ⟨Ψ, hΨ⟩ := hG.exists_shiftsBy (gluingLocality A B) hG' h₁ h₂
  refine (hΨ.isRelated fun U hU => ?_).mk_eq_mk hdet
  rw [componentSum_add, componentSum_pushComponents _ (isClopen_trace z hU),
    componentSum_pushComponents _ (isClopen_trace z hU), componentSum_zero, componentSum_zero,
    add_zero]

/-- The mapping cylinder of weight zero of a diffeomorphism which extends over the bounding
3-manifolds is inverse to that of the inverse diffeomorphism. -/
theorem vcomp_cyl_symm (G : GluingData) (hL : IsLocal) {A B : Obj} {f g : CSig.Hom A B}
    {p : CollarDiffeo f.bordism g.bordism} (hp : ExtendsOverBounding (f := f) (g := g) p) :
    G.operations.vcomp (G.operations.cyl f g p) (G.operations.cyl g f p.symm) =
      G.operations.idCell f := by
  have hP := G.isClosedStructural hL isNeutral isZeroGluing
  refine (G.operationLaws hL isNeutral isZeroGluing).eq_of_structural hP
    (hP.vcomp (G.isStructuralCell_cyl hp) (G.isStructuralCell_cyl hp.symm)) (hP.idCell f) ?_
  simp [G.operations.bordismClass_vcomp, Class.vcomp_ofDiffeo_symm]

/-- The mapping cylinders of weight zero of a diffeomorphism which extends over the bounding
3-manifolds and of its inverse, as an isomorphism of 1-morphisms. -/
def cylIso (G : GluingData) (hL : IsLocal) {A B : Obj} {f g : CSig.Hom A B}
    (p : CollarDiffeo f.bordism g.bordism) (hp : ExtendsOverBounding (f := f) (g := g) p) :
    letI := homCategory (G.operationLaws hL isNeutral isZeroGluing) A B
    f ≅ g :=
  letI := homCategory (G.operationLaws hL isNeutral isZeroGluing) A B
  { hom := G.operations.cyl f g p
    inv := G.operations.cyl g f p.symm
    hom_inv_id := vcomp_cyl_symm G hL hp
    inv_hom_id := vcomp_cyl_symm G hL hp.symm }

variable {C : Type 1} [Bicategory.{1, 1} C] {obj : C ≃ Obj}
  {hom : ∀ {a b : C}, (a ⟶ b) ≃ CSig.Hom (obj a) (obj b)}
  {hom₂ : ∀ {a b : C} {f g : a ⟶ b}, (f ⟶ g) ≃ TwoClass (hom f) (hom g)}
  {K₀ : BordismB.BicategoryCells 1 C (fun a => (obj a).manifold) (fun f => (hom f).bordism)
    (fun η => (hom₂ η).bordismClass)}
  (K : CSig.BicategoryCells C obj hom hom₂ K₀) (G : GluingData) {a b c d : C}

include K

/-- The diffeomorphism from the surface of a composite onto the glued surface extends over the
bounding 3-manifolds. -/
theorem extendsOverBounding_compDiffeo (f : a ⟶ b) (g : b ⟶ c) :
    ExtendsOverBounding (f := hom (f ≫ g)) (g := (G.operations.compData (hom f) (hom g)).toHom)
      (compDiffeo K₀ f g) :=
  isFillable_id_iff.1 (IsFillable.glue (K.isGluing f g) (G.isCollaredGluing _ _).isGluing
    (.refl _) (.refl _) surjective_id (compDiffeo_inl K₀ f g) (compDiffeo_inr K₀ f g))

/-- The diffeomorphism from the surface of an identity onto the cylinder extends over the bounding
3-manifolds. -/
theorem extendsOverBounding_idDiffeo (a : C) :
    ExtendsOverBounding (f := hom (𝟙 a)) (g := (G.operations.idData (obj a)).toHom)
      (idDiffeo K₀ a) := by
  obtain ⟨φ, k, hk, h⟩ := isSegmented_of_isProductOver (f := hom (𝟙 a))
    (Homeomorph.refl (obj a).bounding.carrier) (K.hom_id a)
  obtain ⟨φ', k', hk', h'⟩ := isSegmented_of_isProductOver
    (f := (G.operations.idData (obj a)).toHom) (Homeomorph.refl (obj a).bounding.carrier)
    (G.isProductOver_idData (obj a))
  have hp := hk.unique (hk'.of_collars (idDiffeo K₀ a).toDiffeomorph (idDiffeo K₀ a).preserves
    (idDiffeo_collars K₀ a).1 (idDiffeo_collars K₀ a).2)
  refine h.extendsOverBounding h' _ fun x => ?_
  rw [hp.2]
  rfl

/-- **The comparison of composites is natural**: a horizontal composite is read as the horizontal
composite between the glued surfaces. -/
theorem vcomp_cyl_compDiffeo (hL : IsLocal) {f f' : a ⟶ b} {g g' : b ⟶ c} (η : f ⟶ f')
    (θ : g ⟶ g') :
    G.operations.vcomp (hom₂ ((η ▷ g) ≫ (f' ◁ θ)))
        (G.operations.cyl (hom (f' ≫ g')) (G.operations.compData (hom f') (hom g')).toHom
          (compDiffeo K₀ f' g')) =
      G.operations.vcomp (G.operations.cyl (hom (f ≫ g))
        (G.operations.compData (hom f) (hom g)).toHom (compDiffeo K₀ f g))
        (G.operations.hcomp (hom₂ η) (hom₂ θ)) := by
  obtain ⟨x, y, z, hx, hy, hz, j, j', i, i', hX, hp, eS, eS', eT, eT', eB, eB', eI, eO⟩ :=
    K.isHComp η θ
  obtain ⟨w, _, _, _, _, hw⟩ := G.exists_horizontal x y
  have hrange : range z.boundaryIncl = i '' (range (x.boundaryIncl ∘ x.inclIn) ∪ endFaces x) ∪
      i' '' (endFaces y ∪ range (y.boundaryIncl ∘ y.inclOut)) := by
    rw [range_boundaryIncl_eq, middleFaces,
      show z.boundaryIncl ∘ z.inclIn = i ∘ x.boundaryIncl ∘ x.inclIn from funext eI,
      show z.boundaryIncl ∘ z.inclOut = i' ∘ y.boundaryIncl ∘ y.inclOut from funext eO,
      range_comp i, range_comp i',
      range_eq_union_image (k := z.boundaryIncl ∘ z.inclSource) (i := i) (j := i')
        (u := x.boundaryIncl ∘ x.inclSource) (v := y.boundaryIncl ∘ y.inclSource)
        (K.isGluing f g).2.1.2.2.1.1 eS eS',
      range_eq_union_image (k := z.boundaryIncl ∘ z.inclBordism) (i := i) (j := i')
        (u := x.boundaryIncl ∘ x.inclBordism) (v := y.boundaryIncl ∘ y.inclBordism)
        hX.2.2.1.2.2.1.1 eB eB',
      range_eq_union_image (k := z.boundaryIncl ∘ z.inclTarget) (i := i) (j := i')
        (u := x.boundaryIncl ∘ x.inclTarget) (v := y.boundaryIncl ∘ y.inclTarget)
        (K.isGluing f' g').2.1.2.2.1.1 eT eT']
    simp only [endFaces, image_union]
    ac_rfl
  obtain ⟨ψ, Φ, r, hψ, htr, hr, hin, hout, hsrc, htgt⟩ :=
    exists_transports_of_pieces hX hp eB eB' hrange hw
  obtain ⟨s, hs, hs0, hsm⟩ := G.exists_rep_cyl (hom (f ≫ g))
    (G.operations.compData (hom f) (hom g)).toHom (compDiffeo K₀ f g)
  obtain ⟨t, ht, ht0, htm⟩ := G.exists_rep_cyl (hom (f' ≫ g'))
    (G.operations.compData (hom f') (hom g')).toHom (compDiffeo K₀ f' g')
  obtain ⟨v, _, _, _, _, hv⟩ := G.exists_stacked z t
  obtain ⟨v', _, _, _, _, hv'⟩ := G.exists_stacked s w
  rw [← hx, ← hy, ← hz, ← hs, ← ht, G.hcomp_mk hL hw, G.vcomp_mk hL hv]
  refine Eq.trans ?_ (G.vcomp_mk hL hv').symm
  exact mk_eq_mk_of_transports_cylinders (hL.determine _ _) hψ htr hr
    (hsrc _ (compDiffeo_inl K₀ f g) (compDiffeo_inr K₀ f g))
    (htgt _ (compDiffeo_inl K₀ f' g') (compDiffeo_inr K₀ f' g')) hin hout
    ((congrArg TwoClass.bordismClass hs).trans (G.operations.bordismClass_cyl _ _ _))
    ((congrArg TwoClass.bordismClass ht).trans (G.operations.bordismClass_cyl _ _ _)) hv hv'
    (isNeutral.stacked_left hv ((extendsOverBounding_compDiffeo K G f' g').isGood htm).2 ht0)
    (isNeutral.stacked_right hv' ((extendsOverBounding_compDiffeo K G f g).isGood hsm).1 hs0)

/-- An identity 2-cell is read as the identity 2-morphism. -/
theorem hom₂_id (hL : IsLocal) (f : a ⟶ b) : hom₂ (𝟙 f) = G.operations.idCell (hom f) :=
  WeightsDetermine.eq_of_hasZeroSignature (hL.determine _ _) (K.hom₂_id f)
    (G.operations.hasZeroSignature_lift _ _ _)
    ((K₀.hom₂_id f).trans (G.operations.bordismClass_idCell _).symm)

/-- An associator is read as the associator of the glued surfaces. -/
theorem hom₂_associator_eq (hL : IsLocal) (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    hom₂ (α_ f g h).hom = G.operations.vcomp (G.operations.cyl (hom ((f ≫ g) ≫ h))
      (G.operations.compData (hom (f ≫ g)) (hom h)).toHom (compDiffeo K₀ (f ≫ g) h))
      (G.operations.vcomp (G.operations.hcomp (G.operations.cyl (hom (f ≫ g))
        (G.operations.compData (hom f) (hom g)).toHom (compDiffeo K₀ f g))
        (G.operations.idCell (hom h)))
        (G.operations.vcomp (G.operations.assocHom (hom f) (hom g) (hom h))
          (G.operations.vcomp (G.operations.hcomp (G.operations.idCell (hom f))
            (G.operations.cyl (G.operations.compData (hom g) (hom h)).toHom (hom (g ≫ h))
              (compDiffeo K₀ g h).symm))
            (G.operations.cyl (G.operations.compData (hom f) (hom (g ≫ h))).toHom
              (hom (f ≫ g ≫ h)) (compDiffeo K₀ f (g ≫ h)).symm)))) := by
  have hP := G.isClosedStructural hL isNeutral isZeroGluing
  have hc := fun {a b c : C} (f : a ⟶ b) (g : b ⟶ c) => extendsOverBounding_compDiffeo K G f g
  refine WeightsDetermine.eq_of_hasZeroSignature (hL.determine _ _) (K.associator f g h)
    (hP.vcomp (G.isStructuralCell_cyl (hc (f ≫ g) h))
      (hP.vcomp (hP.hcomp (G.isStructuralCell_cyl (hc f g)) (hP.idCell (hom h)))
        (hP.vcomp (hP.assocHom (hom f) (hom g) (hom h))
          (hP.vcomp (hP.hcomp (hP.idCell (hom f)) (G.isStructuralCell_cyl (hc g h).symm))
            (G.isStructuralCell_cyl (hc f (g ≫ h)).symm))))).1 ?_
  simp only [Operations.assocHom, G.operations.bordismClass_vcomp,
    G.operations.bordismClass_hcomp, G.operations.bordismClass_cyl,
    G.operations.bordismClass_idCell]
  exact (toCobBicat K₀).map₂_associator f g h

/-- A left unitor is read as the left unitor of the glued surfaces. -/
theorem hom₂_leftUnitor_eq (hL : IsLocal) (f : a ⟶ b) :
    hom₂ (λ_ f).hom = G.operations.vcomp (G.operations.cyl (hom (𝟙 a ≫ f))
      (G.operations.compData (hom (𝟙 a)) (hom f)).toHom (compDiffeo K₀ (𝟙 a) f))
      (G.operations.vcomp (G.operations.hcomp (G.operations.cyl (hom (𝟙 a))
        (G.operations.idData (obj a)).toHom (idDiffeo K₀ a)) (G.operations.idCell (hom f)))
        (G.operations.leftHom (hom f))) := by
  have hP := G.isClosedStructural hL isNeutral isZeroGluing
  refine WeightsDetermine.eq_of_hasZeroSignature (hL.determine _ _) (K.leftUnitor f)
    (hP.vcomp (G.isStructuralCell_cyl (extendsOverBounding_compDiffeo K G (𝟙 a) f))
      (hP.vcomp (hP.hcomp (G.isStructuralCell_cyl (extendsOverBounding_idDiffeo K G a))
        (hP.idCell (hom f))) (hP.leftHom (hom f)))).1 ?_
  simp only [Operations.leftHom, G.operations.bordismClass_vcomp,
    G.operations.bordismClass_hcomp, G.operations.bordismClass_cyl,
    G.operations.bordismClass_idCell]
  exact hom₂_leftUnitor K₀ f

/-- A right unitor is read as the right unitor of the glued surfaces. -/
theorem hom₂_rightUnitor_eq (hL : IsLocal) (f : a ⟶ b) :
    hom₂ (ρ_ f).hom = G.operations.vcomp (G.operations.cyl (hom (f ≫ 𝟙 b))
      (G.operations.compData (hom f) (hom (𝟙 b))).toHom (compDiffeo K₀ f (𝟙 b)))
      (G.operations.vcomp (G.operations.hcomp (G.operations.idCell (hom f))
        (G.operations.cyl (hom (𝟙 b)) (G.operations.idData (obj b)).toHom (idDiffeo K₀ b)))
        (G.operations.rightHom (hom f))) := by
  have hP := G.isClosedStructural hL isNeutral isZeroGluing
  refine WeightsDetermine.eq_of_hasZeroSignature (hL.determine _ _) (K.rightUnitor f)
    (hP.vcomp (G.isStructuralCell_cyl (extendsOverBounding_compDiffeo K G f (𝟙 b)))
      (hP.vcomp (hP.hcomp (hP.idCell (hom f))
        (G.isStructuralCell_cyl (extendsOverBounding_idDiffeo K G b)))
        (hP.rightHom (hom f)))).1 ?_
  simp only [Operations.rightHom, G.operations.bordismClass_vcomp,
    G.operations.bordismClass_hcomp, G.operations.bordismClass_cyl,
    G.operations.bordismClass_idCell]
  exact hom₂_rightUnitor K₀ f

/-- **Reading each cell as its manifolds** is a pseudofunctor to the bicategory of the cells with
bounding manifolds by chosen gluings. -/
def toSigBicat (hL : IsLocal) :
    letI := bicategory (G.operationLaws hL isNeutral isZeroGluing)
    C ⥤ᵖ SigBicat :=
  letI := bicategory (G.operationLaws hL isNeutral isZeroGluing)
  { obj := fun a => obj a
    map := fun f => hom f
    map₂ := fun η => hom₂ η
    map₂_id := hom₂_id K G hL
    map₂_comp := fun η θ => eq_of_isVComp (hL.determine _ _) (K.isVComp η θ)
      (G.operations.isVComp (hom₂ η) (hom₂ θ))
    mapId := fun a => cylIso G hL (idDiffeo K₀ a) (extendsOverBounding_idDiffeo K G a)
    mapComp := fun f g => cylIso G hL (compDiffeo K₀ f g) (extendsOverBounding_compDiffeo K G f g)
    map₂_whisker_left := fun {_ _ _} f {_ h} η => by
      refine (G.operationLaws hL isNeutral isZeroGluing).eq_vcomp_of_vcomp_eq
        (vcomp_cyl_symm G hL (extendsOverBounding_compDiffeo K G f h)) ?_
      have e := vcomp_cyl_compDiffeo K G hL (𝟙 f) η
      rwa [id_whiskerRight, Category.id_comp, hom₂_id K G hL] at e
    map₂_whisker_right := fun {_ _ _} {_ g} η h => by
      refine (G.operationLaws hL isNeutral isZeroGluing).eq_vcomp_of_vcomp_eq
        (vcomp_cyl_symm G hL (extendsOverBounding_compDiffeo K G g h)) ?_
      have e := vcomp_cyl_compDiffeo K G hL η (𝟙 h)
      rwa [Bicategory.whiskerLeft_id, Category.comp_id, hom₂_id K G hL] at e
    map₂_associator := hom₂_associator_eq K G hL
    map₂_left_unitor := hom₂_leftUnitor_eq K G hL
    map₂_right_unitor := hom₂_rightUnitor_eq K G hL }

omit K in
/-- **The bicategory is unique up to equivalence**, given the two facts on bordism groups: there is
one bicategory to which every componentwise-signature bordism bicategory has a pseudofunctor that
is bijective on objects, on 1-cells and on 2-cells. -/
theorem exists_pseudofunctor_bijective
    (hzero : ∀ {A B : Obj} (f g : CSig.Hom A B) (K : TwoBordism.Class f.bordism g.bordism),
      ∃ c : TwoClass f g, c.bordismClass = K ∧ c.HasZeroSignature)
    (hdet : ∀ A B : Obj, WeightsDetermine A B) :
    ∃ (D : Type 1) (_ : Bicategory.{1, 1} D),
      ∀ B : Bordism.ComponentwiseSignatureBordismBicategory, ∃ F : B.carrier ⥤ᵖ D,
        Bijective F.obj ∧ (∀ a b : B.carrier, Bijective fun f : a ⟶ b => F.map f) ∧
          ∀ (a b : B.carrier) (f g : a ⟶ b), Bijective fun η : f ⟶ g => F.map₂ η := by
  obtain ⟨G⟩ := nonempty_gluingData_of_zero hzero
  have hL : IsLocal := ⟨hdet, stackedLocality, horizontalLocality⟩
  exact ⟨SigBicat, bicategory (G.operationLaws hL isNeutral isZeroGluing), fun B =>
    ⟨toSigBicat B.bicategoryCells G hL, B.obj.bijective, fun _ _ => B.hom.bijective,
      fun _ _ _ _ => B.hom₂.bijective⟩⟩

end FurtherTheory.SignatureBicategory

end
