import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.BaseChange.PathSquare
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.DerivedGeometry.IndCoherent.CoherentRetract
import Canon.Lemmas.InfinityCat.CoCartesian

/-!
# The de Rham prestack of a product

A point of a product of prestacks in groupoids over an algebra is a pair of points over it, so the
nerve of the category of points of `A × B` is the pullback of those of `A` and `B` over the nerve
of algebras.  Hence `(A × B)_dR` is isomorphic to `A_dR × B_dR` compatibly with the projections
and with maps into products, and pullback of sheaves along the comparison is an equivalence.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, p. 28.

## Main results

* `LanglandsTheory.isPullback_pointsMap_prod`: points of a product are pairs.
* `LanglandsTheory.deRhamProdComparison`: `(A × B)_dR ⟶ A_dR × B_dR`, an isomorphism.
* `LanglandsTheory.isEquivalence_underlyingPullback_deRhamProdComparison`: pullback along it.
* `LanglandsTheory.deRhamMap_prodLift`, `LanglandsTheory.deRhamMap_prodMap`: naturality.
-/

universe u

open CategoryTheory Limits Simplicial SSet DerivedGeometry

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k] {A B A' B' W : ClassicalPrestack k}

/-- The isomorphism of a point of a product is the identity of the algebra. -/
theorem prodPoint_iso_hom (P : ClassicalPrestack.FiberProductPoint A.toFinal B.toFinal) :
    P.iso.hom = eqToHom P.base_eq.symm := by
  have h := @IsHomLift.fac' _ _ _ _ (ClassicalPrestack.base k).p _ _ _ _ _ P.iso.hom P.isHomLift
  refine h.trans ?_
  simp only [Category.id_comp, eqToHom_trans]
  rfl

/-- Points of a product with the same two components are equal. -/
theorem prodPoint_ext {P Q : ClassicalPrestack.FiberProductPoint A.toFinal B.toFinal}
    (h₁ : P.fst = Q.fst) (h₂ : P.snd = Q.snd) : P = Q := by
  have hP := prodPoint_iso_hom P
  have hQ := prodPoint_iso_hom Q
  obtain ⟨a, b, i, hi⟩ := P
  obtain ⟨a', b', j, hj⟩ := Q
  cases h₁
  cases h₂
  obtain rfl : i = j := Iso.ext (hP.trans hQ.symm)
  rfl

/-- Morphisms of points of a product with the same two components are equal. -/
theorem prodPoint_hom_heq {P Q P' Q' : ClassicalPrestack.FiberProductPoint A.toFinal B.toFinal}
    (hP : P = P') (hQ : Q = Q') {m : P ⟶ Q} {m' : P' ⟶ Q'} (h₁ : HEq m.fst m'.fst)
    (h₂ : HEq m.snd m'.snd) : HEq m m' := by
  subst hP hQ
  exact heq_of_eq (ClassicalPrestack.FiberProductPoint.Hom.ext (eq_of_heq h₁) (eq_of_heq h₂))

/-- **The points of a product are the pairs of points over the same algebras.** -/
theorem isPullback_pointsMap_prod (A B : ClassicalPrestack k) :
    IsPullback (ClassicalPrestack.pointsMap (ClassicalPrestack.fiberProductFst A.toFinal B.toFinal))
      (ClassicalPrestack.pointsMap (ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal))
      A.pointsProjection B.pointsProjection := by
  have hw := (ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal).w
  refine IsPullback.of_forall_isPullback_app fun n => ?_
  rw [Types.isPullback_iff]
  refine ⟨congrArg (fun F => (nerveMap F).app n) ((ClassicalPrestack.fiberProductFst A.toFinal
    B.toFinal).w.trans hw.symm), ?_, ?_⟩
  · intro G G' hG
    let σ : Fin (n.unop.len + 1) ⥤ (A.prod B).obj := G
    let σ' : Fin (n.unop.len + 1) ⥤ (A.prod B).obj := G'
    change σ = σ'
    have h₁ : σ ⋙ (ClassicalPrestack.fiberProductFst A.toFinal B.toFinal).toFunctor =
        σ' ⋙ (ClassicalPrestack.fiberProductFst A.toFinal B.toFinal).toFunctor := hG.1
    have h₂ : σ ⋙ (ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal).toFunctor =
        σ' ⋙ (ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal).toFunctor := hG.2
    have hobj : ∀ i, σ.obj i = σ'.obj i := fun i =>
      prodPoint_ext (Functor.congr_obj h₁ i) (Functor.congr_obj h₂ i)
    exact CategoryTheory.Functor.hext hobj fun i j v =>
      prodPoint_hom_heq (hobj i) (hobj j) (Functor.hcongr_hom h₁ v) (Functor.hcongr_hom h₂ v)
  · intro x y hxy
    let a : Fin (n.unop.len + 1) ⥤ A.obj := x
    let b : Fin (n.unop.len + 1) ⥤ B.obj := y
    have h : a ⋙ A.p = b ⋙ B.p := hxy
    refine ⟨{ obj := fun i =>
                { fst := a.obj i
                  snd := b.obj i
                  iso := eqToIso (Functor.congr_obj h i)
                  isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl (Functor.congr_obj h i).symm
                    ((Category.id_comp _).trans (Category.id_comp _)).symm }
              map := fun {i j} v =>
                { fst := a.map v
                  snd := b.map v
                  w := by
                    change A.p.map (a.map v) ≫ eqToHom (Functor.congr_obj h j) =
                      eqToHom (Functor.congr_obj h i) ≫ B.p.map (b.map v)
                    simpa using Functor.congr_hom h v =≫ eqToHom (Functor.congr_obj h j) }
              map_id := fun i => ClassicalPrestack.FiberProductPoint.Hom.ext (a.map_id i)
                (b.map_id i)
              map_comp := fun v w => ClassicalPrestack.FiberProductPoint.Hom.ext (a.map_comp v w)
                (b.map_comp v w) }, rfl, rfl⟩

/-- The comparison of the de Rham prestack of a product with the product of de Rham prestacks. -/
def deRhamProdComparison (A B : ClassicalPrestack k) :
    (A.prod B).deRham ⟶ Prestack.prod A.deRham B.deRham :=
  Prestack.prod.lift
    (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst A.toFinal B.toFinal))
    (ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal))

/-- **The de Rham prestack of a product is the product of the de Rham prestacks.** -/
theorem isIso_deRhamProdComparison (A B : ClassicalPrestack k) :
    IsIso (deRhamProdComparison A B) := by
  have h : IsPullback
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.fiberProductFst A.toFinal B.toFinal)))
      (Prestack.Hom.points (ClassicalPrestack.deRhamMap
        (ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal)))
      A.deRham.proj B.deRham.proj :=
    ClassicalPrestack.isPullback_points_deRhamMap_toPoint (isPullback_pointsMap_prod A B)
  have hp : IsIso (Prestack.Hom.points (deRhamProdComparison A B)) := by
    have : Prestack.Hom.points (deRhamProdComparison A B) = h.isoPullback.hom :=
      pullback.hom_ext ((pullback.lift_fst _ _ _).trans h.isoPullback_hom_fst.symm)
        ((pullback.lift_snd _ _ _).trans h.isoPullback_hom_snd.symm)
    rw [this]
    exact h.isoPullback.isIso_hom
  have : IsIso ((Over.forget _).map (deRhamProdComparison A B).hom) := hp
  have : IsIso (deRhamProdComparison A B).hom := isIso_of_reflects_iso _ (Over.forget _)
  have : IsIso ((ObjectProperty.ι _).map (deRhamProdComparison A B)) :=
    inferInstanceAs (IsIso (deRhamProdComparison A B).hom)
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

/-- The comparison keeps the first projection. -/
@[reassoc (attr := simp)]
theorem deRhamProdComparison_fst (A B : ClassicalPrestack k) :
    deRhamProdComparison A B ≫ Prestack.prod.fst A.deRham B.deRham =
      ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductFst A.toFinal B.toFinal) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))

/-- The comparison keeps the second projection. -/
@[reassoc (attr := simp)]
theorem deRhamProdComparison_snd (A B : ClassicalPrestack k) :
    deRhamProdComparison A B ≫ Prestack.prod.snd A.deRham B.deRham =
      ClassicalPrestack.deRhamMap (ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal) :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

/-- Maps into a product of prestacks are equal when their two components are. -/
theorem prestackProd_hom_ext {X Y T : Prestack k} {f g : T ⟶ Prestack.prod X Y}
    (h₁ : f ≫ Prestack.prod.fst X Y = g ≫ Prestack.prod.fst X Y)
    (h₂ : f ≫ Prestack.prod.snd X Y = g ≫ Prestack.prod.snd X Y) : f = g :=
  ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    (pullback.hom_ext (congrArg Prestack.Hom.points h₁) (congrArg Prestack.Hom.points h₂)))

/-- The map of de Rham prestacks of a composite is the composite. -/
theorem deRhamMap_comp_eq (F : W.toBasedCategory ⥤ᵇ A.toBasedCategory)
    (G : A.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    ClassicalPrestack.deRhamMap F ≫ ClassicalPrestack.deRhamMap G =
      ClassicalPrestack.deRhamMap (F.comp G) := by
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  ext d ⟨⟨x, a⟩, h⟩
  rfl

/-- **Maps into a product**: the comparison takes the de Rham map of a pair to the pair of the
de Rham maps. -/
theorem deRhamMap_prodLift (F : W.toBasedCategory ⥤ᵇ A.toBasedCategory)
    (G : W.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift F G) ≫ deRhamProdComparison A B =
      Prestack.prod.lift (ClassicalPrestack.deRhamMap F) (ClassicalPrestack.deRhamMap G) := by
  refine prestackProd_hom_ext ?_ ?_
  · rw [Category.assoc, deRhamProdComparison_fst, deRhamMap_comp_eq]
    exact (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))).symm
  · rw [Category.assoc, deRhamProdComparison_snd, deRhamMap_comp_eq]
    exact (ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))).symm

/-- **Products of maps**: the comparison is natural in both factors. -/
theorem deRhamMap_prodMap (F : A.toBasedCategory ⥤ᵇ A'.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ B'.toBasedCategory) :
    ClassicalPrestack.deRhamMap (ClassicalPrestack.prodLift
        ((ClassicalPrestack.fiberProductFst A.toFinal B.toFinal).comp F)
        ((ClassicalPrestack.fiberProductSnd A.toFinal B.toFinal).comp G)) ≫
        deRhamProdComparison A' B' =
      deRhamProdComparison A B ≫
        Prestack.prod.map (ClassicalPrestack.deRhamMap F) (ClassicalPrestack.deRhamMap G) := by
  rw [deRhamMap_prodLift]
  refine prestackProd_hom_ext ?_ ?_
  · rw [Category.assoc,
      show Prestack.prod.map (ClassicalPrestack.deRhamMap F) (ClassicalPrestack.deRhamMap G) ≫
          Prestack.prod.fst _ _ = Prestack.prod.fst _ _ ≫ ClassicalPrestack.deRhamMap F from
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _)),
      deRhamProdComparison_fst_assoc, deRhamMap_comp_eq]
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_fst _ _ _))
  · rw [Category.assoc,
      show Prestack.prod.map (ClassicalPrestack.deRhamMap F) (ClassicalPrestack.deRhamMap G) ≫
          Prestack.prod.snd _ _ = Prestack.prod.snd _ _ ≫ ClassicalPrestack.deRhamMap G from
        ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _)),
      deRhamProdComparison_snd_assoc, deRhamMap_comp_eq]
    exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (pullback.lift_snd _ _ _))

section Sheaves

variable [Algebra ℚ k]

/-- Pullback of sheaves along the comparison is an isomorphism. -/
theorem isIso_underlyingPullback_deRhamProdComparison (A B : ClassicalPrestack k) :
    IsIso (Prestack.underlyingPullback (deRhamProdComparison A B)) := by
  have := isIso_deRhamProdComparison A B
  refine ⟨Prestack.underlyingPullback (inv (deRhamProdComparison A B)), ?_, ?_⟩
  · rw [← Prestack.underlyingPullback_comp, IsIso.inv_hom_id, Prestack.underlyingPullback_id]
  · rw [← Prestack.underlyingPullback_comp, IsIso.hom_inv_id, Prestack.underlyingPullback_id]

/-- **Pullback of sheaves from `A_dR × B_dR` to `(A × B)_dR` is an equivalence.** -/
theorem isEquivalence_underlyingPullback_deRhamProdComparison (A B : ClassicalPrestack k) :
    InfinityCat.IsEquivalence
      (Prestack.underlyingPullback (deRhamProdComparison A B)) := by
  have := isIso_underlyingPullback_deRhamProdComparison A B
  have := Prestack.quasicategory_qcoh (Prestack.prod A.deRham B.deRham)
  exact InfinityCat.isEquivalence_of_isIso _

end Sheaves

end LanglandsTheory
