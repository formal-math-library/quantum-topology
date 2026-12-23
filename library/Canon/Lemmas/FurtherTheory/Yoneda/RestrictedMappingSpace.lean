import Canon.Lemmas.FurtherTheory.Yoneda.SimplicialSetEmbedding
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.PullbackNaturalEquivalence
import Canon.Lemmas.SatakeTheory.IndCompletion.ClassifiedFibration
import Canon.Lemmas.SatakeTheory.IndCompletion.TwistedArrowSlice

/-!
# Restriction of a mapping-space functor along an equivalence

A functor `F : Cᵒᵖ × C ⟶ Spaces` classifies the twisted arrows of a quasicategory `C` exactly when
a map over `Cᵒᵖ × C` from the twisted arrows to the left fibration of `F` takes the identity of
each object `a` to an initial object of the left fibration of `F (a, -)`.  So such an `F` restricts
along an equivalence to a functor of the same kind, and a Yoneda embedding of the simplicial set
underlying a quasicategory is a Yoneda embedding.

See more: Lurie, *Higher topos theory*, Section 5.1.3.

## Main results

* `FurtherTheory.isStronglyInitial_of_isEquivalenceOver`
* `FurtherTheory.isClassifiedBySpaces_of_isEquivalence`
* `FurtherTheory.isYonedaEmbedding_of_isSimplicialSetYonedaEmbedding`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite SSet

noncomputable section

namespace FurtherTheory

open InfinityCat InfinityFoundations
open SatakeTheory.ClassifiedFibration (leftFibrations_proj)

variable {C D : SSet.{w + 1}}

/-- The pairs with first entry `a`. -/
abbrev outOf (a : C _⦋0⦌) : C ⟶ C.op ⊗ C :=
  lift (SSet.const (opObjEquiv.symm a)) (𝟙 C)

/-- An identity lies over the pair of its object. -/
theorem twistedDiagonal_idArrow (a : C _⦋0⦌) :
    (twistedDiagonal C).app _ (TwistedArrow.idArrow a) = (outOf a).app _ a := by
  have h : TwistedArrow.idArrow a = (Edge.id a).edge :=
    congrArg (fun g : ⦋1⦌ ⟶ ⦋0⦌ => C.map g.op a) (Subsingleton.elim _ _)
  rw [h, twistedDiagonal_app_edge]
  exact congrArg (·, a) (SSet.const_app_vertex _ _).symm

/-- Over the pairs with first entry `a` a vertex of a base change is determined by its image. -/
theorem vertex_ext_of_outOf {P X : SSet.{w + 1}} {a : C _⦋0⦌} {i : P ⟶ X} {t : P ⟶ C}
    {p : X ⟶ C.op ⊗ C} (h : IsPullback i t p (outOf a)) {v v' : P _⦋0⦌}
    (hi : i.app _ v = i.app _ v') : v = v' := by
  have hw := ConcreteCategory.congr_hom (NatTrans.congr_app h.w (op ⦋0⦌))
  have ht : t.app _ v = t.app _ v' :=
    congrArg Prod.snd ((hw v).symm.trans ((congrArg (p.app _) hi).trans (hw v')))
  refine yonedaEquiv.symm.injective (h.hom_ext (yonedaEquiv.injective ?_)
    (yonedaEquiv.injective ?_)) <;>
  rwa [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

/-- The left fibration of a composite is a base change. -/
theorem isPullback_baseChange {B : SSet.{w + 1}} (G : C ⟶ B) (F : B ⟶ kanComplexNerve.{w}) :
    IsPullback (classifiedFibration.baseChange G F) (classifiedFibration.proj (G ≫ F))
      (classifiedFibration.proj F) G := by
  have h : classifiedFibration.baseChange G F ≫ pullback.snd F pointedSpacesProjection =
      pullback.snd (G ≫ F) pointedSpacesProjection :=
    (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  exact IsPullback.of_right ((congrArg (fun a => IsPullback a _ _ _) h).mpr
    (IsPullback.of_hasPullback (G ≫ F) _).flip) (pullback.lift_fst _ _ _)
      (IsPullback.of_hasPullback F _).flip

/-- If `F` classifies the twisted arrows, the identity of `a` gives an initial object of the left
fibration of `F (a, -)`. -/
theorem isStronglyInitial_of_isEquivalenceOver [Quasicategory C]
    {F : C.op ⊗ C ⟶ kanComplexNerve.{w}} {χ : edgewiseSubdivision.obj C ⟶ classifiedFibration F}
    (hχ : IsEquivalenceOver (twistedDiagonal C) (classifiedFibration.proj F) χ) {a : C _⦋0⦌}
    {Z : SSet.{w + 1}} {i : Z ⟶ classifiedFibration F} {t : Z ⟶ C}
    (h : IsPullback i t (classifiedFibration.proj F) (outOf a)) {v : Z _⦋0⦌}
    (hv : i.app _ v = χ.app _ (TwistedArrow.idArrow a)) : IsStronglyInitial v := by
  have hW := IsPullback.of_hasPullback (twistedDiagonal C) (outOf a)
  let e := h.lift (pullback.fst _ _ ≫ χ) (pullback.snd _ _)
    (by rw [Category.assoc, hχ.1, hW.w])
  have he : e ≫ i = pullback.fst _ _ ≫ χ := h.lift_fst _ _ _
  have := (SatakeTheory.leftFibrations_twistedDiagonal C).innerFibration
  have := (leftFibrations_proj F).innerFibration
  obtain ⟨x, hx, -⟩ := exists_app_of_isPullback hW _ _ (twistedDiagonal_idArrow a)
  have hxv : e.app _ x = v := vertex_ext_of_outOf h
    ((ConcreteCategory.congr_hom (NatTrans.congr_app he _) x).trans
      ((congrArg (χ.app _) hx).trans hv.symm))
  exact hxv ▸ (hχ.isEquivalence_baseChange hW h he (h.lift_snd _ _ _)).isStronglyInitial_app
    (SatakeTheory.isStronglyInitial_sourceFibre hW hx)

/-- A map over `Cᵒᵖ × C` from the twisted arrows to the left fibration of `F` is an equivalence if
it takes the identity of each `a` to an initial object of the left fibration of `F (a, -)`. -/
theorem isClassifiedBySpaces_of_isStronglyInitial [Quasicategory C]
    {F : C.op ⊗ C ⟶ kanComplexNerve.{w}} (χ : edgewiseSubdivision.obj C ⟶ classifiedFibration F)
    (hχ : χ ≫ classifiedFibration.proj F = twistedDiagonal C)
    (h : ∀ (a : C _⦋0⦌) (v : (pullback (classifiedFibration.proj F) (outOf a)) _⦋0⦌),
      (pullback.fst (classifiedFibration.proj F) (outOf a)).app _ v =
        χ.app _ (TwistedArrow.idArrow a) → IsStronglyInitial v) :
    IsClassifiedBySpaces (twistedDiagonal C) F := by
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := quasicategory_tensorObj _ _
  have hC := SatakeTheory.leftFibrations_twistedDiagonal C
  refine ⟨hC, χ, isEquivalenceOver_of_isWeakEquivalence_fibres (X := Over.mk (twistedDiagonal C))
    (Y := Over.mk (classifiedFibration.proj F)) hC (leftFibrations_proj F) (Over.homMk χ hχ)
      fun b => ?_⟩
  let a : C _⦋0⦌ := opObjEquiv b.1
  have hW := IsPullback.of_hasPullback (twistedDiagonal C) (outOf a)
  obtain ⟨x, hx, -⟩ := exists_app_of_isPullback hW _ _ (twistedDiagonal_idArrow a)
  have hm : pullback.map (twistedDiagonal C) (outOf a) (classifiedFibration.proj F) (outOf a) χ
      (𝟙 _) (𝟙 _) (by rw [Category.comp_id, hχ]) (by simp) ≫ pullback.fst _ _ =
        pullback.fst _ _ ≫ χ := pullback.lift_fst _ _ _
  have key := hC.isWeakEquivalence_fibre_of_isStronglyInitial (leftFibrations_proj F) χ hχ (outOf a)
    (SatakeTheory.isStronglyInitial_sourceFibre hW hx)
    (h a _ ((ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) x).trans
      (congrArg (χ.app _) hx))) (SSet.const b.2)
  have hb : SSet.const b.2 ≫ outOf a = (SSet.const b : Δ[0] ⟶ C.op ⊗ C) := by
    rw [SSet.const_comp]
    exact congrArg SSet.const (Prod.ext (SSet.const_app_vertex _ _) rfl)
  have aux : ∀ g : Δ[0] ⟶ C.op ⊗ C, SSet.const b.2 ≫ outOf a = g → HigherCat.IsWeakEquivalence
      (pullback.map (twistedDiagonal C) g (classifiedFibration.proj F) g χ (𝟙 _) (𝟙 _)
        (by rw [Category.comp_id, hχ]) (by simp)) := by
    rintro _ rfl
    exact key
  exact aux _ hb

/-- **A mapping-space functor restricts to one along an equivalence.** -/
theorem isClassifiedBySpaces_of_isEquivalence {f : C ⟶ D} (hf : IsEquivalence f)
    {F : D.op ⊗ D ⟶ kanComplexNerve.{w}} (h : IsClassifiedBySpaces (twistedDiagonal D) F)
    {F' : C.op ⊗ C ⟶ kanComplexNerve.{w}}
    (hF : AreNaturallyEquivalent ((opFunctor.map f ⊗ₘ f) ≫ F) F') :
    IsClassifiedBySpaces (twistedDiagonal C) F' := by
  obtain ⟨_, _, f', -, hf'⟩ := id hf
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory C.op := JoyalHorn.quasicategory_op
  have : Quasicategory (C.op ⊗ C) := quasicategory_tensorObj _ _
  obtain ⟨-, χ, hχ⟩ := h
  let b := opFunctor.map f ⊗ₘ f
  have hb := isPullback_baseChange b F
  have hπ : leftFibrations pointedSpacesProjection.{w} := altSlice.leftFibrations_forget _
  obtain ⟨e, he⟩ : ∃ e : classifiedFibration (b ≫ F) ⟶ classifiedFibration F',
      IsEquivalenceOver (classifiedFibration.proj _) (classifiedFibration.proj _) e :=
    (hπ.isCoCartesianFibration.exists_isEquivalenceOver_of_areNaturallyEquivalent hF
      (IsPullback.of_hasPullback _ _).flip (IsPullback.of_hasPullback _ _).flip).imp fun _ h => h.1
  let χ' : edgewiseSubdivision.obj C ⟶ classifiedFibration (b ≫ F) :=
    hb.lift (edgewiseSubdivision.map f ≫ χ) (twistedDiagonal C)
      (by rw [Category.assoc, hχ.1, edgewiseSubdivision_map_twistedDiagonal])
  have hχ' : χ' ≫ classifiedFibration.baseChange b F = edgewiseSubdivision.map f ≫ χ :=
    hb.lift_fst _ _ _
  have hχ'₀ : χ' ≫ classifiedFibration.proj _ = twistedDiagonal C := hb.lift_snd _ _ _
  refine isClassifiedBySpaces_of_isStronglyInitial (χ' ≫ e) (by rw [Category.assoc, he.1, hχ'₀])
    fun a v hv => ?_
  -- the left fibration of `F' (a, -)` is equivalent to that of `F (f a, f -)`
  have hP := IsPullback.of_hasPullback (classifiedFibration.proj (b ≫ F)) (outOf a)
  have hR := IsPullback.of_hasPullback (classifiedFibration.proj F') (outOf a)
  have := (leftFibrations_proj (b ≫ F)).innerFibration
  have := (leftFibrations_proj F').innerFibration
  let e' := hR.lift (pullback.fst _ _ ≫ e) (pullback.snd _ _) (by rw [Category.assoc, he.1, hP.w])
  have he₁ : e' ≫ pullback.fst _ _ = pullback.fst _ _ ≫ e := hR.lift_fst _ _ _
  have he' := he.isEquivalence_baseChange hP hR he₁ (hR.lift_snd _ _ _)
  -- and this is the base change of that of `F (f a, -)` along `f`
  have hQ := IsPullback.of_hasPullback (classifiedFibration.proj F) (outOf (f.app _ a))
  have hab : outOf a ≫ b = f ≫ outOf (f.app _ a) := by
    rw [lift_map, SSet.const_comp, comp_lift, SSet.comp_const, Category.id_comp, Category.comp_id]
    rfl
  let g := hQ.lift (pullback.fst _ _ ≫ classifiedFibration.baseChange b F) (pullback.snd _ _ ≫ f)
    (by rw [Category.assoc, Category.assoc, hb.w, ← hab, hP.w_assoc])
  have hg₁ : g ≫ pullback.fst _ _ = pullback.fst _ _ ≫ classifiedFibration.baseChange b F :=
    hQ.lift_fst _ _ _
  have hg : IsPullback g (pullback.snd _ _) (pullback.snd _ _) f := by
    have h := hP.paste_horiz hb
    rw [← hg₁, hab] at h
    exact IsPullback.of_right h (hQ.lift_snd _ _ _) hQ
  have hg' : IsEquivalence g :=
    (((leftFibrations_proj F).isCoCartesianFibration.of_isPullback hQ)
      |>.exists_isEquivalence_lift_of_isPullback hg hf hf'.symm).1
  obtain ⟨x, hx, -⟩ := exists_app_of_isPullback hP (χ'.app _ (TwistedArrow.idArrow a)) a
    ((ConcreteCategory.congr_hom (NatTrans.congr_app hχ'₀ (op ⦋0⦌)) _).trans
      (twistedDiagonal_idArrow a))
  have hxv : e'.app _ x = v := vertex_ext_of_outOf hR
    ((ConcreteCategory.congr_hom (NatTrans.congr_app he₁ _) x).trans
      ((congrArg (e.app _) hx).trans hv.symm))
  refine hxv ▸ he'.isStronglyInitial_app (hg'.isStronglyInitial_of_app
    (isStronglyInitial_of_isEquivalenceOver hχ hQ ?_))
  exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg₁ _) x).trans
    ((congrArg ((classifiedFibration.baseChange b F).app _) hx).trans
      ((ConcreteCategory.congr_hom (NatTrans.congr_app hχ' _) _).trans
        (congrArg (χ.app _) (TwistedArrow.map_idArrow f a))))

/-- **For a quasicategory a Yoneda embedding of the underlying simplicial set is one.** -/
theorem isYonedaEmbedding_of_isSimplicialSetYonedaEmbedding [Quasicategory C]
    {j : C ⟶ presheaves.{w} C} (h : IsSimplicialSetYonedaEmbedding j) : IsYonedaEmbedding j := by
  obtain ⟨D, f, y, _, -, hf, hy, hj⟩ := h
  refine isClassifiedBySpaces_of_isEquivalence (isEquivalence_of_innerAnodyne hf) hy ?_
  rw [← adjointFunctor_comp_restriction]
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  have : Quasicategory (presheaves.{w} C) :=
    inferInstanceAs (Quasicategory ((ihom C.op).obj kanComplexNerve.{w}))
  have h := ((hj.symm.whiskerRight C.op).comp_left (β_ C.op C).hom).comp_right
    ((β_ _ _).hom ≫ InfinityFoundations.evaluation C)
  simpa [adjointFunctor] using h

end FurtherTheory
