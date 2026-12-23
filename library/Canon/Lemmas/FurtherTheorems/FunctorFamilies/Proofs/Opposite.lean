import Canon.Lemmas.FurtherTheorems.FunctorFamilies.Proofs.Transport
import Canon.Lemmas.FurtherNotions.ModuleTensor.Proofs.Cofinal
import Canon.Lemmas.InfinityCat.RestrictionOfScalars.Opposite
import Canon.Lemmas.InfinityCat.RelativeNerveOpFibre

/-!
# Families of functors on opposites

The Cartesian transformations between the fibres of the opposite of a coCartesian fibration are the
opposites of the coCartesian ones.  So classes of functors on the fibres that are kept by associated
functors give classes on the fibres of the opposite that are kept by pullback.

See more: Lurie, *Higher topos theory*, Section 2.4.1.

## Main definitions and results

* `FurtherTheorems.FunctorFamilies.isEquivalenceBetween_of_op`, `isEquivalenceBetween_op`: parts.
* `FurtherTheorems.FunctorFamilies.exists_isAssociatedFunctor_of_op`: associated functors.
* `FurtherTheorems.FunctorFamilies.functorsOpIso`: functors on the fibres of the opposite.
* `FurtherTheorems.FunctorFamilies.isPullbackClosed_opClasses`: closed classes.
-/

universe u

open CategoryTheory Limits SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat
open MonoidalClosed (pre curry uncurry)

noncomputable section

namespace FurtherTheorems.FunctorFamilies

open FurtherNotions.CofinalInverting

section Parts

variable {A B : SSet.{u}} {R : A ⟶ B}

/-- The opposite of a full part. -/
theorem exists_op_part_iso (P : Set (A _⦋0⦌)) :
    ∃ Φ : (InfinityCat.fullSubcomplex A P : SSet.{u}).op ≅
        (InfinityCat.fullSubcomplex A.op {x | opObjEquiv x ∈ P} : SSet.{u}),
      Φ.hom ≫ (InfinityCat.fullSubcomplex _ _).ι =
        opFunctor.map (InfinityCat.fullSubcomplex A P).ι := by
  obtain ⟨Φ, hΦ⟩ := exists_op_fullSubcomplex_iso (Iso.refl A.op) (P := P)
    (Q := {x | opObjEquiv x ∈ P}) fun a => Iff.rfl
  exact ⟨Φ, hΦ.trans (Category.comp_id _)⟩

/-- A map restricts to an equivalence between parts if its opposite does. -/
theorem isEquivalenceBetween_of_op [Quasicategory A] [Quasicategory B] {P : Set (A _⦋0⦌)}
    {Q : Set (B _⦋0⦌)}
    (h : IsEquivalenceBetween (opFunctor.map R) {x | opObjEquiv x ∈ P} {x | opObjEquiv x ∈ Q}) :
    IsEquivalenceBetween R P Q := by
  have hR : ∀ x ∈ P, R.app _ x ∈ Q := fun x hx =>
    SatakeTheory.app_mem_of_isEquivalenceBetween h (x := opObjEquiv.symm x) hx
  obtain ⟨G', hG', e⟩ := h
  obtain ⟨Φ, hΦ⟩ := exists_op_part_iso P
  obtain ⟨Ψ, hΨ⟩ := exists_op_part_iso Q
  let G : (InfinityCat.fullSubcomplex A P : SSet.{u}) ⟶
      (InfinityCat.fullSubcomplex B Q : SSet.{u}) :=
    Subcomplex.lift ((InfinityCat.fullSubcomplex A P).ι ≫ R) (range_le_fullSubcomplex _ fun x =>
      hR _ ((vertex_mem_fullSubcomplex_iff _).1 x.2))
  have hG : G ≫ (InfinityCat.fullSubcomplex B Q).ι = (InfinityCat.fullSubcomplex A P).ι ≫ R :=
    Subcomplex.lift_ι _ _
  have := SSet.JoyalHorn.quasicategory_op (S := (InfinityCat.fullSubcomplex A P : SSet.{u}))
  have := SSet.JoyalHorn.quasicategory_op (S := (InfinityCat.fullSubcomplex B Q : SSet.{u}))
  have := e.1
  have := e.2.1
  have key : opFunctor.map G = Φ.hom ≫ G' ≫ Ψ.inv := by
    rw [← cancel_mono Ψ.hom, ← cancel_mono (InfinityCat.fullSubcomplex _ _).ι]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
    rw [hΨ, hG', reassoc_of% hΦ, ← Functor.map_comp, hG, Functor.map_comp]
  exact ⟨G, hG, isEquivalence_of_op (key ▸ (isEquivalence_of_isIso Φ.hom).comp
    (e.comp (isEquivalence_of_isIso Ψ.inv)))⟩

/-- The opposite of a map that restricts to an equivalence between parts does so. -/
theorem isEquivalenceBetween_op [Quasicategory A] [Quasicategory B] {P : Set (A _⦋0⦌)}
    {Q : Set (B _⦋0⦌)} (h : IsEquivalenceBetween R P Q) :
    IsEquivalenceBetween (opFunctor.map R) {x | opObjEquiv x ∈ P} {x | opObjEquiv x ∈ Q} := by
  obtain ⟨G, hG, e⟩ := h
  obtain ⟨Φ, hΦ⟩ := exists_op_part_iso P
  obtain ⟨Ψ, hΨ⟩ := exists_op_part_iso Q
  have := SSet.JoyalHorn.quasicategory_op (S := (InfinityCat.fullSubcomplex A P : SSet.{u}))
  have := SSet.JoyalHorn.quasicategory_op (S := (InfinityCat.fullSubcomplex B Q : SSet.{u}))
  have := SSet.JoyalHorn.quasicategory_op (S := A)
  have := SSet.JoyalHorn.quasicategory_op (S := B)
  refine ⟨Φ.inv ≫ opFunctor.map G ≫ Ψ.hom, ?_, (isEquivalence_of_isIso Φ.inv).comp
    (e.op.comp (isEquivalence_of_isIso Ψ.hom))⟩
  rw [Category.assoc, Category.assoc, hΨ, ← Functor.map_comp, hG, Functor.map_comp, ← hΦ,
    Category.assoc, Iso.inv_hom_id_assoc]

end Parts

variable {S X Y E : SSet.{u}} {p : X ⟶ S} {q : Y ⟶ S} {i : X ⟶ Y}

/-- The Cartesian edges of the opposite of a coCartesian fibration. -/
theorem mem_cartesianEdges_op_iff (hq : IsCoCartesianFibration q) (x : Y.op _⦋1⦌) :
    x ∈ cartesianEdges (opFunctor.map q) ↔ IsCoCartesianEdge q (opObjEquiv x) :=
  (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq
    (.of_horiz_isIso ⟨(opFunctorCompOpFunctorIso.hom.naturality q).symm⟩) (opObjEquiv.symm x)).symm

/-- The inclusion of the fibre of the opposite. -/
theorem fibreOpIso_hom_ι (q : Y ⟶ S) (a : S _⦋0⦌) :
    (fibreOpIso q a).hom ≫ (fibre (opFunctor.map q) (opObjEquiv.symm a)).ι =
      opFunctor.map (fibre q a).ι :=
  rfl

/-- A Cartesian transformation between fibres of the opposite is the opposite of a coCartesian one,
so its functor is the opposite of an associated functor. -/
theorem exists_isAssociatedFunctor_of_op (hq : IsCoCartesianFibration q) {a b : S _⦋0⦌}
    (f : Edge b a) {F' : (fibre (opFunctor.map q) (opObjEquiv.symm b) : SSet.{u}) ⟶
      (fibre (opFunctor.map q) (opObjEquiv.symm a) : SSet.{u})}
    {h' : (fibre (opFunctor.map q) (opObjEquiv.symm b) : SSet.{u}) ⊗ Δ[1] ⟶ Y.op}
    (hh : h' ≫ opFunctor.map q = snd _ _ ≫ SSet.yonedaEquiv.symm (opEdge f).edge)
    (h₀ : ι₀ ≫ h' = F' ≫ (fibre (opFunctor.map q) (opObjEquiv.symm a)).ι)
    (h₁ : ι₁ ≫ h' = (fibre (opFunctor.map q) (opObjEquiv.symm b)).ι)
    (hc : ∀ k, SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ h') ∈
      cartesianEdges (opFunctor.map q)) :
    ∃ F : (fibre q b : SSet.{u}) ⟶ (fibre q a : SSet.{u}), IsAssociatedFunctor q f F ∧
      opFunctor.map F = (fibreOpIso q b).hom ≫ F' ≫ (fibreOpIso q a).inv := by
  obtain ⟨h, hhh⟩ := exists_opStdFamily_comp_eq (A := (fibre q b : SSet.{u})) (B := Y)
    ((fibreOpIso q b).hom ▷ Δ[1] ≫ h')
  have := SSet.opFunctor_isEquivalence.{u}
  obtain ⟨F, hF⟩ := opFunctor.{u}.map_surjective ((fibreOpIso q b).hom ≫ F' ≫ (fibreOpIso q a).inv)
  refine ⟨F, ⟨h, ⟨opStdFamily_comp_injective ?_, fun k => ?_⟩, opFunctor.map_injective ?_,
    opFunctor.map_injective ?_⟩, hF⟩
  · rw [Functor.map_comp, reassoc_of% hhh, hh, whiskerRight_snd_assoc]
    refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun z => ?_
    refine congrArg (fun g => S.map g f.edge) (Quiver.Hom.unop_inj ?_)
    refine SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun l => ?_))
    rfl
  · have e := component_opStdFamily h k
    rw [hhh] at e
    exact (mem_cartesianEdges_op_iff hq (opObjEquiv.symm _)).1
      (e ▸ hc ((fibreOpIso q b).hom.app _ (opObjEquiv.symm k)))
  · rw [Functor.map_comp, ← ι₁_opCylinder, Category.assoc, ← opStdFamily_one, hhh,
      ← fibreOpIso_hom_ι, ← h₁]
    rfl
  · rw [Functor.map_comp, ← ι₀_opCylinder, Category.assoc, ← opStdFamily_one, hhh,
      Functor.map_comp, hF, Category.assoc, Category.assoc, ← fibreOpIso_hom_ι,
      Iso.inv_hom_id_assoc, ← h₀]
    rfl

/-- Maps with naturally equivalent opposites are naturally equivalent. -/
theorem areNaturallyEquivalent_of_op {f g : X ⟶ Y}
    (h : AreNaturallyEquivalent (opFunctor.map f) (opFunctor.map g)) :
    AreNaturallyEquivalent g f := by
  obtain ⟨H', h₀, h₁, hH⟩ := h
  obtain ⟨H, rfl⟩ := exists_opStdFamily_comp_eq H'
  have : opFunctor.{u}.Faithful := opEquivalence.faithful_functor
  refine ⟨H, opFunctor.map_injective ?_, opFunctor.map_injective ?_, fun k => ?_⟩
  · rw [Functor.map_comp, ← ι₁_opCylinder, Category.assoc, ← opStdFamily_one, h₁]
  · rw [Functor.map_comp, ← ι₀_opCylinder, Category.assoc, ← opStdFamily_one, h₀]
  · refine (isInvertibleEdge_opEdge_iff _).1
      (isInvertibleEdge_of_edge_eq ?_ (hH (opObjEquiv.symm k)))
    exact component_opStdFamily H k

/-- The functors on a fibre, as functors on the fibre of the opposite. -/
def functorsOpIso (q : Y ⟶ S) (E : SSet.{u}) (a : S _⦋0⦌) :
    ((ihom (fibre q a : SSet.{u})).obj E).op ≅
      (ihom (fibre (opFunctor.map q) (opObjEquiv.symm a) : SSet.{u})).obj E.op :=
  ihomOpIso _ E ≪≫ ⟨(pre (fibreOpIso q a).inv).app E.op, (pre (fibreOpIso q a).hom).app E.op, by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.hom_inv_id, MonoidalClosed.pre_id,
      NatTrans.id_app], by
    rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, Iso.inv_hom_id, MonoidalClosed.pre_id,
      NatTrans.id_app]⟩

/-- It sends a functor to its opposite. -/
theorem homOfVertex_functorsOpIso (q : Y ⟶ S) (a : S _⦋0⦌)
    (G : ((ihom (fibre q a : SSet.{u})).obj E) _⦋0⦌) :
    homOfVertex ((functorsOpIso q E a).hom.app _ (opObjEquiv.symm G)) =
      (fibreOpIso q a).inv ≫ opFunctor.map (homOfVertex G) := by
  rw [← homOfVertex_ihomOpIso, ← homOfVertex_pre_app_vertex]
  rfl

/-- Classes of functors on the fibres, as classes on the fibres of the opposite. -/
def opClasses (q : Y ⟶ S) (P : ∀ s : S _⦋0⦌, Set (((ihom (fibre q s : SSet.{u})).obj E) _⦋0⦌))
    (s : S.op _⦋0⦌) :
    Set (((ihom (fibre (opFunctor.map q) s : SSet.{u})).obj E.op) _⦋0⦌) :=
  {G | opObjEquiv ((functorsOpIso q E (opObjEquiv s)).inv.app _ G) ∈ P (opObjEquiv s)}

variable {P : ∀ s : S _⦋0⦌, Set (((ihom (fibre q s : SSet.{u})).obj E) _⦋0⦌)}

theorem mem_opClasses_iff {a : S _⦋0⦌} (G : ((ihom (fibre q a : SSet.{u})).obj E) _⦋0⦌) :
    (functorsOpIso q E a).hom.app _ (opObjEquiv.symm G) ∈ opClasses q P (opObjEquiv.symm a) ↔
      G ∈ P a := by
  have e := Iso.hom_inv_id_app_apply (functorsOpIso q E a) (op ⦋0⦌) (opObjEquiv.symm G)
  exact iff_of_eq (congrArg (fun z => opObjEquiv z ∈ P a) e)

/-- Every functor on a fibre of the opposite is the opposite of one. -/
theorem exists_functorsOpIso_eq {a : S _⦋0⦌}
    (G : ((ihom (fibre (opFunctor.map q) (opObjEquiv.symm a) : SSet.{u})).obj E.op) _⦋0⦌) :
    ∃ G' : ((ihom (fibre q a : SSet.{u})).obj E) _⦋0⦌,
      (functorsOpIso q E a).hom.app _ (opObjEquiv.symm G') = G := by
  obtain ⟨G', h⟩ := opObjEquiv.symm.surjective ((functorsOpIso q E a).inv.app _ G)
  exact ⟨G', by rw [h, Iso.inv_hom_id_app_apply]⟩

/-- Classes of functors on the fibres that are kept by associated functors. -/
def IsTransportClosed (q : Y ⟶ S)
    (P : ∀ s : S _⦋0⦌, Set (((ihom (fibre q s : SSet.{u})).obj E) _⦋0⦌)) : Prop :=
  ∀ ⦃a b : S _⦋0⦌⦄ (f : Edge a b) (F : (fibre q a : SSet.{u}) ⟶ (fibre q b : SSet.{u})),
    IsAssociatedFunctor q f F → ∀ G ∈ P b, ∀ G',
      AreNaturallyEquivalent (homOfVertex G') (F ≫ homOfVertex G) → G' ∈ P a

/-- The opposites of classes kept by associated functors are kept by pullback. -/
theorem isPullbackClosed_opClasses (hq : IsCoCartesianFibration q) (hP : IsTransportClosed q P) :
    IsPullbackClosed (opFunctor.map q) (opClasses q P) := by
  intro a b f F' h hh h₀ h₁ hc G hG G' e
  obtain ⟨a, rfl⟩ := opObjEquiv.symm.surjective a
  obtain ⟨b, rfl⟩ := opObjEquiv.symm.surjective b
  obtain ⟨f, rfl⟩ := exists_opEdge_eq f
  obtain ⟨F, hF, hFF⟩ := exists_isAssociatedFunctor_of_op hq f hh h₀ h₁ hc
  obtain ⟨G, rfl⟩ := exists_functorsOpIso_eq G
  obtain ⟨G', rfl⟩ := exists_functorsOpIso_eq G'
  rw [mem_opClasses_iff] at hG ⊢
  refine hP f F hF G hG G' (areNaturallyEquivalent_of_op ?_)
  rw [homOfVertex_functorsOpIso, homOfVertex_functorsOpIso] at e
  rw [Functor.map_comp, hFF]
  have e' := e.comp_left (fibreOpIso q b).hom
  rw [Iso.hom_inv_id_assoc] at e'
  exact e'

end FurtherTheorems.FunctorFamilies
