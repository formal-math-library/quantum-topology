import Canon.Bridge.Proofs.DerivedGeometry.IndProper.QCohExact
import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.InfinityCat.EquivalenceOfHomotopyCategory
import Canon.Lemmas.InfinityCat.FullyFaithfulEdges
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.LanglandsTheory.Tori.InvolutionSplitting
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.UnitRootsPushforward
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.UntwistParts
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable

/-!
# Untwisting half-twisted D-modules by a trivialisation

For a trivialised line, pullback along the section is an equivalence from the half-twisted
D-modules on the gerbe of square roots to the D-modules on the prestack.  The section is a double
cover of the gerbe, whose deck exchange is the action of `-1`: so an object of the minus part is a
D-module on the prestack.

## Main results

* `LanglandsTheory.exists_terminalArrow_sqrtSection`: pushforward along the section.
* `LanglandsTheory.isEquivalence_halfTwisted_sqrtSection`: **untwisting**.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
open LanglandsSpectral (rootedGerbe rootBundle rootProj rootSection)

namespace LanglandsTheory

/-- Terminal arrows that split by an involution, moved along equivalences of both sides. -/
theorem exists_splitTerminalArrow_of_isEquivalence {A A' C' C : Type*} [Category* A] [Category* A']
    [Category* C'] [Category* C] (E : A ⥤ A') (S' : A' ⥤ C') (E' : C' ⥤ C) [E.IsEquivalence]
    [E'.IsEquivalence] {S : A ⥤ C} (hS : E ⋙ S' ⋙ E' = S) (t : CatCenter A) (t' : CatCenter A')
    (ht : ∀ X, E.map (t.app X) = t'.app (E.obj X))
    (h : ∀ M : C', ∃ (R : A') (ε : S'.obj R ⟶ M),
      (∀ X : A', Function.Bijective fun f : X ⟶ R => S'.map f ≫ ε) ∧
      ∀ N : C', Function.Bijective fun g : N ⟶ S'.obj R => (g ≫ ε, g ≫ S'.map (t'.app R) ≫ ε))
    (M : C) : ∃ (R : A) (ε : S.obj R ⟶ M),
      (∀ X : A, Function.Bijective fun f : X ⟶ R => S.map f ≫ ε) ∧
      ∀ N : C, Function.Bijective fun g : N ⟶ S.obj R => (g ≫ ε, g ≫ S.map (t.app R) ≫ ε) := by
  subst hS
  obtain ⟨R', ε', hu, hs⟩ := h (E'.objPreimage M)
  let m := E'.objObjPreimageIso M
  let r := E.objObjPreimageIso R'
  have bE : ∀ {x y : A}, Function.Bijective (E.map : (x ⟶ y) → _) :=
    ⟨E.map_injective, E.map_surjective⟩
  have bE' : ∀ {x y : C'}, Function.Bijective (E'.map : (x ⟶ y) → _) :=
    ⟨E'.map_injective, E'.map_surjective⟩
  refine ⟨E.objPreimage R', E'.map (S'.map r.hom ≫ ε') ≫ m.hom, fun X => ?_, fun N => ?_⟩
  · refine Eq.mp (congrArg Function.Bijective (funext fun f => ?_))
      ((((Iso.refl (E'.obj (S'.obj (E.obj X)))).homCongr m).bijective.comp
        (bE'.comp ((hu _).comp
          (((Iso.refl (E.obj X)).homCongr r).bijective.comp bE)))))
    simp
  · let n := E'.objObjPreimageIso N
    let a : (E'.objPreimage N ⟶ S'.obj R') ≃ (N ⟶ E'.obj (S'.obj (E.obj (E.objPreimage R')))) :=
      (((Iso.refl _).homCongr (S'.mapIso r.symm))).trans
        ((Equiv.ofBijective _ bE').trans (n.homCongr (Iso.refl _)))
    let c : ((E'.objPreimage N ⟶ E'.objPreimage M) ≃ (N ⟶ M)) :=
      (Equiv.ofBijective _ bE').trans (n.homCongr m)
    refine (Function.Bijective.of_comp_iff _ a.bijective).1 ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
      ((c.prodCongr c).bijective.comp (hs _))
    have ht' : S'.map (E.map (t.app (E.objPreimage R'))) ≫ S'.map r.hom =
        S'.map r.hom ≫ S'.map (t'.app R') := by
      rw [ht, ← S'.map_comp, ← S'.map_comp]
      exact congrArg S'.map (t'.naturality r.hom).symm
    have ht'' : E'.map (S'.map (E.map (t.app (E.objPreimage R')))) ≫ E'.map (S'.map r.hom) =
        E'.map (S'.map r.hom) ≫ E'.map (S'.map (t'.app R')) := by
      rw [← E'.map_comp, ← E'.map_comp, ht']
    have hr : E'.map (S'.map r.inv) ≫ E'.map (S'.map r.hom) = 𝟙 _ := by
      rw [← E'.map_comp, ← S'.map_comp, r.inv_hom_id, S'.map_id, E'.map_id]
    simp [a, c, reassoc_of% ht'', reassoc_of% hr]

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

/-- **Pushforward along the section**, with the decomposition of its pullback. -/
theorem exists_terminalArrow_sqrtSection
    [Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})]
    (M : hoFunctor.obj (Prestack.QCoh X.deRham : SSet.{u + 1})) :
    ∃ (R : hoFunctor.obj (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}))
      (ε : (hoPullback (sqrtSection e)).obj R ⟶ M),
      (∀ Y, Function.Bijective fun f : Y ⟶ R => (hoPullback (sqrtSection e)).map f ≫ ε) ∧
      ∀ N, Function.Bijective fun g : N ⟶ (hoPullback (sqrtSection e)).obj R =>
        (g ≫ ε, g ≫ (hoPullback (sqrtSection e)).map
          (((squareRootGerbe L).hoCentre (gerbeCentre L)).app R) ≫ ε) := by
  have := (Prestack.isStableCategory_qcoh (rootedGerbe e).deRham).quasicategory
  have := Prestack.quasicategory_qcoh (rootBundle e).deRham
  have := Prestack.quasicategory_qcoh X.deRham
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨Gq, ⟨adjq⟩, hGq⟩ := exists_pushforward_deRham_unitRoots k hq
  have : (hoPullback (rootedInclusion e)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_rootedInclusion e)
  have : (hoPullback (rootSection e)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_rootSection e)
  refine exists_splitTerminalArrow_of_isEquivalence (hoPullback (rootedInclusion e))
    (hoPullback (rootProj e)) (hoPullback (rootSection e))
    ((congrArg (hoPullback (rootedInclusion e) ⋙ ·) (hoPullback_comp _ _)).trans
      (hoPullback_comp _ _))
    ((squareRootGerbe L).hoCentre (gerbeCentre L)) ((rootedGerbe e).hoCentre (rootedNeg e))
    (fun Y => ?_) (fun M' => ?_) M
  · obtain ⟨N, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact hoPullback_rootedInclusion_involutionClass e N
  · obtain ⟨b, ε, hu, hs⟩ := exists_terminalArrow_rootProj e hq adjq hGq M'
    exact ⟨SSet.hoObj b, ε, hu, hs⟩

/-- **Untwisting**: pullback along the section of a trivialised line is an equivalence from the
half-twisted D-modules on the gerbe of square roots to the D-modules. -/
theorem isEquivalence_halfTwisted_sqrtSection :
    InfinityCat.IsEquivalence ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e)) := by
  let Z := (squareRootGerbe L).deRham
  have hS := Prestack.isStableCategory_qcoh Z
  have hX := Prestack.isStableCategory_qcoh X.deRham
  have hQ := hS.quasicategory
  have hQX := hX.quasicategory
  have : IsIdempotentComplete (hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) := by
    obtain ⟨_, _, _, _, _, _, -, -, hcop, -, -⟩ := Prestack.exists_triangulated_qcohHo (k := k)
    have : HasCoproductsOfShape (ULift.{u} ℕ) (Prestack.qcohHo.obj (op Z)) := hcop Z _
    have : HasCoproductsOfShape ℕ (Prestack.qcohHo.obj (op Z)) :=
      hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
    exact Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
      (C := Prestack.qcohHo.obj (op Z))
  let _ := hoPreadditive hS
  let _ := hoPreadditive hX
  let S := hoPullback (sqrtSection e)
  have hSc := Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap (sqrtSection e))
  have : S.Additive := additive_hoFunctor_map.{u} hS hX (Prestack.isCocomplete_qcoh Z) hSc
  have : S.ReflectsIsomorphisms :=
    (isConservative_dmodPullback_sqrtSection e).reflectsIsomorphisms_hoFunctor
  let c : CatCenter (hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) :=
    (squareRootGerbe L).hoCentre (gerbeCentre L)
  have hcc : c * c = 1 := (map_mul _ _ _).symm.trans
    ((congrArg _ (gerbeCentre_mul_self L)).trans (map_one _))
  let P : ObjectProperty (hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) :=
    fun Y => c.app Y = -𝟙 Y
  have hP : (P.ι ⋙ S).IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_ι_comp_of_involution (fun Y => c.app Y)
      (fun f => c.naturality f)
      (fun Y => (CatCenter.mul_app _ _ Y).symm.trans (congrArg (fun z : CatCenter _ => z.app Y) hcc))
      (Prestack.isIso_id_add_id Z) (exists_terminalArrow_sqrtSection e) P fun _ => Iff.rfl
  have : Quasicategory (halfTwisted L : SSet.{u + 1}) := InfinityCat.quasicategory_fullSubcomplex _
  let I := (hoFunctor.map (halfTwisted L).ι).toFunctor
  have : I.Full := full_mapHomotopyCategory_ι _
  have : I.Faithful := faithful_mapHomotopyCategory_ι _
  have hI : ∀ a, P (I.obj a) := fun a => by
    obtain ⟨⟨⟨F, hF⟩⟩⟩ := a
    exact (mem_halfTwisted_iff_involution L F).1 hF
  let J := P.lift I hI
  have : J.EssSurj := ⟨fun ⟨Y, hY⟩ => by
    obtain ⟨F, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Y
    exact ⟨Truncated.HomotopyCategory.mk (V := (truncation 2).obj (halfTwisted L : SSet.{u + 1}))
      ⟨F, (mem_halfTwisted_iff_involution L F).2 hY⟩, ⟨Iso.refl _⟩⟩⟩
  have : J.Full := inferInstance
  have : J.Faithful := inferInstance
  have hJ : J.IsEquivalence := { }
  have hIS : (hoFunctor.map ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e))).toFunctor =
      J ⋙ P.ι ⋙ S :=
    congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)
  refine isEquivalence_of_homotopyCategory (C := ⟨_, InfinityCat.quasicategory_fullSubcomplex _⟩)
    (D := ⟨_, hQX⟩) (ObjectProperty.homMk ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e)))
    (fun n => hasColimitsOfShape_of_isCocomplete (isCocomplete_halfTwisted L) fun _ => inferInstance)
    (fun n h x hx => ?_) ?_
  · exact (Category.assoc h _ _).symm ▸ (preservesSmallColimits_iff _).1 hSc _
      (fun _ => inferInstance) _ _
      ((preservesSmallColimits_iff _).1 (preservesSmallColimits_halfTwisted_ι L) _
        (fun _ => inferInstance) h x hx)
  · change (hoFunctor.map ((halfTwisted L).ι ≫ dmodPullback (sqrtSection e))).toFunctor.IsEquivalence
    rw [hIS]
    infer_instance

end LanglandsTheory

end
