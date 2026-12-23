import Canon.Lemmas.FurtherTheory.SheafColimits.MonoidalProduct
import Canon.Lemmas.InfinityCat.EquivalencePreimage
import Canon.Lemmas.InfinityCat.InvolutionColimit
import Canon.Lemmas.InfinityCat.LeftAdjointImageTransfer
import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.LanglandsSpectral.HK.CentrePullback
import Canon.Lemmas.LanglandsStatement.HalfTwistedModule.InvertibleEdges
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeInvolution
import Canon.Lemmas.MainEquivalence.LeviTwist.RootEquivalence
import Canon.Lemmas.SatakeTheory.HeckeKernel.ImageRoots

/-!
# Half-twisted D-modules along equivalences of gerbes

An equivalence of gerbes of square roots that commutes with `-1` identifies the half-twisted
D-modules.  Isomorphic lines have equivalent gerbes.

## Main results

* `LanglandsStatement.isPointEquivalence_squareRootGerbeMap_id`: isomorphic lines;
* `LanglandsStatement.map_involutionClass`: pullbacks of the action of `-1`;
* `LanglandsStatement.exists_isEquivalence_halfTwisted`: **equivalent gerbes**.
-/

noncomputable section

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat SatakeTheory

namespace LanglandsStatement

/-- **Isomorphic lines have the same square roots.** -/
theorem isPointEquivalence_squareRootGerbeMap_id {k : Type u} [CommRing k] {X : ClassicalPrestack k}
    {L M : StackLine X} (e : StackLine.Iso M (L.pullback (BasedFunctor.id X.toBasedCategory))) :
    IsPointEquivalence (squareRootGerbeMap (BasedFunctor.id X.toBasedCategory) e) where
  bijective_map P Q := by
    refine ⟨fun f g h => ?_, fun m => ?_⟩
    · have h₁ := congrArg (fun m => SquareRootPoint.Hom.point m) h
      have h₂ := congrArg (fun m => SquareRootPoint.Hom.root m) h
      exact SquareRootPoint.Hom.ext h₁ (AddMonoidHom.ext fun x => DFunLike.congr_fun h₂ x)
    · let m : SquareRootPoint.image _ e P ⟶ SquareRootPoint.image _ e Q := m
      obtain ⟨n, -, hn⟩ := HeckeKernel.exists_imageMap _ e (P := P) (Q := Q) m.point m rfl
      exact ⟨n, hn⟩
  reachesPoints P := by
    obtain ⟨a, ha⟩ : ∃ a, SquareRootPoint.point P = a := ⟨_, rfl⟩
    obtain ⟨Q, rfl, m, hm⟩ := HeckeKernel.exists_hom_image _ e P a (eqToHom ha)
    have hm' : m.point = eqToHom ha := (Category.comp_id _).symm.trans hm
    let R := (squareRootGerbe L).p.obj P
    have h : (squareRootGerbe L).p.IsHomLift (𝟙 R) m :=
      IsHomLift.of_fac' _ _ _ rfl (congrArg X.p.obj ha.symm)
        ((congrArg X.p.map hm').trans ((eqToHom_map X.p ha).trans
          ((eqToHom_trans _ _).symm.trans (congrArg _ (Category.id_comp _).symm))))
    have hi := LanglandsTheory.BunPicard.isIso_of_isHomLift_id (squareRootGerbe L) m (R := R)
    exact ⟨Q, @inv _ _ _ _ m hi, @IsHomLift.lift_id_inv_isIso _ _ _ _ _ R _ _ m hi h⟩

variable {k : Type u} [Field k] [CharZero k] {X Y : ClassicalPrestack k} {L : StackLine X}
  {M : StackLine Y}

/-- Pullback of D-modules along an equivalence of prestacks is an equivalence. -/
theorem isEquivalence_dmodPullback_of_isPointEquivalence
    {Φ : Y.toBasedCategory ⥤ᵇ X.toBasedCategory} (hΦ : IsPointEquivalence Φ) :
    InfinityCat.IsEquivalence (dmodPullback Φ) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : Φ.toFunctor.Full := ⟨(hΦ.1 _ _).2⟩
  have : Φ.toFunctor.Faithful := ⟨fun {_ _} _ _ e => (hΦ.1 _ _).1 e⟩
  exact isEquivalence_pullback_deRhamMap Φ fun R _ =>
    LanglandsTheory.BunPicard.isEquivalence_fibre_of_fullyFaithful Φ hΦ.2 R

variable {Φ : (squareRootGerbe M).toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory}
  (hn : ∀ P, Φ.map ((gerbeNeg M).hom.app P) = (gerbeNeg L).hom.app (Φ.obj P))

include hn in
/-- Pullback along a map of gerbes takes the action of `-1` to the action of `-1`. -/
theorem map_involutionClass (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    (hoFunctor.map (dmodPullback Φ)).toFunctor.map (involutionClass L F) =
      involutionClass M ((dmodPullback Φ).app _ F) :=
  (Truncated.mapHomotopyCategory_homMk _ _).trans
    (congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext
      (LanglandsSpectral.underlyingPullback_actEdge Φ (gerbeCentre M) (gerbeCentre L) hn F)))

include hn in
/-- D-modules on a gerbe of square roots are half-twisted if their pullbacks along an equivalence
of gerbes are. -/
theorem mem_halfTwisted_iff_dmodPullback (hΦ : IsPointEquivalence Φ)
    (F : (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) _⦋0⦌) :
    F ∈ (halfTwisted L).obj (op ⦋0⦌) ↔
      (dmodPullback Φ).app _ F ∈ (halfTwisted M).obj (op ⦋0⦌) := by
  have hL := StableSheaves.isStableCategory_qcoh (squareRootGerbe L).deRham
  have hM := StableSheaves.isStableCategory_qcoh (squareRootGerbe M).deRham
  have := hL.quasicategory
  have := hM.quasicategory
  let _ := hoPreadditive hL
  let _ := hoPreadditive hM
  let S := (hoFunctor.map (dmodPullback Φ)).toFunctor
  have hS : S.IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_dmodPullback_of_isPointEquivalence hΦ)
  have : S.Additive := additive_hoFunctor_map.{u} hL hM
    (FurtherTheory.SheafColimits.isCocomplete_qcoh _)
    (FurtherTheory.SheafColimits.preservesSmallColimits_underlyingPullback (deRhamMap Φ))
  rw [mem_halfTwisted_iff_involution, mem_halfTwisted_iff_involution]
  refine (S.map_injective.eq_iff (a := involutionClass L F) (b := -𝟙 _)).symm.trans ?_
  rw [S.map_neg, S.map_id]
  exact (Eq.congr_left (map_involutionClass hn F) :)

include hn in
/-- **Equivalent gerbes of square roots have the same half-twisted D-modules**, if the equivalence
commutes with `-1`. -/
theorem exists_isEquivalence_halfTwisted (hΦ : IsPointEquivalence Φ) :
    ∃ E : (halfTwisted L : SSet.{u + 1}) ⟶ halfTwisted M,
      E ≫ (halfTwisted M).ι = (halfTwisted L).ι ≫ dmodPullback Φ ∧ InfinityCat.IsEquivalence E := by
  have h := (isEquivalence_dmodPullback_of_isPointEquivalence hΦ).fullMap
    (P := {F | ∀ e ∈ negLoops L, Prestack.IsNegatedBy (squareRootGerbe L).deRham F e})
    (Q := {F | ∀ e ∈ negLoops M, Prestack.IsNegatedBy (squareRootGerbe M).deRham F e})
    (Set.ext fun F => (vertex_mem_fullSubcomplex_iff F).symm.trans
      ((mem_halfTwisted_iff_dmodPullback hn hΦ F).trans (vertex_mem_fullSubcomplex_iff _)))
    fun a b g hg hb => by
      have := (StableSheaves.isStableCategory_qcoh (squareRootGerbe M).deRham).quasicategory
      obtain ⟨f, hf⟩ := exists_isInvertibleEdge_symm hg
      exact (vertex_mem_fullSubcomplex_iff _).1
        (mem_halfTwisted_of_invertibleEdge f hf ((vertex_mem_fullSubcomplex_iff _).2 hb))
  exact ⟨_, InfinityCat.fullMap_ι _ _, h⟩

end LanglandsStatement

end
