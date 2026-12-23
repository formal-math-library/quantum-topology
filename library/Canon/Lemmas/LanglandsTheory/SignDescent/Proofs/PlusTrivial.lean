import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableCalculus
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.Untwist

/-!
# Invariant D-modules on the gerbe of square roots of a trivial line

On the gerbe of square roots of a line the automorphism `-1` fixes every D-module pulled back from
the prestack.  When the line is trivial, pullback along the section of the trivialisation is an
equivalence from the D-modules fixed by `-1`, as the section is a double cover.  So an arrow from
such a D-module universal to pullback from the prestack is an isomorphism.

## Main results

* `LanglandsTheory.hoCentre_app_sheafPullback_squareRootGerbeProj`: pullbacks are fixed;
* `LanglandsTheory.isEquivalence_plus_sqrtSection`: fixed D-modules on a trivial gerbe;
* `LanglandsTheory.isIso_of_isUniversalArrowTo_of_trivialisation`: universal arrows.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat LanglandsStatement
open DerivedGeometry.Prestack (sheafPullback)

namespace LanglandsTheory

/-- When a functor is an equivalence onto a part of its target, arrows universal to it out of
objects of that part are isomorphisms. -/
theorem isIso_of_isUniversalArrowTo_of_lift {C D : Type*} [Category* C] [Category* D] (G : D ⥤ C)
    (P : ObjectProperty C) (hG : ∀ N, P (G.obj N)) [(P.lift G hG).IsEquivalence] {M : C}
    (hM : P M) {N : D} {η : M ⟶ G.obj N} (hη : G.IsUniversalArrowTo η) : IsIso η := by
  let T := P.lift G hG
  let i : M ≅ G.obj (T.objPreimage ⟨M, hM⟩) := (P.ι.mapIso (T.objObjPreimageIso ⟨M, hM⟩)).symm
  have hu : G.IsUniversalArrowTo i.hom := fun W => by
    have hb : Function.Bijective fun φ : T.objPreimage ⟨M, hM⟩ ⟶ W => G.map φ :=
      ⟨fun a b h => T.map_injective (P.hom_ext h), fun ψ => by
        obtain ⟨φ, hφ⟩ := T.map_surjective (P.homMk ψ)
        exact ⟨φ, congrArg (·.hom) hφ⟩⟩
    exact (i.symm.homFromEquiv (Z := G.obj W)).bijective.comp hb
  obtain ⟨a, ha : i.hom ≫ G.map a = η⟩ := (hu N).2 η
  obtain ⟨b, hb : η ≫ G.map b = i.hom⟩ := (hη _).2 i.hom
  have : IsIso a := ⟨b, (hu _).1 (by simp [reassoc_of% ha, hb]),
    (hη _).1 (by simp [reassoc_of% hb, ha])⟩
  rw [← ha]
  infer_instance

section Centre

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B : ClassicalPrestack k}
  (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) (β : A.baseCenter) (γ : B.baseCenter)
  (h : ∀ P, F.map (β.1.app P) = γ.1.app (F.obj P))

include h in
/-- Pullback takes the action of an element of the centre to that of an element over it. -/
theorem sheafPullback_map_hoCentre_app [Quasicategory (Prestack.QCoh A.deRham : SSet.{u + 1})]
    [Quasicategory (Prestack.QCoh B.deRham : SSet.{u + 1})] (M : Prestack.qcohHo.obj (op B.deRham)) :
    (sheafPullback (deRhamMap F)).map ((B.hoCentre γ).app M) =
      (A.hoCentre β).app ((sheafPullback (deRhamMap F)).obj M) := by
  obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
  refine (Truncated.mapHomotopyCategory_homMk _ _).trans
    (congrArg Truncated.HomotopyCategory.homMk (Truncated.Edge.ext ?_))
  exact LanglandsSpectral.underlyingPullback_actEdge F β γ h x

end Centre

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  [Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})]

/-- D-modules pulled back from the prestack are fixed by `-1`. -/
theorem hoCentre_app_sheafPullback_squareRootGerbeProj
    (N : Prestack.qcohHo.obj (op X.deRham)) :
    ((squareRootGerbe L).hoCentre (gerbeCentre L)).app
        ((sheafPullback (deRhamMap (squareRootGerbeProj L))).obj N) = 𝟙 _ := by
  have := Prestack.quasicategory_qcoh X.deRham
  refine (sheafPullback_map_hoCentre_app (squareRootGerbeProj L) (gerbeCentre L) 1
    (fun _ => rfl) N).symm.trans ?_
  rw [map_one]
  exact CategoryTheory.Functor.map_id _ _

variable (e : StackLine.Iso (StackLine.trivial X) L)

/-- **The plus part on a trivial gerbe**: pullback along the section is an equivalence from the
D-modules that `-1` fixes. -/
theorem isEquivalence_plus_sqrtSection :
    (ObjectProperty.ι (fun Y : hoFunctor.obj
        (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) =>
      ((squareRootGerbe L).hoCentre (gerbeCentre L)).app Y = 𝟙 Y) ⋙
        hoPullback (sqrtSection e)).IsEquivalence := by
  let Z := (squareRootGerbe L).deRham
  have hS := Prestack.isStableCategory_qcoh Z
  have hX := Prestack.isStableCategory_qcoh X.deRham
  have := hX.quasicategory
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
  have : S.Additive := additive_hoFunctor_map.{u} hS hX (Prestack.isCocomplete_qcoh Z)
    (Prestack.preservesSmallColimits_underlyingPullback_field (deRhamMap (sqrtSection e)))
  have : S.ReflectsIsomorphisms :=
    (isConservative_dmodPullback_sqrtSection e).reflectsIsomorphisms_hoFunctor
  let c : CatCenter (hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1})) :=
    (squareRootGerbe L).hoCentre (gerbeCentre L)
  have hcc : c * c = 1 := (map_mul _ _ _).symm.trans
    ((congrArg _ (gerbeCentre_mul_self L)).trans (map_one _))
  have hP : ∀ Y : hoFunctor.obj (Prestack.QCoh Z : SSet.{u + 1}),
      c.app Y = 𝟙 Y ↔ -c.app Y = -𝟙 Y := fun Y => neg_inj.symm
  refine CategoryTheory.Functor.isEquivalence_ι_comp_of_involution (fun Y => -c.app Y)
    (fun f => by rw [Preadditive.comp_neg, Preadditive.neg_comp]; exact congrArg _ (c.naturality f))
    (fun Y => ?_) (Prestack.isIso_id_add_id Z) (fun M => ?_) _ hP
  · rw [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg]
    exact (CatCenter.mul_app _ _ Y).symm.trans (congrArg (fun z : CatCenter _ => z.app Y) hcc)
  · obtain ⟨R, ε, hu, hs⟩ := exists_terminalArrow_sqrtSection e M
    refine ⟨R, ε, hu, fun N => ?_⟩
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
      (((Equiv.refl _).prodCongr (Equiv.neg (N ⟶ M))).bijective.comp (hs N))
    refine Prod.ext rfl ?_
    change -(g ≫ S.map (c.app R) ≫ ε) = g ≫ S.map (-c.app R) ≫ ε
    rw [S.map_neg, Preadditive.neg_comp, Preadditive.comp_neg]

include e in
/-- **Universal arrows out of fixed D-modules on a trivial gerbe** are isomorphisms. -/
theorem isIso_of_isUniversalArrowTo_of_trivialisation
    {M : Prestack.qcohHo.obj (op (squareRootGerbe L).deRham)}
    (hM : ((squareRootGerbe L).hoCentre (gerbeCentre L)).app M = 𝟙 M)
    {N : Prestack.qcohHo.obj (op X.deRham)}
    {η : M ⟶ (sheafPullback (deRhamMap (squareRootGerbeProj L))).obj N}
    (hη : (sheafPullback (deRhamMap (squareRootGerbeProj L))).IsUniversalArrowTo η) : IsIso η := by
  let P : ObjectProperty (hoFunctor.obj
      (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})) :=
    fun Y => ((squareRootGerbe L).hoCentre (gerbeCentre L)).app Y = 𝟙 Y
  have : (P.ι ⋙ hoPullback (sqrtSection e)).IsEquivalence := isEquivalence_plus_sqrtSection e
  let G := hoPullback (squareRootGerbeProj L)
  let T := P.lift G hoCentre_app_sheafPullback_squareRootGerbeProj
  have hT : T ⋙ P.ι ⋙ hoPullback (sqrtSection e) = 𝟭 _ :=
    (hoPullback_comp (sqrtSection e) (squareRootGerbeProj L)).trans
      (hoPullback_eq_id (sqrtSection_proj e))
  have : (T ⋙ P.ι ⋙ hoPullback (sqrtSection e)).IsEquivalence := by
    rw [hT]; infer_instance
  have : T.IsEquivalence :=
    CategoryTheory.Functor.isEquivalence_of_comp_right T (P.ι ⋙ hoPullback (sqrtSection e))
  exact isIso_of_isUniversalArrowTo_of_lift G P hoCentre_app_sheafPullback_squareRootGerbeProj
    hM hη

end LanglandsTheory

end
