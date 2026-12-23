import Canon.Lemmas.DerivedGeometry.BaseChange.AffinePushforward
import Canon.Lemmas.DerivedGeometry.BaseChange.LeftFibrationSquares
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.ProductHoEquivalence
import Canon.Lemmas.InfinityCat.TransformationOfIdentity
import Canon.Lemmas.LanglandsTheory.Tori.DoubleCoverBijection
import Canon.Lemmas.LanglandsTheory.Tori.SignCover
import Canon.Lemmas.LanglandsTheory.Tori.TransformationPullback
import Canon.Lemmas.LanglandsStatement.HalfTwist.RootCover

/-!
# Pushforward of D-modules from the roots of a trivialised line

The roots of a trivialised line cover the rooted points of its gerbe of square roots by two sheets,
which the automorphism `-1` of the gerbe exchanges.  So the pullback to the roots of a pushforward
from the roots is a sum of two copies.

## Main definitions and results

* `LanglandsStatement.HalfTwist.rootedInvolution`: the action of `-1` on D-modules on the rooted
  points.
* `LanglandsStatement.HalfTwist.exists_exchangeIso`: the exchange of the sheets.
* `LanglandsStatement.HalfTwist.exists_terminalArrow_rootProj`: **pushforward along the roots**.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open LanglandsSpectral (rootedGerbe rootBundle rootProj rootPairs rootPairsFst
  rootPairsSnd hasTrivialisingRoot negTransformation signSection_one_comp_snd)
open LanglandsTheory (signPairs signPairsSection isEquivalence_piLift_signPairsSection
  transformationHomotopy transformationHomotopy_proj
  ι₀_pullbackHomotopy_transformationHomotopy ι₁_pullbackHomotopy_transformationHomotopy
  pullbackHomotopy_transformationHomotopy_edge)

namespace LanglandsStatement.HalfTwist

/-- The values at a vertex of two equal composites. -/
theorem app_app_eq {A B B' C : SSet.{u}} {f : A ⟶ B} {g : B ⟶ C} {f' : A ⟶ B'} {g' : B' ⟶ C}
    (h : f ≫ g = f' ≫ g') (a : A _⦋0⦌) : g.app _ (f.app _ a) = g'.app _ (f'.app _ a) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) a

section Pullback

variable {k : Type u} [CommRing k] [Algebra ℚ k] {A B C : ClassicalPrestack k}

/-- Pullback of D-modules on homotopy categories. -/
abbrev hoPullback (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory) :
    hoFunctor.obj (Prestack.QCoh B.deRham : SSet.{u + 1}) ⥤
      hoFunctor.obj (Prestack.QCoh A.deRham : SSet.{u + 1}) :=
  (hoFunctor.map (dmodPullback F)).toFunctor

/-- Pullback along a composite, up to an equality of functors, is the composite of pullbacks. -/
theorem hoPullback_comp (F : A.toBasedCategory ⥤ᵇ B.toBasedCategory)
    (G : B.toBasedCategory ⥤ᵇ C.toBasedCategory) {H : A.toBasedCategory ⥤ᵇ C.toBasedCategory}
    (h : H.toFunctor = F.toFunctor ⋙ G.toFunctor) :
    hoPullback G ⋙ hoPullback F = hoPullback H := by
  have h₁ : dmodPullback H = dmodPullback G ≫ dmodPullback F :=
    (congrArg Prestack.underlyingPullback (deRhamMap_congr (g := F.comp G) h)).trans
      (Prestack.underlyingPullback_comp (deRhamMap F) (deRhamMap G))
  exact (congrArg Cat.Hom.toFunctor ((congrArg hoFunctor.map h₁).trans
    (hoFunctor.map_comp _ _))).symm

/-- Pullback of D-modules along the identity is the identity. -/
theorem dmodPullback_id (A : ClassicalPrestack k) :
    dmodPullback (BasedFunctor.id A.toBasedCategory) = 𝟙 _ :=
  (congrArg Prestack.underlyingPullback (ObjectProperty.hom_ext _ (Over.OverMorphism.ext rfl) :
    deRhamMap (BasedFunctor.id A.toBasedCategory) = 𝟙 _)).trans (Prestack.underlyingPullback_id _)

/-- Pullback along a morphism with the functor of the identity is the identity. -/
theorem hoPullback_eq_id {F : A.toBasedCategory ⥤ᵇ A.toBasedCategory}
    (h : F.toFunctor = 𝟭 A.obj) : hoPullback F = 𝟭 _ := by
  have h₁ : dmodPullback F = 𝟙 _ := (congrArg Prestack.underlyingPullback
    (deRhamMap_congr (g := BasedFunctor.id _) h)).trans (dmodPullback_id A)
  exact (congrArg (fun f => (hoFunctor.map f).toFunctor) h₁).trans
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_id _))

/-- Maps of D-modules on the pairs of a point and a sign are pairs of maps. -/
theorem bijective_hoPullback_signPairsSection (Y : ClassicalPrestack k)
    (x y : hoFunctor.obj (Prestack.QCoh (signPairs Y).deRham : SSet.{u + 1})) :
    Function.Bijective fun f : x ⟶ y => ((hoPullback (signPairsSection Y 1)).map f,
      (hoPullback (signPairsSection Y (-1))).map f) := by
  have := Prestack.quasicategory_qcoh Y.deRham
  let σ : Bool → ℤˣ := fun b => cond b 1 (-1)
  let b : ℤˣ → Bool := fun τ => decide (τ = 1)
  have hb : ∀ τ, σ (b τ) = τ := fun τ => by
    rcases Int.units_eq_one_or τ with rfl | rfl <;> rfl
  let Q : SSet.{u + 1} := (Prestack.QCoh Y.deRham : SSet.{u + 1})
  let r : (∏ᶜ fun _ : ULift.{u + 1} ℤˣ => Q) ⟶ ∏ᶜ fun _ : Bool => Q :=
    Pi.lift fun i => Pi.π _ (ULift.up (σ i))
  have : IsIso r := by
    refine ⟨Pi.lift fun τ => Pi.π _ (b τ.down), Pi.hom_ext _ _ fun τ => ?_,
      Pi.hom_ext _ _ fun i => ?_⟩
    · simp [r, hb]
    · cases i <;> simp [r, σ, b]
  have h := (isEquivalence_piLift_signPairsSection Y).comp (isEquivalence_of_isIso r)
  have hr : (Pi.lift fun τ : ULift.{u + 1} ℤˣ => dmodPullback (signPairsSection Y τ.down)) ≫ r =
      Pi.lift fun i => dmodPullback (signPairsSection Y (σ i)) :=
    Pi.hom_ext _ _ fun i => by rw [Category.assoc, Pi.lift_π, Pi.lift_π, Pi.lift_π]
  let P := CategoryTheory.Functor.pi' fun i => hoPullback (signPairsSection Y (σ i))
  have hP : P.IsEquivalence := isEquivalence_pi'_of_isEquivalence_pi_lift (hr ▸ h)
  refine ⟨fun f g e => P.map_injective (funext fun i => ?_), fun w => ?_⟩
  · cases i
    · exact congrArg Prod.snd e
    · exact congrArg Prod.fst e
  · let w' : P.obj x ⟶ P.obj y := fun i => match i with
      | true => w.1
      | false => w.2
    obtain ⟨f, hf⟩ := P.map_surjective w'
    exact ⟨f, Prod.ext (congrFun hf true) (congrFun hf false)⟩

end Pullback

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  (e : StackLine.Iso (StackLine.trivial X) L)

omit [CharZero k] in
/-- The automorphism `-1` of the gerbe on its rooted points. -/
def rootedNeg : (rootedGerbe e).baseCenter :=
  ⟨{ app := fun P => (hasTrivialisingRoot e).homMk ((gerbeNeg L).hom.app P.obj)
     naturality := fun _ _ m => (hasTrivialisingRoot e).hom_ext
       ((gerbeNeg L).hom.naturality m.hom) },
    fun _ => X.p.map_id _⟩

/-- The action of `-1` on a D-module on the rooted points. -/
abbrev rootedInvolution (b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌) :
    (SSet.hoObj b : hoFunctor.obj (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1})) ⟶
      SSet.hoObj b :=
  edgeHoClass (MonoidAction.actEdge (rootedGerbe e).centreAction
    (rootedGerbe e).lift_basePoint_centreAction (rootedNeg e) b)

/-- It is an involution. -/
theorem rootedInvolution_comp_self
    (b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌) :
    rootedInvolution e b ≫ rootedInvolution e b = 𝟙 _ := by
  have := Prestack.quasicategory_qcoh (rootedGerbe e).deRham
  have h₁ : rootedNeg e * rootedNeg e = 1 := Subtype.ext (NatTrans.ext (funext fun P =>
    (hasTrivialisingRoot e).hom_ext ((gerbeNeg L).hom_inv_id_app P.obj)))
  let c := (rootedGerbe e).hoCentre
  have h₂ : c (rootedNeg e) * c (rootedNeg e) = 1 := by rw [← map_mul, h₁, map_one]
  exact (CatCenter.mul_app _ _ (Truncated.HomotopyCategory.mk b)).symm.trans
    (congrArg (fun z : CatCenter _ => z.app _) h₂)

/-- The root that differs from a root by a sign. -/
abbrev signRoot (σ : ℤˣ) : (rootBundle e).toBasedCategory ⥤ᵇ (rootBundle e).toBasedCategory :=
  (signPairsSection (rootBundle e) σ).comp (rootPairsSnd e)

/-- **The exchange of the two sheets**: pullback along the opposite root is isomorphic to the
identity, by an isomorphism that is the action of `-1` at pullbacks from the rooted points. -/
theorem exists_exchangeIso :
    ∃ ν : 𝟭 (hoFunctor.obj (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1})) ≅
        hoPullback (signRoot e (-1)),
      ∀ b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌,
        ∃ p, ν.hom.app ((hoPullback (rootProj e)).obj (SSet.hoObj b)) =
          (hoPullback (rootProj e)).map (rootedInvolution e b) ≫ eqToHom p := by
  let U := rootBundle e
  let N : (BasedFunctor.id U.toBasedCategory).toFunctor ⟶ (signRoot e (-1)).toFunctor :=
    negTransformation e
  have hN : LanglandsTheory.transformationFunctor N ⋙ U.p = CategoryTheory.Prod.snd _ _ ⋙ U.p := by
    refine CategoryTheory.Functor.hext (fun ⟨i, x⟩ => by fin_cases i <;> rfl) ?_
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨v, n⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
      | exact heq_of_eq ((U.p.map_comp _ _).trans
          ((congrArg (· ≫ _) (X.p.map_id _)).trans (Category.id_comp _)))
  have hΦ : LanglandsTheory.transformationFunctor N ⋙ (rootProj e).toFunctor =
      (ComposableArrows.mk₁ (C := SingleObj (rootedGerbe e).baseCenter) (X₀ := SingleObj.star _)
        (X₁ := SingleObj.star _) (rootedNeg e)).prod (rootProj e).toFunctor ⋙
        (rootedGerbe e).centreFunctor := by
    refine CategoryTheory.Functor.hext (fun ⟨i, x⟩ => by fin_cases i <;> rfl) ?_
    rintro ⟨i, x⟩ ⟨j, y⟩ ⟨v, n⟩
    fin_cases i <;> fin_cases j <;> first
      | exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom v) (by decide)
      | exact heq_of_eq rfl
  have := Prestack.quasicategory_qcoh U.deRham
  have := quasicategory_dgAlgebra k
  obtain ⟨ν, hν⟩ := exists_iso_of_isInvertibleTransformation
    ((ι₀_pullbackHomotopy_transformationHomotopy N hN).trans (dmodPullback_id U))
    (ι₁_pullbackHomotopy_transformationHomotopy N hN)
    (Prestack.isInvertibleTransformation_pullbackHomotopy (isCoCartesianFamily_moduleFamilyProj k)
      (transformationHomotopy N hN) (transformationHomotopy_proj N hN))
  exact ⟨ν, fun b => hν (dmodPullback (rootProj e)) _ (pullbackHomotopy_transformationHomotopy_edge
    N hN (rootProj e) (rootedNeg e) (rootProj e) hΦ b)⟩

/-- Pullback to the pairs of roots of the pullback from the rooted points, along either root. -/
theorem hoPullback_rootPairs :
    hoPullback (rootProj e) ⋙ hoPullback (rootPairsFst e) =
      hoPullback (rootProj e) ⋙ hoPullback (rootPairsSnd e) :=
  (hoPullback_comp _ _ (H := (rootPairsFst e).comp (rootProj e)) rfl).trans
    (hoPullback_comp _ _ rfl).symm

/-- If maps into the pullback of `b` are maps over the pairs of roots by `ε`, then they are pairs
of maps, by `ε` and by `ε` after the action of `-1`. -/
theorem bijective_pair_rootProj {b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌}
    {M N : hoFunctor.obj (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1})}
    (ε : (hoPullback (rootProj e)).obj (SSet.hoObj b) ⟶ M)
    (h : Function.Bijective fun g : N ⟶ (hoPullback (rootProj e)).obj (SSet.hoObj b) =>
      (hoPullback (rootPairsFst e)).map g ≫
        eqToHom (CategoryTheory.Functor.congr_obj (hoPullback_rootPairs e) (SSet.hoObj b)) ≫
          (hoPullback (rootPairsSnd e)).map ε) :
    Function.Bijective fun g : N ⟶ (hoPullback (rootProj e)).obj (SSet.hoObj b) =>
      (g ≫ ε, g ≫ (hoPullback (rootProj e)).map (rootedInvolution e b) ≫ ε) := by
  obtain ⟨ν, hν⟩ := exists_exchangeIso e
  obtain ⟨p, hp⟩ := hν b
  have hid : hoPullback (BasedFunctor.id (rootBundle e).toBasedCategory) = 𝟭 _ :=
    hoPullback_eq_id rfl
  exact bijective_pair_of_baseChange
    (Φ₁ := hoPullback (signPairsSection (rootBundle e) 1))
    (Φ₂ := hoPullback (signPairsSection (rootBundle e) (-1)))
    ((hoPullback_comp _ _ rfl).trans hid) ((hoPullback_comp _ _ rfl).trans hid)
    ((hoPullback_comp _ _ rfl).trans (hoPullback_eq_id (signSection_one_comp_snd e)))
    (hoPullback_comp _ _ rfl) (hoPullback_rootPairs e) (bijective_hoPullback_signPairsSection _) ν
    (rootedInvolution e b) (rootedInvolution_comp_self e b) hp h

/-- **Pushforward along the roots**: maps into the pullback of the pushforward are pairs of maps, by
the counit and by the counit after the action of `-1`. -/
theorem exists_terminalArrow_rootProj
    (M : hoFunctor.obj (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1})) :
    ∃ (b : (Prestack.QCoh (rootedGerbe e).deRham : SSet.{u + 1}) _⦋0⦌)
      (ε : (hoPullback (rootProj e)).obj (SSet.hoObj b) ⟶ M),
      (∀ x, Function.Bijective fun f : x ⟶ SSet.hoObj b =>
        (hoPullback (rootProj e)).map f ≫ ε) ∧
      ∀ N, Function.Bijective fun g : N ⟶ (hoPullback (rootProj e)).obj (SSet.hoObj b) =>
        (g ≫ ε, g ≫ (hoPullback (rootProj e)).map (rootedInvolution e b) ≫ ε) := by
  have hB := Prestack.quasicategory_qcoh (rootedGerbe e).deRham
  have hP := Prestack.quasicategory_qcoh (rootBundle e).deRham
  have := Prestack.quasicategory_qcoh (rootPairs e).deRham
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨m, rfl⟩ : ∃ m : (Prestack.QCoh (rootBundle e).deRham : SSet.{u + 1}) _⦋0⦌,
      SSet.hoObj m = M := Truncated.HomotopyCategory.mk_surjective M
  obtain ⟨G₀, adj₀, -, hpw, -⟩ := Prestack.exists_affinePushforward (deRhamMap (rootProj e))
    (leftFibrations_dgPointsMap_rootProj e) (isAffineMorphism_rootProj e) hB hP
  let G : (⟨_, hP⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hB⟩ := G₀
  let adj : InfinityCat.Adjunction
      (ObjectProperty.homMk (Prestack.underlyingPullback (deRhamMap (rootProj e))) :
        (⟨_, hB⟩ : SSet.QCat.{u + 1}) ⟶ ⟨_, hP⟩) G := adj₀
  have hw : dmodPullback (rootProj e) ≫ dmodPullback (rootPairsSnd e) =
      dmodPullback (rootProj e) ≫ dmodPullback (rootPairsFst e) :=
    (Prestack.underlyingPullback_comp _ _).symm.trans
      ((congrArg Prestack.underlyingPullback (deRhamMap_rootPairsSnd_comp e)).trans
        (Prestack.underlyingPullback_comp _ _))
  have hfin := Prestack.isStronglyFinal_mapSquare_of_leftFibration hq.1
    (hq.1.of_isPullback isPullback_moduleOneProj) (deRhamMap (rootProj e))
    (leftFibrations_points_deRhamMap _ (leftFibrations_pointsMap_elementsProj _ _)) hpw (hX := hP)
    (hY := hB) adj (deRhamMap (rootProj e)) (isPullback_dgPointsMap_rootPairs e) hw m
  let b := G.hom.app _ m
  let E : Edge ((dmodPullback (rootProj e)).app _ b) m := adj.counitArrow m
  let E' : Edge ((dmodPullback (rootPairsFst e)).app _ ((dmodPullback (rootProj e)).app _ b))
      ((dmodPullback (rootPairsSnd e)).app _ m) :=
    (E.map (dmodPullback (rootPairsSnd e))).ofEq (app_app_eq hw b) rfl
  have huniv := adj.isStronglyFinal_counitObject m
  rw [adj.counitObject_eq_pointOfEdge] at hfin huniv
  rw [← SSet.yonedaEquiv_comp] at hfin
  replace hfin := (congrArg (fun z => IsStronglyFinal (SSet.yonedaEquiv z))
    (overObjects.pointOfEdge_mapSquare (a := Prestack.underlyingPullback (deRhamMap (rootProj e)))
      (b := Prestack.underlyingPullback (deRhamMap (rootPairsSnd e))) (h := hw) (hd := rfl)
      (adj.counitArrow m) E' rfl)).mp hfin
  refine ⟨b, Truncated.HomotopyCategory.homMk E.toTruncated, fun x => ?_, fun N => ?_⟩
  · obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
    exact overObjects.bijective_map_comp_of_isStronglyFinal (ε := E) huniv x
  · obtain ⟨n, rfl⟩ := Truncated.HomotopyCategory.mk_surjective N
    refine bijective_pair_rootProj e (Truncated.HomotopyCategory.homMk E.toTruncated) ?_
    refine Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
      (overObjects.bijective_map_comp_of_isStronglyFinal (F := dmodPullback (rootPairsFst e))
        (ε := E') hfin n)
    refine congrArg ((hoPullback (rootPairsFst e)).map g ≫ ·) ?_
    exact (eqToHom_comp_homMk (E.map (dmodPullback (rootPairsSnd e))) _ _).symm

end LanglandsStatement.HalfTwist

end
