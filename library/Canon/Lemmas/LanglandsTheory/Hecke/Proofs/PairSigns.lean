import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.PartSigns
import Canon.Lemmas.LanglandsTheory.Hecke.SignPair
import Canon.Lemmas.LanglandsSpectral.HK.Family.CylinderIso

/-!
# What the signs of a part fix

In a family of sheaves over the dg points of spaces over operations let a part have two leaves and
let monoids of central elements move the objects over the operations of the part and of its
leaves, compatibly with transport.  If an element of square one is negated by its loops at both
leaves, it fixes the product of the values at the leaves.  Elements that transport kills fix
what is pulled back along transports.

## Main results

* `LanglandsTheory.Hecke.sectionsCentre_app_eq_id_of_negated_leaves`: **the signs cancel**.
* `LanglandsTheory.Hecke.sectionsCentre_app_pullFunctor_eq_id`: **pulled sections are fixed**.
-/

universe w u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat InfinityCat.Operators DerivedGeometry LanglandsSpectral
open DerivedGeometry.Prestack (qcohMonoidal)

noncomputable section

namespace LanglandsTheory.Hecke

variable {k : Type u} [Field k] [CharZero k]
  {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {C : Type (u + 1)} [Category.{u} C] {p : C ⥤ Operation π × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : Operation π × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k}
  {c : W ⟶ nerve C}
  (hc : IsPullback c (lift ω a)
    (lift (smallNerveMap (p ⋙ CategoryTheory.Prod.fst _ _))
      (nerveMap (p ⋙ CategoryTheory.Prod.snd _ _)))
    (nerve (Operation π) ◁ animatedAlgebras.reducedPiZero k))
  (hW : SSet.leftFibrations (lift ω a))
  {n : ℕ} {σ : ComposableArrows O n}
  {s : partPoints (pullback.fst a (toAnimated k) ≫ ω) σ ⟶ moduleFamily k}
  (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) σ s)
  [Quasicategory (DGAlgebra k)] (hm : IsCoCartesianFamily (moduleFamilyProj k))
  {M : Type (u + 1)} [Monoid M] {m : M}

attribute [local instance] quasicategory_sheaves preadditiveSheaves preadditiveSheafColours
  monoidalPreadditive_sheafColours

include hm in
/-- **Signs at both leaves cancel**: where an element of square one negates both leaves of a part
with two leaves it fixes the product of the values at the leaves. -/
theorem sectionsCentre_app_eq_id_of_negated_leaves (hm2 : m * m = 1) {x : SubOperation π σ}
    (hx2 : x.leaves.card = 2) (φ : M →* (partFibre hlift hfac x).baseCenter)
    (z : Fin x.leaves.card → SubOperation π σ) (g : ∀ i, x ⟶ z i)
    (hlevel : ∀ i, x.level = (z i).level) (hz : ∀ i, (z i).leaves.card = 1)
    (hg : ∀ i, (SubOperation.toFinPtd σ).map (g i) ≫ eqToHom (congrArg FinPtd.of.{u + 1} (hz i)) =
      FinPtd.rho.{u + 1} x.leaves.card i)
    (φz : ∀ i, M →* (partFibre hlift hfac (z i)).baseCenter)
    (hfz : ∀ i m a, (operationTransport p hlift hfac ((SubOperation.toOperation σ).map (g i))).map
      ((φ m).1.app a) = (φz i m).1.app
        ((operationTransport p hlift hfac ((SubOperation.toOperation σ).map (g i))).obj a))
    (hneg : ∀ i v, Prestack.IsNegationEdge
      ((Prestack.dgPoints.algebra (partFibre hlift hfac (z i)).deRham).app _ v)
      ((fibreModules hlift hfac hc hW (z i) (s := s)).app _ v)
      ((fibreModules hlift hfac hc hW (z i) (s := s)).app _
        (pointLoop (partFibre hlift hfac (z i)).deRham (centrePoints (φz i)) m v)))
    {ψ : FinPtd.of.{u + 1} x.leaves.card ⟶ FinPtd.of 1}
    (hψ : ∀ i : Fin x.leaves.card, ψ i = some (0 : Fin 1))
    (T : Colour (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)))
    (u : (toFibre hlift hfac hc hW x).obj (valueObj hs x) ⟶ T.1)
    (hu : IsUniversalArrow (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)) u)
    (hψu : (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)).IsHomLift ψ u) :
    (sectionsCentre (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham) (centrePoints φ)
      (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) m).app T.1 = 𝟙 _ := by
  obtain ⟨zs, π', hπ, hzs, -⟩ := exists_fibre_tuple hlift @hfac hc hW hs hm z g hlevel hz hg
  have hx : (sectionsIndex (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham)).obj
        ((toFibre hlift hfac hc hW x).obj (valueObj hs x)) = FinPtd.of x.leaves.card :=
    @IsHomLift.domain_eq _ _ _ _ _ _ _ _ _ _ _ hψu
  refine transHom_eq_id_of_pair (isOperatorCategory_homotopyIndex (qcohMonoidal hm _)) _
    (sectionsIndex_map_centre _ _ (centrePoints φ) (lift_basePoint_centrePoints φ)
      (centrePoints_algebra φ) m) hπ hx hx2 hu (fun i => ?_) (fun i => ?_)
  · refine (congrArg (fun g => (eqToHom hx.symm ≫ g) i)
      (selection_of_isHomLift (x := T) u hψu)).trans ?_
    simpa using hψ i
  · refine (transHom_eq_neg_iff _ (centrePoints φ) (lift_basePoint_centrePoints φ)
      (centrePoints_algebra φ) hm hm2 (zs i)).2 fun v => ?_
    have hl : (Prestack.dgPointsMap (partMap hlift hfac (g i))).app _
        (pointLoop _ (centrePoints φ) m v) =
        pointLoop _ (centrePoints (φz i)) m
          ((Prestack.dgPointsMap (partMap hlift hfac (g i))).app _ v) := by
      refine (ConcreteCategory.congr_hom (NatTrans.congr_app
        (centrePoints_natural φ (φz i) _ (hfz i)) (op ⦋1⦌)) _).symm.trans ?_
      exact congrArg (fun q => (centrePoints (φz i)).app _ (q, (MonoidAction.elementEdge m).edge))
        (SSet.σ_naturality_apply (Prestack.dgPointsMap (partMap hlift hfac (g i))) 0 v)
    rw [hzs i]
    change Prestack.IsNegationEdge _ _ ((fibreModules hlift hfac hc hW (z i) (s := s)).app _
      ((Prestack.dgPointsMap (partMap hlift hfac (g i))).app _ (pointLoop _ (centrePoints φ) m v)))
    rw [hl]
    have ha := ConcreteCategory.congr_hom (NatTrans.congr_app
      (Prestack.dgPointsMap_algebra (partMap hlift hfac (g i))) (op ⦋0⦌)) v
    exact ha ▸ hneg i _

omit [CharZero k] in
include hm in
/-- **Pulled sections are fixed**: along any transport what is pulled back is fixed by the elements
that transport kills. -/
theorem sectionsCentre_app_pullFunctor_eq_id
    (hW' : leftFibrations (CartesianMonoidalCategory.lift
      (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))))
    {x y : SubOperation π σ} {f : x ⟶ y}
    (T : PartTransport (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) f)
    (φ : M →* (partFibre hlift hfac x).baseCenter)
    (hf : ∀ m a, (operationTransport p hlift hfac ((SubOperation.toOperation σ).map f)).map
      ((φ m).1.app a) = 𝟙 _)
    (b : PartSections (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k) y) :
    (sectionsCentre (moduleFamilyProj k)
      (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham) (centrePoints φ)
      (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) m).app
        ((toFibre hlift hfac hc hW x).obj ((T.pullFunctor (moduleFamilyProj k)).obj b)) = 𝟙 _ := by
  obtain ⟨T₀, hT₀⟩ := exists_partTransport_transport hlift @hfac hc hW f
  obtain ⟨r, hr⟩ := PartTransport.exists_cylinder hW' T T₀
  have hfix : centrePoints φ ≫ Prestack.dgPointsMap (partMap hlift hfac f) =
      fst _ _ ≫ Prestack.dgPointsMap (partMap hlift hfac f) := by
    rw [← centrePoints_natural φ 1 _ (fun m a => hf m a), centrePoints_one, whiskerRight_fst]
  have h₀ : (toFibre hlift hfac hc hW x).obj ((T₀.pullFunctor (moduleFamilyProj k)).obj b) =
      (sectionsFunctor (moduleFamilyProj k) (Prestack.dgPointsMap (partMap hlift hfac f))
        (Prestack.dgPointsMap_algebra _)).obj ((toFibre hlift hfac hc hW y).obj b) :=
    congrArg (fun R : PartSections _ _ (moduleFamilyProj k) y ⥤ _ => R.obj b)
      (toFibre_pullFunctor hlift @hfac hc hW T₀ hT₀)
  let t := sectionsCentre (moduleFamilyProj k)
    (Prestack.dgPoints.algebra (partFibre hlift hfac x).deRham) (centrePoints φ)
    (lift_basePoint_centrePoints φ) (centrePoints_algebra φ) m
  have key : t.app ((toFibre hlift hfac hc hW x).obj
      ((T₀.pullFunctor (moduleFamilyProj k)).obj b)) = 𝟙 _ := by
    rw [h₀]
    exact sectionsCentre_app_eq_id _ _ _ _ _ _ _ _ hfix m _
  have : Quasicategory (DGAlgebra k ⊗ NFin.{u + 1}) := quasicategory_tensor_NFin (DGAlgebra k)
  let e := (toFibre hlift hfac hc hW x).mapIso ((hr.pullIso hm.1).app b)
  have hn : t.app _ ≫ e.hom = e.hom ≫ t.app _ := (t.naturality e.hom).symm
  rw [key, Category.comp_id] at hn
  exact (cancel_mono e.hom).1 (hn.trans (Category.id_comp _).symm)

end LanglandsTheory.Hecke

end
