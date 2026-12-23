import Canon.Lemmas.ClassicalLanglands.Picard.TensorShear
import Canon.Lemmas.ClassicalLanglands.Picard.TensorUnit
import Canon.Lemmas.LanglandsSpectral.ICN.Proofs.SchemePointsLifts
import Canon.Lemmas.LanglandsSpectral.LS.Chart.Proofs.ClassifyingInjective
import Canon.Lemmas.LanglandsSpectral.LS.CurveGluing
import Canon.Lemmas.LanglandsSpectral.RK1.Proofs.ShearComponents
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.FieldDeformations
import Canon.Lemmas.LanglandsStatement.RankOne.BundleStack.Proofs.StackOperation

/-!
# Deformations of the derived Picard stack over an extension

Let `K` be an algebraic extension of the ground field `k`, and let the derived stack of `P × Spec K`
be a product `F × Z`, where `F` is the derived stack of a scheme `W` that is smooth over `K`.  The
scheme `W` need not be a group, and it is not of finite type over `k`.  If `P` has an operation with
a unit and an invertible shear, two deformations of one point differ by a deformation of the unit.
With a point of `Spec K` that is a deformation of a point of `W` over `K`, and so it is trivial.

## Main results

* `LanglandsStatement.injectiveOnShift_of_operation`: connected deformations for such a `P`.
* `LanglandsStatement.injectiveOnShift_fieldCoordinates`: the Picard stack of a scheme.
-/

universe u

open CategoryTheory Limits Simplicial AlgebraicGeometry InfinityCat
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
open DerivedGeometry.DGQuotient (commQuotientMap)
open SSet (overFibreMap IsUniversalMapTo)
open ClassicalLanglands CommDGAlgCat FurtherTheory LanglandsTheory.BunPicard LanglandsSpectral

noncomputable section

namespace LanglandsStatement

variable {k K : Type u} [Field k] [CharZero k] [Field K] [Algebra k K] [Algebra.IsAlgebraic k K]
  {W : Over (Spec (CommRingCat.of k))} {ψ : W ⟶ Picard.specOver k K}
  [AlgebraicGeometry.IsSeparated W.hom] [AlgebraicGeometry.Smooth ψ.left] {F Z : Prestack k}
  {η : (schemeOrdinaryPoints k).obj W ⟶ F.obj}

attribute [local instance] DivisionRing.toRatAlgebra

include ψ

/-- Let `W` be smooth over `K`, and `i` an initial point of `G`, over `K`.  A component of the
product of the stack of `W` with `Z` that is transported to that of the image of a point of `G` is
the component of that image, if this is so for `Z`. -/
theorem eq_mapπ₀_of_transportComponents_eq (hη : IsUniversalMapTo IsDerivedStack η)
    {G : Prestack k} {i : G.points _⦋0⦌} (hi : IsStronglyInitial i)
    (hiK : G.proj.app _ i = discretePoint (CommAlgCat.of k K)) (δ : G ⟶ Prestack.prod F Z)
    {A B : CommDGAlgCat.{u} k} (hA : ∀ j < 0, A.obj.deg j = ⊥) (hB : ∀ j < 0, B.obj.deg j = ⊥)
    {q : A ⟶ B} (hq : Function.Bijective (homologyZeroMap q))
    (hZ : Function.Injective (transportComponents Z.property (resolvedClass q)))
    {c : SSet.π₀ (algebraFibre (Prestack.prod F Z).obj A)} {g : SSet.π₀ (algebraFibre G.obj A)}
    (h : transportComponents (Prestack.prod F Z).property (resolvedClass q) c =
      transportComponents (Prestack.prod F Z).property (resolvedClass q)
        (SSet.mapπ₀ (overFibreMap δ.hom _) g)) :
    c = SSet.mapπ₀ (overFibreMap δ.hom _) g := by
  have := animatedAlgebras.quasicategory k
  have hF := F.property
  have hG := G.property
  have hFZ := (Prestack.prod F Z).property
  refine (baseProd.componentsEquiv (J := F.obj) (O := Z.obj) _).injective (Prod.ext ?_ (hZ ?_))
  · let φ : G ⟶ F := δ ≫ Prestack.prod.fst F Z
    obtain ⟨z, hz⟩ := SSet.π₀.mk_surjective (transportComponents hG (resolvedClass q) g)
    have key (c') (hc' : transportComponents hFZ (resolvedClass q) c' =
          transportComponents hFZ (resolvedClass q) (SSet.mapπ₀ (overFibreMap δ.hom _) g)) (x)
        (hx : SSet.π₀.mk x = SSet.mapπ₀ (overFibreMap (baseProd.fst F.obj Z.obj) _) c') :
        Transports (resolvedClass q) x ((overFibreMap φ.hom _).app _ z) := by
      refine transports_of_transportComponents_eq hF ?_
      rw [hx]
      refine (mapπ₀_transportComponents hFZ hF (baseProd.fst F.obj Z.obj) _ c').symm.trans ?_
      rw [hc']
      refine (congrArg _ (mapπ₀_transportComponents hG hFZ δ.hom _ g).symm).trans ?_
      rw [← hz]
      exact (overFibreMap_comp_apply δ.hom (baseProd.fst F.obj Z.obj) _ _).symm
    obtain ⟨x, hx⟩ := SSet.π₀.mk_surjective
      (SSet.mapπ₀ (overFibreMap (baseProd.fst F.obj Z.obj) _) c)
    obtain ⟨x', hx'⟩ := SSet.π₀.mk_surjective
      (SSet.mapπ₀ (overFibreMap (baseProd.fst F.obj Z.obj) _) (SSet.mapπ₀ (overFibreMap δ.hom _) g))
    refine hx.symm.trans (Eq.trans ?_ hx')
    exact π₀_mk_eq_of_transports_of_specOver (ψ := ψ) hη hi hiK φ hA hB hq (key _ h x hx)
      (key _ rfl x' hx')
  · exact (mapπ₀_transportComponents hFZ Z.property (baseProd.snd F.obj Z.obj) _ _).symm.trans
      ((congrArg _ h).trans (mapπ₀_transportComponents hFZ Z.property _ _ _))

/-- **Deformations by the shear.** Let `P` have an operation `m` with a unit `o` and an invertible
shear, and let the derived stack of `P × Spec K` be the product of that of `W` with `Z`.  It has
connected deformations if `Z` has. -/
theorem injectiveOnShift_of_operation {P : ClassicalPrestack k}
    (m : (P.prod P).toBasedCategory ⥤ᵇ P.toBasedCategory)
    [(prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Full]
    [(prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Faithful]
    (hm : ReachesPoints (prodLift m (fiberProductSnd P.toFinal P.toFinal)))
    (o : (base k).toBasedCategory ⥤ᵇ P.toBasedCategory)
    (α : (prodLift (P.toFinal.comp o) (𝟙 P.toBasedCategory)).comp m ⟶ 𝟙 P.toBasedCategory)
    (hη : IsUniversalMapTo IsDerivedStack η)
    {κ : (P.prod (schemePrestack (Picard.specOver k K))).toPrestack ⟶ Prestack.prod F Z}
    (hκ : IsUniversalMapTo IsDerivedStack κ.hom) {n : ℕ} (hZ : InjectiveOnShift Z.obj (n + 1 : ℕ)) :
    InjectiveOnShift (Prestack.prod F Z).obj (n + 1 : ℕ) := by
  have := animatedAlgebras.quasicategory k
  -- the derived stacks `S` of `P` and `G` of the extension
  obtain ⟨S, β, hβ⟩ := exists_isUniversalMapTo_isDerivedStack P.toPrestack.obj
  let S' : Prestack k := ⟨S, hβ.1⟩
  let β' : P.toPrestack ⟶ S' := ObjectProperty.homMk β
  obtain ⟨μ, e, hμ, he⟩ := exists_operation (β := β') hβ m hm o α
  obtain ⟨G, γ, hγ⟩ := exists_isUniversalMapTo_isDerivedStack
    (schemePrestack (Picard.specOver k K)).toPrestack.obj
  let G' : Prestack k := ⟨G, hγ.1⟩
  let γ' : (schemePrestack (Picard.specOver k K)).toPrestack ⟶ G' := ObjectProperty.homMk γ
  obtain ⟨i, hi, hiK⟩ := exists_isStronglyInitial_spec (CommAlgCat.of k K) (γ := γ') hγ
  have hS := hβ.1
  have hG := hγ.1
  have hSG := (Prestack.prod S' G').property
  have hFZ := (Prestack.prod F Z).property
  have hυ := isUniversalMapTo_prodLift (β := β') hβ (γ := γ') hγ
  obtain ⟨θ, hθ, -⟩ := hυ.exists_isEquivalenceOver hκ
  obtain ⟨θ', hθ', -⟩ := hκ.exists_isEquivalenceOver hυ
  refine InjectiveOnShift.of_isEquivalenceOver ?_ hκ.1 hυ.1 θ' hθ'
  intro T _ _ N _ _ _ _ _ _
  refine (injective_transportComponents_iff hSG).1 (injective_transportComponents_of_shear hS hG
    e.hom μ.hom hμ he ((injective_transportComponents_iff hG).2
      (injectiveOnShift_specOver (γ := γ') hγ n T N)) fun g a ha => ?_)
  let v := resolvedPoint (squareZeroShift k T N (n + 1 : ℕ))
  let s := resolvedClass (commQuotientMap (splitSquareZero k T N (n + 1 : ℕ)).isDGIdeal_ann)
  -- the points of `G` with the unit of `S`
  let δ : G' ⟶ Prestack.prod S' G' := Prestack.prod.lift (toPoint G' ≫ e) (𝟙 G')
  have hδ (v) (g : SSet.π₀ (pullback G.hom (SSet.const (X := Δ[0]) v))) :
      baseProd.componentsEquiv (J := S) (O := G) v (SSet.mapπ₀ (overFibreMap δ.hom v) g) =
        (SSet.π₀.mk (sectionValue e.hom v), g) := by
    refine (componentsEquiv_mapπ₀_lift (toPoint G' ≫ e).hom (𝟙 G) v g).trans
      (Prod.ext ?_ (mapπ₀_overFibreMap_id _ v g))
    obtain ⟨g₀, rfl⟩ := SSet.π₀.mk_surjective g
    refine (overFibreMap_comp_apply (toPoint G').hom e.hom v (SSet.π₀.mk g₀)).trans ?_
    exact congrArg (fun p => SSet.π₀.mk ((overFibreMap e.hom v).app _ p))
      (eq_identityFibrePoint ((overFibreMap (toPoint G').hom v).app _ g₀))
  obtain ⟨c, hc⟩ := (baseProd.componentsEquiv (J := S) (O := G) v).surjective (a, g)
  have hcδ : transportComponents hSG s c =
      transportComponents hSG s (SSet.mapπ₀ (overFibreMap δ.hom v) g) := by
    refine Eq.trans ?_ (mapπ₀_transportComponents hG hSG δ.hom s g)
    refine (baseProd.componentsEquiv (J := S) (O := G) _).injective (Eq.trans ?_ (hδ _ _).symm)
    exact Prod.ext ((mapπ₀_transportComponents hSG hS (baseProd.fst S G) s c).trans
      ((congrArg (transportComponents hS s) (congrArg Prod.fst hc)).trans ha))
      ((mapπ₀_transportComponents hSG hG (baseProd.snd S G) s c).trans
        (congrArg (transportComponents hG s) (congrArg Prod.snd hc)))
  have hinj : Function.Injective (SSet.mapπ₀ (overFibreMap θ v)) := by
    have := quasicategory_of_leftFibrations hSG
    have := quasicategory_of_leftFibrations hFZ
    exact (isWeakEquivalence_fibre_of_isEquivalence
      (ObjectProperty.homMk θ : Prestack.prod S' G' ⟶ Prestack.prod F Z) hθ.isEquivalence
        v).bijective_mapπ₀.1
  have hcg : c = SSet.mapπ₀ (overFibreMap δ.hom v) g := by
    refine hinj ((eq_mapπ₀_of_transportComponents_eq (ψ := ψ) hη hi hiK
      (δ ≫ ObjectProperty.homMk θ)
      (squareZeroShift_connective k T N (Int.natCast_nonneg (n + 1)))
      (fun i hi => splitSquareZero_quotient_discrete k T N ((n + 1 : ℕ) : ℤ) i hi.ne)
      (bijective_homologyZeroMap_splitQuotient T N n)
      ((injective_transportComponents_iff Z.property).2 (hZ T N)) ?_).trans
        (overFibreMap_comp_apply δ.hom θ v g))
    exact (mapπ₀_transportComponents hSG hFZ θ s c).symm.trans ((congrArg _ hcδ).trans
      ((mapπ₀_transportComponents hSG hFZ θ s _).trans
        (congrArg _ (overFibreMap_comp_apply δ.hom θ v g).symm)))
  exact (congrArg Prod.fst hc).symm.trans
    ((congrArg (fun c => (baseProd.componentsEquiv (J := S) (O := G) v c).1) hcg).trans
      (congrArg Prod.fst (hδ v g)))

/-- **The derived Picard stack over an extension has connected deformations.** -/
theorem injectiveOnShift_fieldCoordinates (X : Over (Spec (CommRingCat.of k)))
    {ζ : classifyingPoints k (AddMonoidAlgebra k ℤ) ⟶ Z.obj}
    (hζ : IsClassifyingStack k (AddMonoidAlgebra k ℤ) ζ) (hη : IsUniversalMapTo IsDerivedStack η)
    {κ : ((picardPrestack X).prod (schemePrestack (Picard.specOver k K))).toPrestack ⟶
      Prestack.prod F Z} (hκ : IsUniversalMapTo IsDerivedStack κ.hom) (n : ℕ) :
    InjectiveOnShift (Prestack.prod F Z).obj (n + 1 : ℕ) := by
  let P := picardPrestack X
  let m : (P.prod P).toBasedCategory ⥤ᵇ P.toBasedCategory := picardTensor X
  have : (prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Full := full_tensorShear X
  have : (prodLift m (fiberProductSnd P.toFinal P.toFinal)).toFunctor.Faithful :=
    faithful_tensorShear X
  obtain ⟨i⟩ := nonempty_tensor_trivial_iso X
  exact injectiveOnShift_of_operation (ψ := ψ) m (reachesPoints_tensorShear X)
    (RK1.trivialPicardPoint X) i.hom hη hκ
      (injectiveOnShift_classifyingStack hζ (Int.natCast_nonneg _))

end LanglandsStatement

end
