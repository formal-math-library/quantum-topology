import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.InfinityCat.PathFibreProduct.UnitFibreSplit
import Canon.Lemmas.LanglandsStatement.LocalSystemsP1.ChartGluing
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.Tori.Characters.DisjointCover

/-!
# Local systems on a disjoint union

Maps out of the de Rham prestack of a scheme into a derived stack glue along open covers.  If two
parts of a cover do not meet, nothing has to be glued, so maps out of a disjoint union are pairs of
maps out of the parts.

## Main definitions

* `LanglandsStatement.localSystemsRestrict c Z`: restriction of local systems along `c`.

## Main results

* `DerivedGeometry.rlp_monomorphisms_mappingFibration_of_subsingleton`: a prestack with points over
  zero algebras alone has one map to each derived stack.
* `LanglandsStatement.isEquivalenceOver_localSystems_of_isCompl`: local systems on a disjoint union
  are pairs of local systems on the parts.
* `LanglandsStatement.map_comp_universalLocalSystem`: the universal local system is compatible with
  restriction.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open AlgebraicGeometry DerivedGeometry InfinityCat InfinityCat.LeftLocalization
open HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace InfinityCat.mappingFibration

variable {S : SSet.{u}} {N W : Over S}

/-- The mapping object out of nothing is the base. -/
theorem isIso_hom_of_isEmpty [IsEmpty (N.left _⦋0⦌)] : IsIso (mappingFibration N W).hom := by
  have hE (K : Over S) : IsEmpty (((arrowsOut N).obj K).left _⦋0⦌) :=
    ⟨fun x => isEmptyElim ((pullback.snd _ N.hom).app (op ⦋0⦌) x)⟩
  have hbij (n : SimplexCategoryᵒᵖ) : Function.Bijective ((mappingFibration N W).hom.app n) := by
    refine ⟨?_, fun b => ?_⟩
    · rintro ⟨b, f⟩ ⟨b', g⟩ h
      obtain rfl : b = b' := SSet.yonedaEquiv.injective h
      have := hE (Over.mk b)
      exact congrArg (MappingSimplex.mk b) (Over.OverMorphism.ext (hom_ext_of_isEmpty_vertex _ _))
    · have := hE (Over.mk (SSet.yonedaEquiv.symm b))
      obtain ⟨f⟩ := nonempty_hom_of_isEmpty
        (X := ((arrowsOut N).obj (Over.mk (SSet.yonedaEquiv.symm b))).left) W.left
      exact ⟨MappingSimplex.mk (SSet.yonedaEquiv.symm b)
        (Over.homMk f (hom_ext_of_isEmpty_vertex _ _)), Equiv.apply_symm_apply _ _⟩
  have (n : SimplexCategoryᵒᵖ) : IsIso ((mappingFibration N W).hom.app n) :=
    (isIso_iff_bijective _).2 (hbij n)
  exact NatIso.isIso_of_isIso_app _

variable {N' : Over S} (g : N' ⟶ N)

/-- The value of a restricted map at a point is the value of the map at the image of the point. -/
theorem evalSimplex_precomp {n : SimplexCategoryᵒᵖ} (x : MappingSimplex N W n)
    (z : SSet.stdSimplex.obj n.unop ⟶ N'.left) (hz : z ≫ N'.hom = x.base) :
    evalSimplex (N := N') ((precomp g W).left.app n x) z hz =
      evalSimplex x (z ≫ g.left) (by rw [Category.assoc, Over.w g, hz]) := by
  let t : pullback (pullback.snd x.base (arrowSource S) ≫ arrowTarget S) N'.hom ⟶
      pullback (pullback.snd x.base (arrowSource S) ≫ arrowTarget S) N.hom :=
    pullback.lift (pullback.fst _ _) (pullback.snd _ _ ≫ g.left)
      (by rw [Category.assoc, Over.w g]; exact pullback.condition)
  have key : pullback.lift (𝟙 _) z (by simp [hz]) ≫ constantTriple N' x.base ≫ t =
      pullback.lift (𝟙 _) (z ≫ g.left) (by simp [hz]) ≫ constantTriple N x.base := by
    refine pullback.hom_ext (pullback.hom_ext ?_ ?_) ?_ <;>
      simp only [t, constantTriple, Category.assoc, pullback.lift_fst, pullback.lift_snd,
        pullback.lift_fst_assoc, pullback.lift_snd_assoc]
  refine congrArg SSet.yonedaEquiv ?_
  refine Eq.trans ?_ ((congrArg (· ≫ x.map.left) key).trans (Category.assoc _ _ _))
  exact ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Category.assoc _ _ _))).symm

/-- A map restricted along `g` takes a point to the value of the map at the image of the point. -/
theorem lift_comp_evalMap :
    pullback.lift (pullback.fst (mappingFibration N W).hom N'.hom) (pullback.snd _ _ ≫ g.left)
        (by rw [Category.assoc, Over.w g]; exact pullback.condition) ≫ evalMap N W =
      pullback.lift (pullback.fst (mappingFibration N W).hom N'.hom ≫ (precomp g W).left)
        (pullback.snd _ _) (by rw [Category.assoc, Over.w]; exact pullback.condition) ≫
          evalMap N' W := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun p => ?_)
  have app_eq {A B C : SSet.{u}} {a : A ⟶ B} {b : B ⟶ C} {c : A ⟶ C} (h : a ≫ b = c)
      (p : A.obj n) : b.app n (a.app n p) = c.app n p :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h n) p
  have hz : SSet.yonedaEquiv.symm ((pullback.snd (mappingFibration N W).hom N'.hom).app n p) ≫
      N'.hom = MappingSimplex.base (N := N) (W := W)
        ((pullback.fst (mappingFibration N W).hom N'.hom).app n p) :=
    SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      exact (app_eq pullback.condition p).symm)
  refine Eq.trans (evalSimplex_congr (h := pairRight_hom _) (app_eq (pullback.lift_fst _ _ _) p) ?_)
    ((evalSimplex_precomp g _ _ hz).symm.trans (evalSimplex_congr (h' := pairRight_hom _)
      (app_eq (pullback.lift_fst (pullback.fst _ _ ≫ (precomp g W).left) _ _) p).symm
      (congrArg SSet.yonedaEquiv.symm (app_eq (pullback.lift_snd _ _ _) p).symm)))
  refine SSet.yonedaEquiv.injective ?_
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact app_eq (pullback.lift_snd _ _ _) p

end InfinityCat.mappingFibration

namespace DerivedGeometry

variable {k : Type u} [CommRing k] {N W : Over (animatedAlgebras k : SSet.{u + 1})}

/-- Maps into a derived stack out of a prestack with points over zero algebras alone form the
point. -/
theorem rlp_monomorphisms_mappingFibration_of_subsingleton (hW : IsDerivedStack W)
    (hN : SSet.leftFibrations N.hom)
    (h : ∀ z, Subsingleton (pointRing (animatedAlgebras.piZero k) N.hom z)) :
    (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (mappingFibration N W).hom := by
  have := animatedAlgebras.quasicategory k
  let E : Over (animatedAlgebras k : SSet.{u + 1}) :=
    Over.mk ((fullSubcomplex N.left ∅).ι ≫ N.hom)
  have : IsEmpty (E.left _⦋0⦌) := ⟨fun a => (vertex_mem_fullSubcomplex_iff a.1).1 a.2⟩
  let j : E ⟶ N := Over.homMk (fullSubcomplex N.left ∅).ι rfl
  have : Mono j.left := inferInstanceAs (Mono (fullSubcomplex N.left ∅).ι)
  have hj : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp
      (mappingFibration.precomp j W).left := by
    refine mappingFibration.rlp_precomp_of_restricts j hW.1 fun s => ?_
    let T : Over (animatedAlgebras k : SSet.{u + 1}) :=
      Over.mk (SSet.const s : (Δ[0] : SSet.{u + 1}) ⟶ _)
    have hE : IsEmpty (((arrowsOut E).obj T).left _⦋0⦌) :=
      ⟨fun x => isEmptyElim ((pullback.snd _ E.hom).app (op ⦋0⦌) x)⟩
    have hp : SSet.leftFibrations ((arrowsOut N).obj T).hom :=
      SSet.leftHornInclusions.rlp.comp_mem _ _
        (MorphismProperty.pullback_snd _ _ (leftFibrations_sliceEnd s)) hN
    have : Mono ((mappingFibration.arrowsOutMap j).app T).left :=
      ⟨fun {Z} f g _ =>
        have : IsEmpty (Z _⦋0⦌) := ⟨fun z => hE.false (f.app _ z)⟩
        hom_ext_of_isEmpty_vertex f g⟩
    have := fun {A : SSet.{u + 1}} (g : A ⟶ animatedAlgebras k) ↦ hW.1.kanComplex_mapOver g
    have : Fibration (restr ((mappingFibration.arrowsOutMap j).app T) W) :=
      hW.1.fibration_precomp _ _
    exact TangleGeneral.rlp_monomorphisms_of_isWeakEquivalence
      (SatakeTheory.isWeakEquivalence_precomp_isEmpty hW hp (fun z => h _) _ _)
  have : IsIso (mappingFibration E W).hom := mappingFibration.isIso_hom_of_isEmpty
  rw [← Over.w (mappingFibration.precomp j W)]
  exact MorphismProperty.comp_mem _ _ _ hj fun _ _ i _ => HasLiftingProperty.of_right_iso _ i

end DerivedGeometry

namespace LanglandsStatement

variable {k : Type u} [CommRing k] {X X₁ X₂ U : Over (Spec (CommRingCat.of k))}

/-- The de Rham prestack of an empty scheme has points over zero algebras alone. -/
theorem subsingleton_pointRing_schemeDeRham [IsEmpty U.left]
    (z : (schemeDeRham U).points _⦋0⦌) :
    Subsingleton (pointRing (animatedAlgebras.piZero k) (schemeDeRham U).obj.hom z) := by
  let F := (Scheme.schemePoints (CommRingCat.of k)).obj U
  let R := (deRhamPointAt F z).1
  let p : (algSpec (CommRingCat.of k)).obj (op R) ⟶ U := (deRhamPointAt F z).2
  have hR : R = (CommAlgCat.nilradicalReduction k).obj
      (pointRing (animatedAlgebras.piZero k) (schemeDeRham U).obj.hom z) := deRhamPointAt_fst F z
  have : IsEmpty (PrimeSpectrum R) := ⟨fun q => isEmptyElim (α := U.left) (p.left q)⟩
  have hs : Subsingleton R := PrimeSpectrum.isEmpty_iff_subsingleton.1 this
  rw [hR] at hs
  have h := Ideal.Quotient.subsingleton_iff.1 hs
  obtain ⟨n, hn⟩ := (Ideal.eq_top_iff_one _).1 h
  exact subsingleton_of_zero_eq_one (by rw [← hn, one_pow])

/-- Restriction of local systems along a morphism of schemes. -/
def localSystemsRestrict (c : X₁ ⟶ X) (Z : Prestack k) : localSystems X Z ⟶ localSystems X₁ Z :=
  ObjectProperty.homMk (mappingFibration.precomp (chartDeRhamMap c) Z.obj)

/-- The universal local system on `X`, seen on `X₁`, is that on `X₁` at the restrictions. -/
theorem map_comp_universalLocalSystem (c : X₁ ⟶ X) (Z : Prestack k) :
    (Prestack.prod.map (𝟙 (localSystems X Z))
        (ObjectProperty.homMk (chartDeRhamMap c) : schemeDeRham X₁ ⟶ schemeDeRham X)).hom ≫
          universalLocalSystem X Z =
      (Prestack.prod.map (localSystemsRestrict c Z) (𝟙 (schemeDeRham X₁))).hom ≫
        universalLocalSystem X₁ Z := by
  rw [Prestack.prod.map, Prestack.prod.map, Category.comp_id, Category.comp_id]
  exact Over.OverMorphism.ext (mappingFibration.lift_comp_evalMap (chartDeRhamMap c))

variable [Algebra ℚ k]

/-- **Local systems on a disjoint union are pairs of local systems on the parts.** -/
theorem isEquivalenceOver_localSystems_of_isCompl (c : X₁ ⟶ X) (d : X₂ ⟶ X)
    [IsOpenImmersion c.left] [IsOpenImmersion d.left]
    (h : IsCompl c.left.opensRange d.left.opensRange) {Z : Prestack k}
    (hZ : IsDerivedStack Z.obj) :
    IsEquivalenceOver (localSystems X Z).proj
      (Prestack.prod (localSystems X₁ Z) (localSystems X₂ Z)).proj
      (Prestack.Hom.points
        (Prestack.prod.lift (localSystemsRestrict c Z) (localSystemsRestrict d Z))) := by
  have := animatedAlgebras.quasicategory k
  have hab := IsPullback.of_hasPullback c d
  have : IsEmpty (pullback c d).left := ⟨fun x => by
    have e := congrArg (fun f : pullback c d ⟶ X => f.left x) pullback.condition
    exact h.disjoint.le_bot (show _ ∈ c.left.opensRange ⊓ d.left.opensRange from
      ⟨⟨_, rfl⟩, ⟨_, e.symm⟩⟩)⟩
  have hM (N : Over (animatedAlgebras k : SSet.{u + 1})) :
      SSet.leftFibrations (mappingFibration N Z.obj).hom :=
    mappingFibration.leftFibrations_hom Z.property
  let a := mappingFibration.precomp (chartDeRhamMap (pullback.fst c d)) Z.obj
  let b := mappingFibration.precomp (chartDeRhamMap (pullback.snd c d)) Z.obj
  have h₁ := isEquivalenceOver_chartGluing hab (congrArg SetLike.coe h.sup_eq_top) Z.property
    (restricts_unitArrows_of_isDerivedStack
      (SatakeTheory.AnimatedEquivalence.isEquivalence_toAnimated k) hZ)
  let P := pathFibreProduct a b
  let M := (Prestack.prod (localSystems X₁ Z) (localSystems X₂ Z)).obj
  let t : P ⟶ M := Over.homMk (pullback.fst (imagesOfPair a b) (SSet.VerticalPath.ends _))
    (congrArg (pullback.fst (imagesOfPair a b) (SSet.VerticalPath.ends _) ≫ ·)
      pullback.condition.symm)
  have ht : (MorphismProperty.monomorphisms SSet.{u + 1}).rlp t.left :=
    MorphismProperty.pullback_fst _ _ (SSet.VerticalPath.rlp_monomorphisms_ends
      (rlp_monomorphisms_mappingFibration_of_subsingleton hZ (schemeDeRham _).property
        subsingleton_pointRing_schemeDeRham))
  have h₂ := isEquivalenceOver_of_trivialFibration
    (pathFibreProduct.leftFibrations_hom a b (hM _) (hM _) (hM _))
    (Prestack.prod (localSystems X₁ Z) (localSystems X₂ Z)).property t ht
  have e := pathFibreProduct.lift_projections (f := a) (g := b)
    (mappingFibration.precomp (chartDeRhamMap c) Z.obj)
    (mappingFibration.precomp (chartDeRhamMap d) Z.obj) (by
      rw [← mappingFibration.precomp_comp', ← mappingFibration.precomp_comp',
        ← chartDeRhamMap_comp, ← chartDeRhamMap_comp, hab.w])
  refine (congrArg (IsEquivalenceOver _ _) ?_).mp (IsEquivalenceOver.trans (hM _)
    (Prestack.prod (localSystems X₁ Z) (localSystems X₂ Z)).property h₁ h₂)
  refine pullback.hom_ext (f := (localSystems X₁ Z).proj) (g := (localSystems X₂ Z).proj) ?_ ?_
  · exact ((Category.assoc _ _ _).trans e.1).trans (pullback.lift_fst _ _ _).symm
  · exact ((Category.assoc _ _ _).trans e.2.1).trans (pullback.lift_snd _ _ _).symm

end LanglandsStatement

end
