import Canon.Lemmas.DerivedGeometry.SimplicialModules.QCohMonoidal
import Canon.Lemmas.DerivedGeometry.SimplicialModules.StableVertical
import Canon.Lemmas.FurtherTheory.ExteriorProduct.Products
import Canon.Lemmas.FurtherTheory.ExternalProduct.Components
import Canon.Lemmas.FurtherTheory.ExternalProduct.Multiplication
import Canon.Lemmas.FurtherTheory.ExternalProduct.Uniqueness
import Canon.Lemmas.FurtherTheory.RelativeTensor.PointExteriorProduct
import Canon.Lemmas.FurtherNotions.ExternalProduct.RightAction

/-!
# External products of sheaves are exterior products of pullbacks

The multiplication of a monoidal infinity-category `E`, as a functor out of the bar construction of
its two actions on itself, is the exterior product of two copies of the identity.  Restricted along
monoidal functors `hB : B ⟶ E` and `hC : C ⟶ E` that agree on `A`, it is their exterior product.

For maps `f : X ⟶ Y` and `g : Z ⟶ Y` of prestacks the external product of sheaves on `X` and on `Z`
is therefore the exterior product of the pullbacks to the fibre product, once sheaves on `Z` are
read as sheaves on the path replacement of `g`.

## Main results

* `FurtherNotions.ExternalProduct.isExteriorProduct_of_isBarMultiplication`
* `FurtherNotions.ExternalProduct.isExteriorProduct_barMap`
* `FurtherNotions.ExternalProduct.isExternalProduct_iff_isExteriorProduct`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory Limits SSet InfinityCat FurtherTheory
  DerivedGeometry DerivedGeometry.Prestack

namespace FurtherNotions.ExternalProduct

section Monoidal

variable {A B C E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {qB : B ⟶ NDelta.{u} 1}
  {qC : C ⟶ NDelta.{u} 1} {q : E ⟶ NDelta.{u} 1} {f : A ⟶ B} {g : A ⟶ C} {hB : B ⟶ E} {hC : C ⟶ E}
  {m : selfBar q ⟶ (deltaUnderlying 1 q : SSet.{u})}

/-- A functor that inverts the coCartesian edges and is the tensor product on pairs is the
multiplication. -/
theorem areNaturallyEquivalent_multiplication (hq : IsDeltaMonoidal 1 q)
    (hm : IsBarMultiplication q m) {S : ((ihom (Δ[1] : SSet.{u})).obj E).Subcomplex}
    (hS : S = selfTensored (reversedMonoidal q))
    {P : pullback (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1))
      (leftModuleOfFunctor.toAlgebra q (𝟙 E)) ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (hinv : ∀ e, IsCoCartesianEdge (barToBase q (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1))
      (leftModuleOfFunctor.toAlgebra q (𝟙 E))) e →
        InfinityCat.IsInvertibleEdge (Edge.mk' (P.app _ e)))
    (hval : ∀ (T : (deltaUnderlying 1 q : SSet.{u}) ⊗ (deltaUnderlying 1 q : SSet.{u}) ⟶
        (deltaUnderlying 1 q : SSet.{u})) (b c : _ ⟶ (deltaUnderlying 1 q : SSet.{u})),
      IsMonoidalProduct q T →
      b ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying q _).ι ≫ pullback.snd _ _ ≫ S.ι ≫
        arrowEnd E 0 →
      c ≫ (deltaUnderlying 1 q).ι = (tensoredUnderlying q _).ι ≫
        leftModuleOfFunctor.source q (𝟙 E) →
      AreNaturallyEquivalent (barEnds q (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1))
          (leftModuleOfFunctor.toAlgebra q (𝟙 E)) ≫ (b ⊗ₘ c) ≫ T)
        ((fibre (barToBase q (pullback.fst (𝟙 E) (S.ι ≫ arrowEnd E 1))
          (leftModuleOfFunctor.toAlgebra q (𝟙 E))) (NDelta.pt fun _ => ⦋0⦌)).ι ≫ P)) :
    AreNaturallyEquivalent P (barOfEq (𝟙 E) (leftModuleOfFunctor.toAlgebra q (𝟙 E)) hS ≫ m) := by
  subst hS
  refine (congrArg (AreNaturallyEquivalent P) ((congrArg (· ≫ m) (barOfEq_rfl _ _)).trans
    (Category.id_comp m))).mpr ?_
  obtain ⟨hinv', T, e, hT, he, hmT⟩ := hm
  obtain ⟨R, hR, -⟩ := UnitBar.exists_isEquivalence_rightSource hq hq (Category.id_comp q)
  obtain ⟨L, hL⟩ : ∃ L : (tensoredUnderlying q (leftModuleOfFunctor.toAlgebra q (𝟙 E)) : SSet.{u}) ⟶
      (deltaUnderlying 1 q : SSet.{u}), L ≫ (deltaUnderlying 1 q).ι =
        (tensoredUnderlying q _).ι ≫ leftModuleOfFunctor.source q (𝟙 E) :=
    ⟨_, ModuleAlong.fibreSource_ι (Category.id_comp q) 0⟩
  have := hq.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u}
  have : Quasicategory (deltaUnderlying 1 q : SSet.{u}) := quasicategory_fibre _ _
  have := mono_ι_tensorHom_ι (deltaUnderlying 1 q) (deltaUnderlying 1 q)
  obtain rfl : e = barEnds q _ _ ≫ (R ⊗ₘ L) :=
    (cancel_mono ((deltaUnderlying 1 q).ι ⊗ₘ (deltaUnderlying 1 q).ι)).1
      (he.trans (entries_eq hR hL).symm)
  exact areNaturallyEquivalent_of_pairs
    (LanglandsTheory.RankOne.isLeftTensored_leftModuleOfFunctor hq.reversedMonoidal
      hq.reversedMonoidal ⟨Category.id_comp _, fun _ he => he⟩) hinv hinv'
    ((hval T R L hT hR hL).symm.trans (Category.assoc _ _ T ▸ hmT).symm)

/-- **The multiplication is the exterior product of two copies of the identity.** -/
theorem isExteriorProduct_of_isBarMultiplication (hq : IsDeltaMonoidal 1 q)
    (hm : IsBarMultiplication q m) :
    IsExteriorProduct q q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) q
      (barOfEq (𝟙 E) (leftModuleOfFunctor.toAlgebra q (𝟙 E))
        (ModuleReversal.rightSelfTensored_eq_selfTensored q) ≫ m) := by
  have hid : IsMonoidalFunctor q q (𝟙 E) := ⟨Category.id_comp q, fun _ he => he⟩
  have hc := hq.isCoCartesianFibration
  obtain ⟨P, hP⟩ := ExteriorProduct.exists_isExteriorProduct hq hid hid hid hid rfl
  refine (ExteriorProduct.isExteriorProduct_iff hq hP).2
    (areNaturallyEquivalent_multiplication hq hm _
      (fun e he => ExteriorProduct.isInvertibleEdge_app hq hc hc hc hP he)
      fun T b c hT hb hc => ExteriorProduct.value_barEnds hT hP ?_ ?_)
  · exact hb.trans (congrArg (_ ≫ ·) (Category.comp_id (rightModuleOfFunctor.source q (𝟙 E))).symm)
  · exact hc.trans (congrArg (_ ≫ ·) (Category.comp_id (leftModuleOfFunctor.source q (𝟙 E))).symm)

/-- An exterior product of two copies of the identity restricts to exterior products, along maps of
bar constructions that are compatible with the edges that give the two entries. -/
theorem isExteriorProduct_of_sides
    {P : functorBar q q (𝟙 E) (𝟙 E) ⟶ (deltaUnderlying 1 q : SSet.{u})}
    (hP : IsExteriorProduct q q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) q P) (hf : IsMonoidalFunctor p qB f)
    (hg : IsMonoidalFunctor p qC g) (hhB : IsMonoidalFunctor qB q hB)
    (hhC : IsMonoidalFunctor qC q hC) (hfg : f ≫ hB = g ≫ hC)
    {b : functorBar qB qC f g ⟶ functorBar q q (𝟙 E) (𝟙 E)}
    (hb : b ≫ functorBar.sides q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E) = functorBar.sides qB qC f g hB hC) :
    IsExteriorProduct qB qC q f g hB hC p (b ≫ P) := by
  refine ⟨hf, hg, hhB, hhC, hfg, ?_⟩
  have h := hP.2.2.2.2.2.comp_left (pullback.map (functorBar.sides qB qC f g hB hC)
    (exteriorSquares.sides q) (functorBar.sides q q (𝟙 E) (𝟙 E) (𝟙 E) (𝟙 E))
    (exteriorSquares.sides q) b (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hb.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm))
  simp only [pullback.lift_fst_assoc, pullback.lift_snd_assoc, Category.comp_id,
    Category.assoc] at h
  exact h

/-- **The multiplication restricts to the exterior product** of monoidal functors `hB` and `hC`. -/
theorem isExteriorProduct_barMap (hq : IsDeltaMonoidal 1 q) (hm : IsBarMultiplication q m)
    (hf : IsMonoidalFunctor p qB f) (hg : IsMonoidalFunctor p qC g)
    (hhB : IsMonoidalFunctor qB q hB) (hhC : IsMonoidalFunctor qC q hC) {φ : A ⟶ E}
    (hF : f ≫ hB = φ ≫ 𝟙 E) (hG : g ≫ hC = φ ≫ 𝟙 E) :
    IsExteriorProduct qB qC q f g hB hC p
      (barOfEq f (leftModuleOfFunctor.toAlgebra qC g)
        (ModuleReversal.rightSelfTensored_eq_selfTensored qB) ≫
          barMap φ hB hC hhB hhC hF hG ≫ m) := by
  have key {U V W X Y Z : SSet.{u}} {x : U ⟶ V} {y : V ⟶ W} {z : W ⟶ X} {a : X ⟶ Y} {b : W ⟶ Y}
      {c : V ⟶ Z} {d : U ⟶ Z} {t : Z ⟶ Y} (hz : z ≫ a = b) (hy : y ≫ b = c ≫ t) (hx : x ≫ c = d) :
      (x ≫ y ≫ z) ≫ a = d ≫ t := by
    rw [Category.assoc, Category.assoc, hz, hy, ← hx, Category.assoc]
  have hid : (ihom (Δ[1] : SSet.{u})).map (𝟙 E) = 𝟙 _ := (ihom _).map_id E
  let b : functorBar qB qC f g ⟶ functorBar q q (𝟙 E) (𝟙 E) :=
    barOfEq f (leftModuleOfFunctor.toAlgebra qC g)
      (ModuleReversal.rightSelfTensored_eq_selfTensored qB) ≫ barMap φ hB hC hhB hhC hF hG ≫
        barOfEq (𝟙 E) (leftModuleOfFunctor.toAlgebra q (𝟙 E))
          (ModuleReversal.rightSelfTensored_eq_selfTensored q).symm
  have h₁ : b ≫ pullback.fst _ _ ≫ rightModuleOfFunctor.arrow q (𝟙 E) =
      pullback.fst _ _ ≫ rightModuleOfFunctor.arrow qB f ≫ (ihom (Δ[1] : SSet.{u})).map hB :=
    (key (barOfEq_fst _ _ _) ((barMap_firstEdge hhB hhC hF hG).trans
      ((congrArg (pullback.fst _ _ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)) (barOfEq_fst _ _ _)).trans (Category.assoc _ _ _)
  have h₂ : b ≫ pullback.snd _ _ ≫ leftModuleOfFunctor.arrow q (𝟙 E) =
      pullback.snd _ _ ≫ leftModuleOfFunctor.arrow qC g ≫ (ihom (Δ[1] : SSet.{u})).map hC :=
    (key (barOfEq_snd_assoc _ _ _ _) ((barMap_lastEdge hhB hhC hF hG).trans
      ((congrArg (pullback.snd _ _ ≫ ·) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm)) (barOfEq_snd_assoc _ _ _ _)).trans (Category.assoc _ _ _)
  have cancel {U V W X Y : SSet.{u}} (x : U ⟶ V) (y : V ⟶ W) {z : W ⟶ X} {w : X ⟶ W} {m : W ⟶ Y}
      (h : z ≫ w = 𝟙 W) : (x ≫ y ≫ z) ≫ w ≫ m = x ≫ y ≫ m := by
    rw [Category.assoc, Category.assoc, reassoc_of% h]
  exact (congrArg (IsExteriorProduct qB qC q f g hB hC p) (cancel _ _ (barOfEq_symm _ _ _))).mp
    (isExteriorProduct_of_sides (isExteriorProduct_of_isBarMultiplication hq hm) hf hg hhB hhC
      (hF.trans hG.symm) (b := b) (by
        simp only [functorBar.sides, CartesianMonoidalCategory.comp_lift, hid, Category.comp_id,
          h₁, h₂]))

end Monoidal

section Sheaves

variable {k : Type u} [CommRing k] {X Y Z : Prestack k} (f : X ⟶ Y) (g : Z ⟶ Y)

/-- **External products of sheaves are exterior products of pullbacks.**  Sheaves on `Z` are read as
sheaves on the path replacement of `g`, by pullback along constant paths. -/
theorem isExternalProduct_iff_isExteriorProduct
    {P : pullback (qcRightModule f).hom (qcModule g).hom ⟶
      (deltaUnderlying 1 (associativeMonoidal (qcProj (fibreProduct f g))) : SSet.{u + 1})} :
    IsExternalProduct f g P ↔
      IsExteriorProduct (associativeMonoidal (qcProj X))
        (associativeMonoidal (qcProj (pathReplacement g)))
        (associativeMonoidal (qcProj (fibreProduct f g))) (qcMonoidalPullback f)
        (qcMonoidalPullback (pathReplacement.proj g)) (qcMonoidalPullback (fibreProduct.fst f g))
        (qcMonoidalPullback (fibreProduct.toPathReplacement f g)) (associativeMonoidal (qcProj Y))
        (barOfEq (qcMonoidalPullback f) _ (ModuleReversal.rightSelfTensored_eq_selfTensored _) ≫
          constantPathsPullback f g ≫ P) := by
  have hq := isCoCartesianFamily_simplicialModuleFamilyProj k
  have := isSymmetricMonoidal_qcProj hq (fibreProduct f g)
  have hW := isDeltaMonoidal_associativeMonoidal (qcProj (fibreProduct f g))
  have := hW.isCoCartesianFibration.1
  have := quasicategory_nDelta_one.{u + 1}
  have := quasicategory_of_innerFibration (associativeMonoidal (qcProj (fibreProduct f g)))
  have key {m} (hm : IsBarMultiplication _ m) := isExteriorProduct_barMap hW hm
    (isMonoidalFunctor_qcMonoidalPullback hq f)
    (isMonoidalFunctor_qcMonoidalPullback hq (pathReplacement.proj g))
    (isMonoidalFunctor_qcMonoidalPullback hq (fibreProduct.fst f g))
    (isMonoidalFunctor_qcMonoidalPullback hq (fibreProduct.toPathReplacement f g))
    (φ := qcMonoidalPullback (fibreProduct.fst f g ≫ f)) (by
      rw [Category.comp_id, qcMonoidalPullback_comp]) (by
      rw [Category.comp_id, ← fibreProduct.toPathReplacement_proj, qcMonoidalPullback_comp])
  constructor
  · rintro ⟨m, hm, h⟩
    exact (ExteriorProduct.isExteriorProduct_iff hW (key hm)).2 (h.symm.comp_left (barOfEq _ _ _))
  · intro h
    obtain ⟨m, hm⟩ := exists_isBarMultiplication hW
    exact ⟨m, hm, areNaturallyEquivalent_of_barOfEq _ _ _
      ((ExteriorProduct.isExteriorProduct_iff hW h).1 (key hm))⟩

end Sheaves

end FurtherNotions.ExternalProduct
