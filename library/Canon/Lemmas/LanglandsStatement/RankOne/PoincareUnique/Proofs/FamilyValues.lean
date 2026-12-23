import Canon.Lemmas.DerivedGeometry.LineBundleInvariance
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.FamilyFunctors
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.CurveFamilies
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.PairValues
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.Proofs.SchemeClasses
import Canon.Lemmas.LanglandsStatement.RankOne.PoincareUnique.SchemePairs

/-!
# Values at families of line bundles

Let a line bundle on `T × Pic` be multiplicative for the tensor product of line bundles on a curve
`X`, and trivial on the map of the diagonal, as the quotient of two Poincaré bundles is.  Over a
reduced scheme `S` over `T` its values are trivial at the families of line bundles with a degree
that are trivial at a rational point, and at the families of constant bundles of the point.

## Main definitions

* `LanglandsSpectral.RankOne.IsPoincareQuotient c`: the class `c` obeys these laws.
* `LanglandsSpectral.RankOne.familyValue c t L`: the value of `c` at a family `L`.

## Main results

* `LanglandsSpectral.RankOne.IsPoincareQuotient.exists_familyClasses`: the values as homomorphisms
  of line classes.
* `LanglandsSpectral.RankOne.IsPoincareQuotient.familyValue_eq_one`: the trivial values.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry SSet Simplicial
open DerivedGeometry DerivedGeometry.ClassicalPrestack DerivedGeometry.Prestack ClassicalLanglands
open AlgebraicGeometry.Scheme (LineClass)
open AlgebraicGeometry.Scheme.LineClass (along mk_eq_mk_iff mk_surjective along_along)
open AlgebraicGeometry.Autoduality (graphIdealClass pointIdealClass IsDegreeClass)
open LanglandsSpectral.RK1 (familyAtlas nonempty_familyAtlas_hom nonempty_comp_familyAtlas_hom
  nonempty_tensor_familyAtlas_hom)
open SatakeTheory.MainEquivalence (prodSecondMap)

noncomputable section

namespace LanglandsSpectral.RankOne

variable {k : Type u} [Field k] [CharZero k] {X S : Over (Spec (CommRingCat.of k))}
  {T : ClassicalPrestack k}

attribute [local instance] DivisionRing.toRatAlgebra

/-- The laws of a quotient of two Poincaré bundles: the class of a line bundle on `T × Pic` that is
trivial on the map of the diagonal and multiplicative for tensor products. -/
structure IsPoincareQuotient (c : SheafClasses (T.prod (picardPrestack X)).toPrestack) : Prop where
  /-- It is the class of a line bundle. -/
  exists_isLineBundle : ∃ M, IsLineBundle _ M ∧ sheafClass M = c
  /-- It is trivial on the map of the diagonal. -/
  diagonal : ∃ a : (schemePrestack X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
    IsDiagonalMap a ∧ pullbackClass (toPrestackMap (prodSecondMap T a)) c = 1
  /-- It is multiplicative for tensor products. -/
  tensor : ∃ m : (picardSquare X).toBasedCategory ⥤ᵇ (picardPrestack X).toBasedCategory,
    IsTensorMap m ∧ pullbackClass (toPrestackMap (prodSecondMap T m)) c =
      pullbackClass (toPrestackMap (prodSecondMap T (picardSquareFst X))) c *
        pullbackClass (toPrestackMap (prodSecondMap T (picardSquareSnd X))) c

section Value

variable (c : SheafClasses (T.prod (picardPrestack X)).toPrestack)
  (t : (schemePrestack S).toBasedCategory ⥤ᵇ T.toBasedCategory)
  {V V' : Over (Spec (CommRingCat.of k))}

/-- The value at a family of line bundles, for a scheme over the first factor. -/
def familyValue (L : (X ⊗ V).left.LineBundle) : SheafClasses (schemePrestack (V ⊗ S)).toPrestack :=
  pairValue c ((schemeMap (snd V S)).comp t) ((schemeMap (fst V S)).comp (familyAtlas L))

/-- Isomorphic families have one value. -/
theorem familyValue_congr {L M : (X ⊗ V).left.LineBundle} (e : L.1 ≅ M.1) :
    familyValue c t L = familyValue c t M :=
  pairValue_congr c ⟨𝟙 _⟩
    ⟨BasedCategory.whiskerLeft (schemeMap (fst V S)) (nonempty_familyAtlas_hom e).some⟩

/-- The values are natural in the base of the family. -/
theorem familyValue_pullback (f : V' ⟶ V) (L : (X ⊗ V).left.LineBundle) :
    familyValue c t ((Scheme.LineBundle.pullback (X ◁ f).left).obj L) =
      pullbackClass (toPrestackMap (schemeMap (f ▷ S))) (familyValue c t L) := by
  have h₁ : (schemeMap (f ▷ S)).comp ((schemeMap (snd V S)).comp t) =
      (schemeMap (snd V' S)).comp t := by
    rw [← BasedFunctor.comp_assoc, ← schemeMap_comp, whiskerRight_snd]
  have h₂ : (schemeMap (f ▷ S)).comp ((schemeMap (fst V S)).comp (familyAtlas L)) =
      (schemeMap (fst V' S)).comp ((schemeMap f).comp (familyAtlas L)) := by
    rw [← BasedFunctor.comp_assoc, ← schemeMap_comp, whiskerRight_fst, schemeMap_comp,
      BasedFunctor.comp_assoc]
  rw [familyValue, familyValue, pullbackClass_pairValue, h₁, h₂]
  exact pairValue_congr c ⟨𝟙 _⟩
    ⟨BasedCategory.whiskerLeft (schemeMap (fst V' S)) (nonempty_comp_familyAtlas_hom f L).some⟩

variable {c t}

/-- Maps to the scheme and to the base of the family have the value of its inverse image. -/
theorem pairValue_of_familyValue {L : (X ⊗ V).left.LineBundle} (h : familyValue c t L = 1)
    (s : V' ⟶ S) (v : V' ⟶ V) :
    pairValue c ((schemeMap s).comp t) ((schemeMap v).comp (familyAtlas L)) = 1 := by
  have h' := congrArg (pullbackClass (toPrestackMap (schemeMap (lift v s)))) h
  rwa [map_one, familyValue, pullbackClass_pairValue, ← BasedFunctor.comp_assoc, ← schemeMap_comp,
    lift_snd, ← BasedFunctor.comp_assoc, ← schemeMap_comp, lift_fst] at h'

end Value

namespace IsPoincareQuotient

variable {c : SheafClasses (T.prod (picardPrestack X)).toPrestack} (hc : IsPoincareQuotient c)
  (t : (schemePrestack S).toBasedCategory ⥤ᵇ T.toBasedCategory) {V : Over (Spec (CommRingCat.of k))}

include hc

/-- The values are multiplicative in the family. -/
theorem familyValue_tensor (L M : (X ⊗ V).left.LineBundle) :
    familyValue c t (⟨Scheme.Modules.tensorObj L.1 M.1, L.2.tensorObj M.2⟩ :
      (X ⊗ V).left.LineBundle) = familyValue c t L * familyValue c t M := by
  obtain ⟨m, hm, h⟩ := hc.tensor
  exact (pairValue_congr c ⟨𝟙 _⟩ ⟨BasedCategory.whiskerLeft (schemeMap (fst V S))
    (nonempty_tensor_familyAtlas_hom hm L M).some⟩).trans
      (pairValue_comp_product h _ (schemeMap (fst V S)) (familyAtlas L) (familyAtlas M))

/-- The value at a line bundle inverse to the ideal of the diagonal is trivial. -/
theorem exists_familyValue_eq_one [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] :
    ∃ M : (X ⊗ X).left.LineBundle, LineClass.mk M.1 M.2 * graphIdealClass (𝟙 X) = 1 ∧
      familyValue c t M = 1 := by
  obtain ⟨a, ⟨M, hM, ⟨i⟩, ⟨j⟩⟩, h⟩ := hc.diagonal
  refine ⟨⟨M, hM⟩, mk_eq_mk_iff.2 ⟨i⟩, ?_⟩
  refine (pairValue_congr c ⟨𝟙 _⟩
    ⟨BasedCategory.whiskerLeft (schemeMap (fst X S)) j.hom⟩).symm.trans ?_
  rw [pairValue_comp, h]
  exact map_one _

/-- **The values are homomorphisms of line classes**, naturally. -/
theorem exists_familyClasses (hS : qcsSchemes k S) :
    ∃ w : ∀ V : (qcsSchemes k).FullSubcategory,
        (X ⊗ V.obj).left.LineClass →* (V.obj ⊗ S).left.LineClass,
      (∀ (V V' : (qcsSchemes k).FullSubcategory) (f : V' ⟶ V)
        (a : (X ⊗ V.obj).left.LineClass), w V' (along (X ◁ f.hom) a) = along (f.hom ▷ S) (w V a)) ∧
      ∀ (V : (qcsSchemes k).FullSubcategory) (L : (X ⊗ V.obj).left.LineBundle),
        w V (LineClass.mk L.1 L.2) = 1 ↔ familyValue c t L = 1 := by
  obtain ⟨e, he, hs, hn⟩ := exists_lineClasses_toPrestack k
  let S₀ : (qcsSchemes k).FullSubcategory := ⟨S, hS⟩
  have hb (V : (qcsSchemes k).FullSubcategory) (L : (X ⊗ V.obj).left.LineBundle) :
      ∃ b : (V ⊗ S₀).obj.left.LineClass, e (V ⊗ S₀) b = familyValue c t L := by
    obtain ⟨M, hM, rfl⟩ := hc.exists_isLineBundle
    exact (hs (V ⊗ S₀) _ (hM.pullback _)).imp fun _ h => h.trans (pullbackClass_sheafClass _ _).symm
  choose b hb using hb
  let r (V : (qcsSchemes k).FullSubcategory) (a : (X ⊗ V.obj).left.LineClass) :
      (X ⊗ V.obj).left.LineBundle :=
    ⟨(mk_surjective a).choose, (mk_surjective a).choose_spec.choose⟩
  have hr (V : (qcsSchemes k).FullSubcategory) (a : (X ⊗ V.obj).left.LineClass) :
      LineClass.mk (r V a).1 (r V a).2 = a := (mk_surjective a).choose_spec.choose_spec
  have hw (V : (qcsSchemes k).FullSubcategory) (L : (X ⊗ V.obj).left.LineBundle) :
      e (V ⊗ S₀) (b V (r V (LineClass.mk L.1 L.2))) = familyValue c t L :=
    (hb V _).trans (familyValue_congr c t (mk_eq_mk_iff.1 (hr V _)).some)
  refine ⟨fun V => MonoidHom.mk' (fun a => b V (r V a)) fun a a' => he (V ⊗ S₀) ?_,
    fun V V' f a => he (V' ⊗ S₀) ?_, fun V L => ?_⟩
  · rw [map_mul, hb V (r V a), hb V (r V a'), ← hc.familyValue_tensor t, ← hw V]
    exact congrArg (fun z => e (V ⊗ S₀) (b V (r V z)))
      (congrArg₂ (· * ·) (hr V a) (hr V a')).symm
  · refine Eq.trans ?_ (hn (V ⊗ S₀) (V' ⊗ S₀) (f ▷ S₀) (b V (r V a))).symm
    rw [hb V (r V a)]
    refine Eq.trans ?_ (familyValue_pullback c t f.hom (r V a))
    refine Eq.trans ?_ (hw V' _)
    exact congrArg (fun z => e (V' ⊗ S₀) (b V' (r V' z)))
      (congrArg (along (X ◁ f.hom)) (hr V a)).symm
  · rw [← (he (V ⊗ S₀)).eq_iff, map_one]
    exact Eq.congr_left (hw V L)

/-- **The value is trivial** at the tensor product of a family with a degree that is trivial at a
rational point and a family of constant bundles of the point. -/
theorem familyValue_eq_one [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] [IsReduced S.left]
    [LocallyOfFiniteType S.hom] (hS : qcsSchemes k S) (hV : qcsSchemes k V)
    (x : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ X) (y : V ⟶ X) {b : (X ⊗ V).left.LineClass} {d : ℤ}
    (hb : IsDegreeClass b d) (hx : along (sectionAlong x V) b = 1) {L : (X ⊗ V).left.LineBundle}
    (hL : LineClass.mk L.1 L.2 = b * along (snd X V) (along y (pointIdealClass x))) :
    familyValue c t L = 1 := by
  obtain ⟨w, hw, hv⟩ := hc.exists_familyClasses t hS
  have hX : qcsSchemes k X := ⟨inferInstance, inferInstance⟩
  obtain ⟨D, hD, hD'⟩ := hc.exists_familyValue_eq_one t
  have hΔ : w ⟨X, hX⟩ (graphIdealClass (𝟙 X)) = 1 := by
    have h := congrArg (w ⟨X, hX⟩) hD
    rwa [map_mul, (hv ⟨X, hX⟩ D).2 hD', _root_.one_mul, map_one] at h
  refine (hv ⟨V, hV⟩ L).1 ?_
  rw [hL, map_mul, apply_eq_one_of_isDegreeClass hw hΔ x ⟨V, hV⟩ hb hx, _root_.one_mul,
    along_along, ← whiskerLeft_snd, ← along_along]
  exact (hw ⟨X, hX⟩ ⟨V, hV⟩ (ObjectProperty.homMk y) _).trans
    ((congrArg (along (y ▷ S)) (apply_along_snd_eq_one hw hΔ x)).trans (map_one _))

end IsPoincareQuotient

end LanglandsSpectral.RankOne

end
