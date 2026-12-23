import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.StratumTriangle
import Canon.Lemmas.LanglandsTheory.Proofs.PerverseShift
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.CodimCharts
import Canon.Lemmas.InfinityCat.Stable.SuspensionShift
import Canon.Lemmas.InfinityCat.TStructureOfHomotopy

/-!
# Connective crystals with strictly bounded values off a closed locus vanish there

Let `S` and `O` be cut out in `W`.  A crystal `F` maps to the extension `C` of its restriction to
`O`.  If at the field points over `O` the values of `F` are one degree below the bound of the
coconnective part, then so are those of `C` at all charts, as `C` vanishes over `S`; so `C` is a
loop of a coconnective crystal.  A connective `F` has no non-zero map to it, so it is a summand of
its part supported on `S`, and its values over `O` vanish.

Original citation: Hotta, Takeuchi, Tanisaki, D-modules, perverse sheaves, and representation theory.
See more: Gaitsgory and Rozenblyum, Crystals and D-modules, arXiv:1111.2087.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.homologyVanishes_of_leftOrthogonal`: the vanishing.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Simplicial Opposite SSet
  DerivedGeometry InfinityCat InfinityFoundations LanglandsStatement

noncomputable section

namespace LanglandsTheory

/-- An object whose identity factors through a zero object is zero. -/
theorem isZero_of_id_factors {C : Type*} [Category* C] {X Z : C} (hZ : IsZero Z) {i : X ⟶ Z}
    {r : Z ⟶ X} (h : i ≫ r = 𝟙 X) : IsZero X where
  unique_to Y := ⟨⟨⟨i ≫ hZ.to_ Y⟩, fun f =>
    (Category.id_comp f).symm.trans ((congrArg (· ≫ f) h.symm).trans
      ((Category.assoc _ _ _).trans (congrArg (i ≫ ·) (hZ.eq_of_src _ _))))⟩⟩
  unique_from Y := ⟨⟨⟨hZ.from_ Y ≫ r⟩, fun f =>
    (Category.comp_id f).symm.trans ((congrArg (f ≫ ·) h.symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ r) (hZ.eq_of_tgt _ _))))⟩⟩

namespace Kashiwara

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {W : ClassicalPrestack k} {S O : Set W.obj}

omit [CharZero k] in
/-- Over a field a point lies in one of two complementary cut-out loci. -/
theorem CutOut.mem_or_mem_of_isField_obj (h : CutOut W S O) {a : W.obj}
    (ha : IsField (W.p.obj a)) : a ∈ S ∨ a ∈ O := by
  let _ := ha.toField
  have hr : IsReduced (W.p.obj a) := inferInstance
  obtain ⟨t, ht⟩ := h a hr
  obtain ⟨hS, hO⟩ := ht a (𝟙 a) hr
  rw [W.p.map_id] at hS hO
  by_cases hx : ∀ x ∈ t, (x : W.p.obj a) = 0
  · exact Or.inl (hS.2 hx)
  · push Not at hx
    obtain ⟨x, hxt, hx0⟩ := hx
    exact Or.inr (hO.2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨x, hxt, rfl⟩)
      (IsUnit.mk0 _ hx0)))

/-- **A connective crystal whose values over `O` are strictly coconnective has none there**: if
it has no map to a loop of a coconnective crystal, and at the field points over `O` that models of
dimension `e` reach no homology above degree `-1 - e`, it has no homology over `O`. -/
theorem CutOut.homologyVanishes_of_leftOrthogonal [IsAlgClosed k] (h : CutOut W S O)
    (F : (QCoh W.deRham : SSet.{u + 1}) _⦋0⦌)
    (hF : F ∈ InfinityCat.leftOrthogonal _ (perverseCoconnective W))
    (hbound : ∀ (a : W.obj), IsDomain (W.p.obj a) → Algebra.FiniteType k (W.p.obj a) →
      HasFiniteRationalFibres W a → ∀ (e : ℕ), ringKrullDim (W.p.obj a) = e →
        ∀ (R : {R : CommDGAlgCat.{u} k // IsSemifree R}), IsFieldAlgebra R →
          ∀ (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌),
            (dgPoints.algebra W.deRham).app _ y = algebraVertex R →
              ClassicalPrestack.classicalPointAt y ∈ O →
              ∀ φ : a ⟶ ClassicalPrestack.classicalPointAt y, Function.Injective (W.p.map φ).hom →
                ∀ n : ℤ, -1 - (e : ℤ) < n →
                  ∀ i, ((valueTuple W.deRham F y).obj i).toDGModule.HomologyVanishes n)
    (y : (dgPoints W.deRham : SSet.{u + 1}) _⦋0⦌)
    (hy : ClassicalPrestack.classicalPointAt y ∈ O) (n : ℤ) :
    ∀ i, ((valueTuple W.deRham F y).obj i).toDGModule.HomologyVanishes n := by
  have hC := isStableCategory_qcoh W.deRham
  have := hC.quasicategory
  let := hoPreadditive hC
  let := suspensionHasShift hC
  have := hasZeroObject_hoFunctor hC.exists_zero
  have := fun m => additive_shiftFunctor_hoFunctor hC m
  let φ := suspensionShiftIso hC
  let := cofiberPretriangulated hC φ
  obtain ⟨T, hT, hT₂, hNO, hCS, -, hCO⟩ :=
    h.exists_triangle (𝟙 W.deRham) φ (fun _ => Iff.rfl) (SSet.hoObj F)
  obtain ⟨N, M, C, f, g, δ⟩ := T
  obtain rfl : M = SSet.hoObj F := hT₂
  obtain ⟨y', hy'⟩ := exists_isSuspension hC C.as.as
  have hQ : y' ∈ perverseCoconnective W := fun d z hz m hm => by
    refine (valueVanishes_iff_of_isSuspension W hy' z m).2
      (valueVanishes_of_models C.as.as (-1) (fun a ha hft hfin e he R hR p hp χ hχ j hj => ?_) hz
        (by simp only [excludedDegrees, Set.mem_ofPred_eq] at hm; omega))
    rcases h.mem_or_mem_of_isField_obj (isField_classicalPointAt hR hp) with hs | ho
    · exact hCS p hs j
    · exact (hCO p ho j).2 (hbound a ha hft hfin e he R hR p hp ho χ hχ j hj)
  have hg : g = 0 := (hF y' hQ C.as.as hy').elim _ _
  obtain ⟨r, hr⟩ := Triangle.coyoneda_exact₂ _ hT (𝟙 (SSet.hoObj F)) (by rw [hg]; exact comp_zero)
  have hR := CoherentNerve.eq_vertexOf_obj ((dgPoints.algebra W.deRham).app _ y)
  let G := (SSet.hoFunctor.map (pointValue hR)).toFunctor
  have hN : IsZero (G.obj N) := (isZero_pointValue_iff hR N.as.as).2 fun m =>
    (forall_homologyVanishes_iff_pointValue hR _ m).1 (hNO y hy m)
  exact (forall_homologyVanishes_iff_pointValue hR _ n).2 ((isZero_pointValue_iff hR F).1
    (isZero_of_id_factors hN ((G.map_comp r f).symm.trans
      ((congrArg G.map hr.symm).trans (G.map_id _)))) n)

end Kashiwara

end LanglandsTheory

end
