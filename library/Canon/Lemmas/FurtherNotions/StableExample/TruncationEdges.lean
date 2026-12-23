import Canon.Lemmas.FurtherTheory.DerivedInfinityCategory.Stable
import Canon.Lemmas.InfinityCat.RightComplete.TruncationEdge

/-!
# Covers in the derived infinity-category

Let `A` be a Grothendieck abelian category.  In its derived infinity-category, which is stable, a
chain map of fibrant complexes is the cover of its target in degrees at least `-k` exactly when its
source has no homology below `-k` and it is an isomorphism on homology from `-k` on.

## Main results

* `FurtherNotions.StableExample.isTruncationEdge_derivedOfFibrant_iff`: the criterion.
* `FurtherNotions.StableExample.exists_isTruncationEdge`: every object has covers.
* `FurtherNotions.StableExample.mem_derivedLE_of_isTruncationEdge`: covers keep upper bounds of
  homology.
* `FurtherNotions.StableExample.exists_isTruncationEdge_iff`: an object that is its own cover in
  non-positive degrees only.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits Simplicial Opposite SSet InfinityCat
  InfinityCat.RightCompleteness InfinityCat.DerivedHo EnrichedDGCategory ZeroObject
  FurtherTheory.DerivedInfinityCategory

noncomputable section

namespace FurtherNotions.StableExample

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- Reindexing a chain map moves its map on homology to the opposite degree. -/
theorem isIso_homologyMap_reindex_iff {M N : ChainComplex A ℤ} (f : M ⟶ N) {n m : ℤ}
    (h : -n = m) :
    IsIso (HomologicalComplex.homologyMap
        ((ChainComplex.cochainComplexEquivalence A).functor.map f) n) ↔
      IsIso (HomologicalComplex.homologyMap f m) := by
  subst h
  rw [← quasiIsoAt_iff_isIso_homologyMap, ← quasiIsoAt_iff_isIso_homologyMap,
    quasiIsoAt_iff' _ (n - 1) n (n + 1) (by simp) (by simp),
    quasiIsoAt_iff' f (-n + 1) (-n) (-n - 1) (by simp) (by simp)]
  refine ShortComplex.quasiIso_iff_of_arrow_mk_iso _ _ (Arrow.isoMk
    (HomologicalComplex.restriction.sc'Iso M ComplexShape.embeddingUpIntDownInt
      (n - 1) n (n + 1) (by simp; omega) (by simp) (by simp; omega) (by simp) (by simp))
    (HomologicalComplex.restriction.sc'Iso N ComplexShape.embeddingUpIntDownInt
      (n - 1) n (n + 1) (by simp; omega) (by simp) (by simp; omega) (by simp) (by simp)) ?_)
  ext <;>
    simp [ChainComplex.cochainComplexEquivalence, HomologicalComplex.restrictionMap,
      HomologicalComplex.restrictionXIso, HomologicalComplex.shortComplexFunctor'] <;>
    exact (eqToHom_naturality (fun i ↦ f.f i) (by simp; try omega)).symm

/-- **The covers of the derived infinity-category.** -/
theorem isTruncationEdge_derivedOfFibrant_iff {M N : (IsFibrantComplex A).FullSubcategory}
    (f : M ⟶ N) (k : ℤ) :
    IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) k
        (SSet.yonedaEquiv.symm ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) ↔
      (∀ i < -k, IsZero (M.obj.homology i)) ∧
        ∀ i, -k ≤ i → IsIso (HomologicalComplex.homologyMap f.hom i) := by
  let x := (derivedOfFibrant A).app (op ⦋0⦌) (ComposableArrows.mk₀ M)
  let y := (derivedOfFibrant A).app (op ⦋0⦌) (ComposableArrows.mk₀ N)
  let e : Edge x y := Edge.mk ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    (vertex_ext rfl) (vertex_ext rfl)
  let φ : complexOf x ⟶ complexOf y := (ChainComplex.cochainComplexEquivalence A).functor.map f.hom
  have hφ : e.edge.1 = DGNerve.chainEdge φ :=
    congrArg ((nerveToDGNerve ℤ (ChainComplex A ℤ)).app (op ⦋1⦌))
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [isTruncationEdge_iff_cover (hasConeCofibres_derived A)
    (isStableCategory_derivedInfinityCategory A), Equiv.apply_symm_apply]
  refine (cover_iff k e).trans (and_congr ?_ ?_)
  · refine (mem_derivedGE_iff x (-k) k (neg_neg k)).symm.trans ?_
    exact Iff.rfl
  · refine ⟨fun h i hi => ?_, fun h i hi => ?_⟩
    · exact (isIso_homologyMap_reindex_iff f.hom (neg_neg i)).1
        ((isIso_homologyAt_iff e hφ (-i)).1 (h (-i) (by omega)))
    · exact (isIso_homologyAt_iff e hφ i).2
        ((isIso_homologyMap_reindex_iff f.hom rfl).2 (h (-i) (by omega)))

/-- **Every object has a cover in every degree.** -/
theorem exists_isTruncationEdge [IsGrothendieckAbelian.{w} A]
    (x : (derivedInfinityCategory A) _⦋0⦌) (k : ℤ) :
    ∃ (y : (derivedInfinityCategory A) _⦋0⦌) (e : Edge y x),
      IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) k
        (SSet.yonedaEquiv.symm e.edge) := by
  obtain ⟨e, he, rfl⟩ := exists_cover.{w} k x
  refine ⟨_, Edge.mk e rfl rfl, (isTruncationEdge_iff_cover (hasConeCofibres_derived A)
    (isStableCategory_derivedInfinityCategory A) k _).2 ?_⟩
  rwa [Equiv.apply_symm_apply]

/-- **Covers keep upper bounds of homology.** -/
theorem mem_derivedLE_of_isTruncationEdge {x y : (derivedInfinityCategory A) _⦋0⦌} {k m : ℤ}
    {e : Edge y x} (he : IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0)
      (derivedLE A 0) k (SSet.yonedaEquiv.symm e.edge)) (hx : x ∈ derivedLE A m) :
    y ∈ derivedLE A m := by
  rw [isTruncationEdge_iff_cover (hasConeCofibres_derived A)
    (isStableCategory_derivedInfinityCategory A), Equiv.apply_symm_apply, cover_iff] at he
  obtain ⟨hy, hi⟩ := he
  rw [mem_derivedLE_iff _ _ _ rfl, CochainComplex.isGE_iff] at hx ⊢
  intro i him
  rcases le_or_gt i k with hik | hik
  · obtain ⟨φ, hφ⟩ := exists_eq_chainEdge e
    have := (isIso_homologyAt_iff e hφ i).1 (hi i hik)
    rw [HomologicalComplex.exactAt_iff_isZero_homology]
    exact (hx i him).isZero_homology.of_iso
      (asIso (HomologicalComplex.homologyMap φ i))
  · exact (CochainComplex.isLE_iff _ _).1 hy i hik

/-- **The covers of an object of `A` in degree `0`**: in degrees at least `-k` it is the object
itself for `k ≥ 0` and zero for `k < 0`. -/
theorem exists_isTruncationEdge_iff [IsGrothendieckAbelian.{w} A] {M : A} (hM : ¬ IsZero M) :
    ∃ (N Z : (IsFibrantComplex A).FullSubcategory) (f : Z ⟶ N),
      Nonempty (N.obj.homology 0 ≅ M) ∧ ∀ k,
        (IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) k
          (SSet.yonedaEquiv.symm ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ (𝟙 N)))) ↔
            0 ≤ k) ∧
        (IsTruncationEdge (derivedInfinityCategory A) (derivedGE A 0) (derivedLE A 0) k
          (SSet.yonedaEquiv.symm ((derivedOfFibrant A).app (op ⦋1⦌) (ComposableArrows.mk₁ f))) ↔
            k < 0) := by
  obtain ⟨R, η, hη⟩ := exists_functorial_fibrant_replacement.{w} A
  let M₀ := (HomologicalComplex.single A (ComplexShape.down ℤ) 0).obj M
  have := (hη M₀).2
  let i (n : ℤ) : M₀.homology n ≅ (R.obj M₀).obj.homology n :=
    asIso (HomologicalComplex.homologyMap (η.app M₀) n)
  let i₀ : M₀.homology 0 ≅ M :=
    (HomologicalComplex.homologyFunctorSingleIso A (ComplexShape.down ℤ) 0).app M
  have h₀ : ¬ IsZero ((R.obj M₀).obj.homology 0) := fun h => hM (h.of_iso (i₀.symm ≪≫ i 0))
  have h₁ : ∀ n ≠ 0, IsZero ((R.obj M₀).obj.homology n) := fun n hn =>
    (HomologicalComplex.exactAt_single_obj _ _ _ _ hn).isZero_homology.of_iso (i n).symm
  have hZ : ∀ n, IsZero ((ofUp (0 : CochainComplex A ℤ)).homology n) := fun n =>
    (HomologicalComplex.homologyFunctor A _ n).map_isZero
      ((ChainComplex.cochainComplexEquivalence A).inverse.map_isZero (isZero_zero _))
  refine ⟨R.obj M₀, ⟨_, isFibrantComplex_ofUp_zero⟩, ObjectProperty.homMk 0,
    ⟨(i 0).symm ≪≫ i₀⟩, fun k => ⟨?_, ?_⟩⟩
  · rw [isTruncationEdge_derivedOfFibrant_iff]
    refine ⟨fun h => ?_, fun hk => ⟨fun n hn => h₁ n (by omega), fun n _ => ?_⟩⟩
    · by_contra hk
      exact h₀ (h.1 0 (by omega))
    · rw [ObjectProperty.FullSubcategory.id_hom, HomologicalComplex.homologyMap_id]
      infer_instance
  · rw [isTruncationEdge_derivedOfFibrant_iff]
    refine ⟨fun h => ?_, fun hk => ⟨fun n _ => hZ n, fun n hn => ?_⟩⟩
    · by_contra hk
      have := h.2 0 (by omega)
      exact h₀ ((hZ 0).of_iso (@asIso _ _ _ _ _ this).symm)
    · exact ⟨0, (hZ n).eq_of_src _ _, (h₁ n (by omega)).eq_of_src _ _⟩

end FurtherNotions.StableExample
