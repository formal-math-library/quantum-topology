import Canon.Lemmas.DerivedGeometry.IndProper.AdjointableSquares
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.Locus
import Canon.Lemmas.LanglandsTheory.Kashiwara.SubPrestack

/-!
# Kashiwara's theorem for crystals on prestacks in groupoids

Let `G : Z ⟶ W` be fully faithful into points over reduced algebras with image a cut-out locus
`S`, with complementary locus `O`.  Pullback of crystals along `G` has a fully faithful left
adjoint, its essential image consists of the crystals with zero values over `O`, and pullback is
bijective on morphisms out of these.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Proposition 2.5.6.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.exists_isLeftAdjoint_dmodPullback`: the adjoint;
* `LanglandsTheory.Kashiwara.CutOut.isUniversallyLeftAdjointable_deRhamMap`: its base changes;
* `LanglandsTheory.Kashiwara.CutOut.nonempty_iso_of_zeroValues`: supported crystals are determined
  by their restrictions.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z W : ClassicalPrestack k} {S O : Set W.obj}
  (h : CutOut W S O) (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hS : ∀ z, IsReduced (Z.p.obj z) → G.obj z ∈ S)
  (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))

/-- Two objects out of which a functor is bijective on morphisms are isomorphic once their images
are. -/
theorem nonempty_iso_of_bijective_map {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)
    {M N : C} (hM : ∀ X, Function.Bijective fun φ : M ⟶ X => F.map φ)
    (hN : ∀ X, Function.Bijective fun φ : N ⟶ X => F.map φ) (e : F.obj M ≅ F.obj N) :
    Nonempty (M ≅ N) := by
  obtain ⟨f, hf⟩ := (hM N).2 e.hom
  obtain ⟨g, hg⟩ := (hN M).2 e.inv
  refine ⟨f, g, (hM M).1 ?_, (hN N).1 ?_⟩
  · simp only at hf hg ⊢
    rw [F.map_comp, hf, hg, e.hom_inv_id, F.map_id]
  · simp only at hf hg ⊢
    rw [F.map_comp, hf, hg, e.inv_hom_id, F.map_id]

/-- The crystals on `W` with zero values at the points over a set. -/
def zeroCrystals (W : ClassicalPrestack k) (O : Set W.obj) :
    Set ((QCoh (ClassicalPrestack.deRham W) : SSet.{u + 1}) _⦋0⦌) :=
  {N | (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) _).inv.app _ N ∈
    zeroSections (deRhamSet W O)}

include h hS hff hcov in
/-- **Kashiwara's theorem**: pullback of crystals along `G` has a fully faithful left adjoint
whose essential image consists of the crystals with zero values over the complementary locus. -/
theorem CutOut.exists_isLeftAdjoint_dmodPullback :
    ∃ L : (QCoh (ClassicalPrestack.deRham Z) : SSet.{u + 1}) ⟶
        QCoh (ClassicalPrestack.deRham W),
      IsLeftAdjoint L (ClassicalPrestack.dmodPullback G) ∧ InfinityCat.IsFullyFaithful L ∧
        ∀ N, N ∈ (essentialImage L).obj (op ⦋0⦌) ↔ N ∈ zeroCrystals W O := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := fun V : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra V)
  have := fun V : Prestack k =>
    quasicategory_of_iso (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) V)
  obtain ⟨L₀, hL₀, hff₀, himg⟩ := h.exists_isLeftAdjoint_locus
  have hψ : InfinityCat.IsEquivalence (underlyingPullback (h.toLocus G hS)) :=
    isEquivalence_underlying_pullback_of_fibrewise _
      (h.isPointwiseEquivalence_toLocus G hS hff hcov)
  have hid : InfinityCat.IsEquivalence
      (𝟙 (QCoh (ClassicalPrestack.deRham W) : SSet.{u + 1})) :=
    InfinityCat.isEquivalence_of_isIso _
  obtain ⟨L, hL, hLff, hLimg⟩ := exists_isLeftAdjoint_isFullyFaithful_of_equivalence hid hψ hL₀
    hff₀ (G := underlyingPullback (h.toLocus G hS ≫ h.locusMap)) (by
      rw [Category.id_comp, underlyingPullback_comp])
  refine ⟨L, ?_, hLff, fun N => ?_⟩
  · rw [h.toLocus_comp G hS] at hL
    exact hL
  · rw [hLimg]
    exact (vertex_mem_fullSubcomplex_iff _).trans (himg N)

include h hS hff hcov in
/-- **Pullback along a cut-out sub-prestack is universally left adjointable.** -/
theorem CutOut.isUniversallyLeftAdjointable_deRhamMap :
    IsUniversallyLeftAdjointable (ClassicalPrestack.deRhamMap G) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  rw [isUniversallyLeftAdjointable_iff_forall, ← h.toLocus_comp G hS]
  intro A t
  exact (hasKeptUniversalArrows_comp_iff (h.isPointwiseEquivalence_toLocus G hS hff hcov) _ t).2
    (isUniversallyLeftAdjointable_iff_forall.1 h.isUniversallyLeftAdjointable_locus A t)

include h hS hff hcov in
/-- **Supported crystals are determined by their restrictions**: crystals with zero values over
the complementary locus are equivalent as soon as their pullbacks along `G` are. -/
theorem CutOut.nonempty_iso_of_zeroValues {M N : qcohHo.obj (op (ClassicalPrestack.deRham W))}
    (hM : M.as.as ∈ zeroCrystals W O) (hN : N.as.as ∈ zeroCrystals W O)
    (e : (sheafPullback (ClassicalPrestack.deRhamMap G)).obj M ≅
      (sheafPullback (ClassicalPrestack.deRhamMap G)).obj N) : Nonempty (M ≅ N) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := fun V : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra V)
  have := fun V : Prestack k =>
    quasicategory_of_iso (sectionsIso (isCoCartesianFibration_moduleFamilyProj k) V)
  obtain ⟨L, hL, hLff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback G hS hff hcov
  exact nonempty_iso_of_bijective_map _
    (hL.bijective_map_of_mem_essentialImage hLff ((himg M.as.as).2 hM))
    (hL.bijective_map_of_mem_essentialImage hLff ((himg N.as.as).2 hN)) e

end LanglandsTheory.Kashiwara
