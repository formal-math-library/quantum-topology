import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues

/-!
# Crystals supported on a cut-out sub-prestack are pushed from it

Let `G : Z ⟶ W` map the points over reduced algebras fully faithfully onto a cut-out locus.  A
crystal acyclic over the complementary locus is universal from its pullback along `G`: the counit
of the push along `G` is invertible on it.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Proposition 2.5.6.

## Main results

* `LanglandsTheory.Kashiwara.CutOut.isUniversalArrowTo_of_forall_homologyVanishes`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat InfinityCat.MarkedPair

noncomputable section

namespace LanglandsTheory.Kashiwara

open DerivedGeometry.Prestack

variable {k : Type u} [Field k] [CharZero k] {Z W : ClassicalPrestack k} {S O : Set W.obj}

/-- **A crystal supported on a cut-out sub-prestack is the push of its pullback.** -/
theorem CutOut.isUniversalArrowTo_of_forall_homologyVanishes (h : CutOut W S O)
    (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory) (hS : ∀ z, IsReduced (Z.p.obj z) → G.obj z ∈ S)
    (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') →
      Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
    (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))
    {M : qcohHo.obj (op (ClassicalPrestack.deRham W))}
    (hM : ∀ y, ClassicalPrestack.classicalPointAt y ∈ O → ∀ (n : ℤ) a,
      ((valueTuple (ClassicalPrestack.deRham W) M.as.as y).obj a).toDGModule.HomologyVanishes n) :
    (sheafPullback (ClassicalPrestack.deRhamMap G)).IsUniversalArrowTo
      (𝟙 ((sheafPullback (ClassicalPrestack.deRhamMap G)).obj M)) := by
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
  intro V
  have hb := hL.bijective_map_of_mem_essentialImage hLff
    ((himg M.as.as).2 (mem_zeroCrystals_of_forall_homologyVanishes _ hM)) V
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mpr hb
  exact Category.id_comp _

end LanglandsTheory.Kashiwara

end
