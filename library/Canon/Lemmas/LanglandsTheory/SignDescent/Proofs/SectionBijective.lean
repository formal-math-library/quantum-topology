import Canon.Lemmas.LanglandsTheory.Hecke.RootedTransport.Proofs.RootFamily
import Canon.Lemmas.LanglandsTheory.Kashiwara.Proofs.ZeroValues
import Canon.Lemmas.LanglandsTheory.SignDescent.Proofs.PlusDescent

/-!
# Pullback along the section of a gerbe over a cut-out locus

Let a gerbe of square roots with a section map onto a cut-out locus, `-1` going to an element of
the centre.  Pullback along the section is bijective on the arrows out of a D-module supported on
the locus to one, when this element fixes both.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, Proposition 2.5.6; Gaitsgory,
*Outline of the proof for GL(2)*, twisted D-modules.

## Main results

* `LanglandsTheory.bijective_map_sheafPullback_section`: on the gerbe itself;
* `LanglandsTheory.Kashiwara.CutOut.bijective_map_sheafPullback`: out of supported crystals;
* `LanglandsTheory.bijective_map_sheafPullback_gerbeSection`: the combination.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite SSet
open DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat InfinityCat.MarkedPair
open LanglandsStatement
open DerivedGeometry.Prestack (sheafPullback sheafPullback_comp sheafPullback_id qcohHo dgPoints
  valueTuple)

namespace LanglandsTheory

/-- A left inverse of a functor is bijective on the arrows between objects whose universal arrows
to it are isomorphisms. -/
theorem bijective_map_of_isIso_universal {C D : Type*} [Category* C] [Category* D] (p : D ⥤ C)
    (s : C ⥤ D) (e : p ⋙ s ≅ 𝟭 D) {M N : C} {M₀ N₀ : D} (η : M ⟶ p.obj M₀) [IsIso η]
    (hη : p.IsUniversalArrowTo η) (j : N ≅ p.obj N₀) :
    Function.Bijective (s.map : (M ⟶ N) → (s.obj M ⟶ s.obj N)) := by
  have he : ∀ h : M₀ ⟶ N₀, s.map (p.map h) = e.hom.app M₀ ≫ h ≫ e.inv.app N₀ := fun h => by
    have := e.hom.naturality h
    simp only [Functor.comp_map, Functor.id_map] at this
    rw [← Category.assoc, ← this, Category.assoc, Iso.hom_inv_id_app]
    exact (Category.comp_id _).symm
  refine ⟨fun f f' hff => ?_, fun g => ?_⟩
  · obtain ⟨h, hh : η ≫ p.map h = f ≫ j.hom⟩ := (hη N₀).2 (f ≫ j.hom)
    obtain ⟨h', hh' : η ≫ p.map h' = f' ≫ j.hom⟩ := (hη N₀).2 (f' ≫ j.hom)
    have hs : s.map (η ≫ p.map h) = s.map (η ≫ p.map h') := by
      rw [hh, hh', s.map_comp, s.map_comp, hff]
    rw [s.map_comp, s.map_comp, cancel_epi, he, he, cancel_epi, cancel_mono] at hs
    exact (cancel_mono j.hom).1 (hh.symm.trans ((congrArg (fun t => η ≫ p.map t) hs).trans hh'))
  · refine ⟨η ≫ p.map (e.inv.app M₀ ≫ inv (s.map η) ≫ g ≫ s.map j.hom ≫ e.hom.app N₀) ≫ j.inv,
      ?_⟩
    rw [s.map_comp, s.map_comp, he]
    simp

/-- Bijectivity on arrows depends only on the functor. -/
theorem bijective_map_of_eq {C D : Type*} [Category* C] [Category* D] {F F' : C ⥤ D} (e : F = F')
    {M N : C} (h : Function.Bijective (F'.map : (M ⟶ N) → (F'.obj M ⟶ F'.obj N))) :
    Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N)) := by
  subst e
  exact h

variable {k : Type u} [Field k] [CharZero k] {X : ClassicalPrestack k} {L : StackLine X}
  [Quasicategory (Prestack.QCoh (squareRootGerbe L).deRham : SSet.{u + 1})]
  (hX : ∀ x : X.obj, IsReduced (X.p.obj x) → ∃ v : X.obj, Nonempty (v ⟶ x) ∧
    Algebra.FiniteType k (X.p.obj v) ∧ IsReduced (X.p.obj v))
  (σ : X.toBasedCategory ⥤ᵇ (squareRootGerbe L).toBasedCategory)
  (hσ : deRhamMap σ ≫ deRhamMap (squareRootGerbeProj L) = 𝟙 X.deRham)

include hX hσ in
/-- **Pullback along a section of the gerbe is bijective on the arrows between D-modules fixed by
`-1`.** -/
theorem bijective_map_sheafPullback_section {M N : qcohHo.obj (op (squareRootGerbe L).deRham)}
    (hM : ((squareRootGerbe L).hoCentre (gerbeCentre L)).app M = 𝟙 M)
    (hN : ((squareRootGerbe L).hoCentre (gerbeCentre L)).app N = 𝟙 N) :
    Function.Bijective ((sheafPullback (deRhamMap σ)).map : (M ⟶ N) → _) := by
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have hU := LanglandsSpectral.isUniversallyLeftAdjointable_deRhamMap_squareRootGerbeProj L hX
  obtain ⟨M₀, η, hη, -⟩ := hU.exists_isKeptUniversal (isEquivalence_toAnimated k) M
  obtain ⟨N₀, ζ, hζ, -⟩ := hU.exists_isKeptUniversal (isEquivalence_toAnimated k) N
  have := isIso_of_isUniversalArrowTo_squareRootGerbeProj hX hM hη
  have := isIso_of_isUniversalArrowTo_squareRootGerbeProj hX hN hζ
  exact bijective_map_of_isIso_universal _ _
    (eqToIso ((sheafPullback_comp _ _).symm.trans
      ((congrArg sheafPullback hσ).trans (sheafPullback_id _)))) η hη (asIso ζ)

namespace Kashiwara

variable {Z W : ClassicalPrestack k} {S O : Set W.obj} (h : CutOut W S O)
  (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hS : ∀ z, IsReduced (Z.p.obj z) → G.obj z ∈ S)
  (hff : ∀ z z' : Z.obj, IsReduced (Z.p.obj z') →
    Function.Bijective (G.map : (z ⟶ z') → (G.obj z ⟶ G.obj z')))
  (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (G.obj z ⟶ b))

include h hS hff hcov in
/-- **Pullback to a cut-out locus is bijective on the arrows out of crystals supported there.** -/
theorem CutOut.bijective_map_sheafPullback {M : qcohHo.obj (op W.deRham)}
    (hM : M.as.as ∈ zeroCrystals W O) (N : qcohHo.obj (op W.deRham)) :
    Function.Bijective ((sheafPullback (deRhamMap G)).map : (M ⟶ N) → _) := by
  have := quasicategory_dgAlgebra k
  have hfam := isCoCartesianFamily_moduleFamilyProj k
  have : InnerFibration (moduleFamilyProj k) := hfam.1.1
  have : Quasicategory (moduleFamily k) := quasicategory_moduleFamily k
  have hq : IsCoCartesianFibration (moduleOneProj k) :=
    (isCoCartesianFibration_moduleFamilyProj k).of_isPullback isPullback_moduleOneProj
  have := fun V : Prestack k => quasicategory_sectionsOver hq.1 (dgPoints.algebra V)
  have := fun V : Prestack k =>
    quasicategory_of_iso (Prestack.sectionsIso (isCoCartesianFibration_moduleFamilyProj k) V)
  obtain ⟨L, hL, hLff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback G hS hff hcov
  exact hL.bijective_map_of_mem_essentialImage hLff ((himg M.as.as).2 hM) N

end Kashiwara

variable {W : ClassicalPrestack k} [Quasicategory (Prestack.QCoh W.deRham : SSet.{u + 1})]
  {S O : Set W.obj} (h : Kashiwara.CutOut W S O)
  (Φ : (squareRootGerbe L).toBasedCategory ⥤ᵇ W.toBasedCategory)
  (hS : ∀ z, IsReduced ((squareRootGerbe L).p.obj z) → Φ.obj z ∈ S)
  (hff : ∀ z z' : (squareRootGerbe L).obj, IsReduced ((squareRootGerbe L).p.obj z') →
    Function.Bijective (Φ.map : (z ⟶ z') → (Φ.obj z ⟶ Φ.obj z')))
  (hcov : ∀ b ∈ S, IsReduced (W.p.obj b) → ∃ z, Nonempty (Φ.obj z ⟶ b))
  (G : X.toBasedCategory ⥤ᵇ W.toBasedCategory) (hG : σ.comp Φ = G) (δ : W.baseCenter)
  (hδ : ∀ P, Φ.map ((gerbeCentre L).1.app P) = δ.1.app (Φ.obj P))

include hX hσ h hS hff hcov hG hδ in
/-- **Pullback along the section is bijective on the arrows out of a D-module supported on the
locus, between D-modules that the element of the centre fixes.** -/
theorem bijective_map_sheafPullback_gerbeSection {M N : qcohHo.obj (op W.deRham)}
    (hM₀ : ∀ y, classicalPointAt y ∈ O → ∀ (n : ℤ) a,
      ((valueTuple W.deRham M.as.as y).obj a).toDGModule.HomologyVanishes n)
    (hM : (W.hoCentre δ).app M = 𝟙 M) (hN : (W.hoCentre δ).app N = 𝟙 N) :
    Function.Bijective ((sheafPullback (deRhamMap G)).map : (M ⟶ N) → _) := by
  have fixed : ∀ {P : qcohHo.obj (op W.deRham)}, (W.hoCentre δ).app P = 𝟙 P →
      ((squareRootGerbe L).hoCentre (gerbeCentre L)).app
        ((sheafPullback (deRhamMap Φ)).obj P) = 𝟙 _ := fun {P} hP => by
    rw [← sheafPullback_map_hoCentre_app Φ (gerbeCentre L) δ hδ P, hP]
    exact CategoryTheory.Functor.map_id _ _
  subst hG
  refine bijective_map_of_eq
    ((congrArg sheafPullback (Hecke.deRhamMap_comp σ Φ)).trans (sheafPullback_comp _ _)) ?_
  exact (bijective_map_sheafPullback_section hX σ hσ (fixed hM) (fixed hN)).comp
    (h.bijective_map_sheafPullback Φ hS hff hcov
      (Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ hM₀) N)

end LanglandsTheory

end
