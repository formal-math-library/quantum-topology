import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.FamilyColimitWhisker
import Canon.Lemmas.InfinityCat.LocalizationRestriction

/-!
# Colimits of families in `Pr^L` are unique

Colimit-preserving functors out of a colimit in `Pr^L` of a family are naturally equivalent as soon
as their restrictions along the colimit cocone are.  So two colimits of one family are equivalent,
by a functor that carries one cocone to the other.

## Main results

* `InfinityCat.IsFamilyColimit.areNaturallyEquivalent_of_comp`: functors that agree on the family.
* `InfinityCat.IsFamilyColimit.exists_isEquivalence`: uniqueness.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
  CobordismGeneral.Localisation

namespace InfinityCat.IsFamilyColimit

variable {R S C E : SSet.{u}} {p : R ⟶ S} {j : R ⟶ C}

/-- Colimit-preserving functors out of a colimit that are naturally equivalent on the family are
naturally equivalent. -/
theorem areNaturallyEquivalent_of_comp [Quasicategory R] [Quasicategory E]
    (hj : IsFamilyColimit.{w} p j) (hE : IsPresentable.{w} E) {f g : C ⟶ E}
    (hf : SSet.PreservesSmallColimits.{w} f) (hg : SSet.PreservesSmallColimits.{w} g)
    (h : AreNaturallyEquivalent (j ≫ f) (j ≫ g)) : AreNaturallyEquivalent f g := by
  obtain ⟨hC, -⟩ := hj.2.2.2.1
  obtain ⟨Φ, hΦ, hqX, hqY, G, h₁, -⟩ := hj.2.2.2.2.2 E hE
  let v : ∀ k : C ⟶ E, SSet.PreservesSmallColimits.{w} k →
      (colimitPreservingMaps.{w} C E : SSet.{u}) _⦋0⦌ := fun k hk =>
    ⟨homVertexEquiv C E k, (vertex_mem_fullSubcomplex_iff _).2
      (show SSet.PreservesSmallColimits.{w} _ by rwa [Equiv.symm_apply_apply])⟩
  have hv : ∀ k hk, (familyCocones.{w} p E).ι.app _ (Φ.app _ (v k hk)) =
      homVertexEquiv R E (j ≫ k) := fun k hk => by
    refine (ConcreteCategory.congr_hom (congr_app hΦ (op ⦋0⦌)) (v k hk)).trans ?_
    refine (homVertexEquiv R E).symm.injective ?_
    rw [Equiv.symm_apply_apply]
    exact (HigherCat.homVertexEquiv_symm_pre_app j E (homVertexEquiv C E k)).trans
      (congrArg (j ≫ ·) ((homVertexEquiv C E).symm_apply_apply k))
  have hm : VertexIso _ ((familyCocones.{w} p E).ι.app _ (Φ.app _ (v f hf)))
      ((familyCocones.{w} p E).ι.app _ (Φ.app _ (v g hg))) := by
    rw [hv f hf, hv g hg]
    exact natEquiv_of_areNaturallyEquivalent h
  obtain ⟨m⟩ : VertexIso _ (Φ.app _ (v f hf)) (Φ.app _ (v g hg)) := vertexIso_fullSubcomplex hm
  obtain ⟨a⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ (v f hf)
  obtain ⟨b⟩ := vertexIso_app_of_areNaturallyEquivalent h₁ (v g hg)
  obtain ⟨k⟩ : VertexIso _ ((colimitPreservingMaps.{w} C E).ι.app _ (v f hf))
      ((colimitPreservingMaps.{w} C E).ι.app _ (v g hg)) :=
    ⟨(hoFunctor.map (colimitPreservingMaps.{w} C E).ι).toFunctor.mapIso
      (a ≪≫ (hoFunctor.map G).toFunctor.mapIso m ≪≫ b.symm)⟩
  exact areNaturallyEquivalent_of_natEquiv ⟨k⟩

/-- **Colimits in `Pr^L` are unique.**  Two colimits of one family are equivalent by a
colimit-preserving functor that carries one cocone to the other. -/
theorem exists_isEquivalence [Quasicategory R] {C' : SSet.{u}} {j' : R ⟶ C'}
    (hj : IsFamilyColimit.{w} p j) (hj' : IsFamilyColimit.{w} p j') :
    ∃ f : C ⟶ C', SSet.PreservesSmallColimits.{w} f ∧ IsEquivalence f ∧
      AreNaturallyEquivalent (j ≫ f) j' := by
  obtain ⟨hC, hCp⟩ := hj.2.2.2.1
  obtain ⟨hC', hCp'⟩ := hj'.2.2.2.1
  obtain ⟨f, hf, ef⟩ := exists_extension (C := ⟨C, hC⟩) (E := ⟨C', hC'⟩) hj hCp' hj'.2.2.2.2.1
  obtain ⟨g, hg, eg⟩ := exists_extension (C := ⟨C', hC'⟩) (E := ⟨C, hC⟩) hj' hCp hj.2.2.2.2.1
  have back : ∀ {T : SSet.{u}} [Quasicategory T] {k : R ⟶ T}, IsFamilyColimit.{w} p k →
      IsPresentable.{w} T → ∀ {h : T ⟶ T}, SSet.PreservesSmallColimits.{w} h →
        AreNaturallyEquivalent (k ≫ h) k → AreNaturallyEquivalent h (𝟙 T) :=
    fun hk hT _ hh e => hk.areNaturallyEquivalent_of_comp hT hh
      (fun _ _ _ _ hc => mapsToColimit_of_isIso _ hc) (by rwa [Category.comp_id])
  refine ⟨f.hom, hf, ⟨hC, hC', g.hom, (back hj hCp ?_ ?_).symm, back hj' hCp' ?_ ?_⟩, ef⟩
  · exact PresentableObj.preservesSmallColimits_comp hf hg
  · rw [← Category.assoc]
    exact (ef.comp_right g.hom).trans eg
  · exact PresentableObj.preservesSmallColimits_comp hg hf
  · rw [← Category.assoc]
    exact (eg.comp_right f.hom).trans ef

end InfinityCat.IsFamilyColimit
