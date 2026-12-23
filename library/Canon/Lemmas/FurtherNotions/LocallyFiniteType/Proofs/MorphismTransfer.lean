import Canon.Bridge.Proofs.InfinityCat.Presheaves.CorepresentedTotals
import Canon.Bridge.Proofs.InfinityCat.Presheaves.MapsOutUniversal
import Canon.Lemmas.InfinityCat.CoherentTransformation
import Canon.Lemmas.InfinityCat.Filtered.StartInvariance
import Canon.Lemmas.InfinityCat.SpacesInvertible

/-!
# Colimits of maps out of the ends of a morphism

Let `r ⟶ s` be a morphism of a category enriched in Kan complexes, and consider a cocone on whose
values composition with the morphism is a homotopy equivalence.  If the arrows out of `r` take the
cocone to a colimit of spaces, so do the arrows out of `s`: the left fibrations of arrows are pulled
back from one of spaces along the functors that `r` and `s` corepresent, and these agree on the
cocone.

* `FurtherNotions.LocallyFiniteType.isWeakEquivalence_totals_comp`: the comparison with the
  corepresented functors.
* `FurtherNotions.LocallyFiniteType.isWeakEquivalence_start_of_sPrecomp`: the transfer.
-/

universe v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial SimplicialCategory
  Opposite Limits SSet

noncomputable section

namespace FurtherNotions.LocallyFiniteType

section

open InfinityCat

variable {P S Q R : SSet.{u}} [Quasicategory P] [Quasicategory S]

/-- A map of diagrams which is a weak equivalence on the totals of the arrows out of an object is
one on the totals of the functors that the object corepresents. -/
theorem isWeakEquivalence_totals_comp {G : P ⟶ S} {s : S _⦋0⦌} {a : P _⦋0⦌}
    {η : SSet.Edge s (G.app _ a)} (hη : IsUniversalArrow G η) {t : Q ⟶ P} {ι : R ⟶ Q}
    {A' M' : SSet.{u}} {aA : A' ⟶ altSlice (SSet.const a : (Δ[0] : SSet.{u}) ⟶ P)} {a' : A' ⟶ Q}
    (hA : IsPullback aA a' (altSlice.forget _) t)
    {mM : M' ⟶ altSlice (SSet.const s : (Δ[0] : SSet.{u}) ⟶ S)} {m' : M' ⟶ Q}
    (hM : IsPullback mM m' (altSlice.forget _) (t ≫ G))
    (hw : HigherCat.IsWeakEquivalence (pullback.fst a' ι)) :
    HigherCat.IsWeakEquivalence (pullback.fst m' ι) := by
  obtain ⟨τ, hτ, -⟩ := underObjects.exists_isPullback_altSlice G s
  obtain ⟨σ, hσ, -⟩ := underObjects.exists_isPullback_altSlice (𝟙 P) a
  have : IsIso σ := hσ.isIso_fst_of_isIso
  obtain ⟨i, hi, hia⟩ := underObjects.isStronglyInitial_id a
  obtain ⟨f, g, Φ, hf, hg, hΦ₀, hΦ₁, hΦ⟩ :=
    (underObjects.leftFibrations_base G s).exists_retraction_of_leftAnodyne
      (underObjects.leftFibrations_base (𝟙 P) a)
      (underObjects.isStronglyInitial_of_isUniversalArrow hη).leftAnodyne hi.leftAnodyne (by
        rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp, hia,
          underObjects.base_ofEdge])
  have hA' : IsPullback (aA ≫ inv σ) a' (underObjects.base (𝟙 P) a) t := by
    refine hA.of_iso (Iso.refl _) (asIso σ).symm (Iso.refl _) (Iso.refl _) (by simp) (by simp) ?_
      (by simp)
    rw [Iso.symm_hom, asIso_inv, Iso.refl_hom, Category.comp_id, IsIso.eq_inv_comp, hσ.w,
      Category.comp_id]
  have hM' : IsPullback (hτ.lift mM (m' ≫ t) (by rw [hM.w, Category.assoc])) m'
      (underObjects.base G s) t :=
    IsPullback.of_right (by rw [hτ.lift_fst]; exact hM) (hτ.lift_snd _ _ _) hτ
  exact (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    (SSet.isWeakEquivalence_fst_of_retract_over hM' hA' ι f hf g hg Φ hΦ₀ hΦ₁ hΦ
      ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hw))

end

open CoherentNerve

variable {C : Type (v + 1)} [Category.{v} C] [SimplicialCategory C]
  [∀ X Y : C, KanComplex (sHom X Y)] {r s : C} (f : r ⟶ s)

/-- Composition with a morphism, between the maps out of its ends. -/
def mapsOutPrecomp (S : C) : (mapsOutFunctor s).obj S ⟶ (mapsOutFunctor r).obj S :=
  ObjectProperty.homMk (sPrecomp f S)

/-- Composition with a morphism is natural. -/
theorem isNatural_mapsOutPrecomp : IsNatural (mapsOutPrecomp f) := by
  intro S T d x
  refine Functor.functorHom_ext fun c θ => ?_
  ext y
  exact (sComp_assoc _ _ _)

/-- The functors corepresented by the ends of a morphism agree on a diagram on whose objects
composition with the morphism is a homotopy equivalence. -/
theorem areNaturallyEquivalent_mapsOut {L : SSet.{v + 1}} (g : L ⟶ SimplicialNerve C)
    (hf : ∀ (v : L _⦋0⦌) (S : C), g.app _ v = vertexOf S →
      InfinityCat.IsHomotopyEquivalence (sPrecomp f S)) :
    InfinityCat.AreNaturallyEquivalent (g ≫ mapOfEnriched (mapsOutFunctor s))
      (g ≫ mapOfEnriched (mapsOutFunctor r)) := by
  have : Quasicategory SSet.infinityCategoryOfSpaces.{v} :=
    SSet.quasicategory_infinityCategoryOfSpaces.{v}
  refine ⟨g ▷ Δ[1] ≫ transformation _ (isNatural_mapsOutPrecomp f), ?_, ?_, fun v => ?_⟩
  · rw [ι₀_comp_assoc, ι₀_comp_transformation]
  · rw [ι₁_comp_assoc, ι₁_comp_transformation]
  · obtain ⟨S, hS⟩ := exists_eq_vertexOf (g.app _ v)
    refine (InfinityCat.isInvertibleEdge_iff_edge _).2 ?_
    have h := InfinityCat.isInvertibleEdge_ofNerve (mapsOutPrecomp f S) (hf v S hS)
    refine Eq.subst (motive := fun z => SSet.IsInvertibleEdge _ z) ?_ h
    rw [Edge.mk'_edge, lift_whiskerRight_assoc, const_comp, hS, yonedaEquiv_comp,
      yonedaEquiv_lift_const_id]
    exact (transformation_app_edge _ (isNatural_mapsOutPrecomp f) (vertexOf S)).symm

/-- **Transfer of colimits of maps along a morphism.** If composition with `f : r ⟶ s` is a homotopy
equivalence on the values of a cocone and the arrows out of `r` take it to a colimit, so do those
out of `s`. -/
theorem isWeakEquivalence_start_of_sPrecomp {K : SSet.{v + 1}}
    (g : K ⊗ Δ[1] ⟶ SimplicialNerve C)
    (hf : ∀ (v : (K ⊗ Δ[1] : SSet.{v + 1}) _⦋0⦌) (S : C), g.app _ v = vertexOf S →
      InfinityCat.IsHomotopyEquivalence (sPrecomp f S))
    (hr : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (InfinityCat.altSlice.forget
        (SSet.const (vertexOf r) : (Δ[0] : SSet.{v + 1}) ⟶ SimplicialNerve C))
      (snd (Δ[0] : SSet.{v + 1}) K ▷ Δ[1] ≫ g)) ι₀)) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (InfinityCat.altSlice.forget
        (SSet.const (vertexOf s) : (Δ[0] : SSet.{v + 1}) ⟶ SimplicialNerve C))
      (snd (Δ[0] : SSet.{v + 1}) K ▷ Δ[1] ≫ g)) ι₀) := by
  have : Quasicategory (SimplicialNerve C) := quasicategory_simplicialNerve
  have : Quasicategory SSet.kanComplexNerve.{v} := SSet.quasicategory_kanComplexNerve
  obtain ⟨ηr, hηr⟩ := exists_isUniversalArrow_mapsOutFunctor r
  obtain ⟨ηs, hηs⟩ := exists_isUniversalArrow_mapsOutFunctor s
  let W : CategoryTheory.Over SSet.kanComplexNerve.{v} := .mk (InfinityCat.altSlice.forget
    (SSet.const SSet.kanComplexNerve.point.{v} : (Δ[0] : SSet.{v + 1}) ⟶ SSet.kanComplexNerve.{v}))
  have sq : ∀ F : SimplicialNerve C ⟶ SSet.kanComplexNerve.{v}, IsPullback
      (pullback.fst W.hom (snd (Δ[0] : SSet.{v + 1}) K ▷ Δ[1] ≫ 𝟙 _ ≫ g ≫ F))
      (pullback.snd W.hom (snd (Δ[0] : SSet.{v + 1}) K ▷ Δ[1] ≫ 𝟙 _ ≫ g ≫ F)) W.hom
      ((snd (Δ[0] : SSet.{v + 1}) K ▷ Δ[1] ≫ g) ≫ F) := fun F => by
    convert IsPullback.of_hasPullback W.hom _ using 1
    rw [Category.id_comp, Category.assoc]
  exact hηs.isWeakEquivalence_totals (IsPullback.of_hasPullback _ _) (sq _)
    ((Eventual.isWeakEquivalence_start_iff_of_areNaturallyEquivalent (W := W)
      (InfinityCat.altSlice.leftFibrations_forget _) (areNaturallyEquivalent_mapsOut f g hf)
      (𝟙 _)).2
      (isWeakEquivalence_totals_comp hηr (IsPullback.of_hasPullback _ _) (sq _) hr))

end FurtherNotions.LocallyFiniteType
