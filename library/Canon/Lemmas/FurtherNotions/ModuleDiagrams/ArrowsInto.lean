import Canon.Lemmas.InfinityCat.CoCartesianSectionsBaseChange
import Canon.Lemmas.InfinityCat.FreeLinear.EquivalenceLifting
import Canon.Lemmas.InfinityCat.Monadicity.InvertibleArrows
import Canon.Lemmas.InfinityCat.PrLLimits.InvertiblePart
import Canon.Lemmas.InfinityCat.TrivialFibrationEquivalence

/-!
# Invertible arrows into the values of an equivalence

The sources of the invertible arrows into the values of an equivalence `F : C ⟶ D` of
quasicategories form a trivial fibration over `D`: the arrows into values are `C` up to
equivalence, and their sources an isofibration.

## Main results

* `FurtherNotions.isIsofibration_invertibleEnds`
* `FurtherNotions.trivialFibrations_arrowsInto`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherNotions

variable {C D : SSet.{u}} [Quasicategory D]

/-- **The ends of the invertible arrows form an isofibration.** -/
theorem isIsofibration_invertibleEnds :
    InfinityCat.IsIsofibration (lift (invertibleArrows.ev D 0) (invertibleArrows.ev D 1)) := by
  have h := (isIsofibration_arrowEnds D).comp_fullSubcomplex_ι
    (P := {G | D.IsInvertibleEdge (SSet.yonedaEquiv (homOfVertex G))}) fun {x y} e he hx => by
      obtain ⟨I⟩ := he.nonempty_invStruct
      have := SSet.isIso_homMk_of_invStruct I
      have key := LocalizationExistence.invertsEdges_of_iso
        (S := fun s => s = SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))
        (asIso (Truncated.HomotopyCategory.homMk e.toTruncated)) (by
          rintro _ rfl
          rw [← SSet.yonedaEquiv_comp, Category.id_comp]
          exact hx)
      have := key _ rfl
      rwa [← SSet.yonedaEquiv_comp, Category.id_comp] at this
  exact (congrArg InfinityCat.IsIsofibration (comp_lift (invertibleArrows D).ι _ _)).mp h

/-- **The sources of the invertible arrows into the values of an equivalence** form a trivial
fibration. -/
theorem trivialFibrations_arrowsInto {F : C ⟶ D} (hF : IsEquivalence F) :
    trivialFibrations (pullback.fst (invertibleArrows.ev D 1) F ≫ invertibleArrows.ev D 0) := by
  obtain ⟨hC, -, -⟩ := id hF
  let T : SSet.{u} := pullback (invertibleArrows.ev D 1) F
  let p : T ⟶ (invertibleArrows D : SSet.{u}) := pullback.fst _ _
  let r : T ⟶ C := pullback.snd _ _
  have sq : IsPullback p r (invertibleArrows.ev D 1) F := IsPullback.of_hasPullback _ _
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp r :=
    MorphismProperty.of_isPullback sq (invertibleArrows.trivialFibrations_ev 1)
  have hT : Quasicategory T := quasicategory_of_trivialFibrations hr
  -- the constant arrows are a section over `C`
  obtain ⟨E, hE₀, hE₁, hE⟩ := areNaturallyEquivalent_refl (𝟙 D)
  let c : D ⟶ (invertibleArrows D : SSet.{u}) := invertibleArrows.ofCylinder E hE
  have hc₀ : c ≫ invertibleArrows.ev D 0 = 𝟙 D :=
    (invertibleArrows.ofCylinder_ev_zero E hE).trans hE₀
  have hc₁ : c ≫ invertibleArrows.ev D 1 = 𝟙 D :=
    (invertibleArrows.ofCylinder_ev_one E hE).trans hE₁
  let s : C ⟶ T := pullback.lift (F ≫ c) (𝟙 C) (by
    rw [Category.assoc, hc₁, Category.comp_id, Category.id_comp])
  have hs : s ≫ r = 𝟙 C := pullback.lift_snd _ _ _
  have hsp : s ≫ p = F ≫ c := pullback.lift_fst _ _ _
  -- the sources are an equivalence
  have hπ : IsEquivalence (p ≫ invertibleArrows.ev D 0) :=
    (isEquivalence_section_of_rlp hr hs).of_comp_left (by
      rw [← Category.assoc, hsp, Category.assoc, hc₀, Category.comp_id]
      exact hF)
  -- and an isofibration
  have hiso : InfinityCat.IsIsofibration (p ≫ invertibleArrows.ev D 0) := by
    have : Quasicategory (D ⊗ C) := quasicategory_tensorObj D C
    have h₁ : InfinityCat.IsIsofibration (lift (p ≫ invertibleArrows.ev D 0) r) := by
      refine isIsofibration_invertibleEnds.of_isPullback (t := p) (g := D ◁ F) ⟨⟨?_⟩, ⟨?_⟩⟩
      · refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
        simpa using sq.w
      · refine PullbackCone.IsLimit.mk _ (fun z => pullback.lift z.fst (z.snd ≫ snd _ _) ?_)
          ?_ ?_ ?_
        · simpa using z.condition =≫ snd _ _
        · exact fun z => pullback.lift_fst _ _ _
        · intro z
          refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
          · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
              ((pullback.lift_fst_assoc _ _ _ _).trans ?_))
            simpa using z.condition =≫ fst _ _
          · exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
              (pullback.lift_snd _ _ _))
        · intro z m h₁ h₂
          refine pullback.hom_ext (h₁.trans (pullback.lift_fst _ _ _).symm) ?_
          refine Eq.trans ?_ (pullback.lift_snd _ _ _).symm
          rw [← h₂, Category.assoc, lift_snd]
    have h₂ : InfinityCat.IsIsofibration ((β_ D C).hom ≫ snd C D) :=
      (isIsofibration_isoMap (β_ D C).hom).trans (isIsofibration_snd C D)
    simpa using h₁.trans h₂
  obtain ⟨-, -, hi, hlift⟩ := hiso
  unfold trivialFibrations
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a b} w => ?_⟩
  obtain ⟨σ, h₁, h₂⟩ := hπ.exists_lift_boundary (fun x e hx he => by
    obtain ⟨x', e', -, he'⟩ := hlift x _ (Edge.mk e hx rfl) (by
      obtain ⟨I⟩ := he
      exact ⟨I.ofEq rfl⟩)
    exact ⟨e'.edge, e'.src_eq, he'⟩) a b w.w
  exact ⟨⟨⟨σ, h₁, h₂⟩⟩⟩

end FurtherNotions
