import Canon.Lemmas.FurtherTheory.RelativeTensor.UnitBar
import Canon.Lemmas.InfinityCat.BarContraction.Decalage
import Canon.Lemmas.InfinityCat.BarContraction.Restriction
import Canon.Lemmas.InfinityCat.CatTransfer.Localization
import Canon.Lemmas.InfinityCat.TrivialFibrationSpan

/-!
# Localisation of a shifted coCartesian fibration

The families of a simplicial infinity-category `p : X ⟶ N(Δᵒᵖ)` over `[n + 1]`, regarded over
`[n]`, are contracted onto the fibre of `p` over a point by the extra degeneracy.  The contraction
is a localisation at the coCartesian edges.

## Main results

* `FurtherTheory.UnitBar.isLocalization_of_contraction`: contractions are localisations.
* `FurtherTheory.UnitBar.exists_localization_shift`: the localisation of the shift and its section.
* `FurtherTheory.UnitBar.isLocalization_section`, `FurtherTheory.UnitBar.isLocalization_comp`:
  localisations at coCartesian edges do not change along trivial fibrations.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
  InfinityCat

namespace FurtherTheory.UnitBar

section Localization

variable {X X' S D : SSet.{u}} {π : X' ⟶ X}

/-- A localisation at coCartesian edges, restricted along a section of a trivial fibration. -/
theorem isLocalization_section (hπ : trivialFibrations π) {b : X ⟶ S} {f : X' ⟶ D}
    (hf : IsLocalization f {e | IsCoCartesianEdge (π ≫ b) e}) :
    IsLocalization (trivialFibrationSection hπ ≫ f) {e | IsCoCartesianEdge b e} := by
  obtain ⟨H, H₀, H₁, -, hH⟩ := exists_invertibleTransformation_of_comp_eq hπ
    (f := 𝟙 X') (g := π ≫ trivialFibrationSection hπ) (by simp)
  obtain ⟨H', H'₀, H'₁, hH'⟩ := areNaturallyEquivalent_refl (𝟙 X)
  refine CatTransfer.isLocalization_comp_of_homotopyInverse π (trivialFibrationSection hπ) H H₀ H₁
    hH H' (H'₀.trans (trivialFibrationSection_comp hπ).symm) H'₁ hH' (fun e he => ?_)
    (fun e he => ?_) hf
  · exact (isCoCartesianEdge_comp_iff_of_rlp hπ b e).1 he
  · refine (isCoCartesianEdge_comp_iff_of_rlp hπ b _).2 ?_
    rw [← NatTrans.comp_app_apply, trivialFibrationSection_comp]
    exact he

/-- A localisation at coCartesian edges, restricted along a trivial fibration. -/
theorem isLocalization_comp (hπ : trivialFibrations π) {b : X ⟶ S} {f : X ⟶ D}
    (hf : IsLocalization f {e | IsCoCartesianEdge b e}) :
    IsLocalization (π ≫ f) {e | IsCoCartesianEdge (π ≫ b) e} := by
  obtain ⟨H, H₀, H₁, -, hH⟩ := exists_invertibleTransformation_of_comp_eq hπ
    (f := π ≫ trivialFibrationSection hπ) (g := 𝟙 X') (by simp)
  obtain ⟨H', H'₀, H'₁, hH'⟩ := areNaturallyEquivalent_refl (𝟙 X)
  refine CatTransfer.isLocalization_comp_of_homotopyInverse (trivialFibrationSection hπ) π H' H'₀
    (H'₁.trans (trivialFibrationSection_comp hπ).symm) hH' H H₀ H₁ hH (fun e he => ?_)
    (fun e he => ?_) hf
  · refine (isCoCartesianEdge_comp_iff_of_rlp hπ b _).2 ?_
    rw [← NatTrans.comp_app_apply, trivialFibrationSection_comp]
    exact he
  · exact (isCoCartesianEdge_comp_iff_of_rlp hπ b e).1 he

open CobordismGeneral.Localisation LocalizationExistence MonoidalClosed in
/-- The map of a contraction is a localisation at the coCartesian edges. -/
theorem isLocalization_of_contraction [Quasicategory D] {q : X ⟶ S} {μ : X ⟶ D}
    (hμ : ∀ e, IsCoCartesianEdge q e → IsInvertibleEdge (Edge.mk' (μ.app _ e)))
    {σ : D ⟶ X} (hσμ : AreNaturallyEquivalent (σ ≫ μ) (𝟙 D)) {h₁ h₂ : X ⊗ Δ[1] ⟶ X}
    (h₀ : ι₀ ≫ h₁ = ι₀ ≫ h₂) (h₁₁ : ι₁ ≫ h₁ = 𝟙 _) (h₂₁ : ι₁ ≫ h₂ = μ ≫ σ)
    (hc₁ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₁)))
    (hc₂ : ∀ v, IsCoCartesianEdge q (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h₂))) :
    IsLocalization μ {e | IsCoCartesianEdge q e} := by
  refine ⟨inferInstance, fun E hE => ?_⟩
  have := hE
  have hle : Subcomplex.range ((pre μ).app E) ≤
      InfinityCat.fullSubcomplex ((ihom X).obj E)
        (invertingFunctors {e | IsCoCartesianEdge q e} E) := by
    refine range_le_fullSubcomplex _ fun x => ?_
    rw [CatTransfer.mem_invertingFunctors_iff]
    intro e he
    rw [homVertexEquiv_symm_pre_app]
    exact isInvertibleEdge_of_edge_eq
      (f := (Edge.mk' (μ.app _ e)).map ((homVertexEquiv D E).symm x)) rfl
      ((hμ e he).map ((homVertexEquiv D E).symm x))
  refine ⟨Subcomplex.lift _ hle, Subcomplex.lift_ι _ _,
    (isEquivalence_invertingFunctors_pre hμ hσμ h₀ h₁₁ h₂₁ hc₁ hc₂).of_comp_right ?_⟩
  rw [← Category.assoc, Subcomplex.lift_ι, ← NatTrans.comp_app, ← pre_map]
  have h := natEquiv_pre_app (E := E) (areNaturallyEquivalent_iff_natEquiv.1 hσμ)
  rw [pre_id, NatTrans.id_app] at h
  exact (isEquivalence_of_isIso (𝟙 _)).of_areNaturallyEquivalent
    (areNaturallyEquivalent_iff_natEquiv.2 h).symm

end Localization

/-- **An extra degeneracy gives a localisation.**  For a coCartesian fibration with an extra
degeneracy, transport to the constant functor is a localisation of the shift at its coCartesian
edges, with transport from it as a section. -/
theorem exists_localization_shift {C : Type u} [Category.{0} C] {F : C ⥤ C} {X : SSet.{u}}
    {p : X ⟶ nerve C} (hp : IsCoCartesianFibration p) {z : C} (ω : F ⟶ (Functor.const C).obj z)
    (e : z ⟶ F.obj z) (he : e ≫ ω.app z = 𝟙 z) (ε : F ⟶ 𝟭 C) (δ : F ⟶ F ⋙ F)
    (hδ : ∀ c, δ.app c ≫ F.map (ε.app c) = 𝟙 (F.obj c))
    (hω : ∀ c, δ.app c ≫ F.map (ω.app c) = ω.app c ≫ e) :
    ∃ (μ : pullback p (nerveMap F) ⟶ fibre p (nerveEquiv.symm z))
      (h : pullback p (nerveMap F) ⊗ Δ[1] ⟶ X)
      (σ : (fibre p (nerveEquiv.symm z) : SSet.{u}) ⟶ pullback p (nerveMap F))
      (s : (fibre p (nerveEquiv.symm z) : SSet.{u}) ⊗ Δ[1] ⟶ X),
      (h ≫ p = pullback.snd p (nerveMap F) ▷ Δ[1] ≫ nerveHomotopy ω ∧
        (∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ h))) ∧
        ι₀ ≫ h = pullback.fst p (nerveMap F) ∧
        ι₁ ≫ h = μ ≫ (fibre p (nerveEquiv.symm z)).ι) ∧
      (s ≫ p = SSet.const (nerveEquiv.symm z) ▷ Δ[1] ≫ nerveHomotopy ((Functor.const C).map e) ∧
        (∀ v, IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const v) (𝟙 Δ[1]) ≫ s))) ∧
        ι₀ ≫ s = (fibre p (nerveEquiv.symm z)).ι ∧
        σ ≫ pullback.fst p (nerveMap F) = ι₁ ≫ s ∧
        σ ≫ pullback.snd p (nerveMap F) = SSet.const (nerveEquiv.symm z)) ∧
      IsLocalization μ {e | IsCoCartesianEdge (pullback.snd p (nerveMap F)) e} ∧
      AreNaturallyEquivalent (σ ≫ μ) (𝟙 _) := by
  have := hp.1
  have : Quasicategory (fibre p (nerveEquiv.symm z) : SSet.{u}) :=
    quasicategory_fibre p (nerveEquiv.symm z : ComposableArrows C 0)
  obtain ⟨μ, h, σ, s, ⟨hhp, hhc, hh₀, hh₁⟩, hsp, hsc, hs₀, hσ, hσb⟩ := hp.exists_transports ω e
  obtain ⟨k₁, k₂, hk, hk₁, hk₂, -, -, hk₁c, hk₂c⟩ := hp.exists_contraction_homotopies ε δ hδ hω
    hhp hhc hh₀ hh₁ hsp hsc hs₀ hσ hσb
  have hσμ := hp.areNaturallyEquivalent_section_transport he hhp hhc hh₀ hh₁ hsp hsc hs₀ hσ hσb
  exact ⟨μ, h, σ, s, ⟨hhp, hhc, hh₀, hh₁⟩, ⟨hsp, hsc, hs₀, hσ, hσb⟩,
    isLocalization_of_contraction (fun a ha => (isInvertibleEdge_iff_edge _).2
      (hp.isInvertibleEdge_transport hhc hh₀ hh₁ ha)) hσμ hk hk₁ hk₂ hk₁c hk₂c, hσμ⟩

end FurtherTheory.UnitBar
