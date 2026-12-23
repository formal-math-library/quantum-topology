import Canon.Lemmas.InfinityCat.CatTransfer.OverEquivalence
import Canon.Lemmas.InfinityCat.CoCartesianBaseEquivalence
import Canon.Lemmas.InfinityCat.Corepresenting
import Canon.Lemmas.InfinityCat.EquivalenceOverBase
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.MarkedFamilies
import Canon.Lemmas.InfinityCat.Straightening.Edges
import Canon.Lemmas.InfinityCat.Straightening.HomotopyEdges

/-!
# Transport of marked families

Marked families are functorial in maps of fibrations preserving coCartesian edges.  An equivalence
of coCartesian fibrations over an equivalence of their bases gives an equivalence of marked
families over every equivalence of the parameters.

## Main results

* `InfinityCat.areNaturallyEquivalent_markedFamilies`: maps to marked families with equivalent
  families are equivalent.
* `InfinityCat.exists_isEquivalence_markedFamilies`: the transport.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

variable {X X' S S' D D' L T : SSet.{u}} {q : X ⟶ S} {q' : X' ⟶ S'} {χ : D ⟶ S} {χ' : D' ⟶ S'}

/-- A map of fibrations preserving coCartesian edges acts on marked families. -/
theorem exists_markedFamilies_map (φ : X ⟶ X') {τ : S ⟶ S'} {c : D ⟶ D'}
    (w : φ ≫ q' = q ≫ τ) (hc : c ≫ χ' = χ ≫ τ)
    (hφ : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge q' (φ.app _ e)) (T : SSet.{u}) :
    ∃ Φ : (markedFamilies q χ T : SSet.{u}) ⟶ markedFamilies q' χ' T,
      markedFamiliesMap Φ = markedFamiliesMap (𝟙 _) ≫ φ ∧
        Φ ≫ markedFamiliesProj q' χ' T = markedFamiliesProj q χ T ≫ c :=
  exists_hom_markedFamilies _ _ (by
    rw [Category.assoc, w, ← Category.assoc, markedFamiliesMap_comp, Category.id_comp]
    simp only [Category.assoc, hc])
    fun t e => hφ _ (isCoCartesianEdge_markedFamiliesMap (𝟙 _) t e)

/-- The family of a composite with a map of marked families. -/
theorem markedFamiliesMap_comp_map {φ : X ⟶ X'}
    {Φ : (markedFamilies q χ T : SSet.{u}) ⟶ markedFamilies q' χ' T}
    (hΦ : markedFamiliesMap Φ = markedFamiliesMap (𝟙 _) ≫ φ)
    (h : L ⟶ (markedFamilies q χ T : SSet.{u})) :
    markedFamiliesMap (h ≫ Φ) = markedFamiliesMap h ≫ φ := by
  rw [markedFamiliesMap_whiskerLeft, hΦ, ← Category.assoc, ← markedFamiliesMap_whiskerLeft,
    Category.comp_id]

/-- Marked families of a base change are the base change of the marked families. -/
theorem isPullback_markedFamilies_map {φ : X ⟶ X'} {τ : S ⟶ S'} {c : D ⟶ D'}
    (sq : IsPullback φ q q' τ) (hc : c ≫ χ' = χ ≫ τ)
    {Φ : (markedFamilies q χ T : SSet.{u}) ⟶ markedFamilies q' χ' T}
    (hΦ : markedFamiliesMap Φ = markedFamiliesMap (𝟙 _) ≫ φ)
    (hΦp : Φ ≫ markedFamiliesProj q' χ' T = markedFamiliesProj q χ T ≫ c) :
    IsPullback Φ (markedFamiliesProj q χ T) (markedFamiliesProj q' χ' T) c := by
  have key : ∀ s : PullbackCone (markedFamiliesProj q' χ' T) c,
      ∃ h : s.pt ⟶ (markedFamilies q χ T : SSet.{u}),
        h ≫ Φ = s.fst ∧ h ≫ markedFamiliesProj q χ T = s.snd := fun s => by
    have hw : markedFamiliesMap s.fst ≫ q' = (snd T s.pt ≫ s.snd ≫ χ) ≫ τ := by
      rw [markedFamiliesMap_comp, s.condition]
      simp only [Category.assoc, hc]
    obtain ⟨h, h₁, h₂⟩ := exists_hom_markedFamilies (q := q) (χ := χ) (sq.lift _ _ hw) s.snd
      (sq.lift_snd _ _ _) fun t e => IsCoCartesianEdge.of_isPullback sq (by
        refine (congrArg (IsCoCartesianEdge q') ?_).mp (isCoCartesianEdge_markedFamiliesMap s.fst t e)
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app (sq.lift_fst _ _ hw) _) _).symm)
    refine ⟨h, markedFamilies_hom_ext ?_ ?_, h₂⟩
    · rw [markedFamiliesMap_comp_map hΦ, h₁, sq.lift_fst]
    · rw [Category.assoc, hΦp, ← Category.assoc, h₂, s.condition]
  choose h h₁ h₂ using key
  refine ⟨⟨hΦp⟩, ⟨PullbackCone.IsLimit.mk _ h h₁ h₂ fun s m m₁ m₂ => ?_⟩⟩
  refine markedFamilies_hom_ext (sq.hom_ext ?_ ?_) (m₂.trans (h₂ s).symm)
  · rw [← markedFamiliesMap_comp_map hΦ, m₁, ← h₁, markedFamiliesMap_comp_map hΦ]
  · rw [markedFamiliesMap_comp, markedFamiliesMap_comp, m₂, h₂]

/-- Maps to the marked families with the same projection and families naturally equivalent over
the base are naturally equivalent. -/
theorem areNaturallyEquivalent_markedFamilies [Quasicategory S] [Quasicategory D]
    (hq : IsCoCartesianFibration q) {a b : L ⟶ (markedFamilies q χ T : SSet.{u})}
    (h : AreNaturallyEquivalentOver q (markedFamiliesMap a) (markedFamiliesMap b))
    (hab : a ≫ markedFamiliesProj q χ T = b ≫ markedFamiliesProj q χ T) :
    AreNaturallyEquivalent a b := by
  obtain ⟨H, hH, h₀, h₁⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 h
  obtain ⟨K, hK, hKp⟩ := exists_hom_markedFamilies (q := q) (χ := χ)
    ((α_ T L Δ[1]).inv ≫ H) (fst L Δ[1] ≫ a ≫ markedFamiliesProj q χ T) (by
      rw [Category.assoc, hH.comp_eq, markedFamiliesMap_comp]
      exact SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
    fun t e => hH.isCoCartesianEdge_app hq (T.σ 0 t, e.1)
      (h₀.symm ▸ isCoCartesianEdge_markedFamiliesMap a t e.1) e.2
  refine SSet.leftFibrations.areNaturallyEquivalent_of_homotopy
    (leftFibrations_markedFamiliesProj hq χ T) K hKp
    (markedFamilies_hom_ext ?_ ?_) (markedFamilies_hom_ext ?_ ?_)
  · rw [markedFamiliesMap_whiskerLeft, hK, ← h₀, ← Category.assoc]
    exact congrArg (· ≫ H) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · rw [Category.assoc, hKp, ι₀_fst_assoc]
  · rw [markedFamiliesMap_whiskerLeft, hK, ← h₁, ← Category.assoc]
    exact congrArg (· ≫ H) (SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun _ => rfl)
  · rw [Category.assoc, hKp, ι₁_fst_assoc, hab]

/-- An equivalence over the base of coCartesian fibrations is an equivalence of marked families. -/
theorem exists_isEquivalence_markedFamilies_over [Quasicategory S] [Quasicategory D] {p : X' ⟶ S}
    (hp : IsCoCartesianFibration p) (hq : IsCoCartesianFibration q) {e : X' ⟶ X}
    (he : IsEquivalenceOver p q e) (χ : D ⟶ S) (T : SSet.{u}) :
    ∃ Φ : (markedFamilies p χ T : SSet.{u}) ⟶ markedFamilies q χ T, IsEquivalence Φ ∧
      markedFamiliesMap Φ = markedFamiliesMap (𝟙 _) ≫ e ∧
        Φ ≫ markedFamiliesProj q χ T = markedFamiliesProj p χ T := by
  obtain ⟨hep, hec, g, hgp, hgc, hX, hY⟩ := CatTransfer.exists_inverse_preserving hp hq he
  obtain ⟨Φ, hΦ, hΦp⟩ := exists_markedFamilies_map (χ := χ) (χ' := χ) (c := 𝟙 D) e
    (τ := 𝟙 S) (by rw [Category.comp_id, hep]) (by rw [Category.comp_id, Category.id_comp]) hec T
  obtain ⟨Ψ, hΨ, hΨp⟩ := exists_markedFamilies_map (χ := χ) (χ' := χ) (c := 𝟙 D) g
    (τ := 𝟙 S) (by rw [Category.comp_id, hgp]) (by rw [Category.comp_id, Category.id_comp]) hgc T
  rw [Category.comp_id] at hΦp hΨp
  have hP := (leftFibrations_markedFamiliesProj hp χ T).innerFibration
  have hQ := (leftFibrations_markedFamiliesProj hq χ T).innerFibration
  refine ⟨Φ, ⟨quasicategory_of_innerFibration (markedFamiliesProj p χ T),
    quasicategory_of_innerFibration (markedFamiliesProj q χ T), Ψ, ?_, ?_⟩, hΦ, hΦp⟩
  · refine areNaturallyEquivalent_markedFamilies hp ?_ ?_
    · rw [markedFamiliesMap_comp_map hΨ, hΦ, Category.assoc]
      have := CatTransfer.areNaturallyEquivalentOver_comp_left
        (markedFamiliesMap (𝟙 (markedFamilies p χ T : SSet.{u}))) hX
      rwa [Category.comp_id] at this
    · rw [Category.id_comp, Category.assoc, hΨp, hΦp]
  · refine areNaturallyEquivalent_markedFamilies hq ?_ ?_
    · rw [markedFamiliesMap_comp_map hΦ, hΨ, Category.assoc]
      have := CatTransfer.areNaturallyEquivalentOver_comp_left
        (markedFamiliesMap (𝟙 (markedFamilies q χ T : SSet.{u}))) hY
      rwa [Category.comp_id] at this
    · rw [Category.id_comp, Category.assoc, hΦp, hΨp]

/-- **Transport of marked families**: an equivalence of coCartesian fibrations over an equivalence
of their bases gives an equivalence of marked families over an equivalence of the parameters. -/
theorem exists_isEquivalence_markedFamilies {τ : S ⟶ S'} {j : X ⟶ X'}
    (hq : IsCoCartesianFibration q) (hq' : IsCoCartesianFibration q') (hτ : IsEquivalence τ)
    (hj : IsEquivalence j) (w : j ≫ q' = q ≫ τ) {c : D ⟶ D'} (hc : IsEquivalence c)
    (hcc : c ≫ χ' = χ ≫ τ) (T : SSet.{u}) :
    ∃ Φ : (markedFamilies q χ T : SSet.{u}) ⟶ markedFamilies q' χ' T, IsEquivalence Φ ∧
      markedFamiliesMap Φ = markedFamiliesMap (𝟙 _) ≫ j ∧
        Φ ≫ markedFamiliesProj q' χ' T = markedFamiliesProj q χ T ≫ c := by
  obtain ⟨hS, hS', τ', -, h₂⟩ := id hτ
  obtain ⟨hD, hD', c', -, hc₂⟩ := id hc
  let sq := IsPullback.of_hasPullback q' τ
  have hθ := (hq'.exists_isEquivalence_lift_of_isPullback sq hτ h₂.symm).1
  have hr := hq'.of_isPullback sq
  obtain ⟨F, hFθ, hFp⟩ : ∃ F, F ≫ pullback.fst q' τ = j ∧ F ≫ pullback.snd q' τ = q :=
    ⟨sq.lift j q w, sq.lift_fst _ _ _, sq.lift_snd _ _ _⟩
  have hF := (IsEquivalence.of_comp_right hθ (hFθ.symm ▸ hj)).isEquivalenceOver hq hr hFp
  obtain ⟨Φ₁, hΦ₁, hΦ₁m, hΦ₁p⟩ := exists_isEquivalence_markedFamilies_over hq hr hF χ T
  obtain ⟨Φ₂, hΦ₂m, hΦ₂p⟩ := exists_markedFamilies_map (χ := χ) (χ' := χ') (pullback.fst q' τ)
    sq.w hcc (fun e he => (Straightening.isCoCartesianEdge_app_iff_of_isPullback hq' sq e).2 he) T
  have hΦ₂ := ((SSet.leftFibrations.isCoCartesianFibration
    (leftFibrations_markedFamiliesProj hq' χ' T)).exists_isEquivalence_lift_of_isPullback
      (isPullback_markedFamilies_map sq hcc hΦ₂m hΦ₂p) hc hc₂.symm).1
  refine ⟨Φ₁ ≫ Φ₂, hΦ₁.comp hΦ₂, ?_, ?_⟩
  · rw [markedFamiliesMap_comp_map hΦ₂m, hΦ₁m, Category.assoc, hFθ]
  · rw [Category.assoc, hΦ₂p, ← Category.assoc, hΦ₁p]

end InfinityCat
