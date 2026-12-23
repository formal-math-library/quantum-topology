import Canon.Lemmas.InfinityCat.Filtered.ConstantEnd
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence

/-!
# Comparing the values of left fibrations at a filtered colimit

Let `φ` be a map of left fibrations over `S`, and let both take a cocone on a weakly contractible
diagram to a colimit, in the sense that the values over the diagram are weakly equivalent to those
over the whole cocone. If `φ` is a weak equivalence over every vertex of the diagram, it is one
over the apex.

## Main results

* `SSet.leftFibrations.isWeakEquivalence_of_fibres`: fibrewise weak equivalences are weak
  equivalences of the totals.
* `SSet.Eventual.isWeakEquivalence_fibre_apex`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {Y Y' S : SSet.{u}} {p : Y ⟶ S} {p' : Y' ⟶ S}

/-- The map of fibres over a point induced by a map over the base. -/
noncomputable abbrev pullbackFibreMap (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) {T : SSet.{u}} (c : T ⟶ S) :
    pullback p c ⟶ pullback p' c :=
  pullback.map p c p' c φ (𝟙 _) (𝟙 _) ((Category.comp_id _).trans hφ.symm)
    ((Category.comp_id _).trans (Category.id_comp _).symm)

/-- The map of fibres lies over the map. -/
@[reassoc]
theorem pullbackFibreMap_fst (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) {T : SSet.{u}} (c : T ⟶ S) :
    pullbackFibreMap φ hφ c ≫ pullback.fst p' c = pullback.fst p c ≫ φ :=
  pullback.lift_fst _ _ _

/-- The map of fibres lies over the point. -/
@[reassoc]
theorem pullbackFibreMap_snd (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) {T : SSet.{u}} (c : T ⟶ S) :
    pullbackFibreMap φ hφ c ≫ pullback.snd p' c = pullback.snd p c :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- A map of left fibrations that is a weak equivalence on every fibre is a weak equivalence. -/
theorem leftFibrations.isWeakEquivalence_of_fibres (hp : leftFibrations p)
    (hp' : leftFibrations p') (φ : Y ⟶ Y') (hφ : φ ≫ p' = p)
    (h : ∀ b : S _⦋0⦌, HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (const (X := Δ[0]) b))) :
    HigherCat.IsWeakEquivalence φ := by
  obtain ⟨g, -, ⟨Φ, hΦ₀, hΦ₁, -⟩, Ψ, hΨ₀, hΨ₁, -⟩ := hp.exists_inverse_over hp' φ hφ h
  refine HigherCat.isWeakEquivalence_of_homotopyInverse φ g ?_ ?_
  · exact HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk Φ hΦ₀ hΦ₁ (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))
  · exact (HigherCat.HomotopyClass.mk_eq_of_homotopy
      (RelativeMorphism.Homotopy.mk Ψ hΨ₀ hΨ₁ (by ext n ⟨⟨x, hx⟩, _⟩; exact hx.elim))).symm

namespace Eventual

variable {K : SSet.{u}} {h₀ : ((Δ[0] : SSet.{u}) ⊗ K) ⊗ Δ[1] ⟶ S} {x : S _⦋0⦌}

/-- **Comparison at the apex.**  A map of left fibrations that take a cocone to a colimit and
agree on the diagram agree at the apex. -/
theorem isWeakEquivalence_fibre_apex (hp : leftFibrations p) (hp' : leftFibrations p')
    (φ : Y ⟶ Y') (hφ : φ ≫ p' = p) (hx : ι₁ ≫ h₀ = const x)
    (hK : HigherCat.IsWeakEquivalence (toUnit K)) (k : K _⦋0⦌)
    (hw : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p h₀) ι₀))
    (hw' : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd p' h₀) ι₀))
    (hfib : ∀ t : ((Δ[0] : SSet.{u}) ⊗ K) _⦋0⦌,
      HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (const (X := Δ[0]) t ≫ ι₀ ≫ h₀))) :
    HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ (const (X := Δ[0]) x)) := by
  let c : (Δ[0] : SSet.{u}) ⟶ S := const x
  have hz : leftFibrations (pullback.snd p h₀) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p h₀) hp
  have hz' : leftFibrations (pullback.snd p' h₀) := MorphismProperty.of_isPullback
    (P := leftHornInclusions.rlp) (IsPullback.of_hasPullback p' h₀) hp'
  let Φ := pullbackFibreMap φ hφ h₀
  have hΦ : Φ ≫ pullback.snd p' h₀ = pullback.snd p h₀ := pullbackFibreMap_snd φ hφ h₀
  -- over the diagram the map is a weak equivalence
  have h₀' : HigherCat.IsWeakEquivalence (pullbackFibreMap Φ hΦ ι₀) := by
    refine leftFibrations.isWeakEquivalence_of_fibres (p := pullback.snd _ _)
      (p' := pullback.snd _ _)
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ ι₀) hz)
      (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
        (IsPullback.of_hasPullback _ ι₀) hz') _ (pullbackFibreMap_snd Φ hΦ ι₀) fun t => ?_
    let ct : (Δ[0] : SSet.{u}) ⟶ (Δ[0] : SSet.{u}) ⊗ K := const t
    let sq := (IsPullback.of_hasPullback (pullback.snd (pullback.snd p h₀) ι₀) ct).paste_horiz
      ((IsPullback.of_hasPullback (pullback.snd p h₀) ι₀).paste_horiz
        (IsPullback.of_hasPullback p h₀))
    let sq' := (IsPullback.of_hasPullback (pullback.snd (pullback.snd p' h₀) ι₀) ct).paste_horiz
      ((IsPullback.of_hasPullback (pullback.snd p' h₀) ι₀).paste_horiz
        (IsPullback.of_hasPullback p' h₀))
    have e : pullbackFibreMap (pullbackFibreMap Φ hΦ ι₀) (pullbackFibreMap_snd Φ hΦ ι₀) ct =
        sq.isoPullback.hom ≫ pullbackFibreMap φ hφ (ct ≫ ι₀ ≫ h₀) ≫ sq'.isoPullback.inv := by
      rw [← Category.assoc, Iso.eq_comp_inv]
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, pullbackFibreMap_fst, sq'.isoPullback_hom_fst,
          sq.isoPullback_hom_fst_assoc, pullbackFibreMap_fst_assoc, pullbackFibreMap_fst_assoc]
        simp only [Φ, pullbackFibreMap_fst, Category.assoc]
      · rw [Category.assoc, Category.assoc, pullbackFibreMap_snd, sq'.isoPullback_hom_snd,
          sq.isoPullback_hom_snd, pullbackFibreMap_snd]
    rw [e]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((hfib t).comp (HigherCat.isWeakEquivalence_of_isIso _))
  have hΦw : HigherCat.IsWeakEquivalence Φ := by
    refine hw.of_comp_left ?_
    rw [show pullback.fst _ _ ≫ Φ = pullbackFibreMap Φ hΦ ι₀ ≫ pullback.fst _ _ from
      (pullback.lift_fst _ _ _).symm]
    exact h₀'.comp hw'
  -- hence so is it at the apex
  have hc : ι₁ ≫ h₀ = fst _ _ ≫ c := by rw [hx, comp_const]
  have hB : HigherCat.IsWeakEquivalence (pullbackFibreMap φ hφ c ▷ K) := by
    refine (isWeakEquivalence_end hz' (isPullback_constEnd p' hc)).of_comp_right ?_
    rw [show pullbackFibreMap φ hφ c ▷ K ≫ constEnd p' hc = constEnd p hc ≫ Φ by
      apply pullback.hom_ext
      · rw [Category.assoc, Category.assoc, constEnd_fst, pullbackFibreMap_fst,
          whiskerRight_fst_assoc, pullbackFibreMap_fst, constEnd_fst_assoc]
      · rw [Category.assoc, Category.assoc, (isPullback_constEnd p' hc).w, pullbackFibreMap_snd,
          (isPullback_constEnd p hc).w, ← comp_whiskerRight_assoc, pullbackFibreMap_snd]]
    exact (isWeakEquivalence_end hz (isPullback_constEnd p hc)).comp hΦw
  refine (isWeakEquivalence_fst_of_contractible (pullback p c) hK k).of_comp_left ?_
  rw [← whiskerRight_fst]
  exact hB.comp (isWeakEquivalence_fst_of_contractible _ hK k)

end Eventual

end SSet
