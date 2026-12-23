import Canon.Lemmas.InfinityCat.CommaCylinder
import Canon.Lemmas.InfinityCat.LocalAlongExistence
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.GraphValues
import Canon.Lemmas.LanglandsSpectral.SL.SmallDiagramColimits
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Maps out of a left fibration with a small local part

Let `n : N ⟶ Q` lie over a base with pushouts, by left fibrations, and let `i : K ⟶ N` be a part
with fewer than `κ` cells along which left fibrations over `N ⊗ Q` are local at each vertex of
`Q`.  The mapping object of `N` into a left fibration `W` is a retract of the points of the
pushforward along the graph over diagrams on `N`, which are those over diagrams on `K`; these
commute with `κ`-filtered colimits as their values at the vertices do.

## Main results

* `LanglandsSpectral.isWeakEquivalence_start_mappingFibration_of_local`
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits
open SSet SSet.Eventual InfinityCat

noncomputable section

namespace LanglandsSpectral

/-- **Maps out of a left fibration with a small local part keep filtered colimits.** -/
theorem isWeakEquivalence_start_mappingFibration_of_local {Q A F K' : SSet.{u}} [Quasicategory Q]
    [Quasicategory A] {N₀ W : Over Q} [Quasicategory N₀.left]
    (hA : HasColimitsOfShape (pushout intervalZero.{u} intervalZero.{u}) A) {π : Q ⟶ A}
    (hπ : leftFibrations π) {q₀ : Q _⦋0⦌} (hq₀ : IsStronglyInitial q₀)
    (hn : leftFibrations (N₀.hom ≫ π)) (hW : leftFibrations W.hom)
    {κ : Cardinal.{w}} (hκ : κ.IsRegular) {i : K' ⟶ N₀.left} [Mono i]
    (hK' : HasCardinalLT (Σ n, K'.nonDegenerate n) κ)
    (hloc : ∀ (b : Q _⦋0⦌) (V : Over (N₀.left ⊗ Q)), leftFibrations V.hom →
      IsLocalAlong (diagramAt (𝟙 (N₀.left ⊗ Q)) i b) V)
    (hF : SSet.IsCardinalFiltered.{w} κ F) {f₀ : F _⦋0⦌} (hf₀ : IsStronglyInitial f₀)
    (hFA : HasColimitsOfShape F A)
    (hgood : ∀ (h : F ⊗ Δ[1] ⟶ N₀.left) (x : N₀.left _⦋0⦌),
      IsColimitCocone (h ≫ N₀.hom ≫ π) ((N₀.hom ≫ π).app _ x) →
        HigherCat.IsWeakEquivalence (pullback.fst
          (pullback.snd W.hom (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h ≫ N₀.hom)) ι₀))
    {h : F ⊗ Δ[1] ⟶ Q} {x : Q _⦋0⦌} (hh : IsColimitCocone h x) :
    HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (mappingFibration N₀ W).hom
      (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h)) ι₀) := by
  have := quasicategory_tensorObj N₀.left Q
  have : Quasicategory F := hF.1
  let G := graphPush N₀ W
  have hG : leftFibrations G.hom := endsPushforward.leftFibrations_hom
    (MorphismProperty.of_isPullback (P := leftHornInclusions.rlp)
      (IsPullback.of_hasPullback W.hom N₀.hom) hW)
  let ψ : N₀.left ⊗ Q ⟶ N₀.left ⊗ Q := 𝟙 _
  have hD : leftFibrations (diagramPoints ψ G).hom := leftFibrations_diagramPoints hG
  have hD' : leftFibrations (diagramPoints ((i ▷ Q) ≫ ψ) G).hom := leftFibrations_diagramPoints hG
  -- the values at the vertices of the small part
  have hpart : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd
      (diagramPoints ((i ▷ Q) ≫ ψ) G).hom (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h)) ι₀) := by
    refine isWeakEquivalence_start_diagramPoints hF hκ hG hK' hh.choose fun a => ?_
    refine (isWeakEquivalence_start_congr h ?_).2
      (isWeakEquivalence_start_graphPush hA hπ hq₀ hn hW hf₀ hFA hgood hh (i.app _ a))
    rw [Category.comp_id, lift_whiskerRight, const_comp]
  have hr : (MorphismProperty.monomorphisms SSet.{u}).rlp (diagramPointsRestrict ψ G i).left := by
    refine rlp_diagramPointsRestrict_of_restricts hG fun b => ?_
    rw [← isLocalAlong_iff_restricts _ hG]
    exact hloc b G hG
  have hgoodD : HigherCat.IsWeakEquivalence (pullback.fst (pullback.snd (diagramPoints ψ G).hom
      (snd (Δ[0] : SSet.{u}) F ▷ Δ[1] ≫ h)) ι₀) :=
    (isWeakEquivalence_start_iff_of_rlp hD hD' _ (Over.w (diagramPointsRestrict ψ G i)) hr _).2
      hpart
  obtain ⟨Φ, Ψ, hΦΨ⟩ := exists_retract_diagramPoints (N₀ := N₀) (W := W)
  refine (SSet.Ulift.isWeakEquivalence_iff_higherCat _).1
    (isWeakEquivalence_fst_of_retract_over (IsPullback.of_hasPullback _ _)
    (IsPullback.of_hasPullback _ _) ι₀ Φ.left (Over.w Φ) Ψ.left (Over.w Ψ) (fst _ _)
    (by rw [ι₀_fst, ← Over.comp_left, hΦΨ]; rfl) (ι₁_fst _) rfl
    ((SSet.Ulift.isWeakEquivalence_iff_higherCat _).2 hgoodD))

end LanglandsSpectral

end
