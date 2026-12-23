/-
Cancellation of universal arrows.
-/
import Canon.Lemmas.FurtherTheory.AnimatedEquivalence.UniversalComposite
import Canon.Lemmas.InfinityCat.AdjunctionUnit
import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowTransport
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalPairs
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Cancellation of universal arrows

An arrow to a value of `H` is universal when its image under `G`, composed with an arrow that is
universal for `G`, is universal for `H ≫ G`.  An object that is initial over a functor has the
mapping spaces of its image.

## Main results

* `InfinityCat.IsUniversalArrow.of_comp_of_compStruct`: cancellation.
* `InfinityCat.IsUniversalArrow.precomp_of_isHomotopyEquivalence`.
* `InfinityCat.isHomotopyEquivalence_mapSpaceMap_of_isInitialOver`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapSpace

variable {B C D : SSet.{u}} [Quasicategory B] [Quasicategory C] [Quasicategory D]

/-- **Cancellation of universal arrows.** -/
theorem IsUniversalArrow.of_comp_of_compStruct {G : D ⟶ C} {H : B ⟶ D} {c : C _⦋0⦌} {d : D _⦋0⦌}
    {b : B _⦋0⦌} {e₁ : Edge c (G.app _ d)} {e₂ : Edge d (H.app _ b)}
    {e : Edge c ((H ≫ G).app _ b)} (h₁ : IsUniversalArrow G e₁) (h : IsUniversalArrow (H ≫ G) e)
    (s : Edge.CompStruct e₁ (e₂.map G) e) : IsUniversalArrow H e₂ := by
  intro y
  obtain ⟨φ₁, hφ₁, k₁⟩ := h₁ (H.app _ y)
  obtain ⟨φ₂, hφ₂⟩ := exists_isComparisonMap (G := H) e₂ y
  obtain ⟨φ, hφ, k⟩ := h y
  let M := SSet.mapSpace B b y
  -- the comparison maps compose
  have hG : edgeCls (e₂.map G) M ≫ imageCls (H ≫ G) (𝟙 _) = imageCls G φ₂ := by
    refine MapEdge.cls_comp_cls_map ((isComparisonMap_iff φ₂).1 hφ₂) G ?_ ?_ rfl _ _ _ _ _ _
    · rw [Category.assoc, SSet.yonedaEquiv_symm_comp]
      rfl
    · rw [Category.assoc]
  have h₁₂ : edgeCls e₁ M ≫ imageCls G φ₂ = MapSpace.cls (φ₂ ≫ φ₁) := by
    obtain ⟨σ, h₂, h₀, h₁⟩ := hφ₁
    refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨(φ₂ ▷ _) ≫ σ, ?_, ?_, ?_⟩
    · rw [whisker_exchange_assoc, h₂, whiskerRight_snd_assoc]
    · rw [whisker_exchange_assoc, h₀]
      simp only [family, Category.assoc]
    · rw [whisker_exchange_assoc, h₁]
      simp only [family, comp_whiskerRight, Category.assoc]
  have hs : edgeCls e₁ M ≫ edgeCls (e₂.map G) M = edgeCls e M := constCls_comp s
  have hc : MapSpace.cls (φ₂ ≫ φ₁) = MapSpace.cls φ := by
    refine h₁₂.symm.trans ((congrArg (edgeCls e₁ M ≫ ·) hG.symm).trans ?_)
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ imageCls (H ≫ G) (𝟙 M)) hs)).trans
      ((isComparisonMap_iff φ).1 hφ)
  have k₂ : InfinityFoundations.IsHomotopyEquivalence (φ₂ ≫ φ₁) := by
    obtain ⟨g, hg, hg'⟩ := (isHomotopyEquivalence_iff φ).1 k
    exact (isHomotopyEquivalence_iff _).2
      ⟨g, (cls_comp_eq hc g).trans hg, (comp_cls_eq hc g).trans hg'⟩
  exact ⟨φ₂, hφ₂, MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
    ((IsHomotopyEquivalence.isWeakEquivalence k₁).of_comp_right
      (IsHomotopyEquivalence.isWeakEquivalence k₂))⟩

/-- An arrow out of `c` that is universal for `K` at `H d` is universal for `H ≫ K` when `H` is an
equivalence on the mapping spaces out of `d`. -/
theorem IsUniversalArrow.precomp_of_isHomotopyEquivalence {H : B ⟶ D} {K : D ⟶ C} {c : C _⦋0⦌}
    {d : B _⦋0⦌}
    (hH : ∀ y : B _⦋0⦌, InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap H d y))
    {η : Edge c (K.app _ (H.app _ d))} (hη : IsUniversalArrow K η) :
    IsUniversalArrow (d := d) (H ≫ K) η := by
  intro y
  obtain ⟨φ, ⟨σ, h₂, h₀, h₁⟩, hφ⟩ := hη (H.app _ y)
  refine ⟨mapSpaceMap H d y ≫ φ, ⟨(mapSpaceMap H d y ▷ Δ[2]) ≫ σ, ?_, ?_, ?_⟩,
    MapSpace.isHomotopyEquivalence_of_isWeakEquivalence
      ((IsHomotopyEquivalence.isWeakEquivalence (hH y)).comp
        (IsHomotopyEquivalence.isWeakEquivalence hφ))⟩
  · rw [whisker_exchange_assoc, h₂, whiskerRight_snd_assoc]
    rfl
  · rw [whisker_exchange_assoc, h₀, ← Category.assoc, whiskerRight_mapSpaceMap_comp_eval,
      Category.assoc]
  · rw [whisker_exchange_assoc, h₁, ← Category.assoc, ← comp_whiskerRight]
    rfl

/-- **An object initial over a functor has the mapping spaces of its image.** -/
theorem isHomotopyEquivalence_mapSpaceMap_of_isInitialOver {q : B ⟶ D} {m : B _⦋0⦌}
    (hm : IsInitialOver q m) (y : B _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap q m y) := by
  have hid : IsUniversalArrow (𝟙 B) (Edge.id m : Edge m ((𝟙 B : B ⟶ B).app _ m)) := fun y => by
    refine ⟨𝟙 _, (isComparisonMap_iff _).2 ?_, (isHomotopyEquivalence_iff _).2
      ⟨𝟙 _, by rw [Category.comp_id], by rw [Category.comp_id]⟩⟩
    refine (congrArg (· ≫ _) (constCls_id _ _)).trans ((Category.id_comp _).trans ?_)
    simp only [imageCls, Category.comp_id]
    rfl
  have hu : IsUniversalArrow (𝟙 B ≫ q)
      (Edge.id (q.app _ m) : Edge (q.app _ m) ((𝟙 B ≫ q).app _ m)) :=
    hid.map_of_isInitialOver hm _ (congrArg Edge.edge (Edge.map_id m q)).symm
  refine hu.isHomotopyEquivalence (y := y) ((isComparisonMap_iff _).2 ?_)
  refine (congrArg (· ≫ _) (constCls_id _ _)).trans ((Category.id_comp _).trans ?_)
  refine congrArg Truncated.HomotopyCategory.homMk
    (Truncated.Edge.ext (congrArg TwoCells.funSimplex ?_))
  rw [MapSpace.family_id]
  exact (whiskerRight_mapSpaceMap_comp_eval q m y).symm

end InfinityCat
