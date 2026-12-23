import Canon.InfinityCat.TensorPairing.Proofs.UniversalArrows
import Canon.Lemmas.InfinityCat.Proofs.CocontinuousEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionMaps
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionUnique

/-!
# Universal arrows restricted to the fibre over an initial object

Let `τ` be a transformation with Cartesian components from a map into the fibre over a strongly
initial object to a map `s`.  An arrow from an object of the fibre to the start of a component is
universal as soon as its composite with the component is universal for `s`.

## Main results

* `LanglandsSpectral.isUniversalArrow_of_cartesian_comp`
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {A X S : SSet.{u}} [Quasicategory A] [Quasicategory X] [Quasicategory S] {p : X ⟶ S}
  [InnerFibration p] {s₀ : S _⦋0⦌} (hs₀ : IsStronglyInitial s₀)
  {U : X ⟶ (fibre p s₀ : SSet.{u})} {H : X ⊗ Δ[1] ⟶ X} (h₀ : ι₀ ≫ H = U ≫ (fibre p s₀).ι)
  (h₁ : ι₁ ≫ H = 𝟙 _) (hH : ∀ x, SSet.IsCartesianEdge p (homotopyTrace H x))
  {F : A ⟶ (fibre p s₀ : SSet.{u})} {s : A ⟶ X} {τ : A ⊗ Δ[1] ⟶ X}
  (τ₀ : ι₀ ≫ τ = F ≫ (fibre p s₀).ι) (τ₁ : ι₁ ≫ τ = s)
  (hτ : ∀ z, SSet.IsCartesianEdge p (homotopyTrace τ z))

include hs₀ h₀ h₁ hH τ₀ τ₁ hτ

/-- A universal arrow for `s` out of the fibre gives one for its restriction. -/
theorem exists_isUniversalArrow_restriction_fibre {v : (fibre p s₀ : SSet.{u}) _⦋0⦌} {a : A _⦋0⦌}
    {g : Edge ((fibre p s₀).ι.app _ v) (s.app _ a)} (hg : IsUniversalArrow s g) :
    ∃ η : Edge v (F.app _ a), IsUniversalArrow F η := by
  have := quasicategory_fibre p s₀
  let i := (fibre p s₀).ι
  have hU : IsUniversalArrow U (Edge.id (U.app _ (i.app _ v))) :=
    isUniversalArrow_id_of_isHomotopyEquivalence U
      (isHomotopyEquivalence_mapSpaceMap_coreflection hs₀ h₀ h₁ hH v)
  have hgU : IsUniversalArrow (s ≫ U) (d := a) (g.map U) :=
    IsUniversalArrow.comp_of_compStruct hU hg (Edge.CompStruct.idComp _)
  -- the fibre is fixed by the restriction
  have hfix : AreNaturallyEquivalent (𝟙 (fibre p s₀ : SSet.{u})) (i ≫ U) := by
    refine areNaturallyEquivalent_of_cartesian_coreflection hs₀ (h₁ := fst _ _ ≫ i)
      (h₂ := i ▷ Δ[1] ≫ H) ?_ ?_ ?_ (fun z => ?_) fun z => ?_
    · rw [ι₀_fst_assoc, Category.id_comp]
    · rw [ι₀_comp_assoc, h₀, Category.assoc]
    · rw [ι₁_fst_assoc, ι₁_comp_assoc, h₁, Category.comp_id]
    · have hz : homotopyTrace (fst _ _ ≫ i) z = (Edge.id (i.app _ z)).edge :=
        component_fst_comp i z
      rw [hz]
      exact isCartesianEdge_of_isInvertibleEdge inferInstance _ (isInvertibleEdge_id _)
    · rw [homotopyTrace_whiskerRight]
      exact hH _
  obtain ⟨L, L₀, L₁, hL⟩ := hfix
  let f : Edge v (U.app _ (i.app _ v)) := MapEdge.component L L₀ L₁ v
  let gU : Edge (U.app _ (i.app _ v)) ((s ≫ U).app _ a) := g.map U
  obtain ⟨η₁, hη₁⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk f.toTruncated ≫
    HomotopyCategory.homMk (V := (truncation 2).obj (fibre p s₀ : SSet.{u})) gU.toTruncated)
  have hu₁ : IsUniversalArrow (s ≫ U) η₁ :=
    hgU.comp_left (f := f) (e := gU) (isInvertibleEdge_of_edge_eq (f := Edge.mk' f.edge) rfl
      (hL v)) hη₁.symm
  -- the two restrictions agree
  have hrestr : AreNaturallyEquivalent (s ≫ U) F := by
    refine areNaturallyEquivalent_of_cartesian_coreflection hs₀ (h₁ := s ▷ Δ[1] ≫ H)
      (h₂ := τ) ?_ τ₀ ?_ (fun z => ?_) hτ
    · rw [ι₀_comp_assoc, h₀, Category.assoc]
    · rw [ι₁_comp_assoc, h₁, Category.comp_id, τ₁]
    · rw [homotopyTrace_whiskerRight]
      exact hH _
  obtain ⟨M, M₀, M₁, hM⟩ := hrestr
  obtain ⟨η, hη⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk η₁.toTruncated ≫
    HomotopyCategory.homMk (V := (truncation 2).obj (fibre p s₀ : SSet.{u}))
      (MapEdge.component M M₀ M₁ a).toTruncated)
  exact ⟨η, hu₁.of_isInvertibleTransformation M₀ M₁ hM rfl hη.symm⟩

/-- **An arrow into the fibre whose composite with a Cartesian component is universal is
universal.** -/
theorem isUniversalArrow_of_cartesian_comp {v : (fibre p s₀ : SSet.{u}) _⦋0⦌} {a : A _⦋0⦌}
    {g : Edge ((fibre p s₀).ι.app _ v) (s.app _ a)} (hg : IsUniversalArrow s g)
    {e : Edge v (F.app _ a)}
    (he : HomotopyCategory.homMk (e.map (fibre p s₀).ι).toTruncated ≫
      HomotopyCategory.homMk (MapEdge.component τ τ₀ τ₁ a).toTruncated =
        HomotopyCategory.homMk g.toTruncated) :
    IsUniversalArrow F e := by
  have := quasicategory_fibre p s₀
  obtain ⟨η, hη⟩ := exists_isUniversalArrow_restriction_fibre hs₀ h₀ h₁ hH τ₀ τ₁ hτ hg
  let i := (fibre p s₀).ι
  -- `e` factors through `η`
  obtain ⟨m', hm'⟩ := (hη.bijective_homMk a).2 (HomotopyCategory.homMk e.toTruncated)
  obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq m'
  -- and `η`, followed by the component, through `g`
  obtain ⟨n', hn'⟩ := (hg.bijective_homMk a).2 (HomotopyCategory.homMk (η.map i).toTruncated ≫
    HomotopyCategory.homMk (MapEdge.component τ τ₀ τ₁ a).toTruncated)
  obtain ⟨n, rfl⟩ := TwoCells.exists_homMk_eq n'
  let T := HomotopyCategory.homMk (MapEdge.component τ τ₀ τ₁ a).toTruncated
  have sq : ∀ l : Edge a a, T ≫ HomotopyCategory.homMk (l.map s).toTruncated =
      HomotopyCategory.homMk (l.map (F ≫ i)).toTruncated ≫ T :=
    fun l => homMk_component_square τ τ₀ τ₁ l
  have hm : HomotopyCategory.homMk (η.map i).toTruncated ≫
      HomotopyCategory.homMk (m.map (F ≫ i)).toTruncated =
        HomotopyCategory.homMk (e.map i).toTruncated :=
    ((mapHomotopyCategory ((truncation 2).map i)).map_comp _ _).symm.trans
      (congrArg (mapHomotopyCategory ((truncation 2).map i)).map hm')
  have hn : HomotopyCategory.homMk g.toTruncated ≫ HomotopyCategory.homMk (n.map s).toTruncated =
      HomotopyCategory.homMk (η.map i).toTruncated ≫ T := hn'
  obtain ⟨nm, hnm⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk n.toTruncated ≫ HomotopyCategory.homMk m.toTruncated)
  obtain ⟨mn, hmn⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk m.toTruncated ≫ HomotopyCategory.homMk n.toTruncated)
  have map_comp : ∀ {Y : SSet.{u}} [Quasicategory Y] (φ : A ⟶ Y) (l l' ll : Edge a a),
      HomotopyCategory.homMk ll.toTruncated =
        HomotopyCategory.homMk l.toTruncated ≫ HomotopyCategory.homMk l'.toTruncated →
      HomotopyCategory.homMk (ll.map φ).toTruncated =
        HomotopyCategory.homMk (l.map φ).toTruncated ≫
          HomotopyCategory.homMk (l'.map φ).toTruncated := fun φ l l' ll h =>
    (congrArg (mapHomotopyCategory ((truncation 2).map φ)).map h).trans
      ((mapHomotopyCategory ((truncation 2).map φ)).map_comp _ _)
  have hnm1 : HomotopyCategory.homMk nm.toTruncated = 𝟙 _ := by
    refine (hg.bijective_homMk a).1 ?_
    refine Eq.trans ?_ ((congrArg (HomotopyCategory.homMk g.toTruncated ≫ ·)
      ((mapHomotopyCategory ((truncation 2).map s)).map_id _)).trans (Category.comp_id _)).symm
    refine (congrArg (HomotopyCategory.homMk g.toTruncated ≫ ·)
      (map_comp s n m nm hnm)).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hn).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq m)).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T) hm).trans he)))))
  have hmn1 : HomotopyCategory.homMk mn.toTruncated = 𝟙 _ := by
    refine (hη.bijective_homMk a).1 ?_
    refine Eq.trans ?_ ((congrArg (HomotopyCategory.homMk η.toTruncated ≫ ·)
      ((mapHomotopyCategory ((truncation 2).map F)).map_id _)).trans (Category.comp_id _)).symm
    obtain ⟨w, hw⟩ := TwoCells.exists_homMk_eq (HomotopyCategory.homMk η.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj (fibre p s₀ : SSet.{u}))
        (mn.map F).toTruncated)
    refine hw.symm.trans ((overObjects.bijective_map_comp_of_isStronglyFinal
      (isStronglyFinal_pointOfEdge_fibre_point hs₀ (MapEdge.component τ τ₀ τ₁ a) (hτ a)) v).1 ?_)
    refine (congrArg (· ≫ T) ((congrArg (mapHomotopyCategory ((truncation 2).map i)).map hw).trans
      ((mapHomotopyCategory ((truncation 2).map i)).map_comp _ _))).trans ?_
    refine (congrArg (fun z => (HomotopyCategory.homMk (η.map i).toTruncated ≫ z) ≫ T)
      (map_comp (F ≫ i) m n mn hmn)).trans ?_
    exact (congrArg (· ≫ T) ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hm))).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (sq n).symm).trans
        ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) he).trans hn))))
  have : IsIso (HomotopyCategory.homMk m.toTruncated) :=
    ⟨HomotopyCategory.homMk n.toTruncated, hmn.symm.trans hmn1, hnm.symm.trans hnm1⟩
  exact hη.of_homMk_eq m hm'

end LanglandsSpectral

end
