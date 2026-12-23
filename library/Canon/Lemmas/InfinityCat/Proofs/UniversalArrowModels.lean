import Canon.InfinityCat.PresentableTensor.Proofs.UniversalArrow
import Canon.Lemmas.InfinityCat.HoEquivalence
import Canon.Lemmas.InfinityCat.Monadicity.UniversalArrowInvertible
import Canon.Lemmas.InfinityCat.MarkedDescent.Homotopy
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LocalCommas
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.StableSquares
import Canon.Lemmas.InfinityCat.UniversalArrowIso

/-!
# Universal arrows seen through two squares

A map `R : X ⟶ Y` lies over `G₀ : X₀ ⟶ Y₀` and over `G₁ : X₁ ⟶ Y₁`.  If the vertical maps to the
first are equivalences and one arrow `w ⟶ R x` gives universal arrows to both, then every arrow
out of an object with an equivalent image that gives a universal arrow to `G₀` gives one to `G₁`.
So a square of the base is stable as soon as it has one model over each object on the left.

## Main results

* `InfinityCat.IsUniversalAlong.of_model`: transfer from one square to the other.
* `InfinityCat.MarkedPair.isStableSquare_of_models`: the criterion for stable squares.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

variable {X Y X₀ Y₀ X₁ Y₁ C D : SSet.{u}}

/-- A universal arrow preceded by an isomorphism is universal. -/
theorem IsUniversalArrow.precomp_of_isIso [Quasicategory C] [Quasicategory D] {G : D ⟶ C}
    {c c' : C _⦋0⦌} {d : D _⦋0⦌} {e : Edge c' (G.app _ d)} (he : IsUniversalArrow G e)
    (h : Edge c c') [IsIso (HomotopyCategory.homMk h.toTruncated)] {e' : Edge c (G.app _ d)}
    (hcomp : HomotopyCategory.homMk h.toTruncated ≫ HomotopyCategory.homMk e.toTruncated =
      HomotopyCategory.homMk e'.toTruncated) : IsUniversalArrow G e' := by
  have h₁ : IsUniversalArrow (𝟙 C) (d := c') h :=
    (isUniversalArrow_id c).of_homMk_eq (d' := c') h
      ((congrArg (· ≫ _) (HomotopyCategory.homMk_id _)).trans (Category.id_comp _))
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff h e e').2 hcomp
  exact IsUniversalArrow.comp_of_compStruct (G := 𝟙 C) (H := G) (e₁ := h) (e₂ := e) h₁ he s

/-- Classes of the images of edges with one edge. -/
theorem homMk_comp_map_eq [Quasicategory C] {F F' : D ⟶ C} (hF : F = F') {u u' : C _⦋0⦌}
    {p p' : D _⦋0⦌} (g : Edge p p') (e₁ : Edge u (F.app _ p)) (e₂ : Edge u' (F.app _ p'))
    (e₁' : Edge u (F'.app _ p)) (e₂' : Edge u' (F'.app _ p')) (h₁ : e₁'.edge = e₁.edge)
    (h₂ : e₂'.edge = e₂.edge) (h : Edge u u') :
    (HomotopyCategory.homMk e₁.toTruncated ≫ HomotopyCategory.homMk (g.map F).toTruncated =
        HomotopyCategory.homMk h.toTruncated ≫ HomotopyCategory.homMk e₂.toTruncated) ↔
      HomotopyCategory.homMk e₁'.toTruncated ≫ HomotopyCategory.homMk (g.map F').toTruncated =
        HomotopyCategory.homMk h.toTruncated ≫ HomotopyCategory.homMk e₂'.toTruncated := by
  subst hF
  rw [Edge.ext h₁, Edge.ext h₂]

variable {R : X ⟶ Y} {G₀ : X₀ ⟶ Y₀} {G₁ : X₁ ⟶ Y₁} {a : X ⟶ X₀} {b : X ⟶ X₁} {c : Y ⟶ Y₀}
  {c' : Y ⟶ Y₁} [Quasicategory X] [Quasicategory Y] [Quasicategory X₀] [Quasicategory Y₀]
  [Quasicategory X₁] [Quasicategory Y₁]

/-- **Transfer of universality from a model.** -/
theorem IsUniversalAlong.of_model (ha : IsEquivalence a) (hc : IsEquivalence c)
    (h₀ : R ≫ c = a ≫ G₀) (h₁ : R ≫ c' = b ≫ G₁) {w v : Y _⦋0⦌} {x z : X _⦋0⦌}
    {m : Edge v (R.app _ z)} (hm₀ : IsUniversalAlong a c G₀ m) (hm₁ : IsUniversalAlong b c' G₁ m)
    {e : Edge w (R.app _ x)} (he : IsUniversalAlong a c G₀ e)
    (φ : hoObj (c.app _ w) ≅ hoObj (c.app _ v)) : IsUniversalAlong b c' G₁ e := by
  let Hc := Truncated.mapHomotopyCategory ((truncation 2).map c)
  let Ha := Truncated.mapHomotopyCategory ((truncation 2).map a)
  have : Hc.IsEquivalence := isEquivalence_hoFunctor_map hc
  have : Ha.IsEquivalence := isEquivalence_hoFunctor_map ha
  obtain ⟨m₀, hm₀, hum₀⟩ := hm₀
  obtain ⟨m₁, hm₁, hum₁⟩ := hm₁
  obtain ⟨e₀, he₀, hue₀⟩ := he
  -- the isomorphism of the sources
  obtain ⟨h', hh'⟩ := Hc.map_surjective (X := HomotopyCategory.mk (V := (truncation 2).obj Y) w)
    (Y := HomotopyCategory.mk v) φ.hom
  obtain ⟨h, rfl⟩ := TwoCells.exists_homMk_eq h'
  have hhc : HomotopyCategory.homMk (h.map c).toTruncated = φ.hom := hh'
  have hhci : IsIso (Hc.map (HomotopyCategory.homMk h.toTruncated)) := hh' ▸ φ.isIso_hom
  have : IsIso (HomotopyCategory.homMk h.toTruncated) := isIso_of_reflects_iso _ Hc
  have : IsIso (HomotopyCategory.homMk (h.map c).toTruncated) := hhc ▸ φ.isIso_hom
  -- the isomorphism of the targets
  obtain ⟨m₀', hm₀'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (h.map c).toTruncated ≫ HomotopyCategory.homMk m₀.toTruncated)
  obtain ⟨g₀, hg₀, hg₀'⟩ := hue₀.exists_iso (hum₀.precomp_of_isIso (h.map c) hm₀'.symm)
  obtain ⟨g', hg'⟩ := Ha.map_surjective (X := HomotopyCategory.mk (V := (truncation 2).obj X) x)
    (Y := HomotopyCategory.mk z) (HomotopyCategory.homMk g₀.toTruncated)
  obtain ⟨g, rfl⟩ := TwoCells.exists_homMk_eq g'
  have hgai : IsIso (Ha.map (HomotopyCategory.homMk g.toTruncated)) := hg' ▸ hg₀
  have : IsIso (HomotopyCategory.homMk g.toTruncated) := isIso_of_reflects_iso _ Ha
  -- the arrows agree up to these
  have key : HomotopyCategory.homMk e.toTruncated ≫ HomotopyCategory.homMk (g.map R).toTruncated =
      HomotopyCategory.homMk h.toTruncated ≫ HomotopyCategory.homMk m.toTruncated := by
    refine Hc.map_injective ?_
    refine (Hc.map_comp _ _).trans (Eq.trans ?_ (Hc.map_comp _ _).symm)
    refine (homMk_comp_map_eq h₀ g (e.map c) (m.map c) e₀ m₀ he₀ hm₀ (h.map c)).2 ?_
    refine Eq.trans ?_ (hg₀'.trans hm₀')
    exact congrArg (HomotopyCategory.homMk e₀.toTruncated ≫ ·)
      (congrArg (Truncated.mapHomotopyCategory ((truncation 2).map G₀)).map hg')
  -- the images under the second square
  let Hc' := Truncated.mapHomotopyCategory ((truncation 2).map c')
  let e₁ : Edge (c'.app _ w) (G₁.app _ (b.app _ x)) :=
    (e.map c').ofEq rfl (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ (op ⦋0⦌)) x)
  have key' := (homMk_comp_map_eq h₁ g (e.map c') (m.map c') e₁ m₁ rfl hm₁
    (h.map c')).1 ((Hc'.map_comp _ _).symm.trans ((congrArg Hc'.map key).trans (Hc'.map_comp _ _)))
  have : IsIso (HomotopyCategory.homMk (h.map c').toTruncated) :=
    Functor.map_isIso Hc' (HomotopyCategory.homMk h.toTruncated)
  obtain ⟨m₁', hm₁'⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (h.map c').toTruncated ≫ HomotopyCategory.homMk m₁.toTruncated)
  have hu := hum₁.precomp_of_isIso (h.map c') hm₁'.symm
  let Hb := Truncated.mapHomotopyCategory ((truncation 2).map b)
  let H₁ := Truncated.mapHomotopyCategory ((truncation 2).map G₁)
  have : IsIso (HomotopyCategory.homMk (g.map b).toTruncated) :=
    Functor.map_isIso Hb (HomotopyCategory.homMk g.toTruncated)
  obtain ⟨k, hk⟩ := TwoCells.exists_homMk_eq (inv (HomotopyCategory.homMk (g.map b).toTruncated))
  have : IsIso (HomotopyCategory.homMk k.toTruncated) := hk ▸ inferInstance
  refine ⟨e₁, rfl, hu.of_homMk_eq k ?_⟩
  refine (congrArg (· ≫ _) (hm₁'.trans key'.symm)).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)))
  refine (congrArg (fun r => _ ≫ H₁.map r) hk).trans ?_
  exact (H₁.map_comp _ _).symm.trans ((congrArg H₁.map (IsIso.hom_inv_id (HomotopyCategory.homMk (g.map b).toTruncated))).trans (H₁.map_id _))

namespace MarkedPair

variable {E S : SSet.{u}} {q : E ⟶ S} {u : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ S}

/-- **A square with enough models is stable.** -/
theorem isStableSquare_of_models [Quasicategory S] (hq : IsCoCartesianFibration q)
    (h₀ : Descends q u ι₀) (h₁ : Descends q (endIncl 1 (Δ[1] : SSet.{u}) ≫ u) edgeStart)
    (hm : ∀ m : (sectionsOver q (edgeEnd ≫ ι₀ ≫ u)) _⦋0⦌,
      ∃ (a : (sectionsOver q u) _⦋0⦌)
        (b : (sectionsOver q (endIncl 1 (Δ[1] : SSet.{u}) ≫ u)) _⦋0⦌)
        (e : Edge b ((restriction q (endIncl 1 (Δ[1] : SSet.{u})) rfl).app _ a)),
        IsUniversalLeft q u e ∧ IsUniversalRight q u e ∧
          Nonempty (hoObj m ≅ hoObj ((restriction q edgeStart
            ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) edgeStart_endIncl_one).trans
              (Category.assoc _ _ _)))).app _ b))) :
    IsStableSquare q u := fun {a b} e he => by
  have := fun {C : SSet.{u}} (v : C ⟶ S) => quasicategory_sectionsOver hq.1 v
  obtain ⟨a', b', e', hl, hr, ⟨φ⟩⟩ := hm ((restriction q edgeStart
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ u) edgeStart_endIncl_one).trans
      (Category.assoc _ _ _)))).app _ b)
  refine IsUniversalAlong.of_model h₀ ((descends_iff_isEquivalence _).1 h₁) ?_ ?_ hl hr he φ
  · exact (restriction_comp _ _).trans ((restriction_congr _ _ edgeStart_endIncl_one).trans
      (restriction_comp _ _).symm)
  · exact (restriction_comp _ _).trans ((restriction_congr _ _ edgeEnd_endIncl_one).trans
      (restriction_comp _ _).symm)

end MarkedPair

end InfinityCat
