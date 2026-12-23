import Canon.Lemmas.InfinityCat.CoCartesianQuasicategoryBase
import Canon.Lemmas.InfinityCat.FinalObjectsBijective
import Canon.Lemmas.InfinityCat.FreeModuleArrowsRestriction
import Canon.Lemmas.InfinityCat.SegalConservative

/-!
# Squares over final arrows

Let `ι : C ⟶ X` be a map of quasicategories.  Arrows from values of `ι` that induce bijections on
homotopy classes of maps out of every value determine their sources and the arrows between these:
two such squares over one arrow of `X` have the same top, up to invertible edges.

## Main results

* `LanglandsSpectral.exists_iso_of_final`, `LanglandsSpectral.isCoCartesianEdge_of_final_squares`.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory SSet InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace LanglandsSpectral

variable {C X : SSet.{u}} (ι : C ⟶ X)

/-- An arrow out of a value of `ι` through which all such arrows factor uniquely in the homotopy
category. -/
def IsHoFinal [Quasicategory X] {a : C _⦋0⦌} {x : X _⦋0⦌} (ε : Edge (ι.app _ a) x) : Prop :=
  ∀ z : C _⦋0⦌, Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj C) z ⟶
      HomotopyCategory.mk a =>
    (mapHomotopyCategory ((truncation 2).map ι)).map g ≫ HomotopyCategory.homMk ε.toTruncated

variable [Quasicategory C] [Quasicategory X]

/-- Two such arrows to one object differ by an isomorphism. -/
theorem exists_iso_of_final {a a' : C _⦋0⦌} {x : X _⦋0⦌} {ε : Edge (ι.app _ a) x}
    {ε' : Edge (ι.app _ a') x} (hε : IsHoFinal ι ε) (hε' : IsHoFinal ι ε') :
    ∃ s : Edge a a', IsIso (HomotopyCategory.homMk s.toTruncated) ∧
      HomotopyCategory.homMk (s.map ι).toTruncated ≫ HomotopyCategory.homMk ε'.toTruncated =
        HomotopyCategory.homMk ε.toTruncated := by
  obtain ⟨g, hg⟩ := (hε' a).2 (HomotopyCategory.homMk ε.toTruncated)
  obtain ⟨g', hg'⟩ := (hε a').2 (HomotopyCategory.homMk ε'.toTruncated)
  simp only at hg hg'
  obtain ⟨s, rfl⟩ := TwoCells.exists_homMk_eq g
  refine ⟨s, ⟨g', (hε a).1 ?_, (hε' a').1 ?_⟩, hg⟩
  · exact ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hg').trans hg))).trans
        ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm
  · exact ((congrArg (· ≫ _) (Functor.map_comp _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) hg).trans hg'))).trans
        ((congrArg (· ≫ _) (CategoryTheory.Functor.map_id _ _)).trans (Category.id_comp _)).symm

/-- Of two squares over one arrow, one has a coCartesian top if the other has. -/
theorem isCoCartesianEdge_of_final_squares {D : Type u} [Category.{0} D] {p : C ⟶ nerve D}
    (hp : InnerFibration p) {a b a' b' : C _⦋0⦌} {x y : X _⦋0⦌} {εa : Edge (ι.app _ a) x}
    {εb : Edge (ι.app _ b) y} {εa' : Edge (ι.app _ a') x} {εb' : Edge (ι.app _ b') y}
    (ha : IsHoFinal ι εa) (hb : IsHoFinal ι εb) (ha' : IsHoFinal ι εa') (hb' : IsHoFinal ι εb')
    (c : Edge a b) (c' : Edge a' b') (d : Edge x y)
    (sq : HomotopyCategory.homMk (c.map ι).toTruncated ≫ HomotopyCategory.homMk εb.toTruncated =
      HomotopyCategory.homMk εa.toTruncated ≫ HomotopyCategory.homMk d.toTruncated)
    (sq' : HomotopyCategory.homMk (c'.map ι).toTruncated ≫
        HomotopyCategory.homMk εb'.toTruncated =
      HomotopyCategory.homMk εa'.toTruncated ≫ HomotopyCategory.homMk d.toTruncated)
    (hc : IsCoCartesianEdge p c.edge) : IsCoCartesianEdge p c'.edge := by
  obtain ⟨s, hs, hs'⟩ := exists_iso_of_final ι ha' ha
  obtain ⟨t, ht, ht'⟩ := exists_iso_of_final ι hb hb'
  have key : HomotopyCategory.homMk c'.toTruncated =
      (HomotopyCategory.homMk s.toTruncated ≫ HomotopyCategory.homMk c.toTruncated) ≫
        HomotopyCategory.homMk t.toTruncated := by
    refine (hb' a').1 (sq'.trans ?_)
    simp only [Functor.map_comp]
    exact ((congrArg (· ≫ _) hs'.symm).trans ((Category.assoc _ _ _).trans
      ((congrArg (_ ≫ ·) (sq.symm.trans (congrArg (_ ≫ ·) ht'.symm))).trans
        ((Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans rfl)))))
  have hid : ∀ {v w : C _⦋0⦌} (e : Edge v w), IsIso (HomotopyCategory.homMk e.toTruncated) →
      IsCoCartesianEdge p e.edge := fun e he =>
    isCoCartesianEdge_of_isInvertibleEdge hp e ((SSet.isInvertibleEdge_iff_isIso_homMk e).2 he)
  obtain ⟨c₁, hc₁⟩ := TwoCells.exists_homMk_eq
    (HomotopyCategory.homMk (V := (truncation 2).obj C) s.toTruncated ≫
      HomotopyCategory.homMk (V := (truncation 2).obj C) c.toTruncated)
  exact IsCoCartesianEdge.comp_of_homMk_eq hp (f := c₁) (g := t) (by rw [hc₁, key])
    (IsCoCartesianEdge.comp_of_homMk_eq hp hc₁.symm (hid s hs) hc) (hid t ht)

end LanglandsSpectral
