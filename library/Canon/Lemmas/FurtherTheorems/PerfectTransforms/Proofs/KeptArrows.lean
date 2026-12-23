import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.InfinityCat.HomotopyCategoryAdjunction
import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowStable
import Canon.Lemmas.InfinityCat.UniversalArrowHomotopyClasses

/-!
# Strict squares of adjunctions keep universal arrows

Let `J : D ⟶ C` and `J' : D' ⟶ C'` commute with left adjoints `D ⟶ D'` and `C ⟶ C'`, with their
right adjoints and with the counits.  If `J'` has universal arrows, the square carries universal
arrows to `J` to universal arrows to `J'`.

## Main results

* `FurtherTheorems.PerfectTransforms.keepsUniversalArrows_of_adjunctions`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite InfinityCat
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

namespace FurtherTheorems.PerfectTransforms

/-- Universal arrows out of one object differ by an isomorphism. -/
theorem exists_isIso_of_isUniversalArrowTo {C D : Type*} [Category* C] [Category* D] {G : D ⥤ C}
    {M : C} {N N' : D} {η : M ⟶ G.obj N} {η' : M ⟶ G.obj N'} (hη : G.IsUniversalArrowTo η)
    (hη' : G.IsUniversalArrowTo η') : ∃ i : N ⟶ N', IsIso i ∧ η ≫ G.map i = η' := by
  obtain ⟨i, hi : η ≫ G.map i = η'⟩ := (hη N').2 η'
  obtain ⟨j, hj : η' ≫ G.map j = η⟩ := (hη' N).2 η
  exact ⟨i, ⟨j, (hη N).1 (by simp [reassoc_of% hi, hj]),
    (hη' N').1 (by simp [reassoc_of% hj, hi])⟩, hi⟩

/-- An arrow that is universal for the homotopy categories is universal if some universal arrow
exists. -/
theorem isUniversalArrow_of_isUniversalArrowTo {C D : SSet.{u}} [Quasicategory C] [Quasicategory D]
    {J : D ⟶ C} {c : C _⦋0⦌} {d d' : D _⦋0⦌} {u : Edge c (J.app _ d)} (hu : IsUniversalArrow J u)
    {a : Edge c (J.app _ d')}
    (ha : (mapHomotopyCategory ((truncation 2).map J)).IsUniversalArrowTo
      (N := HomotopyCategory.mk d') (HomotopyCategory.homMk a.toTruncated)) :
    IsUniversalArrow J a := by
  have hu' : (mapHomotopyCategory ((truncation 2).map J)).IsUniversalArrowTo
      (N := HomotopyCategory.mk d) (HomotopyCategory.homMk u.toTruncated) := fun W => by
    obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective W
    exact hu.bijective_homMk y
  obtain ⟨i, _, hi⟩ := exists_isIso_of_isUniversalArrowTo hu' ha
  obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq i
  exact hu.of_homMk_eq γ hi

/-- Composites of three edges agree if the edges do. -/
theorem homMk_comp_congr {X : SSet.{u}} {p q r s q' r' : X _⦋0⦌} {a : Edge p q} {b : Edge q r}
    {c : Edge r s} {a' : Edge p q'} {b' : Edge q' r'} {c' : Edge r' s} (ha : a.edge = a'.edge)
    (hb : b.edge = b'.edge) (hc : c.edge = c'.edge) :
    HomotopyCategory.homMk a.toTruncated ≫ HomotopyCategory.homMk b.toTruncated ≫
        HomotopyCategory.homMk c.toTruncated =
      HomotopyCategory.homMk a'.toTruncated ≫ HomotopyCategory.homMk b'.toTruncated ≫
        HomotopyCategory.homMk c'.toTruncated := by
  obtain rfl : q = q' := a.tgt_eq.symm.trans ((congrArg _ ha).trans a'.tgt_eq)
  obtain rfl : r = r' := b.tgt_eq.symm.trans ((congrArg _ hb).trans b'.tgt_eq)
  obtain rfl := Edge.ext ha
  obtain rfl := Edge.ext hb
  obtain rfl := Edge.ext hc
  rfl

/-- Transposition along an arrow depends only on its edge. -/
theorem bijective_transpose_congr {X Y : SSet.{u}} {P : X ⟶ Y} {x x' : X _⦋0⦌} {z z' : Y _⦋0⦌}
    {c : Edge (P.app _ x) z} {c' : Edge (P.app _ x') z'} (hx : x = x') (hz : z = z')
    (hc : c.edge = c'.edge) {a : X _⦋0⦌}
    (h : Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj X) a ⟶
        HomotopyCategory.mk x =>
      (mapHomotopyCategory ((truncation 2).map P)).map g ≫ HomotopyCategory.homMk c.toTruncated) :
    Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj X) a ⟶
        HomotopyCategory.mk x' =>
      (mapHomotopyCategory ((truncation 2).map P)).map g ≫
        HomotopyCategory.homMk c'.toTruncated := by
  subst hx hz
  obtain rfl := Edge.ext hc
  exact h

/-- Transposition along the counit of an adjunction. -/
theorem bijective_transpose_counit {X Y : SSet.QCat.{u}} {P : X ⟶ Y} {P' : Y ⟶ X}
    (adj : InfinityCat.Adjunction P P') (a : X.obj _⦋0⦌) (y : Y.obj _⦋0⦌) :
    Function.Bijective fun g : HomotopyCategory.mk (V := (truncation 2).obj X.obj) a ⟶
        HomotopyCategory.mk (P'.hom.app _ y) =>
      (mapHomotopyCategory ((truncation 2).map P.hom)).map g ≫ HomotopyCategory.homMk
        (TwoCells.componentEdge (f := P' ≫ P) (g := 𝟙 Y) adj.counit adj.ι₀_counit adj.ι₁_counit
          y).toTruncated := by
  exact (congrArg Function.Bijective (funext fun g =>
    adj.homotopyCategoryAdjunction.homEquiv_counit (HomotopyCategory.mk a) (HomotopyCategory.mk y)
      g)).mp (Equiv.bijective _)

variable {C C' D D' : SSet.QCat.{u}} {J : D.obj ⟶ C.obj} {J' : D'.obj ⟶ C'.obj} {P : C ⟶ C'}
  {P' : C' ⟶ C} {Q : D ⟶ D'} {Q' : D' ⟶ D} (adjP : InfinityCat.Adjunction P P')
  (adjQ : InfinityCat.Adjunction Q Q')

/-- **Strict squares of adjunctions keep universal arrows.** -/
theorem keepsUniversalArrows_of_adjunctions (h : J ≫ P.hom = Q.hom ≫ J')
    (h' : Q'.hom ≫ J = J' ≫ P'.hom) (hε : adjQ.counit ≫ J' = (J' ▷ Δ[1]) ≫ adjP.counit)
    {c : C.obj _⦋0⦌} (hJ' : ∃ (d : D'.obj _⦋0⦌) (a : Edge (P.hom.app _ c) (J'.app _ d)),
      IsUniversalArrow J' a) :
    KeepsUniversalArrows J J' P.hom Q.hom c := by
  have := C.property
  have := D.property
  have := C'.property
  have := D'.property
  intro d a a' ha' ha
  obtain ⟨d₀, u, hu⟩ := hJ'
  refine isUniversalArrow_of_isUniversalArrowTo hu fun W => ?_
  obtain ⟨y, rfl⟩ := HomotopyCategory.mk_surjective W
  let εQ := TwoCells.componentEdge (f := Q' ≫ Q) (g := 𝟙 D') adjQ.counit adjQ.ι₀_counit
    adjQ.ι₁_counit y
  let εP := TwoCells.componentEdge (f := P' ≫ P) (g := 𝟙 C') adjP.counit adjP.ι₀_counit
    adjP.ι₁_counit (J'.app _ y)
  have hy : P'.hom.app _ (J'.app _ y) = J.app _ (Q'.hom.app _ y) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app h'.symm _) y
  -- the image of the counit
  let ε : Edge (P.hom.app _ (J.app _ (Q'.hom.app _ y))) (J'.app _ y) :=
    (εQ.map J').ofEq (ConcreteCategory.congr_hom (NatTrans.congr_app h.symm _) _) rfl
  have h₁ := bijective_transpose_counit adjQ d y
  have hεe : εP.edge = ε.edge := (HoCat.component_whiskerRight adjP.counit J' y).symm.trans
    (congrArg (fun z => SSet.yonedaEquiv (lift (SSet.const y) (𝟙 Δ[1]) ≫ z)) hε.symm)
  have h₃ := bijective_transpose_congr (c' := ε) hy rfl hεe
    (bijective_transpose_counit adjP c (J'.app _ y))
  have h₂ := ha.bijective_homMk (Q'.hom.app _ y)
  refine (Function.Bijective.of_comp_iff _ h₁).1 ?_
  refine (congrArg Function.Bijective (funext fun t => ?_)).mp (h₃.comp h₂)
  obtain ⟨τ, rfl⟩ := TwoCells.exists_homMk_eq t
  have key := homMk_comp_congr (a := a.map P.hom) (b := (τ.map J).map P.hom) (c := ε) (a' := a')
    (b' := (τ.map Q.hom).map J') (c' := εQ.map J') ha'.symm
    (ConcreteCategory.congr_hom (NatTrans.congr_app h _) τ.edge) rfl
  refine Eq.trans ?_ (key.trans ?_)
  · refine (congrArg (· ≫ _) (((mapHomotopyCategory ((truncation 2).map P.hom)).map_comp _ _).trans
      ?_)).trans (Category.assoc _ _ _)
    rfl
  · refine congrArg (_ ≫ ·) (Eq.symm ?_)
    exact (mapHomotopyCategory ((truncation 2).map J')).map_comp _ _

end FurtherTheorems.PerfectTransforms
