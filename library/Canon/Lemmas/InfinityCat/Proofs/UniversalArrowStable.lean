import Canon.Lemmas.InfinityCat.Proofs.UniversalArrowEquivalence
import Canon.Lemmas.InfinityCat.UniversalArrowIso
import Canon.Lemmas.InfinityCat.UniversalArrowIsomorphism

/-!
# Universal arrows kept by a strict square

A strict square from `G` to `G'` keeps universal arrows out of `c` when it carries each of them to
a universal arrow.  Universal arrows out of one vertex differ by an isomorphism, so this holds as
soon as one of them is so carried; it passes to composed squares, to a square split by one that
keeps universal arrows, and along equivalences of the whole square.

## Main definitions and results

* `InfinityCat.KeepsUniversalArrows`;
* `InfinityCat.keepsUniversalArrows_of_exists`, `InfinityCat.KeepsUniversalArrows.comp`,
  `InfinityCat.KeepsUniversalArrows.of_retraction`, `InfinityCat.KeepsUniversalArrows.transfer`;
* `InfinityCat.IsUniversalArrow.map_square`: universal arrows along a square with equivalences.
-/

universe u

open CategoryTheory SSet Simplicial Opposite
open SSet.Truncated (HomotopyCategory)

namespace InfinityCat

section

variable {C D C' D' : SSet.{u}} (G : D ⟶ C) (G' : D' ⟶ C') (w : C ⟶ C') (z : D ⟶ D')

/-- The square carries universal arrows out of `c` to universal arrows. -/
def KeepsUniversalArrows (c : C _⦋0⦌) : Prop :=
  ∀ (d : D _⦋0⦌) (a : Edge c (G.app _ d)) (a' : Edge (w.app _ c) (G'.app _ (z.app _ d))),
    a'.edge = w.app _ a.edge → IsUniversalArrow G a → IsUniversalArrow G' a'

variable {G G' w z} (h : G ≫ w = z ≫ G')

include h in
/-- The square commutes on simplices. -/
theorem app_app_of_square {n : SimplexCategoryᵒᵖ} (x : D.obj n) :
    w.app n (G.app n x) = G'.app n (z.app n x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app h n) x

/-- The image of an edge under a square. -/
def carriedEdge {c : C _⦋0⦌} {d : D _⦋0⦌} (a : Edge c (G.app _ d)) :
    Edge (w.app _ c) (G'.app _ (z.app _ d)) :=
  (a.map w).ofEq rfl (app_app_of_square h d)

/-- The underlying simplex of the image. -/
theorem carriedEdge_edge {c : C _⦋0⦌} {d : D _⦋0⦌} (a : Edge c (G.app _ d)) :
    (carriedEdge h a).edge = w.app _ a.edge :=
  rfl

variable [Quasicategory C] [Quasicategory D] [Quasicategory C'] [Quasicategory D']

include h in
/-- A square keeps universal arrows out of `c` as soon as it carries one to a universal arrow. -/
theorem keepsUniversalArrows_of_exists {c : C _⦋0⦌} {d₀ : D _⦋0⦌} {e : Edge c (G.app _ d₀)}
    (he : IsUniversalArrow G e) {e' : Edge (w.app _ c) (G'.app _ (z.app _ d₀))}
    (hedge : e'.edge = w.app _ e.edge) (he' : IsUniversalArrow G' e') :
    KeepsUniversalArrows G G' w z c := by
  intro d a a' ha' ha
  obtain ⟨γ, hγ, hcomp⟩ := he.exists_iso ha
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff e (γ.map G) a).2 hcomp
  have : IsIso (HomotopyCategory.homMk (γ.map z).toTruncated) :=
    (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      (((isInvertibleEdge_iff_edge γ).2 ((SSet.isInvertibleEdge_iff_isIso_homMk γ).2 hγ)).map z))
  refine he'.of_homMk_eq (γ.map z) ((TwoCells.nonempty_compStruct_iff _ _ _).1 ⟨?_⟩)
  exact (s.map w).ofEq hedge.symm (app_app_of_square h γ.edge) ha'.symm

end

variable {C D C' D' : SSet.{u}} {G : D ⟶ C} {G' : D' ⟶ C'} {w : C ⟶ C'} {z : D ⟶ D'}

/-- Composed squares keep universal arrows. -/
theorem KeepsUniversalArrows.comp {C'' D'' : SSet.{u}} {G'' : D'' ⟶ C''} {w' : C' ⟶ C''}
    {z' : D' ⟶ D''} {c : C _⦋0⦌} (h₁ : KeepsUniversalArrows G G' w z c) (h : G ≫ w = z ≫ G')
    (h₂ : KeepsUniversalArrows G' G'' w' z' (w.app _ c)) :
    KeepsUniversalArrows G G'' (w ≫ w') (z ≫ z') c := fun d a a'' ha'' ha =>
  h₂ (z.app _ d) (carriedEdge h a) a'' ha'' (h₁ d a (carriedEdge h a) rfl ha)

variable [Quasicategory C] [Quasicategory D] [Quasicategory C'] [Quasicategory D']

/-- A square split by one that keeps universal arrows keeps them. -/
theorem KeepsUniversalArrows.of_retraction (h : G ≫ w = z ≫ G') {s : D' ⟶ D} {t : C' ⟶ C}
    (hst : G' ≫ t = s ≫ G) (hs : s ≫ z = 𝟙 D') (ht : t ≫ w = 𝟙 C') {c : C _⦋0⦌} {c' : C' _⦋0⦌}
    (hc : t.app _ c' = c) (hkeep : KeepsUniversalArrows G' G t s c')
    (hexists : ∃ (d' : D' _⦋0⦌) (a : Edge c' (G'.app _ d')), IsUniversalArrow G' a) :
    KeepsUniversalArrows G G' w z c := by
  subst hc
  obtain ⟨d', a, ha⟩ := hexists
  have hc' : w.app _ (t.app _ c') = c' := ConcreteCategory.congr_hom (NatTrans.congr_app ht _) c'
  have hd' : z.app _ (s.app _ d') = d' := ConcreteCategory.congr_hom (NatTrans.congr_app hs _) d'
  refine keepsUniversalArrows_of_exists h (hkeep d' a (carriedEdge hst a) rfl ha)
    (e' := carriedEdge h (carriedEdge hst a)) rfl ?_
  exact ha.of_endpoints_eq hc'.symm hd'.symm _
    (ConcreteCategory.congr_hom (NatTrans.congr_app ht _) a.edge)

variable {Cm Dm : SSet.{u}} [Quasicategory Cm] [Quasicategory Dm] {Gm : Dm ⟶ Cm} {E : Dm ⟶ D}
  {E₀ : Cm ⟶ C}

omit [Quasicategory C'] [Quasicategory D'] in
/-- **Equivalences carry universal arrows along a square.** -/
theorem IsUniversalArrow.map_square (hE : IsEquivalence E) (hE₀ : IsEquivalence E₀)
    (hsq : Gm ≫ E₀ = E ≫ G) {c : Cm _⦋0⦌} {d : Dm _⦋0⦌} {u : Edge c (Gm.app _ d)}
    (hu : IsUniversalArrow Gm u) :
    IsUniversalArrow G (carriedEdge hsq u) := by
  have key : ∀ {H : Dm ⟶ C} (_ : Gm ≫ E₀ = H) (e : Edge (E₀.app _ c) (H.app _ d)),
      e.edge = E₀.app _ u.edge → IsUniversalArrow H e := by
    rintro H rfl e he
    exact (hu.map_of_isEquivalence hE₀).of_endpoints_eq rfl rfl e he
  exact IsUniversalArrow.of_isEquivalence_comp hE (key hsq _ rfl)

/-- **Keeping universal arrows passes along equivalences of squares.** -/
theorem KeepsUniversalArrows.transfer {Cm' Dm' : SSet.{u}} [Quasicategory Cm'] [Quasicategory Dm']
    {Gm' : Dm' ⟶ Cm'} {E' : Dm' ⟶ D'} {E₀' : Cm' ⟶ C'} {wm : Cm ⟶ Cm'} {zm : Dm ⟶ Dm'}
    (hE : IsEquivalence E) (hE₀ : IsEquivalence E₀) (hsq : Gm ≫ E₀ = E ≫ G)
    (hE' : IsEquivalence E') (hE₀' : IsEquivalence E₀') (hsq' : Gm' ≫ E₀' = E' ≫ G')
    (hm : Gm ≫ wm = zm ≫ Gm') (h : G ≫ w = z ≫ G') (hw : E₀ ≫ w = wm ≫ E₀')
    (hz : E ≫ z = zm ≫ E') {c : Cm _⦋0⦌} (hkeep : KeepsUniversalArrows Gm Gm' wm zm c)
    (hexists : ∃ (d : Dm _⦋0⦌) (u : Edge c (Gm.app _ d)), IsUniversalArrow Gm u) :
    KeepsUniversalArrows G G' w z (E₀.app _ c) := by
  obtain ⟨d, u, hu⟩ := hexists
  refine keepsUniversalArrows_of_exists h (hu.map_square hE hE₀ hsq)
    (e' := carriedEdge h (carriedEdge hsq u)) rfl ?_
  refine IsUniversalArrow.of_endpoints_eq
    ((hkeep d u (carriedEdge hm u) rfl hu).map_square hE' hE₀' hsq') ?_ ?_ _ ?_
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hw _) c).symm
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hz _) d).symm
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app hw _) u.edge

end InfinityCat
