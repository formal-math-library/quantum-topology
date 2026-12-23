/-
The system of oriented families of surfaces with open and closed boundaries.
-/
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.GluingSystem
import Canon.Lemmas.FurtherNotions.OpenClosedModuli.OrientedFamilies
import Canon.Lemmas.StatementNotions.OpenModuli.SmallFamilies

/-!
# The system of oriented families of surfaces

The oriented families of surfaces with open and closed boundaries can be glued and united, so their
classes form a symmetric monoidal category enriched in oriented simplicial sets.

## Main definitions

* `FurtherNotions.OpenClosedModuli.surfaceSystem`: the system of oriented families.
* `FurtherNotions.OpenClosedModuli.surfaceCategory`: the category of their classes.
-/

open CategoryTheory ChainFactorization StatementNotions.OpenModuli

universe u

noncomputable section

namespace FurtherNotions.OpenClosedModuli

open OrientedFamily

variable {L : Type u}

/-- Isomorphism of oriented families as an equivalence relation. -/
def OrientedFamily.isoSetoid (α β : OpenClosedBoundary L) (n : ℕ) : Setoid (OrientedFamily α β n) :=
  ⟨OrientedFamily.IsIso, .refl, .symm, .trans⟩

/-- The isomorphism classes of oriented families form a small type. -/
theorem OrientedFamily.small_quotient (α β : OpenClosedBoundary L) (n : ℕ) :
    Small.{u} (Quotient (isoSetoid α β n)) := by
  refine OpenClosedFamily.small_of_isIso
    (O := fun X : OpenClosedFamily α β n => PairOrientation (outgoingEnds X))
    (fun X o => Quotient.mk (isoSetoid α β n) ⟨X, o⟩)
    (fun q => q.inductionOn fun x => ⟨x.1, x.2, rfl⟩) fun {X Y φ} h o => ?_
  have hp := isPairIso_totalMap h
  obtain ⟨p, hp'⟩ := PairOrientation.exists_pull_eq hp.bijective o
  have H : OrientedFamily.IsIso ⟨X, o⟩ ⟨Y, p⟩ := isIso_iff.2 ⟨φ, h, hp.mapsTo, hp.bijective, hp'⟩
  exact ⟨p, (Quotient.sound H).symm⟩

/-- The system of oriented families of surfaces. -/
def surfaceSystem (L : Type u) : GluingSystem.{u, max 1 u} SimplexCategory L where
  Family α β c := OrientedFamily α β c.len
  iso α β c := isoSetoid α β c.len
  small α β c := small_quotient α β c.len
  pull θ x := x.comap θ.toOrderHom
  reverse x := ⟨x.1, -x.2⟩
  degree x := x.1.degree
  pull_iso θ _ _ h := h.comap θ.toOrderHom
  pull_id x := x.isIso_comap_id
  pull_comp θ η x := x.isIso_comap_comp η.toOrderHom θ.toOrderHom
  reverse_iso h := h.neg
  reverse_reverse x := by
    rw [PairOrientation.neg_neg]
  pull_reverse θ x := .refl _
  degree_iso h := h.degree_eq
  degree_reverse _ := rfl
  degree_pull θ x := x.degree_comap θ.toOrderHom
  IsComposite := OrientedFamily.IsComposite
  exists_isComposite := OrientedFamily.exists_isComposite
  isComposite_iso h := h.isIso
  isComposite_pull θ _ _ _ h := h.comap θ.toOrderHom
  isComposite_reverse_left := .neg_left
  isComposite_reverse_right := .neg_right
  degree_isComposite h := h.degree_eq
  IsUnion := OrientedFamily.IsUnion
  exists_isUnion := OrientedFamily.exists_isUnion
  isUnion_iso h := h.isIso
  isUnion_pull θ _ _ _ h := h.comap θ.toOrderHom
  isUnion_reverse_left := .neg_left
  isUnion_reverse_right := .neg_right
  degree_isUnion h := h.degree_eq
  IsStrip := OrientedFamily.IsThin
  exists_isStrip c := exists_isThin c.len
  isStrip_iso h := h.isIso
  isStrip_pull θ _ _ h := h.comap θ.toOrderHom
  degree_isStrip h := h.degree_eq
  isComposite_assoc := .assoc
  isComposite_strip := isComposite_thin
  strip_isComposite := thin_isComposite
  isStrip_trans hx hy h := hx.trans hy h
  isStrip_union hx hy h := h.isThin hx hy
  interchange {_ _ _ _ _ _ _ x _ _ y' _ _ _ _ s t} hu hu' hs hv hw ht := by
    have h := hu.interchange hu' hs hv hw
    by_cases hE : Even (y'.1.degree * x.1.degree)
    · rw [if_pos hE] at h ⊢
      exact h.isIso ht (.refl _) (.refl _)
    · rw [if_neg hE] at h ⊢
      have h' := (h.isIso ht (.refl _) (.refl _)).neg
      rwa [PairOrientation.neg_neg] at h'
  isUnion_assoc h := h.assoc
  isUnion_swap h := h.swap
  isUnion_empty ho h := h.empty ho

/-- The category of classes of oriented families of surfaces. -/
def surfaceCategory (L : Type u) : OrientedCategory L := (surfaceSystem L).category

end FurtherNotions.OpenClosedModuli
