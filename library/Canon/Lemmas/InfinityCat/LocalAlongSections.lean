import Canon.Lemmas.InfinityCat.CoCartesianSectionsFullyFaithful
import Canon.Lemmas.InfinityCat.CoreflectionRestrictionAdjoint
import Canon.Lemmas.InfinityCat.EquivalenceFullyFaithful
import Canon.Lemmas.InfinityCat.EquivalenceSpan
import Canon.Lemmas.InfinityCat.UniversalMapRestriction
import Canon.Lemmas.InfinityCat.LocalFibrewise
import Canon.Lemmas.SSet.ComponentSubcomplex

/-!
# Locality of arrows between sections from fully faithful restriction

Let `q` be a coCartesian fibration, `a : K ⟶ L` a map over its base and `A`, `A'` two coCartesian
sections.  When restriction of coCartesian sections along `a` is fully faithful, the left
fibration of arrows from `A` to `A'` is local along `a`.

## Main results

* `InfinityCat.isLocalAlong_sectionArrows_of_isFullyFaithful`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open InfinityFoundations (IsHomotopyEquivalence)

noncomputable section

namespace InfinityCat

/-- **The arrows between sections are local along a map along which restriction of sections is
fully faithful.** -/
theorem isLocalAlong_sectionArrows_of_isFullyFaithful {B E K L : SSet.{u}} {q : E ⟶ B}
    [Quasicategory B] (hq : IsCoCartesianFibration q) (a : K ⟶ L) (c : L ⟶ B)
    (A A' : B ⟶ E) (hA : A ≫ q = 𝟙 B) (hA' : A' ≫ q = 𝟙 B)
    (hAc : ∀ e, IsCoCartesianEdge q (A.app _ e)) (hA'c : ∀ e, IsCoCartesianEdge q (A'.app _ e))
    (hff : IsFullyFaithful (coCartesianSectionsRestrict q
      (fst L (Δ[0] : SSet.{u}) ≫ c) a)) :
    IsLocalAlong (Over.homMk a : Over.mk (a ≫ c) ⟶ Over.mk c)
      (Over.mk (sectionArrows.proj q A A')) := by
  have hp := sectionArrows.leftFibrations_proj hq (hA.trans hA'.symm) hAc hA'c
  refine (isLocalAlong_iff_isEquivalence_precomp _ _).2 ?_
  have : KanComplex (mapOver c (sectionArrows.proj q A A')) := hp.kanComplex_mapOver _
  have : KanComplex (mapOver (a ≫ c) (sectionArrows.proj q A A')) := hp.kanComplex_mapOver _
  suffices h : HigherCat.IsWeakEquivalence
      (mapOver.precomp a rfl (sectionArrows.proj q A A') :
        mapOver c (sectionArrows.proj q A A') ⟶ mapOver (a ≫ c) (sectionArrows.proj q A A')) from
    (isEquivalence_iff_isWeakEquivalence
      (mapOver.precomp a rfl (sectionArrows.proj q A A') :
        mapOver c (sectionArrows.proj q A A') ⟶ mapOver (a ≫ c) (sectionArrows.proj q A A'))).2 h
  let g : L ⊗ Δ[0] ⟶ B := fst L (Δ[0] : SSet.{u}) ≫ c
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have := hq.1
  have hbase : sectionsAt.base g pt = c := by
    rw [sectionsAt.base, lift_fst_assoc, Category.id_comp]
  have hvert : ∀ (X : B ⟶ E), X ≫ q = 𝟙 B → (∀ e, IsCoCartesianEdge q (X.app _ e)) →
      ∃ x : (sectionsAt q g pt : SSet.{u}) _⦋0⦌, sectionsAt.value q g pt x = c ≫ X := by
    intro X hX hXc
    obtain ⟨h, hh⟩ := sectionsAt.exists_lift (q := q) (G := g) (t := pt) (fst L Δ[0] ≫ c ≫ X)
      (by rw [Category.assoc, Category.assoc, hX, Category.comp_id, hbase])
      (fun y e => by
        rw [lift_fst_assoc, Category.id_comp]
        exact hXc _)
    refine ⟨h.app _ pt, ?_⟩
    rw [sectionsAt.value, show lift (𝟙 L) (SSet.const (h.app _ pt)) =
      lift (𝟙 L) (SSet.const pt) ≫ L ◁ h by rw [lift_whiskerLeft, const_comp], Category.assoc, hh,
      lift_fst_assoc, Category.id_comp]
  obtain ⟨x, hx⟩ := hvert A hA hAc
  obtain ⟨y, hy⟩ := hvert A' hA' hA'c
  have hR := whiskerLeft_fibreMap_restrict_family q g a pt
  obtain ⟨φ, hφ⟩ := sectionsAt.exists_mapSpaceIso (a := x) (b := y) c A A' hx hy
  obtain ⟨ψ, hψ⟩ := sectionsAt.exists_mapSpaceIso (a ≫ c) A A'
    ((sectionsAt.value_app_of_whiskerLeft_family hR x).trans
      ((congrArg (a ≫ ·) hx).trans (Category.assoc _ _ _).symm))
    ((sectionsAt.value_app_of_whiskerLeft_family hR y).trans
      ((congrArg (a ≫ ·) hy).trans (Category.assoc _ _ _).symm))
  have h := sectionsAt.mapSpaceMap_comp_precomp (rfl : a ≫ c = a ≫ c) hR φ
    (by simpa only [Category.id_comp] using hφ (𝟙 _)) ψ (hψ _)
  have := HomInitial.quasicategory_point.{u}
  have := quasicategory_coCartesianSections_of_innerFibration q g
  have := quasicategory_coCartesianSections_of_innerFibration q (a ▷ (Δ[0] : SSet.{u}) ≫ g)
  let i := (fibre (coCartesianSectionsProj q g) pt).ι
  let i' := (fibre (coCartesianSectionsProj q (a ▷ (Δ[0] : SSet.{u}) ≫ g)) pt).ι
  have : IsIso i := isIso_fibre_ι_point _ pt
  have : IsIso i' := isIso_fibre_ι_point _ pt
  have := quasicategory_of_iso (asIso i).symm
  have := quasicategory_of_iso (asIso i').symm
  have hfib : IsFullyFaithful (fibreMap (coCartesianSectionsRestrict q g a)
      (coCartesianSectionsRestrict_proj q g a) pt) := by
    let F := coCartesianSectionsRestrict q g a
    have hF := coCartesianSectionsRestrict_proj q g a
    have e : fibreMap F hF pt = i ≫ F ≫ inv i' := by
      refine Eq.trans ?_ (Category.assoc _ _ _)
      refine (IsIso.eq_comp_inv i').2 ?_
      exact Subcomplex.lift_ι _ _
    rw [e]
    exact isFullyFaithful_comp_of_quasicategory
      (isEquivalence_of_isIso i).isFullyFaithful_mapSpace
      (isFullyFaithful_comp_of_quasicategory hff
        (isEquivalence_of_isIso (inv i')).isFullyFaithful_mapSpace)
  exact InfinityCat.IsHomotopyEquivalence.isWeakEquivalence
    (InfinityCat.IsHomotopyEquivalence.of_arrow_iso (isFullyFaithful_iff.1 hfib x y) φ ψ h)

end InfinityCat
