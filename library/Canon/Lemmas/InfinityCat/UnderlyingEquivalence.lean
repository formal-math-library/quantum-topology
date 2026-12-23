import Canon.InfinityCat.ClassifyingFibration
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.UnderlyingMap

/-!
# Equivalences over pointed finite sets are equivalences of underlying ∞-categories

An equivalence over `N(Fin_*)` restricts to an equivalence of the fibres over `⟨1⟩`: its inverse
and the transformations, whose components are invertible in the fibres, restrict to them.

## Main results

* `InfinityCat.IsEquivalenceOver.isEquivalence_underlyingMap`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {P V : SSet.{u}} {p : P ⟶ NFin.{u}} {q : V ⟶ NFin.{u}}

/-- A natural equivalence over pointed finite sets restricts to the underlying ∞-categories. -/
theorem AreNaturallyEquivalentOver.underlyingMap {G G' : P ⟶ P} {hG : G ≫ p = p}
    {hG' : G' ≫ p = p} (h : AreNaturallyEquivalentOver p G G') :
    AreNaturallyEquivalent (underlyingMap G hG) (underlyingMap G' hG') := by
  obtain ⟨-, H, h₀, h₁, hq, hk⟩ := h
  have hr : Subcomplex.range ((underlying p).ι ▷ Δ[1] ≫ H) ≤ underlying p :=
    range_le_fibre p _ _ (by
      rw [Category.assoc, hq, whiskerRight_fst_assoc, hG, fibre_ι_comp, comp_const])
  refine ⟨Subcomplex.lift _ hr, ?_, ?_, fun x => ?_⟩
  · rw [← cancel_mono (underlying p).ι, Category.assoc, Subcomplex.lift_ι, underlyingMap_ι,
      ι₀_comp_assoc, h₀]
  · rw [← cancel_mono (underlying p).ι, Category.assoc, Subcomplex.lift_ι, underlyingMap_ι,
      ι₁_comp_assoc, h₁]
  · let k : P _⦋0⦌ := x.1
    obtain ⟨e, he, hinv⟩ := hk k
    have hs : (G ≫ p).app _ k = NFin.pt 1 := by
      rw [hG]
      exact (congrArg (fun φ : (underlying p : SSet.{u}) ⟶ NFin.{u} => φ.app _ x)
        (fibre_ι_comp p (NFin.pt 1))).trans (by
          change NFin.{u}.map _ (NFin.pt 1) = _
          rw [Subsingleton.elim (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 _), op_id,
            CategoryTheory.Functor.map_id]
          rfl)
    have key : ∀ {s : NFin.{u} _⦋0⦌} (e : (fibre p s : SSet.{u}) _⦋1⦌)
        (e' : (underlying p : SSet.{u}) _⦋1⦌), s = NFin.pt 1 → e.1 = e'.1 →
          IsInvertibleEdge (Edge.mk' e) → IsInvertibleEdge (Edge.mk' e') := by
      rintro s e e' rfl he hinv
      obtain rfl : e = e' := Subtype.ext he
      exact hinv
    refine key e _ hs (he.trans ?_) hinv
    have hv : ∀ z : (Δ[1] : SSet.{u}) ⟶ (underlying p : SSet.{u}),
        (yonedaEquiv z).1 = yonedaEquiv (z ≫ (underlying p).ι) := fun z =>
      (yonedaEquiv_comp z (underlying p).ι).symm
    rw [hv, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, lift_whiskerRight, const_comp]
    rfl

/-- An equivalence over pointed finite sets is an equivalence of underlying ∞-categories. -/
theorem IsEquivalenceOver.isEquivalence_underlyingMap [InnerFibration p] [InnerFibration q]
    {F : P ⟶ V} (h : IsEquivalenceOver p q F) : IsEquivalence (underlyingMap F h.1) := by
  obtain ⟨hF, G, hG, h₁, h₂⟩ := h
  refine ⟨quasicategory_fibre p _, quasicategory_fibre q _, underlyingMap G hG, ?_, ?_⟩
  · have e₁ : underlyingMap (q := p) (p := p) (𝟙 P) (Category.id_comp _) = 𝟙 _ := by
      rw [← cancel_mono (underlying p).ι, underlyingMap_ι, Category.comp_id, Category.id_comp]
    have e₂ : underlyingMap (q := p) (p := p) (F ≫ G) (by rw [Category.assoc, hG, hF]) =
        underlyingMap F hF ≫ underlyingMap G hG := by
      rw [← cancel_mono (underlying p).ι, underlyingMap_ι, Category.assoc, underlyingMap_ι,
        underlyingMap_ι_assoc]
    rw [← e₁, ← e₂]
    exact h₁.underlyingMap
  · have e₁ : underlyingMap (q := q) (p := q) (𝟙 V) (Category.id_comp _) = 𝟙 _ := by
      rw [← cancel_mono (underlying q).ι, underlyingMap_ι, Category.comp_id, Category.id_comp]
    have e₂ : underlyingMap (q := q) (p := q) (G ≫ F) (by rw [Category.assoc, hF, hG]) =
        underlyingMap G hG ≫ underlyingMap F hF := by
      rw [← cancel_mono (underlying q).ι, underlyingMap_ι, Category.assoc, underlyingMap_ι,
        underlyingMap_ι_assoc]
    rw [← e₁, ← e₂]
    exact h₂.underlyingMap

end InfinityCat
