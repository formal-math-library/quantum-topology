import Canon.InfinityCat.StableRelativeTensor
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ProductWithOrder

/-!
# Balanced functors and isomorphisms of bar constructions

Two bar constructions may be written over different algebras, with factors that are isomorphic over
`N(Δᵒᵖ)`.

## Main results

* `InfinityCat.IsBalancedCocontinuous.iso_comp_of_iso`: balanced functors restrict along an
  isomorphism of bar constructions that is given by isomorphisms of the factors.
* `InfinityCat.IsBalancedCocontinuous.iso_comp`: the case of the identities of both factors.
-/

universe w u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {A A' M M' N N' E : SSet.{u}} {p : A ⟶ NDelta.{u} 1} {p' : A' ⟶ NDelta.{u} 1} {r : M ⟶ A}
  {l : N ⟶ A} {r' : M' ⟶ A'} {l' : N' ⟶ A'}

/-- **Balanced functors restrict along an isomorphism of bar constructions** that is given by
isomorphisms of the factors over `N(Δᵒᵖ)`. -/
theorem IsBalancedCocontinuous.iso_comp_of_iso {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G) (J : pullback r' l' ≅ pullback r l) (i : M' ≅ M)
    (j : N' ≅ N) (h₁ : J.hom ≫ pullback.fst r l = pullback.fst r' l' ≫ i.hom)
    (h₂ : J.hom ≫ pullback.snd r l = pullback.snd r' l' ≫ j.hom) (hr : i.hom ≫ r ≫ p = r' ≫ p')
    (hl : j.hom ≫ l ≫ p = l' ≫ p') : IsBalancedCocontinuous.{w} p' r' l' (J.hom ≫ G) := by
  obtain ⟨hi, H, hH, h⟩ := hG
  have hb : J.hom ≫ barToBase p r l = barToBase p' r' l' := by
    rw [barToBase, barToBase, reassoc_of% h₁, hr]
  let o := NDelta.pt.{u} fun _ : Fin 1 => ⦋0⦌
  let a : (tensoredUnderlying p' r' : SSet.{u}) ≅ tensoredUnderlying p r :=
    fibreIsoOfIsPullback (g := 𝟙 _) (.of_horiz_isIso ⟨hr.trans (Category.comp_id _).symm⟩) o
  let b : (tensoredUnderlying p' l' : SSet.{u}) ≅ tensoredUnderlying p l :=
    fibreIsoOfIsPullback (g := 𝟙 _) (.of_horiz_isIso ⟨hl.trans (Category.comp_id _).symm⟩) o
  refine ⟨fun e he => hi _ ?_, (a.hom ⊗ₘ b.hom) ≫ H, by simpa using hH.conj a b (Iso.refl _), ?_⟩
  · intro n σ τ hσ hστ
    obtain ⟨L, hL₁, hL₂⟩ := he n (σ ≫ J.inv) τ (by rw [← hb]; simpa using hσ)
      ((congrArg (J.inv.app _) hστ).trans (by change J.inv.app _ (J.hom.app _ e) = e; simp))
    exact ⟨L ≫ J.hom, by rw [← Category.assoc, hL₁]; simp, by rw [Category.assoc, hb, hL₂]⟩
  · have h' := h.comp_left (fibreMap J.hom hb o)
    have e₁ : fibreMap J.hom hb o ≫ barEnds p r l = barEnds p' r' l' ≫ (a.hom ⊗ₘ b.hom) := by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [← cancel_mono (tensoredUnderlying p r).ι]
        simp only [Category.assoc, tensorHom_fst]
        exact congrArg ((fibre _ _).ι ≫ ·) h₁
      · rw [← cancel_mono (tensoredUnderlying p l).ι]
        simp only [Category.assoc, tensorHom_snd]
        exact congrArg ((fibre _ _).ι ≫ ·) h₂
    rw [← Category.assoc (fibreMap J.hom hb _) (barEnds p r l), e₁, Category.assoc] at h'
    exact h'

/-- Balanced functors restrict along an isomorphism of bar constructions that is the identity on
both factors. -/
theorem IsBalancedCocontinuous.iso_comp {r' : M ⟶ A'} {l' : N ⟶ A'} {G : pullback r l ⟶ E}
    (hG : IsBalancedCocontinuous.{w} p r l G) (J : pullback r' l' ≅ pullback r l)
    (h₁ : J.hom ≫ pullback.fst r l = pullback.fst r' l')
    (h₂ : J.hom ≫ pullback.snd r l = pullback.snd r' l') (hr : r' ≫ p' = r ≫ p)
    (hl : l' ≫ p' = l ≫ p) : IsBalancedCocontinuous.{w} p' r' l' (J.hom ≫ G) :=
  hG.iso_comp_of_iso J (.refl M) (.refl N) (h₁.trans (Category.comp_id _).symm)
    (h₂.trans (Category.comp_id _).symm) ((Category.id_comp _).trans hr.symm)
    ((Category.id_comp _).trans hl.symm)

end InfinityCat
