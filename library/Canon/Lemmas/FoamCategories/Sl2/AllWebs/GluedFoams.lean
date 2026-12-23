/-
Foams on top of each other are composites of 2-morphisms of all sl2 webs and foams.
-/
import Canon.Lemmas.FoamCategories.Sl2.AllWebs.AllFoams
import Canon.Lemmas.FoamCategories.Sl2.Webs.StackedFoams

/-!
# Foams on top of each other

If a foam in space from the web `f` to the web `g` is followed by one from `g` to the web `i`, the
two together are a foam from `f` to `i`, and it is the composite of their 2-morphisms in
`FoamCat.Sl2.AllWebs m False ℤ`.

* `FoamCat.Sl2.AllWebs.exists_isClassOf_comp`: **stacks of foams are composites of 2-morphisms.**
-/

open CategoryTheory PresentedBicategory GlFoam GlFoam.Brick FloerLinks

noncomputable section

namespace FoamCat.Sl2.AllWebs

variable {m : ℕ} {ℓ ℓ' : Labels m}

/-- **A foam on top of another one** is the composite of their 2-morphisms. Their dots lie strictly
between the webs. -/
theorem exists_isClassOf_comp {x y : AllWebs m False ℤ} (hx : x = some ℓ) (hy : y = some ℓ')
    (f g i : x ⟶ y) :
    ∃ N : ℕ, ∀ (k e s t t' t'' a : ℕ) (U : Set (ℝ × ℝ)), N ≤ k → N ≤ e → N ≤ s → N ≤ t →
      f.hom.1.length + t = g.hom.1.length + t' →
        IsLadderDisc (k + m + e) (s + f.hom.1.length + t) a U → ∀ {P Q : LocalTerm 2},
          HasInnerDots P → HasInnerDots Q →
          IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t' g.hom.1) P →
          IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t' g.hom.1) (padRows s t'' i.hom.1)
            Q →
          IsPiece (k + m + e) k a U (labelLevel ℓ) (padRows s t f.hom.1) (padRows s t'' i.hom.1)
            (stackTerm P Q) ∧
          ∀ (η : pad s t f ⟶ pad s t' g) (θ : pad s t' g ⟶ pad s t'' i),
            IsClassOf (k + m + e) k a U ℓ P η → IsClassOf (k + m + e) k a U ℓ Q θ →
              IsClassOf (k + m + e) k a U ℓ (stackTerm P Q) (η ≫ θ) := by
  have hW : ∀ f : x ⟶ y, IsWeb ℓ ℓ' (height (labelLevel ℓ) f.hom.1) := by
    subst hx hy
    exact fun f => (isWeb_height f.hom.2).1
  obtain ⟨N₁, h₁⟩ := (hW f).exists_sameRows (hW g)
  obtain ⟨N₂, h₂⟩ := (hW f).exists_sameRows (hW i)
  obtain ⟨r, hr⟩ := (hW f).exists_eq_outside (hW g)
  refine ⟨N₁ + N₂ + r + 1, fun k e s t t' t'' a U hk he hs ht hg hU P Q hPd hQd hP hQ => ?_⟩
  have hL : ∀ (f : x ⟶ y) t, (padRows s t f.hom.1).length = s + f.hom.1.length + t := fun f t => by
    simp [padRows, add_assoc]
  have seen : ∀ {L : ℕ} {f g : x ⟶ y} {t t' : ℕ} {H H' : ℤ × ℤ →₀ ℤ},
      s + f.hom.1.length + t = L → (SeenAt (k + m + e) (padRows s t f.hom.1).length a (k, 0)
        (height (labelLevel ℓ) (padRows s t f.hom.1)) (height (labelLevel ℓ) (padRows s t' g.hom.1))
          H H' ↔ SeenAt (k + m + e) L a (k, s) (height (labelLevel ℓ) f.hom.1)
            (height (labelLevel ℓ) g.hom.1) H H') := fun hf => by
    rw [seenAt_padRows, hL, hf]
  have hgL : s + g.hom.1.length + t' = s + f.hom.1.length + t := by omega
  have key : ∀ {H H'' : ℤ × ℤ →₀ ℤ}, SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s)
      (height (labelLevel ℓ) f.hom.1) (height (labelLevel ℓ) i.hom.1) H H'' →
        ∃ (H' : ℤ × ℤ →₀ ℤ) (V : FoamBetween (web H) (web H'))
          (V' : FoamBetween (web H') (web H'')),
          SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s) (height (labelLevel ℓ) f.hom.1)
            (height (labelLevel ℓ) g.hom.1) H H' ∧
          SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s) (height (labelLevel ℓ) g.hom.1)
            (height (labelLevel ℓ) i.hom.1) H' H'' ∧ P.IsRealizedBy U V ∧ Q.IsRealizedBy U V' ∧
              (stackTerm P Q).IsRealizedBy U (V.stack V') := fun {H H''} h => by
    obtain ⟨c, hc⟩ := h.seen
    obtain ⟨H', hH'⟩ := exists_replaced_at H ((k : ℤ), (s : ℤ)) hr
    have hHH' : SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s)
      (height (labelLevel ℓ) f.hom.1) (height (labelLevel ℓ) g.hom.1) H H' := ⟨h.1, h.2, hH'⟩
    have hH'' : SeenAt (k + m + e) (s + f.hom.1.length + t) a (k, s)
        (height (labelLevel ℓ) g.hom.1) (height (labelLevel ℓ) i.hom.1) H' H'' := by
      refine ⟨(hW g).isPlaneWeb.isBounded_at hr (c := c) (k, s) h.isBounded (fun p hp => ?_) hH',
        ⟨c, fun i j hi hi' hj hj' => ?_⟩, fun p => ?_⟩
      · rw [mem_box] at hp
        have := hc (k + p.1) (s + p.2) (by omega) (by omega) (by omega) (by omega)
        rwa [add_sub_cancel_left, add_sub_cancel_left] at this
      · have e₁ := hH' (i - k, j - s)
        have e₂ := hc i j hi hi' hj hj'
        simp only [Prod.mk_add_mk, add_sub_cancel] at e₁
        rw [e₁, e₂]
        ring
      · rw [h.change, hH']
        ring
    obtain ⟨V, hV⟩ := hP H H' ((seen rfl).2 hHH')
    obtain ⟨V', hV'⟩ := hQ H' H'' ((seen hgL).2 hH'')
    have e := webSupport_sdiff_eq hU
      (h₁ k e s _ a (by omega) (by omega) (by omega) (by omega) hHH').1
    exact ⟨H', V, V', hHH', hH'', hV, hV', isRealizedBy_stack hV hV' hPd hQd e.le fun x hx =>
      ((Set.ext_iff.1 e x).2 ⟨hx.1, fun hi => hx.2 (interior_subset hi)⟩).1⟩
  refine ⟨fun H H'' h => ?_, fun η θ ⟨σ, hσ, hη, hσP⟩ ⟨τ, hτ, hθ, hτQ⟩ =>
    ⟨σ * τ, mul_mem_cells hσ hτ, congrArg₂ Hom₂.comp hη hθ, fun H H'' W h hW => ?_⟩⟩
  · obtain ⟨_, _, _, -, -, -, -, hS⟩ := key ((seen rfl).1 h)
    exact ⟨_, hS⟩
  · replace h := (seen rfl).1 h
    obtain ⟨H', V, V', hH', hH'', hV, hV', hS⟩ := key h
    obtain ⟨ho, hsame⟩ := h₂ k e s _ a (by omega) (by omega) (by omega) (by omega) h
    refine hL f t ▸ mem_frameValues_transfer hU (hsame h).1 ho (add_comm _ _)
      (fun b => ⟨b, fun _ _ _ _ _ _ _ => rfl⟩) hS hW ?_
    rw [map_mul, map_mul]
    exact stack_mem_frameValues (hL f t ▸ hσP H H' V ((seen rfl).2 hH') hV)
      (hgL ▸ hL g t' ▸ hτQ H' H'' V' ((seen hgL).2 hH'') hV')

end FoamCat.Sl2.AllWebs
