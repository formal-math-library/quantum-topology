import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.FlagImages
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Dual.TateShift

/-!
# Tate twists and pairs of decompositions

Let all strands of a web be decomposed into lines. The two inverse images from the web to the pairs
of two decompositions are the same, and this is compatible with the Tate twist with a shift by two.

## Main definitions

* `WebsterWilliamson.RespectsSquare`: an isomorphism of composites of functors respects
  endofunctors.

## Main results

* `FurtherNotions.WebsterWilliamson.respectsSquare_framedPullbackIso`
-/

open CategoryTheory WebsterWilliamson QuotientStack FurtherNotions.WebsterWilliamson

noncomputable section

namespace WebsterWilliamson

section Square

variable {A B B' C : Type*} [Category* A] [Category* B] [Category* B'] [Category* C] {V : A ⥤ A}
  {V' : B ⥤ B} {V₁ : B' ⥤ B'} {V'' : C ⥤ C} {F : A ⥤ B} {F₁ : A ⥤ B'} {G : B ⥤ C} {G₁ : B' ⥤ C}
  {H H' : A ⥤ C}

/-- An isomorphism of composites of functors that commute with endofunctors respects the
isomorphisms. -/
def RespectsSquare (α : F ⋙ G ≅ F₁ ⋙ G₁) (s : V ⋙ F ≅ F ⋙ V') (s' : V' ⋙ G ≅ G ⋙ V'')
    (t : V ⋙ F₁ ≅ F₁ ⋙ V₁) (t' : V₁ ⋙ G₁ ≅ G₁ ⋙ V'') : Prop :=
  ∀ X, G.map (s.hom.app X) ≫ s'.hom.app (F.obj X) ≫ V''.map (α.hom.app X) =
    α.hom.app (V.obj X) ≫ G₁.map (t.hom.app X) ≫ t'.hom.app (F₁.obj X)

variable {s : V ⋙ F ≅ F ⋙ V'} {s' : V' ⋙ G ≅ G ⋙ V''} {s'' : V ⋙ H ≅ H ⋙ V''} {c : F ⋙ G ≅ H}
  (h : IsPasting s s' s'' c)

include h

theorem IsPasting.trans {i : H' ≅ H} {t : V ⋙ H' ≅ H' ⋙ V''} (h' : Respects i.hom t s'') :
    IsPasting s s' t (c ≪≫ i.symm) := by
  intro X
  have h₁ : i.inv.app (V.obj X) ≫ t.hom.app X = s''.hom.app X ≫ V''.map (i.inv.app X) := by
    rw [← cancel_mono (V''.map (i.hom.app X)), ← cancel_epi (i.hom.app (V.obj X))]
    simp [← h' X, ← V''.map_comp]
  have h₂ := h X
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [reassoc_of% h₂, ← h₁]

theorem IsPasting.comp_symm {t : V ⋙ F₁ ≅ F₁ ⋙ V₁} {t' : V₁ ⋙ G₁ ≅ G₁ ⋙ V''} {c' : F₁ ⋙ G₁ ≅ H}
    (h' : IsPasting t t' s'' c') : RespectsSquare (c ≪≫ c'.symm) s s' t t' := by
  intro X
  have h₁ := h X
  have h₂ := h' X
  rw [← cancel_mono (V''.map (c'.hom.app X))]
  simp only [Iso.trans_hom, NatTrans.comp_app, Iso.symm_hom, Functor.map_comp, Category.assoc]
  rw [h₂, reassoc_of% h₁, ← V''.map_comp]
  simp

end Square

variable {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {S T U : QuotientStack k} (ℓ : ℕ) [Fact ℓ.Prime] (u : ℤ_[ℓ]ˣ)
  {φ : Map T S} (hφ : φ.IsSmooth)

theorem isPasting_unitTwistPullIso {θ : Map U T} (hθ : θ.IsSmooth) {π : Map U S} (hπ : π.IsSmooth)
    (h : φ.comp θ = π) : IsPasting (unitTwistPullIso F ℓ @hφ u) (unitTwistPullIso F ℓ @hθ u)
      (unitTwistPullIso F ℓ @hπ u) (compositeIso F ℓ @hφ @hθ @hπ h) := fun _ ↦ by
  subst h
  exact ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦ rfl))

theorem respects_unitTwistPullIso {φ' : Map T S} (hφ' : φ'.IsSmooth) (t : Map.Translation φ φ') :
    Respects (t.inverseImageIso F @hφ @hφ' ℤ_[ℓ]).hom (unitTwistPullIso F ℓ @hφ' u)
      (unitTwistPullIso F ℓ @hφ u) :=
  fun _ ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun _ ↦
    (Category.comp_id _).trans (((congrArg (· • _) (zpow_zero _)).trans (one_smul _ _)).trans
      (Category.id_comp _).symm)))

theorem isPasting_squareCompositeIso {X Y : QuotientStack k} {φ : Map X S} (hφ : φ.IsSmooth)
    {π : Map Y T} (hπ : π.IsSmooth) {χ : Map Y X} (hχ : χ.IsSmooth) {ψ : Map T S} (hψ : ψ.IsSmooth)
    (s : (ψ.comp π).Translation (φ.comp χ)) : IsPasting (unitTwistPullIso F ℓ hψ u)
      (unitTwistPullIso F ℓ hπ u) (unitTwistPullIso F ℓ (φ := φ.comp χ) (hφ.comp hχ) u)
        (squareCompositeIso ℓ hφ hπ hχ hψ s) :=
  (isPasting_unitTwistPullIso F ℓ u hψ hπ (hψ.comp hπ) rfl).trans
    (respects_unitTwistPullIso F ℓ u (hψ.comp hπ) (hφ.comp hχ) s)

end WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

variable {N : ℕ} (W : Web N) {k : Type} [Field k] [Fintype k] (F : Type) [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]

/-- The two inverse images to the pairs of decompositions are compatible with the Tate twist. -/
theorem respectsSquare_framedPullbackIso (hφ : (W.fromFlags.map k).IsSmooth) :
    RespectsSquare (framedPullbackIso W F ℓ hφ) (tateShiftPullIso F ℓ hφ)
      (tateShiftPullIso F ℓ (W.isSmooth_firstLines k)) (tateShiftPullIso F ℓ hφ)
        (tateShiftPullIso F ℓ W.isSmooth_secondLines) :=
  (isPasting_squareCompositeIso F ℓ (twistUnit k ℓ 1) hφ (W.isSmooth_firstLines k)
    W.isSmooth_secondLines hφ (W.linesTranslation k)).doubleShiftIso.comp_symm
      (isPasting_unitTwistPullIso F ℓ (twistUnit k ℓ 1) hφ W.isSmooth_secondLines
        (hφ.comp W.isSmooth_secondLines) rfl).doubleShiftIso

end FurtherNotions.WebsterWilliamson
