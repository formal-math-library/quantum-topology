import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftCriterion
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalAlongLeft

/-!
# Objects with initial values restrict along left fibrations of the base to initial ones

Let `v` be an object under a coCartesian section `F` whose family of arrows has fibrewise initial
values, and `b : B' ⟶ B` a left fibration of the base over which the families out of the pulled
back section have fibrewise initial objects, preserved along coCartesian edges. The family of `v`
pulls back to one with initial values, so the restriction of `v` is strongly initial.

## Main results

* `InfinityCat.sectionUnder.exists_isStronglyInitial_pulled`: the restriction.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.sectionUnder

open arrowsPushforward (pulledSection pulledSection_fst pulledSection_snd)

variable {A B B' N X S Z : SSet.{u}} {q : X ⟶ S} {t : Z _⦋0⦌} {p : N ⟶ B} {h : A ⟶ B}
  {F : A ⟶ N}

/-- **An object with fibrewise initial values stays strongly initial over a left fibration of the
base.** -/
theorem exists_isStronglyInitial_pulled [Quasicategory B] (hq : IsCoCartesianFibration q)
    {g : B ⊗ Z ⟶ S} {g' : A ⊗ Z ⟶ S} {toX : N ⟶ X}
    (hsq : IsPullback toX p q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g))
    (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    {G : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
      (fibre (coCartesianSectionsProj q g') t : SSet.{u})}
    {c : (fibre (coCartesianSectionsProj q g') t : SSet.{u}) _⦋0⦌} {v : (underObjects G c) _⦋0⦌}
    {Φ : B ⊗ Δ[0] ⟶ N} (hΦ : Φ ≫ p = fst B Δ[0])
    (hΦX : Φ ≫ toX = fibreSections.family (SSet.yonedaEquiv.symm v ≫ underObjects.base G c))
    (f : Over.mk Φ ⟶ arrowsPushforward p h F)
    (hf : sectionArrows.arrow (arrowsPushforward.restrict hΦ f) ≫ toX =
      paramCylinder A Δ[0] ≫ fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v)))
    (hvals : ∀ y : B _⦋0⦌, IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B)
      (f.left.app _ ((y, stdSimplex.obj₀Equiv.symm 0) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)))
    {b : B' ⟶ B} (hb : SSet.leftFibrations b) {g₁ : B' ⊗ Z ⟶ S} (hg₁ : b ▷ Z ≫ g = g₁)
    {g₁' : pullback h b ⊗ Z ⟶ S} (hg₁' : pullback.snd h b ▷ Z ≫ g₁ = g₁')
    {G₁ : (fibre (coCartesianSectionsProj q g₁) t : SSet.{u}) ⟶
      (fibre (coCartesianSectionsProj q g₁') t : SSet.{u})}
    (hG₁ : ∀ {T : SSet.{u}} (χ : T ⟶ (fibre (coCartesianSectionsProj q g₁) t : SSet.{u})),
      fibreSections.family (χ ≫ G₁) = pullback.snd h b ▷ T ≫ fibreSections.family χ)
    {c₁ : (fibre (coCartesianSectionsProj q g₁') t : SSet.{u}) _⦋0⦌}
    (hc₁ : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c₁ : T ⟶ _) =
      fst (pullback h b) T ≫ pullback.fst h b ≫ F ≫ toX)
    (hinit : ∀ w, ∃ z, (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).app _ z = w ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)) (𝟙 B') z)
    (hbc : ∀ (z z' : (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).left _⦋0⦌) (e : Edge z z'),
      IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)) (𝟙 B') z →
      IsCoCartesianEdge (pullback.snd p b) ((arrowsPushforward (pullback.snd p b)
        (pullback.snd h b) (pulledSection p h b F hF)).hom.app _ e.edge) →
      IsFibrewiseInitialOver (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)) (𝟙 B') z') :
    ∃ v₁ : (underObjects G₁ c₁) _⦋0⦌, IsStronglyInitial v₁ ∧
      fibreSections.family (SSet.yonedaEquiv.symm v₁ ≫ underObjects.base G₁ c₁) =
        b ▷ Δ[0] ≫ fibreSections.family (SSet.yonedaEquiv.symm v ≫ underObjects.base G c) ∧
      fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v₁)) =
        pullback.fst h b ▷ _ ≫
          fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v)) := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback hsq
  have := hb.innerFibration
  have : Quasicategory B' := quasicategory_of_innerFibration b
  have hsq₁ : IsPullback (pullback.fst p b ≫ toX) (pullback.snd p b) q
      (CartesianMonoidalCategory.lift (𝟙 B') (SSet.const t) ≫ g₁) := by
    rw [base_comp hg₁]
    exact (IsPullback.of_hasPullback p b).paste_horiz hsq
  have hp₁ : IsCoCartesianFibration (pullback.snd p b) := hq.of_isPullback hsq₁
  have := hp₁.1
  have : Quasicategory (pullback p b) := quasicategory_of_innerFibration (pullback.snd p b)
  have hF₁ : pulledSection p h b F hF ≫ pullback.snd p b = pullback.snd h b := pulledSection_snd hF
  have hpe₁ := fun x => Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
    (IsPullback.of_hasPullback p b) x
  have hFe₁ : ∀ e, IsCoCartesianEdge (pullback.snd p b) ((pulledSection p h b F hF).app _ e) :=
    fun e => (hpe₁ _).1 (by
      rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
      exact hFe _)
  have hc₁' : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c₁ : T ⟶ _) =
      fst (pullback h b) T ≫ pulledSection p h b F hF ≫ pullback.fst p b ≫ toX := fun T => by
    rw [hc₁, reassoc_of% (pulledSection_fst (p := p) (b := b) hF)]
  obtain ⟨ω, hω, hωa⟩ := arrowsPushforward.exists_arrowsBaseMap (p := p) (h := h) (b := b) hF
  let Φ₁ : B' ⊗ Δ[0] ⟶ pullback p b :=
    pullback.lift (b ▷ Δ[0] ≫ Φ) (fst B' _) (by rw [Category.assoc, hΦ, whiskerRight_fst])
  have hΦ₁ : Φ₁ ≫ pullback.snd p b = fst B' _ := pullback.lift_snd _ _ _
  have he₁ : Φ₁ ≫ pullback.fst p b = b ▷ Δ[0] ≫ Φ := pullback.lift_fst _ _ _
  let fz : Over.mk (Φ₁ ≫ pullback.fst p b) ⟶ arrowsPushforward p h F :=
    Over.homMk (b ▷ Δ[0] ≫ f.left) (by rw [Category.assoc, Over.w f]; exact he₁.symm)
  obtain ⟨f₁, hf₁⟩ := arrowsPushforward.exists_pulled hω hωa Φ₁ fz
  have hr := arrowsPushforward.restrict_pulled hΦ f hΦ₁ he₁ rfl hf₁
  have hvals₁ : ∀ w : B' _⦋0⦌, IsInitialOver (arrowsPushforwardProj (pullback.snd p b)
      (pullback.snd h b) (pulledSection p h b F hF))
        (f₁.left.app _ ((w, stdSimplex.obj₀Equiv.symm 0) : (B' ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) := by
    intro w
    obtain ⟨z', hz', hzi'⟩ := hinit w
    have hπ : (arrowsPushforwardProj (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).app _ (f₁.left.app _
          ((w, stdSimplex.obj₀Equiv.symm 0) : (B' ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) = w := by
      change (pullback.snd p b).app _ ((f₁.left ≫ (arrowsPushforward (pullback.snd p b)
        (pullback.snd h b) (pulledSection p h b F hF)).hom).app _ _) = w
      rw [show f₁.left ≫ (arrowsPushforward (pullback.snd p b) (pullback.snd h b)
        (pulledSection p h b F hF)).hom = Φ₁ from Over.w f₁]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₁ _) _
    have hi := (arrowsPushforward.isPulled_app hω hωa hf₁
      ((w, stdSimplex.obj₀Equiv.symm 0) : (B' ⊗ Δ[0] : SSet.{u}) _⦋0⦌)).isFibrewiseInitialOver_pulled
      hω hωa hb hp hFe (hvals (b.app _ w)) hzi' (hz'.trans hπ.symm)
    exact isInitialOver_arrowsPushforwardProj hp₁ hF₁ hFe₁ fun z'' x hx => hbc _ z'' x hi hx
  have hΦe : ∀ (x : B _⦋1⦌) (σ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (Φ.app _ (x, (Δ[0] : SSet.{u}).σ 0 σ)) := fun x σ =>
    (isCoCartesianEdge_toX hsq hq _).1 (by
      change IsCoCartesianEdge q ((Φ ≫ toX).app _ _)
      rw [hΦX]
      exact fibreSections.isCoCartesianEdge_family _ x σ)
  have hΦ₁e : ∀ (x : B' _⦋1⦌) (σ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge (pullback.snd p b) (Φ₁.app _ (x, (Δ[0] : SSet.{u}).σ 0 σ)) := fun x σ =>
    (hpe₁ _).1 (by
      change IsCoCartesianEdge p ((Φ₁ ≫ pullback.fst p b).app _ _)
      rw [he₁]
      exact hΦe (b.app _ x) σ)
  obtain ⟨v₁, hv₁Φ, hv₁w⟩ := exists_underObjects hsq₁ hq hg₁' hF₁ hFe₁ hG₁ hc₁' Φ₁ hΦ₁ hΦ₁e
    (arrowsPushforward.restrict hΦ₁ f₁) (arrowsPushforward.restrict_proj hΦ₁ f₁)
  obtain ⟨v₁, rfl⟩ := SSet.yonedaEquiv.symm.surjective v₁
  refine ⟨v₁, isStronglyInitial_of_values hsq₁ hg₁' hF₁ hFe₁ hG₁ hc₁' hq hΦ₁ hv₁Φ.symm f₁
    hv₁w.symm hvals₁, by rw [hv₁Φ, reassoc_of% he₁, hΦX], paramCylinder_cancel ?_⟩
  rw [hv₁w, reassoc_of% (whiskerRight_paramCylinder (pullback.fst h b) Δ[0]), ← hf]
  have er := congrArg sectionArrows.arrow hr
  rw [sectionArrows.arrow_comp, sectionArrows.arrow_comp, hωa, ← Category.assoc,
    ← sectionArrows.arrow_comp, Category.comp_id] at er
  rw [reassoc_of% er]

end InfinityCat.sectionUnder
