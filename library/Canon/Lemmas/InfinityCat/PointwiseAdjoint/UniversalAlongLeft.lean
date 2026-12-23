import Canon.Lemmas.InfinityCat.PointwiseAdjoint.BaseChangeInitial
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftUnderObjects

/-!
# The pointwise criterion from a universal vertex over a left fibration of the base

Let `q : X ⟶ S` be a coCartesian fibration, `p : N ⟶ B` its pullback along `g (-, t)`, `h : A ⟶ B`,
`F` a coCartesian section of `p` over `h` and `b : B' ⟶ B` a left fibration. Let `v` be an object
under the restriction of `F` to the pullback of `h` to `B'`, in the sections over `B'`, such that
every vertex of `B'` is the image of a strongly initial vertex along a left fibration `m` over
which the pullback of `v` is strongly initial. Then the families of arrows out of `F` have a
fibrewise initial object over every vertex in the image of `b`, preserved along coCartesian edges.

## Main results

* `InfinityCat.sectionUnder.exists_isFibrewiseInitialOver_of_vertex`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.sectionUnder

open arrowsPushforward (pulledSection pulledSection_fst pulledSection_snd)

variable {A A' A'' B B' B'' N X S Z : SSet.{u}} {q : X ⟶ S} {t : Z _⦋0⦌} {p : N ⟶ B} {h : A ⟶ B}
  {F : A ⟶ N}

/-- The movement of the parameter is natural in the space. -/
theorem whiskerRight_paramCylinder {A₁ A₂ : SSet.{u}} (k : A₁ ⟶ A₂) (T : SSet.{u}) :
    paramCylinder A₁ T ≫ k ▷ (T ⊗ Δ[1]) = (Δ[1] : SSet.{u}) ◁ (k ▷ T) ≫ paramCylinder A₂ T := by
  ext ⟨⟨d⟩⟩ ⟨x, y, z⟩ <;> rfl

/-- **The pointwise criterion from a vertex under the section, universal after every change to a
vertex.** -/
theorem exists_isFibrewiseInitialOver_of_vertex [Quasicategory B] (hq : IsCoCartesianFibration q)
    {g : B ⊗ Z ⟶ S} {toX : N ⟶ X}
    (hsq : IsPullback toX p q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g))
    (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    {b : B' ⟶ B} (hb : SSet.leftFibrations b) {g₁ : B' ⊗ Z ⟶ S} (hg₁ : b ▷ Z ≫ g = g₁)
    {g₁' : pullback h b ⊗ Z ⟶ S} (hg₁' : pullback.snd h b ▷ Z ≫ g₁ = g₁')
    {G : (fibre (coCartesianSectionsProj q g₁) t : SSet.{u}) ⟶
      (fibre (coCartesianSectionsProj q g₁') t : SSet.{u})}
    (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g₁) t : SSet.{u})),
      fibreSections.family (φ ≫ G) = pullback.snd h b ▷ T ≫ fibreSections.family φ)
    {c : (fibre (coCartesianSectionsProj q g₁') t : SSet.{u}) _⦋0⦌}
    (hc : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
      fst (pullback h b) T ≫ pullback.fst h b ≫ F ≫ toX)
    (v : (underObjects G c) _⦋0⦌)
    (hv : ∀ w : B' _⦋0⦌, ∃ (B'' : SSet.{u}) (m : B'' ⟶ B') (y : B'' _⦋0⦌)
      (g₂ : B'' ⊗ Z ⟶ S) (g₂' : pullback (pullback.snd h b) m ⊗ Z ⟶ S)
      (G' : (fibre (coCartesianSectionsProj q g₂) t : SSet.{u}) ⟶
        (fibre (coCartesianSectionsProj q g₂') t : SSet.{u})),
      SSet.leftFibrations m ∧ m.app _ y = w ∧ IsStronglyInitial y ∧ m ▷ Z ≫ g₁ = g₂ ∧
      pullback.snd (pullback.snd h b) m ▷ Z ≫ g₂ = g₂' ∧
      (∀ (T : SSet.{u}) (φ : T ⟶ (fibre (coCartesianSectionsProj q g₂) t : SSet.{u})),
        fibreSections.family (φ ≫ G') =
          pullback.snd (pullback.snd h b) m ▷ T ≫ fibreSections.family φ) ∧
      ∀ (c' : (fibre (coCartesianSectionsProj q g₂') t : SSet.{u}) _⦋0⦌),
        (∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c' : T ⟶ _) =
          pullback.fst (pullback.snd h b) m ▷ T ≫
            fibreSections.family (SSet.const (X := T) c : T ⟶ _)) →
        ∀ v' : (underObjects G' c') _⦋0⦌,
          fibreSections.family (SSet.yonedaEquiv.symm v' ≫ underObjects.base G' c') =
            m ▷ Δ[0] ≫ fibreSections.family (SSet.yonedaEquiv.symm v ≫ underObjects.base G c) →
          fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v')) =
            pullback.fst (pullback.snd h b) m ▷ _ ≫
              fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v)) →
          IsStronglyInitial v')
    (y' : B' _⦋0⦌) :
    (∃ z, (arrowsPushforwardProj p h F).app _ z = b.app _ y' ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z) ∧
    ∀ (z z' : (arrowsPushforward p h F).left _⦋0⦌) (e : Edge z z'),
      (arrowsPushforwardProj p h F).app _ z = b.app _ y' →
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z →
      IsCoCartesianEdge p ((arrowsPushforward p h F).hom.app _ e.edge) →
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z' := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback hsq
  have := hb.innerFibration
  have : Quasicategory B' := quasicategory_of_innerFibration b
  -- the square over `B'`
  have hsq₁ : IsPullback (pullback.fst p b ≫ toX) (pullback.snd p b) q
      (CartesianMonoidalCategory.lift (𝟙 B') (SSet.const t) ≫ g₁) := by
    rw [base_comp hg₁]
    exact (IsPullback.of_hasPullback p b).paste_horiz hsq
  have hp₁ : IsCoCartesianFibration (pullback.snd p b) := hq.of_isPullback hsq₁
  have hF₁ : pulledSection p h b F hF ≫ pullback.snd p b = pullback.snd h b := pulledSection_snd hF
  have hpe₁ : ∀ x, IsCoCartesianEdge p ((pullback.fst p b).app _ x) ↔
      IsCoCartesianEdge (pullback.snd p b) x := fun x =>
    Straightening.isCoCartesianEdge_app_iff_of_isPullback hp (IsPullback.of_hasPullback p b) x
  have hFe₁ : ∀ e, IsCoCartesianEdge (pullback.snd p b) ((pulledSection p h b F hF).app _ e) :=
    fun e => (hpe₁ _).1 (by
      rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
      exact hFe _)
  have hc₁ : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
      fst (pullback h b) T ≫ pulledSection p h b F hF ≫ pullback.fst p b ≫ toX := fun T => by
    rw [hc, reassoc_of% (pulledSection_fst (p := p) (b := b) hF)]
  obtain ⟨Φ, hΦ, w, hΦX, hw, hwX⟩ :=
    exists_families hsq₁ hg₁' hF₁ hG hc₁ (SSet.yonedaEquiv.symm v)
  have hΦe : ∀ (e : B' _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge (pullback.snd p b) (Φ.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)) := fun e τ =>
    (isCoCartesianEdge_toX hsq₁ hq _).1 (by
      change IsCoCartesianEdge q ((Φ ≫ pullback.fst p b ≫ toX).app _ _)
      rw [hΦX]
      exact fibreSections.isCoCartesianEdge_family _ e τ)
  obtain ⟨f, hf⟩ := arrowsPushforward.exists_family hp₁ hF₁ hFe₁ hΦ hΦe w hw
  obtain ⟨ω, hω, hωa⟩ := arrowsPushforward.exists_arrowsBaseMap (p := p) (h := h) (b := b) hF
  refine arrowsPushforward.exists_isFibrewiseInitialOver_of_values hb hp hFe hω hωa hΦ hΦe f
    (fun w₁ => ?_) y'
  obtain ⟨B'', m, y, g₂, g₂', G', hm, rfl, hy, hg₂, hg₂', hG', hv'⟩ := hv w₁
  -- the square over `B''`
  have hsq₂ : IsPullback (pullback.fst (pullback.snd p b) m ≫ pullback.fst p b ≫ toX)
      (pullback.snd (pullback.snd p b) m) q
      (CartesianMonoidalCategory.lift (𝟙 B'') (SSet.const t) ≫ g₂) := by
    rw [base_comp hg₂]
    exact (IsPullback.of_hasPullback (pullback.snd p b) m).paste_horiz hsq₁
  let F₂ := pulledSection (pullback.snd p b) (pullback.snd h b) m (pulledSection p h b F hF) hF₁
  have hF₂ : F₂ ≫ pullback.snd (pullback.snd p b) m = pullback.snd (pullback.snd h b) m :=
    pulledSection_snd hF₁
  have hpe₂ := fun x => Straightening.isCoCartesianEdge_app_iff_of_isPullback hp₁
    (IsPullback.of_hasPullback (pullback.snd p b) m) x
  have hFe₂ : ∀ e, IsCoCartesianEdge (pullback.snd (pullback.snd p b) m) (F₂.app _ e) :=
    fun e => (hpe₂ _).1 (by
      rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
      exact hFe₁ _)
  obtain ⟨ω₂, hω₂, hωa₂⟩ := arrowsPushforward.exists_arrowsBaseMap (p := pullback.snd p b)
    (h := pullback.snd h b) (b := m) hF₁
  let Φ₂ : B'' ⊗ Δ[0] ⟶ pullback (pullback.snd p b) m :=
    pullback.lift (m ▷ Δ[0] ≫ Φ) (fst B'' _) (by rw [Category.assoc, hΦ, whiskerRight_fst])
  have he : Φ₂ ≫ pullback.fst (pullback.snd p b) m = m ▷ Δ[0] ≫ Φ := pullback.lift_fst _ _ _
  refine arrowsPushforward.isFibrewiseInitialOver_app_of_pulled hm hp₁ hFe₁ hω₂ hωa₂ hΦ hΦe f hy
    (pullback.lift_snd _ _ _) he fun w₀ hw₀ω hw₀p => ?_
  have hΦ₂e : ∀ (e : B'' _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge (pullback.snd (pullback.snd p b) m)
        (Φ₂.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)) := fun e τ => (hpe₂ _).1 (by
    change IsCoCartesianEdge _ ((Φ₂ ≫ pullback.fst (pullback.snd p b) m).app _ _)
    rw [he]
    exact hΦe _ τ)
  obtain ⟨c', hc'⟩ := exists_vertex hsq₂ hq hg₂' F₂ hF₂ hFe₂
  obtain ⟨f', hf'Φ, hf'w⟩ := exists_underObjects hsq₂ hq hg₂' hF₂ hFe₂ (G := G')
    (fun φ => hG' _ φ) hc' Φ₂ (pullback.lift_snd _ _ _) hΦ₂e w₀ hw₀p
  obtain ⟨v', rfl⟩ := SSet.yonedaEquiv.symm.surjective f'
  intro n Ψ hΨ w' hΨe hw' hΨj hw'j
  refine exists_fill hsq₂ hq hg₂' hF₂ hFe₂ (fun φ => hG' _ φ) hc' (hv' c' ?_ v' ?_ ?_)
    hf'Φ.symm hf'w.symm n Ψ hΨ w' hΨe hw' hΨj hw'j
  · intro T
    rw [hc', hc₁, whiskerRight_fst_assoc,
      reassoc_of% (pulledSection_fst (p := pullback.snd p b) (b := m) hF₁)]
  · rw [hf'Φ, reassoc_of% he, hΦX]
  · refine paramCylinder_cancel ?_
    rw [hf'w, reassoc_of% (whiskerRight_paramCylinder (pullback.fst (pullback.snd h b) m) Δ[0]),
      ← hwX, ← hf]
    have e := congrArg sectionArrows.arrow hw₀ω
    rw [sectionArrows.arrow_comp, sectionArrows.arrow_comp, hωa₂, ← Category.assoc,
      ← sectionArrows.arrow_comp, Category.comp_id] at e
    rw [reassoc_of% e]

end InfinityCat.sectionUnder
