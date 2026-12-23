import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftCriterion
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.UniversalAlongLeft

/-!
# Strong initiality of objects under a section is local on the base

Let `q` be a coCartesian fibration and `v` an object under a coCartesian section `c` for
restriction of sections along `h : A ⟶ B`.  If every vertex of `B` is the image of a strongly
initial vertex under a left fibration `m` along which `v` restricts to a strongly initial object,
then `v` is strongly initial: the values of its family are fibrewise initial, and they are carried
to one another along coCartesian edges.

## Main results

* `LanglandsSpectral.isStronglyInitial_of_forall_pulled`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace LanglandsSpectral

open InfinityCat InfinityCat.sectionUnder
open InfinityCat.arrowsPushforward (pulledSection pulledSection_fst pulledSection_snd)

variable {A B N X S Z : SSet.{u}} {q : X ⟶ S} {t : Z _⦋0⦌} {p : N ⟶ B} {h : A ⟶ B} {F : A ⟶ N}

/-- **An object under a section is strongly initial when its restrictions to strongly initial
vertices along left fibrations are.** -/
theorem isStronglyInitial_of_forall_pulled [Quasicategory B] (hq : IsCoCartesianFibration q)
    {g : B ⊗ Z ⟶ S} {g' : A ⊗ Z ⟶ S} {toX : N ⟶ X}
    (hsq : IsPullback toX p q (CartesianMonoidalCategory.lift (𝟙 B) (SSet.const t) ≫ g))
    (hga : h ▷ Z ≫ g = g') (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e))
    {G : (fibre (coCartesianSectionsProj q g) t : SSet.{u}) ⟶
      (fibre (coCartesianSectionsProj q g') t : SSet.{u})}
    (hG : ∀ {T : SSet.{u}} (φ : T ⟶ (fibre (coCartesianSectionsProj q g) t : SSet.{u})),
      fibreSections.family (φ ≫ G) = h ▷ T ≫ fibreSections.family φ)
    {c : (fibre (coCartesianSectionsProj q g') t : SSet.{u}) _⦋0⦌}
    (hc : ∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c : T ⟶ _) =
      fst A T ≫ F ≫ toX)
    (v : (underObjects G c) _⦋0⦌)
    (hv : ∀ w : B _⦋0⦌, ∃ (B'' : SSet.{u}) (m : B'' ⟶ B) (y : B'' _⦋0⦌)
      (g₂ : B'' ⊗ Z ⟶ S) (g₂' : pullback h m ⊗ Z ⟶ S)
      (G' : (fibre (coCartesianSectionsProj q g₂) t : SSet.{u}) ⟶
        (fibre (coCartesianSectionsProj q g₂') t : SSet.{u})),
      SSet.leftFibrations m ∧ m.app _ y = w ∧ IsStronglyInitial y ∧ m ▷ Z ≫ g = g₂ ∧
      pullback.snd h m ▷ Z ≫ g₂ = g₂' ∧
      (∀ (T : SSet.{u}) (φ : T ⟶ (fibre (coCartesianSectionsProj q g₂) t : SSet.{u})),
        fibreSections.family (φ ≫ G') = pullback.snd h m ▷ T ≫ fibreSections.family φ) ∧
      ∀ (c' : (fibre (coCartesianSectionsProj q g₂') t : SSet.{u}) _⦋0⦌),
        (∀ T : SSet.{u}, fibreSections.family (SSet.const (X := T) c' : T ⟶ _) =
          pullback.fst h m ▷ T ≫ fibreSections.family (SSet.const (X := T) c : T ⟶ _)) →
        ∀ v' : (underObjects G' c') _⦋0⦌,
          fibreSections.family (SSet.yonedaEquiv.symm v' ≫ underObjects.base G' c') =
            m ▷ Δ[0] ≫ fibreSections.family (SSet.yonedaEquiv.symm v ≫ underObjects.base G c) →
          fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v')) =
            pullback.fst h m ▷ _ ≫
              fibreSections.family (underObjects.homotopy (SSet.yonedaEquiv.symm v)) →
          IsStronglyInitial v') :
    IsStronglyInitial v := by
  have hp : IsCoCartesianFibration p := hq.of_isPullback hsq
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration p
  obtain ⟨Φ, hΦ, w, hΦX, hw, hwX⟩ := exists_families hsq hga hF hG hc (SSet.yonedaEquiv.symm v)
  have hΦe : ∀ (e : B _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (Φ.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)) := fun e τ =>
    (isCoCartesianEdge_toX hsq hq _).1 (by
      change IsCoCartesianEdge q ((Φ ≫ toX).app _ _)
      rw [hΦX]
      exact fibreSections.isCoCartesianEdge_family _ e τ)
  obtain ⟨f, hf⟩ := arrowsPushforward.exists_family hp hF hFe hΦ hΦe w hw
  let π := arrowsPushforwardProj p h F
  let r := (arrowsPushforward p h F).hom
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  have hfπ : ∀ {n : SimplexCategoryᵒᵖ} (x : (B ⊗ Δ[0] : SSet.{u}).obj n),
      π.app n (f.left.app n x) = x.1 := fun x => by
    change p.app _ ((f.left ≫ r).app _ x) = _
    rw [show f.left ≫ r = Φ from Over.w f]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) x
  -- the values of the family are fibrewise initial
  have hvals : ∀ b : B _⦋0⦌, IsFibrewiseInitialOver π (𝟙 B)
      (f.left.app _ ((b, pt) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) := by
    intro b
    obtain ⟨B'', m, y, g₂, g₂', G', hm, rfl, hy, hg₂, hg₂', hG', hv'⟩ := hv b
    have hsq₂ : IsPullback (pullback.fst p m ≫ toX) (pullback.snd p m) q
        (CartesianMonoidalCategory.lift (𝟙 B'') (SSet.const t) ≫ g₂) := by
      rw [base_comp hg₂]
      exact (IsPullback.of_hasPullback p m).paste_horiz hsq
    let F₂ := pulledSection p h m F hF
    have hF₂ : F₂ ≫ pullback.snd p m = pullback.snd h m := pulledSection_snd hF
    have hpe₂ := fun x => Straightening.isCoCartesianEdge_app_iff_of_isPullback hp
      (IsPullback.of_hasPullback p m) x
    have hFe₂ : ∀ e, IsCoCartesianEdge (pullback.snd p m) (F₂.app _ e) := fun e => (hpe₂ _).1 (by
      rw [← NatTrans.comp_app_apply, pulledSection_fst, NatTrans.comp_app_apply]
      exact hFe _)
    obtain ⟨ω, hω, hωa⟩ := arrowsPushforward.exists_arrowsBaseMap (p := p) (h := h) (b := m) hF
    let Φ₂ : B'' ⊗ Δ[0] ⟶ pullback p m :=
      pullback.lift (m ▷ Δ[0] ≫ Φ) (fst B'' _) (by rw [Category.assoc, hΦ, whiskerRight_fst])
    have he : Φ₂ ≫ pullback.fst p m = m ▷ Δ[0] ≫ Φ := pullback.lift_fst _ _ _
    refine arrowsPushforward.isFibrewiseInitialOver_app_of_pulled hm hp hFe hω hωa hΦ hΦe f hy
      (pullback.lift_snd _ _ _) he fun w₀ hw₀ω hw₀p => ?_
    have hΦ₂e : ∀ (e : B'' _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
        IsCoCartesianEdge (pullback.snd p m) (Φ₂.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)) :=
      fun e τ => (hpe₂ _).1 (by
        change IsCoCartesianEdge _ ((Φ₂ ≫ pullback.fst p m).app _ _)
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
      rw [hc', hc, whiskerRight_fst_assoc,
        reassoc_of% (pulledSection_fst (p := p) (b := m) hF)]
    · rw [hf'Φ, reassoc_of% he, hΦX]
    · refine paramCylinder_cancel ?_
      rw [hf'w, reassoc_of% (whiskerRight_paramCylinder (pullback.fst h m) Δ[0]), ← hwX, ← hf]
      have e := congrArg sectionArrows.arrow hw₀ω
      rw [sectionArrows.arrow_comp, sectionArrows.arrow_comp, hωa, ← Category.assoc,
        ← sectionArrows.arrow_comp, Category.comp_id] at e
      rw [reassoc_of% e]
  -- and carried to one another along coCartesian edges
  have hr : SSet.leftFibrations r := leftFibrations_arrowsPushforward hF hFe
  have := hr.innerFibration
  have : InnerFibration π := ⟨innerFibrations.comp_mem _ _ hr.innerFibration.mem hp.1.mem⟩
  have : Quasicategory (arrowsPushforward p h F).left := quasicategory_of_innerFibration r
  refine isStronglyInitial_of_values hsq hga hF hFe hG hc hq hΦ hΦX f (by rw [hf, hwX]) fun b =>
    isInitialOver_arrowsPushforwardProj hp hF hFe fun z' e he => ?_
  let x := π.app _ e.edge
  have hx : B.δ 1 x = b := by
    rw [← SSet.δ_naturality_apply, e.src_eq]
    exact hfπ _
  let d := f.left.app _ ((x, (Δ[0] : SSet.{u}).σ 0 pt) : (B ⊗ Δ[0] : SSet.{u}) _⦋1⦌)
  have hd : ∀ i, (arrowsPushforward p h F).left.δ i d =
      f.left.app _ ((B.δ i x, pt) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌) := fun i => by
    refine (SSet.δ_naturality_apply f.left i _).symm.trans
      (congrArg (f.left.app _) (Prod.ext rfl ?_))
    exact SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  obtain ⟨ε, hε, hεπ⟩ := exists_invertible_edge_of_lifts hp.1 hr d e.edge
    (by rw [hd, hx, e.src_eq])
    (show x = π.app _ d from
      (hfπ ((x, (Δ[0] : SSet.{u}).σ 0 pt) : (B ⊗ Δ[0] : SSet.{u}) _⦋1⦌)).symm)
    (by
      change IsCoCartesianEdge _ ((f.left ≫ r).app _ _)
      rw [show f.left ≫ r = Φ from Over.w f]
      exact hΦe _ _)
    he
  have h' : IsFibrewiseInitialOver π (𝟙 B) ((arrowsPushforward p h F).left.δ 0 d) :=
    (hd 0).symm ▸ hvals _
  exact e.tgt_eq ▸ h'.of_edge ε hε hεπ

end LanglandsSpectral

end
