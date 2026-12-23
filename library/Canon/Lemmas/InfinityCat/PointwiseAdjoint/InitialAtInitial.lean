import Canon.Lemmas.InfinityCat.CoCartesianSectionsInitial
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftStraighten.Lifting
import Canon.Lemmas.InfinityCat.PointwiseAdjoint.LeftFamily
import Canon.Lemmas.InfinityCat.StronglyInitialContraction

/-!
# Fibrewise initial families at a strongly initial vertex

Let `p : N ⟶ B` be a coCartesian fibration whose base has a strongly initial vertex `y` and `F` a
coCartesian section over `h : A ⟶ B`. Sections of `p` are then determined by their values at `y`,
so the part over `y` of the pushforward of the arrows out of `F` is that of the sections under
`F`: a section with a family of arrows under which boundaries fill gives a vertex over `y` that is
fibrewise initial. This is the step from a left adjoint of restriction to the pointwise criterion.

## Main results

* `InfinityCat.arrowsPushforward.isFibrewiseInitialOver_family`: any such family is fibrewise
  initial, with `InfinityCat.arrowsPushforward.exists_isFibrewiseInitialOver`.
-/

universe u

open CategoryTheory SSet SSet.ArrowRetraction Simplicial MonoidalCategory
open CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat.arrowsPushforward

variable {A B N : SSet.{u}} {p : N ⟶ B} {h : A ⟶ B} {F : A ⟶ N}

/-- A family of arrows through a section under which all boundaries fill is fibrewise initial at
a strongly initial vertex of the base. -/
theorem isFibrewiseInitialOver_family [Quasicategory B] (hp : IsCoCartesianFibration p)
    (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e)) {y : B _⦋0⦌}
    (hy : IsStronglyInitial y) (Φ₀ : B ⊗ Δ[0] ⟶ N) (hΦ₀ : Φ₀ ≫ p = fst B Δ[0])
    (hΦ₀e : ∀ (e : B _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (Φ₀.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)))
    (w₀ : A ⊗ Δ[0] ⟶ arrowsFromSection p h F)
    (f₀ : Over.mk Φ₀ ⟶ arrowsPushforward p h F) (hf₀ : restrict hΦ₀ f₀ = w₀)
    (hfill : ∀ (n : ℕ) (Φ : B ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N) (hΦ : Φ ≫ p = fst B _)
      (w : A ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ arrowsFromSection p h F),
      (∀ (e : B _⦋1⦌) τ, IsCoCartesianEdge p (Φ.app _ (e, (∂Δ[n + 1] : SSet.{u}).σ 0 τ))) →
      w ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
        sectionComma.endPoint p h Φ hΦ →
      B ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Φ = Φ₀ →
      A ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ w = w₀ →
      ∃ (Φ' : B ⊗ Δ[n + 1] ⟶ N) (hΦ' : Φ' ≫ p = fst B _)
        (w' : A ⊗ Δ[n + 1] ⟶ arrowsFromSection p h F),
        (∀ (e : B _⦋1⦌) τ, IsCoCartesianEdge p (Φ'.app _ (e, (Δ[n + 1] : SSet.{u}).σ 0 τ))) ∧
        w' ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
          sectionComma.endPoint p h Φ' hΦ' ∧
        B ◁ ∂Δ[n + 1].ι ≫ Φ' = Φ ∧ A ◁ ∂Δ[n + 1].ι ≫ w' = w) :
    IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B)
      (f₀.left.app _ ((y, stdSimplex.obj₀Equiv.symm 0) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)) := by
  have := hp.1
  have : Quasicategory N := quasicategory_of_innerFibration p
  set r := (arrowsPushforward p h F).hom
  have hr : SSet.leftFibrations r := leftFibrations_arrowsPushforward hF hFe
  obtain ⟨c, hc₀, hc₁, hcv⟩ := hy.exists_contraction
  let pt : (Δ[0] : SSet.{u}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let z := f₀.left.app _ ((y, pt) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)
  have hz : (arrowsPushforwardProj p h F).app _ z = y := by
    change p.app _ ((f₀.left ≫ r).app _ _) = y
    rw [show f₀.left ≫ r = Φ₀ from Over.w f₀]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀ _)
      ((y, pt) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)
  intro n σ τ hσ hσ₀ hτ
  rw [Category.comp_id] at hτ
  change τ = SSet.const _ at hτ
  rw [hz] at hτ
  subst hτ
  let j : (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u}) := SSet.const (boundaryVertex n 0)
  have : Mono j := (NatTrans.mono_iff_mono_app _).2 fun d => (mono_iff_injective _).2
    fun a b _ => SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  have hj₀ : lift (SSet.const y) (𝟙 (Δ[0] : SSet.{u})) ≫ f₀.left = j ≫ σ := by
    rw [const_comp, hσ₀, ← SSet.yonedaEquiv_symm_zero z]
    refine SSet.yonedaEquiv.injective ?_
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
    refine congrArg (f₀.left.app _) (Prod.ext ?_
      (SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _))
    exact const_app_zero y (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  -- the sections through the boundary
  obtain ⟨Φ, hΦ, hΦj, hΦy, hΦe⟩ := hp.exists_family_extension_of_contraction hc₀ hc₁ hcv j
    (fst B _) Φ₀ (σ ≫ r) (by rw [whiskerLeft_fst, hΦ₀])
    (by rw [Category.assoc, lift_fst]; exact hσ.trans (comp_const _ _))
    (by rw [← Category.assoc j, ← hj₀, Category.assoc]; exact congrArg (_ ≫ ·) (Over.w f₀).symm)
    hΦ₀e
  -- the families of arrows through the boundary
  obtain ⟨g, hgr, hgj, hgy, -⟩ :=
    (SSet.leftFibrations.isCoCartesianFibration hr).exists_family_extension_of_contraction
      hc₀ hc₁ hcv j Φ f₀.left σ (by rw [hΦj]; exact Over.w f₀) hΦy.symm hj₀
      fun e k => SSet.leftFibrations.isCoCartesianEdge hr _
  let fg : Over.mk Φ ⟶ arrowsPushforward p h F := Over.homMk g hgr
  obtain ⟨Φ', hΦ', w', hΦ'e, hw', hΦ'Φ, hw'w⟩ := hfill n Φ hΦ (restrict hΦ fg) hΦe
    (restrict_proj hΦ fg) hΦj (by rw [← restrict_comp j hΦj hΦ hΦ₀ fg f₀ hgj, hf₀])
  obtain ⟨f', hf'⟩ := exists_family hp hF hFe hΦ' hΦ'e w' hw'
  let fb : Over.mk Φ ⟶ arrowsPushforward p h F := Over.homMk (B ◁ ∂Δ[n + 1].ι ≫ f'.left) (by
    rw [Category.assoc, Over.w f']
    exact hΦ'Φ)
  obtain ⟨H, hHr, hH₀, hH₁⟩ := exists_homotopy hp hF hFe hΦ hΦe fg fb (by
    rw [restrict_comp ∂Δ[n + 1].ι hΦ'Φ hΦ' hΦ f' fb rfl, hf', hw'w])
  have : Mono (B ◁ ∂Δ[n + 1].ι) := (NatTrans.mono_iff_mono_app _).2 fun d =>
    (mono_iff_injective _).2 fun a b e => Prod.ext (congrArg Prod.fst e :)
      (Subtype.ext (congrArg Prod.snd e :))
  obtain ⟨L, hLr, hLi, -⟩ := hr.exists_homotopy_lift_one_of_const (B ◁ ∂Δ[n + 1].ι) Φ' H f'.left
    (by rw [hΦ'Φ]; exact hHr) (Over.w f') hH₁.symm
  refine ⟨lift (SSet.const y) (𝟙 Δ[n + 1]) ≫ ι₀ ≫ L, ?_, ?_⟩
  · have e : ∂Δ[n + 1].ι ≫ lift (SSet.const y) (𝟙 Δ[n + 1]) ≫ ι₀ =
        lift (SSet.const y) (𝟙 (∂Δ[n + 1] : SSet.{u})) ≫ ι₀ ≫ (B ◁ ∂Δ[n + 1].ι) ▷ Δ[1] := rfl
    rw [reassoc_of% e, hLi, hH₀]
    exact hgy
  · simp only [Category.assoc]
    rw [reassoc_of% hLr, ι₀_fst_assoc, hΦ', lift_fst]
    rfl

/-- A vertex with a section through it and a family of arrows, under which all boundaries fill,
gives a fibrewise initial vertex over a strongly initial vertex of the base. -/
theorem exists_isFibrewiseInitialOver [Quasicategory B] (hp : IsCoCartesianFibration p)
    (hF : F ≫ p = h) (hFe : ∀ e, IsCoCartesianEdge p (F.app _ e)) {y : B _⦋0⦌}
    (hy : IsStronglyInitial y) (Φ₀ : B ⊗ Δ[0] ⟶ N) (hΦ₀ : Φ₀ ≫ p = fst B Δ[0])
    (hΦ₀e : ∀ (e : B _⦋1⦌) (τ : (Δ[0] : SSet.{u}) _⦋0⦌),
      IsCoCartesianEdge p (Φ₀.app _ (e, (Δ[0] : SSet.{u}).σ 0 τ)))
    (w₀ : A ⊗ Δ[0] ⟶ arrowsFromSection p h F)
    (hw₀ : w₀ ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
      sectionComma.endPoint p h Φ₀ hΦ₀)
    (hfill : ∀ (n : ℕ) (Φ : B ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ N) (hΦ : Φ ≫ p = fst B _)
      (w : A ⊗ (∂Δ[n + 1] : SSet.{u}) ⟶ arrowsFromSection p h F),
      (∀ (e : B _⦋1⦌) τ, IsCoCartesianEdge p (Φ.app _ (e, (∂Δ[n + 1] : SSet.{u}).σ 0 τ))) →
      w ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
        sectionComma.endPoint p h Φ hΦ →
      B ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ Φ = Φ₀ →
      A ◁ (SSet.const (boundaryVertex n 0) : (Δ[0] : SSet.{u}) ⟶ _) ≫ w = w₀ →
      ∃ (Φ' : B ⊗ Δ[n + 1] ⟶ N) (hΦ' : Φ' ≫ p = fst B _)
        (w' : A ⊗ Δ[n + 1] ⟶ arrowsFromSection p h F),
        (∀ (e : B _⦋1⦌) τ, IsCoCartesianEdge p (Φ'.app _ (e, (Δ[n + 1] : SSet.{u}).σ 0 τ))) ∧
        w' ≫ sectionArrows.proj p (pullback.snd p h ≫ F) (pullback.fst p h) =
          sectionComma.endPoint p h Φ' hΦ' ∧
        B ◁ ∂Δ[n + 1].ι ≫ Φ' = Φ ∧ A ◁ ∂Δ[n + 1].ι ≫ w' = w) :
    ∃ z, (arrowsPushforwardProj p h F).app _ z = y ∧
      IsFibrewiseInitialOver (arrowsPushforwardProj p h F) (𝟙 B) z := by
  obtain ⟨f₀, hf₀⟩ := exists_family hp hF hFe hΦ₀ hΦ₀e w₀ hw₀
  refine ⟨_, ?_, isFibrewiseInitialOver_family hp hF hFe hy Φ₀ hΦ₀ hΦ₀e w₀ f₀ hf₀ hfill⟩
  change p.app _ ((f₀.left ≫ (arrowsPushforward p h F).hom).app _ _) = y
  rw [show f₀.left ≫ (arrowsPushforward p h F).hom = Φ₀ from Over.w f₀]
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hΦ₀ _)
    ((y, stdSimplex.obj₀Equiv.symm 0) : (B ⊗ Δ[0] : SSet.{u}) _⦋0⦌)

end InfinityCat.arrowsPushforward
