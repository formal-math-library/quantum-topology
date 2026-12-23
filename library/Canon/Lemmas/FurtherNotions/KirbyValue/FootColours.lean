/-
The value of a picture as a function of the colours in the feet of one handle.
-/
import Canon.Lemmas.FurtherNotions.KirbyPlug.TwoCoupons
import Canon.Lemmas.FurtherNotions.KirbyValue.Exists

/-!
# The colours in the feet of one handle

The value of the picture of a framed link that runs over 1-handles depends on the colours of the two
coupons in the feet of one handle only through their tensor product.

## Main results

* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsDrawn.presentedVal_eq`: two pictures with such
  colours have the same value.
* `FurtherNotions.RelativeHandlebody.OneHandlebody.IsStraight.eq_of_pictures`: the same for two values
  that are given by all pictures with such colours.
-/

open Set Function Metric CategoryTheory MonoidalCategory RibbonGraphB FurtherNotions.KirbyPlug

noncomputable section

namespace FurtherNotions.RelativeHandlebody.OneHandlebody

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C] {s t n : ℕ}
  {V : OneHandlebody s t} {ρ : AttachingMap → Bool → ℝ} {g : Fin n → ℝ × ℝ → V.region.Front} {X : C}
  {u u' : AttachingMap → Bool → Arrow C} {D D' : Diagram (footBoundary X s) (footBoundary X t)}

/-- Only the colours in the feet matter for a picture. -/
theorem IsDrawn.congr (hD : V.IsDrawn ρ g X u D) (h : ∀ φ ∈ V.region.feet, u' φ = u φ) :
    V.IsDrawn ρ g X u' D := by
  refine Eq.trans hD (Prod.ext rfl (ext fun x => ?_))
  constructor
  all_goals
    rintro ⟨φ, hφ, e, rfl⟩
    exact ⟨φ, hφ, e, by rw [h φ hφ]⟩

variable [BraidedCategory C] [Preadditive C] [MonoidalPreadditive C] {θ : 𝟭 C ≅ 𝟭 C}
  (hθ : TensorCat.IsRibbon θ) {φ : AttachingMap}

/-- Two pictures of the same bands that differ in the colours of the coupons in the feet of one
handle have the same value if the tensor products of these colours agree. -/
theorem IsDrawn.presentedVal_eq (hD : V.IsDrawn ρ g X u D) (hD' : V.IsDrawn ρ g X u' D')
    (hρ : V.IsCut ρ) (hφ : φ ∈ V.region.feet)
    (hu : ∀ ψ ∈ V.region.feet, ψ ≠ φ → ∀ e, u' ψ e = u ψ e) {Y Z Y' Z' : C} {p q : Y ⟶ Z}
    {p' q' : Y' ⟶ Z'} (hp : u φ false = Arrow.mk p) (hp' : u φ true = Arrow.mk p')
    (hq : u' φ false = Arrow.mk q) (hq' : u' φ true = Arrow.mk q') (h : p ⊗ₘ p' = q ⊗ₘ q') :
    D.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) =
      D'.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t) := by
  let w : AttachingMap → Bool → unitSquare → ℝ × ℝ × ℝ := fun ψ e =>
    unitSquare.domRestrict fun q => toCube V.height (ψ e (couponSquare (ρ ψ e) e q))
  have h0 : ((0 : ℝ), (0 : ℝ)) ∈ unitSquare := by simp [unitSquare]
  have hw : w φ false ≠ w φ true := fun h => by
    have hm : ∀ e, couponSquare (ρ φ e) e (0, 0) ∈ closedBall (0 : Space) 2 := fun e =>
      mem_closedBall_zero_iff.2 ((norm_couponSquare_le (by linarith [(hρ.mem φ hφ e).1]) e h0).trans
        (hρ.mem φ hφ e).2.le)
    exact Bool.false_ne_true (V.region.isFeet.injective φ hφ φ hφ _ _ _ (hm false) _ (hm true)
      (V.injective_toCube (congrFun h ⟨_, h0⟩))).2.1
  have key : ∀ {v : AttachingMap → Bool → Arrow C}
      {E : Diagram (footBoundary X s) (footBoundary X t)}, V.IsDrawn ρ g X v E →
      (∀ ψ ∈ V.region.feet, ψ ≠ φ → ∀ e, v ψ e = u ψ e) → E.figure.2 =
        insert (w φ false, v φ false) (insert (w φ true, v φ true)
          {x | ∃ ψ ∈ V.region.feet, ψ ≠ φ ∧ ∃ e, x = (w ψ e, u ψ e)}) := by
    intro v E hE hv
    rw [hE]
    ext x
    constructor
    · rintro ⟨ψ, hψ, e, rfl⟩
      by_cases hne : ψ = φ
      · subst hne
        cases e
        exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
      · exact Or.inr (Or.inr ⟨ψ, hψ, hne, e, by rw [hv ψ hψ hne]⟩)
    · rintro (rfl | rfl | ⟨ψ, hψ, hne, e, rfl⟩)
      exacts [⟨φ, hφ, false, rfl⟩, ⟨φ, hφ, true, rfl⟩, ⟨ψ, hψ, e, by rw [hv ψ hψ hne]⟩]
  have e := key hD fun _ _ _ _ => rfl
  have e' := key hD' hu
  rw [hp, hp'] at e
  rw [hq, hq'] at e'
  refine presentedVal_eq_of_tensorHom_eq hθ _ _ ?_ hw e e' h
  rw [hD, hD']
  rfl

/-- Two values agree if they are the values of pictures at one cut whose colours at one handle have
the same tensor product. -/
theorem IsStraight.eq_of_pictures (hg : V.IsStraight ρ g) (hup : ∀ φ ∈ V.handles, IsUpright φ)
    (hX : Xᘁ = X) (hφ : φ ∈ V.region.feet) (hu : ∀ ψ ∈ V.region.feet, ψ ≠ φ → ∀ e,
      (u ψ e).left = tensorList (List.replicate (V.legCount ρ g ψ e false) X) ∧
        (u ψ e).right = tensorList (List.replicate (V.legCount ρ g ψ e true) X))
    {Y Z : Bool → C} (hY : ∀ e, Y e = tensorList (List.replicate (V.legCount ρ g φ e false) X))
    (hZ : ∀ e, Z e = tensorList (List.replicate (V.legCount ρ g φ e true) X))
    {p q : ∀ e, Y e ⟶ Z e} (h : p false ⊗ₘ p true = q false ⊗ₘ q true)
    {x y : (footBoundary X s).evalObj ⟶ (footBoundary X t).evalObj}
    (hx : ∀ u' D, V.IsDrawn ρ g X u' D → (∀ ψ, ψ ≠ φ → ∀ e, u' ψ e = u ψ e) →
      (∀ e, u' φ e = Arrow.mk (p e)) →
        x = D.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t))
    (hy : ∀ u' D, V.IsDrawn ρ g X u' D → (∀ ψ, ψ ≠ φ → ∀ e, u' ψ e = u ψ e) →
      (∀ e, u' φ e = Arrow.mk (q e)) →
        y = D.presentedVal hθ (isCentred_footBoundary X s) (isCentred_footBoundary X t)) :
    x = y := by
  classical
  have key : ∀ r : ∀ e, Y e ⟶ Z e, ∃ (u' : AttachingMap → Bool → Arrow C)
        (D : Diagram (footBoundary X s) (footBoundary X t)), V.IsDrawn ρ g X u' D ∧
          (∀ ψ, ψ ≠ φ → ∀ e, u' ψ e = u ψ e) ∧ ∀ e, u' φ e = Arrow.mk (r e) := by
    intro r
    have h1 : ∀ e, update u φ (fun e => Arrow.mk (r e)) φ e = Arrow.mk (r e) := fun e => by
      rw [update_self]
    have h2 : ∀ ψ, ψ ≠ φ → ∀ e, update u φ (fun e => Arrow.mk (r e)) ψ e = u ψ e :=
      fun ψ h e => by rw [update_of_ne h]
    obtain ⟨D, hD⟩ := hg.exists_isDrawn hup hX (u := update u φ fun e => Arrow.mk (r e)) <| by
      constructor
      all_goals
        intro ψ hψ e
        by_cases hne : ψ = φ
        · subst hne
          rw [h1]
          first | exact hY e | exact hZ e
        · rw [h2 ψ hne]
          first | exact (hu ψ hψ hne e).1 | exact (hu ψ hψ hne e).2
    exact ⟨_, D, hD, h2, h1⟩
  obtain ⟨u₁, D₁, h1, h2, h3⟩ := key p
  obtain ⟨u₂, D₂, h4, h5, h6⟩ := key q
  rw [hx u₁ D₁ h1 h2 h3, hy u₂ D₂ h4 h5 h6]
  exact h1.presentedVal_eq hθ h4 hg.isCut hφ
    (fun ψ _ hne e => (h5 ψ hne e).trans (h2 ψ hne e).symm) (h3 _) (h3 _) (h6 _) (h6 _) h

end FurtherNotions.RelativeHandlebody.OneHandlebody

end
