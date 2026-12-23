/-
The ball of a pillow with any colours.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.Theory.PillowBallExists
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.OneFour

/-!
# The ball of a pillow with any colours

A pillow puts two opposite tetrahedra on the face opposite the second vertex of a tetrahedron.  The
drawing of the pillow is the partial trace of the product of the two new coupons, for all colours of
the faces.  So the two systems have drawings in a ratio as soon as this partial trace is a multiple
of the identity.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.pillowBall σ`: the dissected ball of a pillow.
* `FurtherTheorems.GeneralisedOrbifolds.pillowColours`: the colours of its faces.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_picture_pillowBall`: the pictures of the pillow.
-/

open CategoryTheory MonoidalCategory TensorCat RibbonGraphB DGGPR
open DefectTQFT DefectTQFT.Pillow
open DefectTQFT.SurgeryHQFT (exists_straight_diagram)

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

/-- **The dissected ball of a pillow**: the first system is one tetrahedron, positive as `σ` says,
and the second has two more, on one of its faces. -/
def pillowBall (σ : Bool) : Dissection Bool 4 where
  space := spaceOn !σ
  isCompact_space := isCompact_spaceOn _
  system := ballSystem _
  outer := ballOuter _
  outer_injective := ballOuter_injective _
  mate_eq_none_iff := mate_ballSystem_eq_none_iff _
  cell_outer := cell_ballOuter _
  germ_outer := germ_ballOuter _
  outgoing_outer := outgoing_ballOuter _
  isInnerRegular := isInnerRegular_ballSystem _

/-- The sign of the tetrahedron. -/
theorem positive_pillowBall_false (σ : Bool) (t : Fin 1) :
    ((pillowBall σ).system false).positive t = σ := by
  cases σ <;> rfl

/-- The signs of the tetrahedra of the pillow: the lower one of the two new ones is opposite. -/
theorem positive_pillowBall_true (σ : Bool) (t : Fin 3) :
    ((pillowBall σ).system true).positive t = xor σ (decide (t = 1)) := by
  cases σ <;> fin_cases t <;> rfl

variable {C : Type u}

/-- The colours of the faces of the tetrahedra of a pillow: `X` on the faces of the old one, `a`,
`b`, `c` on the three faces at the new vertex and `Y` on the free face. -/
def pillowColours (X : Fin 4 → C) (Y a b c : C) : Fin 3 → Fin 4 → C :=
  ![X, ![a, b, c, X 1], ![a, b, c, Y]]

variable [Category.{v} C]

/-- The coupons of the tetrahedra of a pillow. -/
def pillowCoupons (σ : Bool) (g : Arrow C) (n p : Arrow C) : Fin 3 → Arrow C :=
  ![g, bif σ then n else p, bif σ then p else n]

variable [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)

/-- **The pictures of a pillow** from the partial trace of its two new coupons. -/
theorem exists_picture_pillowBall (σ : Bool) {X : Fin 4 → C} {g : Arrow C} (hg : HasEnds σ X g)
    {a b c : C} {n : b ⊗ X 1 ⟶ c ⊗ a} {p : c ⊗ a ⟶ b ⊗ X 1} {r : k}
    (hrel : @Pivotal.leftPartialTrace C _ _ b (bᘁ : C) _ (twistedPairing θ b) (X 1) (X 1)
      (n ≫ p) = r • 𝟙 (X 1)) :
    ∃ D : (pillowBall σ).Picture C, D.ball.PillowCoordinates (0 : Fin 1) (Equiv.refl (Fin 3)) ∧
      (∀ (t : Fin 1) j, (D.data false).obj (t, j) = X j) ∧
      (∀ t : Fin 1, Arrow.mk ((D.data false).coupon t) = g) ∧
      (∀ (t : Fin 3) j, (D.data true).obj (t, j) = pillowColours X (X 1) a b c t j) ∧
      (∀ t : Fin 3, Arrow.mk ((D.data true).coupon t) =
        pillowCoupons σ g (Arrow.mk n) (Arrow.mk p) t) ∧ D.HasRatio hθ r 1 := by
  obtain ⟨d₀, hd₀, hg₀⟩ := exists_dualData (onBall (!σ) plain) (fun x => X x.2)
    (fun _ _ h => nomatch h) (fun _ => g) (fun _ => by cases σ <;> exact hg.1)
    fun _ => by cases σ <;> exact hg.2
  obtain ⟨d₁, hd₁, hg₁⟩ := exists_dualData (onBall (!σ) split)
    (fun x => pillowColours X (X 1) a b c x.1 x.2)
    (by
      show ∀ x y, splitMate x = some y → _
      rintro ⟨t, j⟩ y h
      fin_cases t <;> fin_cases j <;> simp [splitMate] at h <;> subst h <;> rfl)
    (pillowCoupons σ g (Arrow.mk n) (Arrow.mk p))
    (fun t => by cases σ <;> fin_cases t <;> first | exact hg.1 | rfl)
    fun t => by cases σ <;> fin_cases t <;> first | exact hg.2 | rfl
  have hcol : ∀ j, arcColour (!σ) d₁ j = ![X 1, b, c, a, X 1] j := fun j => by
    cases σ <;> fin_cases j <;> exact congrFun hd₁ _
  have hfree : ∀ j, d₀.obj ((0 : Fin 1), j) = d₁.obj (freeFace j) := fun j => by
    rw [hd₀, hd₁]
    fin_cases j <;> rfl
  have hbase : ∀ j, d₀.obj ((0 : Fin 1), j) = d₁.obj ((0 : Fin 3), j) := fun j => by
    rw [hd₀, hd₁]
    rfl
  have h₀ : arcColour (!σ) d₁ 0 = X 1 := hcol 0
  have h₄ : arcColour (!σ) d₁ 4 = X 1 := hcol 4
  obtain ⟨D₀, hD₀, hD₀'⟩ := exists_straight_diagram (X 1)
  obtain ⟨D₁, hD₁⟩ := Pillow.exists_diagram (col := pillowColouring (!σ) d₁) h₀ h₄
  have hX₀ : d₀.obj ((0 : Fin 1), 1) = X 1 := congrFun hd₀ _
  have hg₀₁ := (hg₀ (0 : Fin 1)).trans (hg₁ (0 : Fin 3)).symm
  refine ⟨{ model (!σ) d₀ d₁ (X 1) hX₀ h₀ h₄ hfree hbase hg₀₁ D₀ D₁ hD₀ hD₀' hD₁ with },
    pillowCoordinates_model (!σ) d₀ d₁ (X 1) hX₀ h₀ h₄ hfree hbase hg₀₁ D₀ D₁ hD₀ hD₀' hD₁,
    fun t j => congrFun hd₀ _, hg₀, fun t j => congrFun hd₁ _, hg₁, ?_⟩
  show (1 : k) • D₁.presentedVal hθ (isCentred_axisBoundary _) (isCentred_axisBoundary _) =
    r • D₀.presentedVal hθ (isCentred_axisBoundary _) (isCentred_axisBoundary _)
  rw [one_smul, presentedVal_straight hθ _ D₀ hD₀, presentedVal_pillow hθ h₀ h₄ hD₁]
  have key : ∀ {A₀ A₁ A₂ A₃ A₄ E : C} (L : A₁ ⊗ A₀ ⟶ A₂ ⊗ A₃) (U : A₂ ⊗ A₃ ⟶ A₁ ⊗ A₄),
      A₀ = X 1 → A₁ = b → A₂ = c → A₃ = a → A₄ = X 1 → Arrow.mk L = Arrow.mk n →
      Arrow.mk U = Arrow.mk p → ∀ (q : E = A₀) (q' : A₄ = E),
        eqToHom q ≫ @Pivotal.leftPartialTrace C _ _ A₁ (A₁ᘁ : C) _ (twistedPairing θ A₁) A₀ A₄
          (L ≫ U) ≫ eqToHom q' = r • 𝟙 E := by
    rintro A₀ A₁ A₂ A₃ A₄ E L U rfl rfl rfl rfl rfl hL hU rfl q'
    rw [(Arrow.mk_inj _ _).1 hL, (Arrow.mk_inj _ _).1 hU, hrel, eqToHom_refl,
      Category.id_comp, Category.comp_id]
  refine key _ _ (hcol 0) (hcol 1) (hcol 2) (hcol 3) (hcol 4) ?_ ?_ _ _
  · refine (coupon_pillowColouring (!σ) d₁ false).symm.trans ((hg₁ _).trans ?_)
    cases σ <;> rfl
  · refine (coupon_pillowColouring (!σ) d₁ true).symm.trans ((hg₁ _).trans ?_)
    cases σ <;> rfl

end FurtherTheorems.GeneralisedOrbifolds

end
