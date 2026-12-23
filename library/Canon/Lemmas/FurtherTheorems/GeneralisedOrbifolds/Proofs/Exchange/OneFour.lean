/-
The ball of the pattern `{1, 4}` with any colours.
-/
import Canon.DefectTQFT.Proofs.SurgeryHQFT.MoveBall.OneFourMirror
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Exchange.Ball

/-!
# The ball of the pattern `{1, 4}` with any colours

Ten colours of triangles and five coupons that satisfy the identity of the pattern `{1, 4}` have
drawings in the ratio of that identity.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_sideData`: the coloured systems of the two sides.
* `FurtherTheorems.GeneralisedOrbifolds.hasValue_oneFour`: the colours of the pattern.
-/

open Set CategoryTheory MonoidalCategory TensorCat Autonomous RibbonGraphB
open DefectTQFT DefectTQFT.MoveBall

universe w v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- The face on the side `top` of the coupon of a tetrahedron of sign `p`, left for `0` and right
for `1`. -/
def cellPort (p top : Bool) (i : Fin 2) : Fin 4 :=
  if p == top then ![1, 3] i else ![2, 0] i

/-- A coupon has the colours `X` of the faces of its tetrahedron, which has the sign `p`. -/
def HasEnds (p : Bool) (X : Fin 4 → C) (g : Arrow C) : Prop :=
  g.left = X (cellPort p false 0) ⊗ X (cellPort p false 1) ∧
    g.right = X (cellPort p true 0) ⊗ X (cellPort p true 1)

/-- The two triangles of a pair have one colour. -/
def IsMatching (X : Fin 5 → Fin 4 → C) : Prop :=
  ∀ l m, l ≠ m → X l (TetraSystem.place l m) = X m (TetraSystem.place m l)

/-- **The coloured systems of the two sides of a pattern.** -/
theorem exists_sideData {K : Set (ℝ × ℝ × ℝ)} {P : Finset (Fin 5)} (F : FiveCells K P) (σ : Bool)
    {X : Fin 5 → Fin 4 → C} (hX : IsMatching X) {g : Fin 5 → Arrow C}
    (hg : ∀ i, ∀ l ∈ sideSet P i, HasEnds (cellSign σ i l) (X l) (g l)) :
    ∃ d : ∀ i, (F.system σ i).DualData C,
      (∀ i i' m, (d i).obj (FiveCells.outer i m) = (d i').obj (FiveCells.outer i' m)) ∧
      (∀ i t j, (d i).obj (t, j) = X (missed P i t) j) ∧
      ∀ i t, Arrow.mk ((d i).coupon t) = g (missed P i t) := by
  have h := fun i => exists_dualData (F.system σ i) (fun c => X (missed P i c.1) c.2)
    (fun a b hab => by
      obtain ⟨hne, ha, hb⟩ := FiveCells.partner_places hab
      exact (congrArg _ ha).trans ((hX _ _ hne.symm).trans (congrArg _ hb).symm))
    (fun t => g (missed P i t))
    (fun t => (hg i _ (missed_mem P i t)).1) fun t => (hg i _ (missed_mem P i t)).2
  choose d hd hc using h
  refine ⟨d, fun i i' m => ?_, fun i t j => congrFun (hd i) _, hc⟩
  rw [hd, hd]
  have key : ∀ i, X (missed P i (FiveCells.outer i m).1) (FiveCells.outer i m).2 =
      X (freeEnd P i m) (TetraSystem.place (freeEnd P i m) (freeEnd P (!i) m)) := fun i => by
    show X (missed P i (slot (freeEnd_mem P i m))) _ = _
    rw [missed_slot]
    rfl
  dsimp only
  rw [key, key]
  cases i <;> cases i'
  exacts [rfl, hX _ _ (freeEnd_ne P false m).symm, hX _ _ (freeEnd_ne P true m).symm, rfl]

omit [Category.{v} C] [MonoidalCategory C] in
/-- Ten colours of triangles match. -/
theorem isMatching_triangleColours (a b e f g q s t v z : C) :
    IsMatching (triangleColours a b e f g q s t v z) := by
  intro l m h
  fin_cases l <;> fin_cases m <;> first | exact absurd rfl h | rfl

end Data

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [Preadditive C]
  [MonoidalPreadditive C] [BraidedCategory C] {k : Type w} [Semiring k] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ) {a b e f g q s t v z : C} {δ : k}

/-- **The ball of `{1, 4}`.** -/
abbrev oneFourBall : PatternBall false {1, 4} :=
  planBall oneFour_places_mem false isInnerRegular_oneFour

/-- **The colours of `{1, 4}`** from the identity of its coupons. -/
theorem hasValue_oneFour {u₁ : f ⊗ q ⟶ b ⊗ z} {u₂ : a ⊗ b ⟶ e ⊗ v} {t₁ : a ⊗ f ⟶ g ⊗ s}
    {t₂ : s ⊗ q ⟶ t ⊗ v} {t₃ : g ⊗ t ⟶ e ⊗ z}
    (hrel : (α_ a f q).inv ≫ t₁ ▷ q ≫ (α_ _ _ _).hom ≫ g ◁ t₂ ≫ (α_ _ _ _).inv ≫
        t₃ ▷ v ≫ (α_ _ _ _).hom =
      δ • (a ◁ u₁ ≫ (α_ _ _ _).inv ≫ u₂ ▷ z ≫ (α_ _ _ _).hom ≫ e ◁ (β_ z v).inv)) :
    oneFourBall.HasValue hθ (triangleColours a b e f g q s t v z)
      ![Arrow.mk t₂, Arrow.mk u₂, Arrow.mk t₁, Arrow.mk t₃, Arrow.mk u₁] δ 1 := by
  obtain ⟨d, hd, hX, hg⟩ := exists_sideData
    (squeezedCells oneFourPlan.isTilt_tiltMap oneFour_places_mem) false
    (isMatching_triangleColours a b e f g q s t v z)
    (g := ![Arrow.mk t₂, Arrow.mk u₂, Arrow.mk t₁, Arrow.mk t₃, Arrow.mk u₁]) (by
      rintro (_ | _) l hl <;> fin_cases l <;>
        first | exact absurd hl (by decide) | exact ⟨rfl, rfl⟩)
  refine hasValue_plan hθ isDrawable_oneFourPlan oneFour_places_mem hd isOrdered_oneFourPlan
    isClear_oneFourPlan isInnerRegular_oneFour hX hg ?_
  rw [one_smul]
  exact presentedVal_oneFourPlan (k := k) _ _
    (fun top => ⟨isEndTurned_oneFourPlan.port_injective top, isEndTurned_oneFourPlan.ratio_ne top,
      isEndTurned_oneFourPlan.root_eq top⟩) _ _ (fun c => hX false c.1 c.2)
    (fun c => hX true c.1 c.2) (u₁ := u₁) (u₂ := u₂) (t₁ := t₁) (t₂ := t₂) (t₃ := t₃)
    (fun hk => ((hg _ _).trans (by rw [missed_slot]; rfl)).symm)
    (fun hk => ((hg _ _).trans (by rw [missed_slot]; rfl)).symm)
    (fun hk => ((hg _ _).trans (by rw [missed_slot]; rfl)).symm)
    (fun hk => ((hg _ _).trans (by rw [missed_slot]; rfl)).symm)
    (fun hk => ((hg _ _).trans (by rw [missed_slot]; rfl)).symm) hrel

end FurtherTheorems.GeneralisedOrbifolds

end
