/-
The weights of coloured six-valent foams.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidColouringWeight
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixEvents
import Canon.Lemmas.LinkPoly.FoamEvaluation.BraidSixSurfaces
import Canon.Lemmas.LinkPoly.FoamEvaluation.LocalWalkCross

/-!
# The weights at a six-valent frame

Against the gauges of its ends a coloured six-valent foam has a weight that depends only on the
choices below and the three colours.  Where both ends have straight choices a circle of the outer
colours closes inside.  There the weight follows from the three neighbouring chains, since the
first step depends on the choices below and the other four on those above.

* `GlFoam.BraidSix.weight`, `GlFoam.BraidSix.weight_eq`: the weight of a chain.
* `GlFoam.BraidDrawing.IsSixFrame.transferWeight_six`: the weight of a coloured foam.
-/

namespace GlFoam

open Triangulation MvPolynomial

set_option maxSynthPendingDepth 3

namespace BraidSix

open Vinyl

/-- The straight choices. -/
def straight : Fin 3 → Bool :=
  fun _ => false

/-- The choices that cross at both ends. -/
def outerCrossed : Fin 3 → Bool :=
  ![true, false, true]

/-- Straight choices are linked with those crossed at both ends. -/
theorem isLinked_outerCrossed : ∀ back,
    IsLinked back straight outerCrossed ∧ IsLinked back outerCrossed straight ∧
      IsLinked back outerCrossed outerCrossed := by
  decide +kernel

/-- Both keep the level. -/
theorem levelAt_straight : ∀ back,
    levelAt back straight 4 = id ∧ levelAt back outerCrossed 4 = id := by
  decide +kernel

/-- The first walk follows the choices below and, if these keep the level, the others follow
those above. -/
theorem pigments_cross : ∀ back e e', levelAt back e 4 = id →
    (pigments back e e').take 1 = (pigments back e straight).take 1 ∧
      (pigments back e e').drop 1 = (pigments back straight e').drop 1 := by
  decide +kernel

/-- The weight of a chain at three colours. -/
noncomputable def weight {N : ℕ} (back : Bool) (e : Fin 3 → Bool) (f : Fin 3 → Fin N) :
    FractionRing (MvPolynomial (Fin N) ℤ) :=
  pairFactor (factor back e 0 1).1 (factor back e 0 1).2 (f 0) (f 1) *
    pairFactor (factor back e 0 2).1 (factor back e 0 2).2 (f 0) (f 2) *
      pairFactor (factor back e 1 2).1 (factor back e 1 2).2 (f 1) (f 2)

/-- **The values of the weights.** -/
theorem weight_eq {N : ℕ} (back : Bool) (e : Fin 3 → Bool) (f : Fin 3 → Fin N) :
    let x := fun q => algebraMap (MvPolynomial (Fin N) ℤ)
      (FractionRing (MvPolynomial (Fin N) ℤ)) (X (f q))
    weight back e f = if e 1 then 1 else
      bif back then (if e 0 then -((x 0 - x 1) / (x 1 - x 2)) else (x 0 - x 2) / (x 1 - x 2))
        else if e 0 then -((x 1 - x 2) / (x 0 - x 1)) else (x 0 - x 2) / (x 0 - x 1) := by
  intro x
  cases h₁ : e 1 <;> cases h₀ : e 0 <;> cases back <;>
    simp [weight, factor, pairFactor, h₁, h₀, x, div_eq_mul_inv] <;> ring

end BraidSix

namespace BraidDrawing

open Vinyl ChainStep LocalStep BraidSix

variable {m : ℕ} {w : List (Fin (m - 1) × Bool)} {N : ℕ} {r r' r'' : (diagram w).State}
  {c : Fin 4 → Fin w.length} {a p : ℕ} {back : Bool}

namespace IsSixFrame

variable (h : IsSixFrame w c a p back r r')
  {hg' : (diagram w).IsThinning r'' ((diagram w).pieceThickness r')}
  {W : SlabFoam ((diagram w).resolution r) ((diagram w).resolution r')}
  (hW : DrawnDiagram.IsChainFoam c ((diagram w).isThinning_pieceThickness r) hg'
    (BraidSix.program back) W)

include h hW

/-- The weight away from the chain of straight choices. -/
theorem transferWeight_six_of_ne {α : LevelColouring w N r} {β : LevelColouring w N r'}
    {y : Colouring N W.toFoam} (hb : W.bottomPigments y = (levelColouringEquiv w N r α).1)
    (ht : W.topPigments y = (levelColouringEquiv w N r' β).1)
    (hne : ¬ (sixChoice c back α = straight ∧ sixChoice c (!back) β = straight)) :
    SlabFoam.transferWeight W y * colouringGauge α =
      colouringGauge β * weight back (sixChoice c back α) (h.roles α) := by
  obtain ⟨A, κ, hκ, h₀, h₅, hmono, hbi, harcs⟩ := h.exists_history hW hb ht
  have hm := h.isMatched_of_history hκ h₀ h₅
  have hf := h.injective_of_history hκ h₀ h₅
  obtain ⟨hl, rfl⟩ := h.history_roles hκ h₀ h₅
  rw [h₀, h.pieceColour_table] at hmono hbi
  classical
  have hfb := ((diagram w).isThinning_pieceThickness r).isFillable _
    (Finset.mem_filter.1 (levelColouringEquiv w N r α).2).2
  have hft := ((diagram w).isThinning_pieceThickness r').isFillable _
    (Finset.mem_filter.1 (levelColouringEquiv w N r' β).2).2
  obtain ⟨hd, hsymm⟩ := sum_exponent back _ _ hl
  have hE : ∀ i j, ¬ IsExceptional (sixChoice c back α) (sixChoice c (!back) β) i j :=
    fun i j e => hne ⟨funext e.1, funext e.2.1⟩
  have hfac := fun i j (hij : i ≠ j) => parity_exponent back _ _ hl i j hij
  rw [transferWeight_mul_colouringGauge hb ht hfb hft
    (fun i => h.half_mono_eq_zero hm hl hf i (hmono i))
    (fun i j hij => h.half_bi_eq hm hl hf hij.ne (hbi i j))
    (δ := roleSum (h.roles α) (parity back (sixChoice c back α) (sixChoice c (!back) β)))
    (fun i j hij => by
      by_cases hr : i ∈ Set.range (h.roles α) ∧ j ∈ Set.range (h.roles α)
      · obtain ⟨⟨u, rfl⟩, v, rfl⟩ := hr
        rw [roleSum_apply hf]
        exact h.even_circles_roles hκ h₀ h₅ hb ht hfb hft (fun e => hij.ne (congrArg _ e)) (hE u v)
          (harcs _ _)
      · rw [roleSum_eq_zero (not_and_or.1 hr), add_zero]
        exact h.even_circles_other hκ h₀ h₅ hb ht hfb hft hij.ne (not_and_or.1 hr) (harcs i j)),
    prod_pairFactor_roleSum hf hsymm fun i j hij => ((hfac i j hij).2 (hE i j)).2.2.2]
  refine congrArg _ ?_
  rw [weight]
  refine congrArg₂ (· * ·) (congrArg₂ (· * ·) ?_ ?_) ?_ <;>
  · rw [(hfac _ _ (by decide)).1, if_pos (by decide),
      ((hfac _ _ (by decide)).2 (hE _ _)).2.2.1 (by decide)]

/-- **The weight of a coloured six-valent foam.** -/
theorem transferWeight_six {α : LevelColouring w N r} {β : LevelColouring w N r'}
    {y : Colouring N W.toFoam} (hb : W.bottomPigments y = (levelColouringEquiv w N r α).1)
    (ht : W.topPigments y = (levelColouringEquiv w N r' β).1) :
    SlabFoam.transferWeight W y * colouringGauge α =
      colouringGauge β * weight back (sixChoice c back α) (h.roles α) := by
  by_cases hs : sixChoice c back α = straight ∧ sixChoice c (!back) β = straight
  swap
  · exact h.transferWeight_six_of_ne hW hb ht hs
  obtain ⟨A, κ, hκ, h₀, h₅, -⟩ := h.exists_history hW hb ht
  have hm := h.isMatched_of_history hκ h₀ h₅
  have hf := h.injective_of_history hκ h₀ h₅
  obtain ⟨l₁, l₂, l₃⟩ := isLinked_outerCrossed back
  -- the partner above
  obtain ⟨β', y₁, hm₁, he₁, hb₁, ht₁⟩ := h.exists_above hW hf (e' := outerCrossed) (hs.1 ▸ l₁)
  -- the partner below, from the frame upside down
  obtain ⟨r₃, hg₃, W', hW'⟩ := h.symm.exists_sixFoam
  have hroles : h.symm.roles β = h.roles α := IsMatched.roles_eq h hm
  obtain ⟨α', -, hm₂, he₂, -, -⟩ := h.symm.exists_above hW' (α := β) (e' := outerCrossed)
    (hroles ▸ hf) (by
      rw [hs.2]
      exact l₂.symm.trans (by rw [Bool.not_not]))
  rw [Bool.not_not] at he₂
  have hm' : IsMatched p α' β := fun l hl => (hm₂ l hl).symm
  have hαα' : ∀ l : Fin (w.length + 1), (l : ℕ) ≤ p ∨ p + 4 ≤ l → α'.1 l = α.1 l :=
    fun l hl => (hm' l hl).trans (hm l hl).symm
  have hm₃ : IsMatched p α' β' := fun l hl => (hαα' l hl).trans (hm₁ l hl)
  have hroles' : h.roles α' = h.roles α := (IsMatched.roles_eq h hm').symm.trans hroles
  obtain ⟨y₂, hb₂, ht₂⟩ := h.exists_colouring hW (hroles' ▸ hf) hm₃ (he₁ ▸ he₂ ▸ l₃)
  obtain ⟨z, z', ⟨hzb, hzt⟩, ⟨hzb', hzt'⟩, hT⟩ := hW.exists_cross h.isArcFrame
    (BraidSix.isProgram back) h.pieceThickness_inr (by rw [BraidSix.length_program]; omega) y y₂
    fun A A' κ κ' hκ hκ' e₀ e₀' e₅ e₅' => by
      obtain ⟨B, κ'', hκ'', f₀, f₅, -⟩ := h.exists_history hW hb₁ ht₁
      rw [BraidSix.length_program] at e₅ e₅'
      have g₀ : κ 0 = pieceColour w N r α.1 :=
        e₀.trans ((congrArg _ hb).trans (webColour_toColouring α))
      have g₀' : κ' 0 = pieceColour w N r α'.1 :=
        e₀'.trans ((congrArg _ hb₂).trans (webColour_toColouring α'))
      have g₅ : κ 5 = pieceColour w N r' β.1 :=
        e₅.trans ((congrArg _ ht).trans (webColour_toColouring β))
      have g₅' : κ' 5 = pieceColour w N r' β'.1 :=
        e₅'.trans ((congrArg _ ht₂).trans (webColour_toColouring β'))
      obtain ⟨-, rfl⟩ := h.history_roles hκ g₀ g₅
      obtain ⟨-, rfl⟩ := h.history_roles hκ' g₀' g₅'
      obtain ⟨-, rfl⟩ := h.history_roles hκ'' f₀ f₅
      have hid : ∀ e, e = straight ∨ e = outerCrossed → levelAt back e 4 = id := by
        rintro _ (rfl | rfl) <;> simp [levelAt_straight back]
      refine (hκ.eq_upward hκ'' (g₀.trans f₀.symm) 1 (by rw [BraidSix.length_program]; omega)
        ?_).trans (hκ'.eq_downward hκ'' (by rw [BraidSix.length_program, g₅', f₅]) 4 1
          (by rw [BraidSix.length_program]) ?_).symm
      · rw [← List.map_take, ← List.map_take, (pigments_cross back _ _ (hid _ (.inl hs.1))).1]
        exact congrArg _ (pigments_cross back _ _ (hid _ (.inl hs.1))).1.symm
      · rw [← List.map_drop, ← List.map_drop, hroles',
          (pigments_cross back _ _ (hid _ (.inr he₂))).2,
          (pigments_cross back _ _ (hid _ (.inl hs.1))).2, he₁]
  obtain rfl : z = y₁ := h.colouring_unique hW (hzb.trans hb) (hzt.trans ht₂) hb₁ ht₁
  have w₁ := h.transferWeight_six_of_ne hW hb₁ ht₁ fun e =>
    absurd (he₁.symm.trans e.2) (by decide)
  have w₂ := h.transferWeight_six_of_ne hW (hzb'.trans hb₂) (hzt'.trans ht) fun e =>
    absurd (he₂.symm.trans e.1) (by decide)
  have w₃ := h.transferWeight_six_of_ne hW hb₂ ht₂ fun e =>
    absurd (he₂.symm.trans e.1) (by decide)
  rw [hroles'] at w₂ w₃
  classical
  have fb := ((diagram w).isThinning_pieceThickness r).isFillable _
    (Finset.mem_filter.1 (levelColouringEquiv w N r α').2).2
  have ft := ((diagram w).isThinning_pieceThickness r').isFillable _
    (Finset.mem_filter.1 (levelColouringEquiv w N r' β').2).2
  have hne : SlabFoam.transferWeight W y₂ * colouringGauge α' ≠ 0 :=
    mul_ne_zero (SlabFoam.transferWeight_ne_zero _ _ (hb₂ ▸ fb) (ht₂ ▸ ft))
      (colouringGauge_ne_zero_iff.2 (SlabFoam.levelGauge_ne_zero fb))
  refine mul_right_cancel₀ hne ?_
  calc _ = SlabFoam.transferWeight W z * colouringGauge α *
        (SlabFoam.transferWeight W z' * colouringGauge α') := by
        rw [mul_mul_mul_comm]
        exact (congrArg (· * _) hT.symm).trans (mul_mul_mul_comm _ _ _ _)
    _ = _ := by rw [w₁, w₂, w₃]; ring

end IsSixFrame

end BraidDrawing

end GlFoam
