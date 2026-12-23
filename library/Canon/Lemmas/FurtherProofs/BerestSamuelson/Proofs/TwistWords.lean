/-
The two outlines agree modulo the meridian after every word of full twists.
-/
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineTwist
import Canon.Lemmas.FurtherProofs.BerestSamuelson.Proofs.OutlineWords

/-!
# The two outlines agree modulo the meridian after every word of full twists

The top edges of the two outlines are moved by the word of a plat, one full twist after the other.
A twist about the feet `x = 1` changes nothing, a twist about `(0, -1)` expresses both cuffed
classes in the same way by those before the twist. So their difference stays in the image of
`x - A - A⁻¹`.

## Main definitions

* `Canon.PlatModel.twistPart`: the twists of a word without its first map.
* `Canon.PlatModel.Agrees`: the cuffed classes of the two outlines agree modulo the meridian.

## Main results

* `Canon.PlatModel.Agrees.trans_twistPart`: they agree after every word of full twists.
-/

open scoped Manifold ContDiff
open Set Function Real

noncomputable section

namespace Canon.PlatModel

open Canon.Skein

/-! ### The twists of a word -/

/-- The twists of a word without its first map. -/
def twistPart : Bool → List ℤ → (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)
  | _, [] => Diffeomorph.refl _ _ _
  | h, a :: l => (twistPart (!h) l).trans (planeTwist (bandCentre h) (bandPower h a))

theorem twistWord_eq : ∀ (h : Bool) (l : List ℤ),
    twistWord h l = (baseTurn (wordBase h l)).trans (twistPart h l)
  | h, [] => by ext1 p; rfl
  | h, a :: l => by
    rw [twistWord, twistWord_eq (!h) l]
    rfl

theorem wordBase_eq : ∀ (h : Bool) (l : List ℤ), wordBase h l = (h != decide (Odd l.length))
  | h, [] => by simp [wordBase]
  | h, a :: l => by
    rw [wordBase, wordBase_eq (!h) l, List.length_cons]
    by_cases ho : Odd l.length
    · have : ¬ Odd (l.length + 1) := by rwa [Nat.odd_add_one, not_not]
      cases h <;> simp [ho, this]
    · have : Odd (l.length + 1) := by rwa [Nat.odd_add_one]
      cases h <;> simp [ho, this]

theorem even_bandPower {a : ℤ} (ha : Even a) (h : Bool) : Even (bandPower h a) := by
  unfold bandPower
  split_ifs <;> simpa

theorem isFootFixing_twistPart : ∀ (h : Bool) {l : List ℤ}, (∀ a ∈ l, Even a) →
    IsFootFixing (twistPart h l)
  | _, [], _ => isFootFixing_refl
  | h, a :: l, hl => (isFootFixing_twistPart (!h) fun b hb => hl b (by simp [hb])).trans
      (isFootFixing_planeTwist h (even_bandPower (hl a (by simp)) h))

/-! ### Agreement -/

variable {R : Type*} [CommRing R] {K : Canon.Knot} {A : Rˣ}
  {x : Module.End R (SkeinModule K.complementOrientation R A)} {f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)}

/-- The cuffed classes of the two outlines agree modulo the image of `x - A - A⁻¹`, beside every
link of the regions off the caps. -/
def Agrees (K : Canon.Knot) (A : Rˣ) (x : Module.End R (SkeinModule K.complementOrientation R A))
    (f g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) : Prop :=
  ∀ S, IsLinkIn (lowerRegion ∪ upperRegion) S → ∃ y, x y - ((A : R) + (↑A⁻¹ : R)) • y =
    cuffedClass K A f g true S - cuffedClass K A f g false S

theorem Agrees.twist_two (h : Agrees K A x f g) (hA : IsUnit ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))
    (hf : IsFootFixing f) (hg : IsFootFixing g) (hK : K.1.image = platSet (quarterTurn.trans f))
    {k : ℤ} (hk : k = 2 ∨ k = -2) : Agrees K A x f ((planeTwist (0, -1) k).trans g) := by
  intro S hS
  obtain ⟨S₁, S₂, h₁, h₂, e⟩ := exists_cuffedClass_twist A hf hg hK hS hk
  obtain ⟨y₁, e₁⟩ := h S₁ h₁
  obtain ⟨y₂, e₂⟩ := h S₂ h₂
  obtain ⟨d, hd⟩ := hA
  refine ⟨(↑d⁻¹ : R) • ((A : R) • y₁ - (↑A⁻¹ : R) • y₂), ?_⟩
  have ec : ∀ c, cuffedClass K A f ((planeTwist (0, -1) k).trans g) c S =
      (↑d⁻¹ : R) • ((A : R) • cuffedClass K A f g c S₁ -
        (↑A⁻¹ : R) • cuffedClass K A f g c S₂) := fun c => by
    rw [← e c, ← hd, smul_smul, Units.inv_mul, one_smul]
  rw [ec, ec, map_smul, map_sub, map_smul, map_smul]
  linear_combination (norm := module)
    ((↑d⁻¹ : R) * (A : R)) • e₁ - ((↑d⁻¹ : R) * (↑A⁻¹ : R)) • e₂

theorem planeTwist_trans_trans (c : ℝ × ℝ) (i j : ℤ) (g : (ℝ × ℝ) ≃ₘ[ℝ] (ℝ × ℝ)) :
    (planeTwist c i).trans ((planeTwist c j).trans g) = (planeTwist c (j + i)).trans g := by
  ext1 p
  simp [planeTwist_planeTwist]

theorem Agrees.twist_even (h : Agrees K A x f g) (hA : IsUnit ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2))
    (hf : IsFootFixing f) (hg : IsFootFixing g) (hK : K.1.image = platSet (quarterTurn.trans f))
    (k : ℤ) : Agrees K A x f ((planeTwist (0, -1) (2 * k)).trans g) := by
  have hs : ∀ j : ℤ, IsFootFixing ((planeTwist (0, -1) (2 * j)).trans g) := fun j =>
    (isFootFixing_planeTwist true (even_two_mul j)).trans hg
  induction k using Int.induction_on with
  | zero =>
    rw [mul_zero, show (planeTwist (0, -1) 0).trans g = g from
      Diffeomorph.ext fun p => by simp [planeTwist_apply, twistFun_zero]]
    exact h
  | succ k ih =>
    have := ih.twist_two hA hf (hs _) hK (k := 2) (by simp)
    rwa [planeTwist_trans_trans, show 2 * (k : ℤ) + 2 = 2 * (k + 1) by ring] at this
  | pred k ih =>
    have := ih.twist_two hA hf (hs _) hK (k := -2) (by simp)
    rwa [planeTwist_trans_trans, show 2 * (-(k : ℤ)) + -2 = 2 * (-k - 1) by ring] at this

/-- **The two outlines agree after every word of full twists.** -/
theorem Agrees.trans_twistPart (h : Agrees K A x f g)
    (hA : IsUnit ((A : R) ^ 2 - (↑A⁻¹ : R) ^ 2)) (hf : IsFootFixing f) (hg : IsFootFixing g)
    (hK : K.1.image = platSet (quarterTurn.trans f)) (b : Bool) {l : List ℤ}
    (hl : ∀ a ∈ l, Even a) : Agrees K A x f ((twistPart b l).trans g) := by
  induction l generalizing b g with
  | nil => exact h
  | cons a l ih =>
    have ha := even_bandPower (hl a (by simp)) b
    rw [show (twistPart b (a :: l)).trans g =
        (twistPart (!b) l).trans ((planeTwist (bandCentre b) (bandPower b a)).trans g) from
      Diffeomorph.ext fun _ => rfl]
    refine ih ?_ ((isFootFixing_planeTwist b ha).trans hg) (!b) fun c hc => hl c (by simp [hc])
    obtain ⟨k, hk⟩ := even_iff_exists_two_mul.1 ha
    rw [hk]
    cases b
    · intro S hS
      change ∃ y, _ = cuffedClass K A f ((planeTwist (1, 0) (2 * k)).trans g) true S -
        cuffedClass K A f ((planeTwist (1, 0) (2 * k)).trans g) false S
      simpa only [cuffedClass, outline_trans_planeTwist] using h S hS
    · exact h.twist_even hA hf hg hK k

end Canon.PlatModel

end
