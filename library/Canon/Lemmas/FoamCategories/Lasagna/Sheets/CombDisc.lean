/-
A rectangle with two hooks is a disc.
-/
import Canon.Lemmas.BordismPresentation.Model.Fill.Planar
import Canon.Lemmas.FoamCategories.Reidemeister.CurlPieceDiscs

/-!
# A planar disc glued from rectangles

A rectangle to which two others are joined by a bar each is a disc, as rectangles are glued to a
disc along a part of a side.

* `FoamCat.comb`: the rectangle with the two hooks.
* `FoamCat.exists_isBallPair_comb`: it is a disc.
* `FoamCat.nonempty_homeomorph_ball_of_isBallPair`: so are its embedded images.
-/

open Set Metric BallCut BordismPresentation.Model.Fill

namespace FoamCat

/-- The rectangle over `[p, q]` between the heights `r` and `s`. -/
def box (p q r s : ℝ) : Set ℂ := {z | z.re ∈ Icc p q ∧ z.im ∈ Icc r s}

/-- The lines that bound a rectangle. -/
def boxRim (p q r s : ℝ) : Set ℂ := {z | z.re = p ∨ z.re = q ∨ z.im = r ∨ z.im = s}

/-- The vertical segment over `x` between the heights `u` and `v`. -/
def upright (x u v : ℝ) : Set ℂ := {z | z.re = x ∧ z.im ∈ Icc u v}

/-- A rectangle is a disc. -/
theorem isBallPair_box {p q r s : ℝ} (h : p < q) (h' : r < s) :
    IsBallPair ℂ (box p q r s) (boxRim p q r s) :=
  isBallPair_between h (u := fun _ => r) (v := fun _ => s) continuousOn_const continuousOn_const
    (fun _ _ => h'.le) fun _ _ => h'

/-- A vertical segment is an arc. -/
theorem isBallPair_upright {x u v : ℝ} (h : u < v) :
    IsBallPair ℝ (upright x u v) {z | z.im = u ∨ z.im = v} := by
  have hne : v - u ≠ 0 := (sub_pos.2 h).ne'
  let e : upright x u v ≃ₜ closedBall (0 : ℝ) 1 :=
    { toFun := fun z => ⟨(2 * (z : ℂ).im - u - v) / (v - u), mem_closedBall_zero_iff.2
        (abs_le.2 ⟨by rw [le_div_iff₀ (sub_pos.2 h)]; linarith [z.2.2.1],
          by rw [div_le_iff₀ (sub_pos.2 h)]; linarith [z.2.2.2]⟩)⟩
      invFun := fun w => ⟨⟨x, (u + v + w * (v - u)) / 2⟩, rfl, by
        have := abs_le.1 (mem_closedBall_zero_iff.1 w.2)
        constructor
        · show u ≤ (u + v + w * (v - u)) / 2
          nlinarith [this.1, sub_pos.2 h]
        · show (u + v + w * (v - u)) / 2 ≤ v
          nlinarith [this.2, sub_pos.2 h]⟩
      left_inv := fun z => Subtype.ext (Complex.ext z.2.1.symm (by
        show (u + v + (2 * (z : ℂ).im - u - v) / (v - u) * (v - u)) / 2 = _
        rw [div_mul_cancel₀ _ hne]
        ring))
      right_inv := fun w => Subtype.ext (by
        show (2 * ((u + v + w * (v - u)) / 2) - u - v) / (v - u) = _
        field_simp
        ring)
      continuous_toFun := by fun_prop
      continuous_invFun := by
        refine Continuous.subtype_mk ?_ _
        have : (fun w : closedBall (0 : ℝ) 1 => (⟨x, (u + v + w * (v - u)) / 2⟩ : ℂ)) =
            fun w : closedBall (0 : ℝ) 1 =>
              (x : ℂ) + (((u + v + w * (v - u)) / 2 : ℝ) : ℂ) * Complex.I :=
          funext fun w => Complex.ext (by simp) (by simp)
        rw [this]
        fun_prop }
  refine ⟨e, fun z => ?_⟩
  show (z : ℂ).im = u ∨ (z : ℂ).im = v ↔ |(2 * (z : ℂ).im - u - v) / (v - u)| = 1
  rw [abs_eq zero_le_one, div_eq_iff hne, div_eq_iff hne, or_comm]
  exact or_congr ⟨fun h => by rw [h]; ring, fun h => by linarith⟩
    ⟨fun h => by rw [h]; ring, fun h => by linarith⟩

/-- A rectangle glued to a disc along a part of its left side. -/
theorem isBallPair_union_box {A T : Set ℂ} {p q r s u v : ℝ} (hA : IsBallPair ℂ A T) (hpq : p < q)
    (hrs : r < s) (huv : u < v) (hAB : A ∩ box p q r s = upright p u v) (hD : upright p u v ⊆ T) :
    IsBallPair ℂ (A ∪ box p q r s) ((A ∩ T ∪ box p q r s ∩ boxRim p q r s) \
      (upright p u v \ {z | z.im = u ∨ z.im = v})) :=
  isBallPair_union_arc hA (isBallPair_box hpq hrs) (isBallPair_upright huv) hAB hD
    fun _ hz => .inl hz.1

/-- A rectangle over `[3, 9]` between the heights `a` and `b` with two rectangles over `[23, 29]`,
each joined to it by a bar over `[9, 23]`. -/
def comb (a b c₁ d₁ e₁ f₁ c₂ d₂ e₂ f₂ : ℝ) : Set ℂ :=
  box 3 9 a b ∪ box 9 23 c₁ d₁ ∪ box 23 29 e₁ f₁ ∪ box 9 23 c₂ d₂ ∪ box 23 29 e₂ f₂

/-- **A rectangle with two hooks is a disc.** -/
theorem exists_isBallPair_comb {a b c₁ d₁ e₁ f₁ c₂ d₂ e₂ f₂ : ℝ} (h₁ : a ≤ c₁) (h₂ : c₁ < d₁)
    (h₃ : c₂ < d₂) (h₄ : d₂ ≤ b) (h₅ : e₁ ≤ c₁) (h₆ : d₁ ≤ f₁) (h₇ : f₁ < e₂) (h₈ : e₂ ≤ c₂)
    (h₉ : d₂ ≤ f₂) : ∃ T, IsBallPair ℂ (comb a b c₁ d₁ e₁ f₁ c₂ d₂ e₂ f₂) T := by
  have k₀ := isBallPair_box (p := 3) (q := 9) (by norm_num) (show a < b by linarith)
  have k₁ := isBallPair_union_box k₀ (p := 9) (q := 23) (r := c₁) (s := d₁) (u := c₁) (v := d₁)
    (by norm_num) h₂ h₂ (by
      ext z
      simp only [box, upright, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨⟨q₁, q₂⟩, q₃, q₄⟩, ⟨q₅, q₆⟩, q₇, q₈⟩
        exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨q₁, q₂, q₃⟩
        refine ⟨⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    fun z hz => .inr (.inl hz.1)
  have k₂ := isBallPair_union_box k₁ (p := 23) (q := 29) (r := e₁) (s := f₁) (u := c₁) (v := d₁)
    (by norm_num) (by linarith) h₂ (by
      ext z
      simp only [box, upright, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨⟨⟨q₁, q₂⟩, q₃, q₄⟩ | ⟨⟨q₁, q₂⟩, q₃, q₄⟩, ⟨q₅, q₆⟩, q₇, q₈⟩
        · linarith
        · exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨q₁, q₂, q₃⟩
        refine ⟨.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    fun z ⟨q₁, q₂⟩ => by
      refine ⟨.inr ⟨⟨⟨by linarith, by linarith⟩, q₂⟩, .inr (.inl q₁)⟩, fun q => ?_⟩
      have := q.1.1
      linarith
  have k₃ := isBallPair_union_box k₂ (p := 9) (q := 23) (r := c₂) (s := d₂) (u := c₂) (v := d₂)
    (by norm_num) h₃ h₃ (by
      ext z
      simp only [box, upright, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨(⟨⟨q₁, q₂⟩, q₃, q₄⟩ | ⟨⟨q₁, q₂⟩, q₃, q₄⟩) | ⟨⟨q₁, q₂⟩, q₃, q₄⟩, ⟨q₅, q₆⟩, q₇, q₈⟩
        · exact ⟨by linarith, by linarith, by linarith⟩
        · linarith
        · linarith
      · rintro ⟨q₁, q₂, q₃⟩
        refine ⟨.inl (.inl ⟨⟨?_, ?_⟩, ?_, ?_⟩), ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    fun z ⟨q₁, q₂, q₃⟩ => by
      have hm : z ∈ box 3 9 a b := ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
      refine ⟨.inl ⟨.inl hm, .inl ⟨hm, .inr (.inl q₁)⟩, fun q => ?_⟩, fun q => ?_⟩
      · have := q.1.2.2
        linarith
      · have := q.1.1
        linarith
  exact ⟨_, isBallPair_union_box k₃ (p := 23) (q := 29) (r := e₂) (s := f₂) (u := c₂) (v := d₂)
    (by norm_num) (by linarith) h₃ (by
      ext z
      simp only [box, upright, mem_union, mem_inter_iff, mem_ofPred_eq, mem_Icc]
      constructor
      · rintro ⟨((⟨⟨q₁, q₂⟩, q₃, q₄⟩ | ⟨⟨q₁, q₂⟩, q₃, q₄⟩) | ⟨⟨q₁, q₂⟩, q₃, q₄⟩) |
          ⟨⟨q₁, q₂⟩, q₃, q₄⟩, ⟨q₅, q₆⟩, q₇, q₈⟩
        · linarith
        · linarith
        · linarith
        · exact ⟨by linarith, by linarith, by linarith⟩
      · rintro ⟨q₁, q₂, q₃⟩
        refine ⟨.inr ⟨⟨?_, ?_⟩, ?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
    fun z ⟨q₁, q₂⟩ => by
      refine ⟨.inr ⟨⟨⟨by linarith, by linarith⟩, q₂⟩, .inr (.inl q₁)⟩, fun q => ?_⟩
      have := q.1.1
      linarith⟩

/-- **An embedded disc is a disc.** -/
theorem nonempty_homeomorph_ball_of_isBallPair {X : Type*} [TopologicalSpace X] [T2Space X]
    {A T : Set ℂ} (hA : IsBallPair ℂ A T) {f : ℂ → X} (hf : Continuous f) (hinj : InjOn f A) :
    Nonempty (f '' A ≃ₜ closedBall (0 : ℝ × ℝ) 1) := by
  obtain ⟨h, -⟩ := hA
  have : CompactSpace A := h.symm.compactSpace
  let e : A ≃ f '' A := Equiv.Set.imageOfInjOn f A hinj
  have he : Continuous e := (hf.comp continuous_subtype_val).subtype_mk _
  let g : ℝ × ℝ → ℂ := Complex.equivRealProdCLM.symm
  have hg : Continuous g := Complex.equivRealProdCLM.symm.continuous
  have image : g '' (g ⁻¹' closedBall 0 1) = closedBall (0 : ℂ) 1 :=
    image_preimage_eq _ Complex.equivRealProdCLM.symm.surjective
  obtain ⟨k⟩ := nonempty_homeomorph_ball (K := g ⁻¹' closedBall (0 : ℂ) 1)
    ((convex_closedBall (0 : ℂ) 1).linear_preimage
      (Complex.equivRealProdCLM.symm : (ℝ × ℝ) →L[ℝ] ℂ).toLinearMap)
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2 (isCompact_closedBall _ _))
    ⟨0, interior_maximal (preimage_mono ball_subset_closedBall) (isOpen_ball.preimage hg)
      (by simp [g])⟩ hg Complex.equivRealProdCLM.symm.injective.injOn
  rw [image] at k
  exact ⟨he.homeoOfEquivCompactToT2.symm.trans (h.trans k)⟩

end FoamCat
