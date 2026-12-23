/-
An embedded rectangle is a marked disc whose chain consists of its four sides.
-/
import Canon.Lemmas.Surface.CrossedBands

/-!
# Embedded rectangles as marked discs

The image of a closed rectangle of the plane under a continuous map into a Hausdorff space which
is injective on the rectangle is a marked disc: its four sides, run through in their order around
the rectangle, form the closed chain.  The image of a marked piece under a homeomorphism of the
ambient space is a marked piece.

## Main statements

* `Surface.isMarked_image_rectangle`: the embedded rectangle.
* `Surface.IsMarked.image`: transport by a homeomorphism.

The rectangle is reduced to the unit square of `Surface.isMarked_range_square` by the affine map
`(u, v) ↦ (a + v (b - a), c + u (d - c))`, which exchanges the two factors: the chain of the
square starts along its first factor, that of the rectangle along its second.
-/

open Set Function

namespace Surface

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **An embedded rectangle is a marked disc.**  Let `Φ` be continuous and injective on the
closed rectangle `[a, b] × [c, d]`.  The four sides of the rectangle, run through from the corner
`(a, c)` by way of `(a, d)`, `(b, d)` and `(b, c)`, form a closed chain, and the image of the
rectangle is a marked disc with this chain. -/
theorem isMarked_image_rectangle [T2Space X] {a b c d : ℝ} (hab : a < b) (hcd : c < d)
    {Φ : ℝ × ℝ → X} (hΦ : ContinuousOn Φ (Icc a b ×ˢ Icc c d))
    (hinj : InjOn Φ (Icc a b ×ˢ Icc c d)) (s₁ s₂ s₃ s₄ : C(unitInterval, X))
    (h₁ : ∀ s : unitInterval, s₁ s = Φ (a, c + s * (d - c)))
    (h₂ : ∀ s : unitInterval, s₂ s = Φ (a + s * (b - a), d))
    (h₃ : ∀ s : unitInterval, s₃ s = Φ (b, d - s * (d - c)))
    (h₄ : ∀ s : unitInterval, s₄ s = Φ (b - s * (b - a), c)) :
    IsMarked (Φ '' (Icc a b ×ˢ Icc c d)) [s₁, s₂, s₃, s₄] 0 0 := by
  have hba : 0 < b - a := sub_pos.2 hab
  have hdc : 0 < d - c := sub_pos.2 hcd
  -- the affine map of the unit square onto the rectangle, exchanging the two factors
  let r : unitInterval × unitInterval → ℝ × ℝ := fun p => (a + p.2 * (b - a), c + p.1 * (d - c))
  have hr : ∀ p, r p ∈ Icc a b ×ˢ Icc c d := fun p => by
    have h1 := p.1.2.1
    have h2 := p.1.2.2
    have h3 := p.2.2.1
    have h4 := p.2.2.2
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> simp only [r] <;> nlinarith
  have hrange : range r = Icc a b ×ˢ Icc c d := by
    refine Subset.antisymm (range_subset_iff.2 hr) ?_
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
    simp only at hx1 hx2 hy1 hy2
    refine ⟨(⟨(y - c) / (d - c), div_nonneg (by linarith) hdc.le,
      (div_le_one hdc).2 (by linarith)⟩, ⟨(x - a) / (b - a), div_nonneg (by linarith) hba.le,
      (div_le_one hba).2 (by linarith)⟩), ?_⟩
    simp only [r, Prod.mk.injEq]
    constructor <;> field_simp <;> ring
  have hrinj : Injective r := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    simp only [r, Prod.mk.injEq] at h
    have h1 : (v : ℝ) * (b - a) = v' * (b - a) := by linarith [h.1]
    have h2 : (u : ℝ) * (d - c) = u' * (d - c) := by linarith [h.2]
    exact Prod.ext (Subtype.ext (mul_right_cancel₀ hdc.ne' h2))
      (Subtype.ext (mul_right_cancel₀ hba.ne' h1))
  have hrc : Continuous r := by fun_prop
  -- the embedded unit square
  let q : C(unitInterval × unitInterval, X) := ⟨Φ ∘ r, hΦ.comp_continuous hrc hr⟩
  have hq : Injective q := fun p p' h => hrinj (hinj (hr p) (hr p') h)
  have hqr : range q = Φ '' (Icc a b ×ˢ Icc c d) := by
    rw [← hrange, ← range_comp]
    rfl
  -- its four sides are the four sides of the rectangle
  have e₁ : s₁ = q.comp squareBottom := by
    ext s
    simp [q, r, h₁, squareBottom]
  have e₂ : s₂ = q.comp squareRight := by
    ext s
    simp [q, r, h₂, squareRight]
  have e₃ : s₃ = q.comp squareTop := by
    ext s
    simp only [h₃, ContinuousMap.comp_apply, squareTop, ContinuousMap.coe_mk, q, r, comp_apply,
      unitInterval.coe_symm_eq, Set.Icc.coe_one]
    congr 2 <;> ring
  have e₄ : s₄ = q.comp squareLeft := by
    ext s
    simp only [h₄, ContinuousMap.comp_apply, squareLeft, ContinuousMap.coe_mk, q, r, comp_apply,
      unitInterval.coe_symm_eq, Set.Icc.coe_zero]
    congr 2 <;> ring
  rw [← hqr, e₁, e₂, e₃, e₄]
  exact isMarked_range_square q hq

/-- The image of a marked piece under a homeomorphism is a marked piece, with the image chain. -/
theorem IsMarked.image (e : X ≃ₜ Y) {A : Set X} {l : List C(unitInterval, X)} {g n : ℕ}
    (h : IsMarked A l g n) :
    IsMarked (e '' A) (l.map fun a => (⟨e, e.continuous⟩ : C(X, Y)).comp a) g n where
  isOfType := h.isOfType.of_homeomorph (e.image A)
  isClosedChain := by
    refine h.isClosedChain.of_map (List.length_map _) e.symm e.symm.injective.injOn ?_
    intro i hi s
    simp
  subset := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    rintro _ ⟨s, rfl⟩
    exact ⟨a s, h.subset a ha (mem_range_self s), rfl⟩
  not_isPlanarAt := by
    intro y hy hpl
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.1 hy
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    obtain ⟨s, hs⟩ := hyc
    -- the point of `A` over `y` lies on the chain of `A`
    have hx : (((e.image A).symm y : ↥A) : X) = a s := by
      apply e.injective
      have hy' : e (((e.image A).symm y : ↥A) : X) = ((e.image A) ((e.image A).symm y) : Y) :=
        rfl
      rw [hy', Homeomorph.apply_symm_apply, ← hs]
      rfl
    refine h.not_isPlanarAt ((e.image A).symm y) ?_ ?_
    · rw [hx]
      exact mem_iUnion₂.2 ⟨a, ha, mem_range_self s⟩
    · rwa [← isPlanarAt_homeomorph_iff (e.image A), Homeomorph.apply_symm_apply]

end Surface
