/-
Two stretched flat covers of one space differ by a homeomorphism linear in natural coordinates.
-/
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Equivariant
import Canon.Lemmas.FurtherTheorems.PseudoAnosov.Extension

/-!
# Two stretched flat covers differ by a homeomorphism

Let two irreducible flat covers of one space have stretch maps which act in the same way on the deck
transformations.  The map on the regular points extends to a homeomorphism which commutes with the
deck transformations and multiplies the two measures by constants.

* `FurtherTheorems.PseudoAnosov.IsStretchPair.exists_homeomorph`: the homeomorphism.
-/

open Set Surface Surface.FlatCover

namespace FurtherTheorems.PseudoAnosov

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G] [MulAction G X]
  [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [ContinuousConstSMul G X]
  {D D' : FlatCover G X} {Φ Ψ : X ≃ₜ X} {θ : G ≃* G} {c c' : ℝ}

/-- **Uniqueness upstairs.** Two irreducible flat covers with stretch maps which act in the same way
on the deck transformations differ by an equivariant homeomorphism which multiplies the two measures
by constants and keeps the singular points. -/
theorem IsStretchPair.exists_homeomorph (h : IsStretchPair D D' Φ Ψ θ c c') :
    ∃ (H : X ≃ₜ X) (a b : ℝ), 0 < a ∧ 0 < b ∧ (∀ (γ : G) x, H (γ • x) = γ • H x) ∧
      (∀ x, (∀ q, D'.point q ≠ some x) → IsAffineAt D D' a b H x) ∧
      ∀ x, (∃ q, D'.point q = some x) ↔ ∃ q, D.point q = some (H x) := by
  obtain ⟨T, T', a, b, ha, hb, hG, hT, hT'⟩ := h.exists_inverse_maps
  obtain ⟨H, hH⟩ := exists_homeomorph_extension ha hb (fun x hx => (hT x hx).1)
    (fun x hx => (hT x hx).2.1) (fun x hx => (hT' x hx).1) (fun x hx => (hT' x hx).2.1)
    (fun x hx => (hT x hx).2.2) (fun x hx => (hT' x hx).2.2) fun γ x _ => hG γ x
  refine ⟨H, a, b, ha, hb, fun γ x => ?_,
    fun x hx => (hT x hx).2.1.congr fun y hy => (hH y hy).symm, fun x => ?_⟩
  · by_contra hne
    have hopen : IsOpen {y | H (γ • y) ≠ γ • H y} := isOpen_ne_fun
      (H.continuous.comp (continuous_const_smul γ)) (H.continuous.const_smul γ)
    obtain ⟨y, hy, hyr⟩ := exists_regular_mem D' x (hopen.mem_nhds hne)
    exact hy (by rw [hH _ (point_ne_smul hyr γ), hH y hyr, hG])
  · rw [← not_iff_not]
    push Not
    refine ⟨fun hx => hH x hx ▸ (hT x hx).1, fun hx => ?_⟩
    obtain ⟨h1, -, h2⟩ := hT' _ hx
    rw [← hH _ h1] at h2
    exact H.injective h2 ▸ h1

end FurtherTheorems.PseudoAnosov
