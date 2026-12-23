/-
The two bracketings of three stacked bordisms are related by a diffeomorphism.
-/
import Canon.Lemmas.Bordism.Oriented.TwoGluingUnique

/-!
# The associator of the vertical gluing of bordisms

Three bordisms between bordisms, stacked on each other, can be glued in two ways: the first two
first, or the last two first.  The two results are related by an orientation-preserving
diffeomorphism which carries the copy of each piece in the one to its copy in the other.

## Main results

* `BordismB.TwoBordism.IsVerticalGluing.exists_diffeomorph`: a diffeomorphism out of a vertical
  gluing from compatible diffeomorphisms of the pieces.
* `BordismB.TwoBordism.IsVerticalGluing.exists_associator`: the associator exists.
-/

open scoped Manifold ContDiff
open Set Function

namespace BordismB.TwoBordism

variable {m : ℕ} {M N : ClosedOrientedManifold m} {S T U V : BordismB M N}
  {W₁ : TwoBordism S T} {W₂ : TwoBordism T U} {W₃ : TwoBordism U V}

/-- Two vertical gluings of the same bordisms are related by an orientation-preserving
diffeomorphism which matches the inclusions of the two pieces. -/
theorem IsVerticalGluing.exists_diffeomorph {X X' : TwoBordism S U}
    {i₁ : W₁.carrier → X.carrier} {i₂ : W₂.carrier → X.carrier}
    {p₁ : W₁.carrier → X'.carrier} {p₂ : W₂.carrier → X'.carrier}
    (h : IsVerticalGluing W₁ W₂ X i₁ i₂) (h' : IsVerticalGluing W₁ W₂ X' p₁ p₂) :
    ∃ φ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X'.carrier,
      X.orientation.Preserves X'.orientation φ ∧ (∀ w, φ (i₁ w) = p₁ w) ∧ ∀ w, φ (i₂ w) = p₂ w :=
  IsSeamGluing.exists_diffeomorph h.1 h'.1 W₁.injective_targetCollar

/-- A vertical gluing with a first piece `X` and one with a first piece `X'` are diffeomorphic
when `X` and `X'` are, by a diffeomorphism which matches the collars of their targets. -/
theorem IsVerticalGluing.exists_diffeomorph_left {X X' : TwoBordism S U} {Z Z' : TwoBordism S V}
    {k : X.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}
    {r : X'.carrier → Z'.carrier} {r₃ : W₃.carrier → Z'.carrier}
    (h : IsVerticalGluing X W₃ Z k k₃) (h' : IsVerticalGluing X' W₃ Z' r r₃)
    (φ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X'.carrier)
    (hφ : X.orientation.Preserves X'.orientation φ) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p : EuclideanHalfSpace 1 × U.carrier, p.1.1 0 < ε →
      φ (X.targetCollar p) = X'.targetCollar p) :
    ∃ ψ : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier,
      Z.orientation.Preserves Z'.orientation ψ ∧ (∀ x, ψ (k x) = r (φ x)) ∧
        ∀ w, ψ (k₃ w) = r₃ w :=
  IsSeamGluing.exists_diffeomorph h.1 (IsSeamGluing.comp_of_collar_eq h'.1 φ
    (Diffeomorph.refl _ _ _) hφ (Manifold.Orientation.preserves_diffeomorph_refl _) hε hc
    fun _ _ => rfl) X.injective_targetCollar

/-- A vertical gluing with a second piece `X` and one with a second piece `X'` are diffeomorphic
when `X` and `X'` are, by a diffeomorphism which matches the collars of their sources. -/
theorem IsVerticalGluing.exists_diffeomorph_right {X X' : TwoBordism T V} {Z Z' : TwoBordism S V}
    {k₁ : W₁.carrier → Z.carrier} {k : X.carrier → Z.carrier}
    {r₁ : W₁.carrier → Z'.carrier} {r : X'.carrier → Z'.carrier}
    (h : IsVerticalGluing W₁ X Z k₁ k) (h' : IsVerticalGluing W₁ X' Z' r₁ r)
    (φ : X.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ X'.carrier)
    (hφ : X.orientation.Preserves X'.orientation φ) {ε : ℝ} (hε : 0 < ε)
    (hc : ∀ p : EuclideanHalfSpace 1 × T.carrier, p.1.1 0 < ε →
      φ (X.sourceCollar p) = X'.sourceCollar p) :
    ∃ ψ : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier,
      Z.orientation.Preserves Z'.orientation ψ ∧ (∀ w, ψ (k₁ w) = r₁ w) ∧
        ∀ x, ψ (k x) = r (φ x) :=
  IsSeamGluing.exists_diffeomorph h.1 (IsSeamGluing.comp_of_collar_eq h'.1
    (Diffeomorph.refl _ _ _) φ (Manifold.Orientation.preserves_diffeomorph_refl _) hφ hε
    (fun _ _ => rfl) hc) W₁.injective_targetCollar

/-- The associator of the vertical gluing of bordisms: if `Z` is glued from three stacked
bordisms, the first two first, and `Z'` from the same bordisms, the last two first, an
orientation-preserving diffeomorphism from `Z` to `Z'` carries the copy of each piece in `Z` to its
copy in `Z'`. -/
theorem IsVerticalGluing.exists_associator {X : TwoBordism S U} {X' : TwoBordism T V}
    {Z Z' : TwoBordism S V}
    {i₁ : W₁.carrier → X.carrier} {i₂ : W₂.carrier → X.carrier}
    {k : X.carrier → Z.carrier} {k₃ : W₃.carrier → Z.carrier}
    {l₂ : W₂.carrier → X'.carrier} {l₃ : W₃.carrier → X'.carrier}
    {r₁ : W₁.carrier → Z'.carrier} {r : X'.carrier → Z'.carrier}
    (hX : IsVerticalGluing W₁ W₂ X i₁ i₂) (hZ : IsVerticalGluing X W₃ Z k k₃)
    (hX' : IsVerticalGluing W₂ W₃ X' l₂ l₃) (hZ' : IsVerticalGluing W₁ X' Z' r₁ r) :
    ∃ a : Z.carrier ≃ₘ^∞⟮(𝓡∂ 1).prod (𝓡∂ (m + 1)), (𝓡∂ 1).prod (𝓡∂ (m + 1))⟯ Z'.carrier,
      Z.orientation.Preserves Z'.orientation a ∧ (∀ w, a (k (i₁ w)) = r₁ w) ∧
        (∀ w, a (k (i₂ w)) = r (l₂ w)) ∧ ∀ w, a (k₃ w) = r (l₃ w) := by
  obtain ⟨Y, Y', Q, p₁, p₂, q₂, q₃, s, s₃, d, hY, hY', hQ, hQ', hd₂, hd₃⟩ :=
    exists_isVerticalGluing_assoc W₁ W₂ W₃
  obtain ⟨φ, hφ, hφ₁, hφ₂⟩ := hX.exists_diffeomorph hY
  obtain ⟨φ', hφ', hφ₂', hφ₃'⟩ := hX'.exists_diffeomorph hY'
  obtain ⟨ε, hε, hXc⟩ := hX.2.2.1
  obtain ⟨δ, hδ, hYc⟩ := hY.2.2.1
  obtain ⟨ε', hε', hXc'⟩ := hX'.2.1
  obtain ⟨δ', hδ', hYc'⟩ := hY'.2.1
  obtain ⟨ψ, hψ, hψ₁, hψ₂⟩ := hZ.exists_diffeomorph_left hQ φ hφ (lt_min hε hδ) fun p hp => by
    rw [← hXc p (hp.trans_le (min_le_left _ _)), hφ₂, hYc p (hp.trans_le (min_le_right _ _))]
  obtain ⟨ψ', hψ', hψ₁', hψ₂'⟩ := hZ'.exists_diffeomorph_right hQ' φ' hφ' (lt_min hε' hδ')
    fun p hp => by
      rw [← hXc' p (hp.trans_le (min_le_left _ _)), hφ₂',
        hYc' p (hp.trans_le (min_le_right _ _))]
  refine ⟨ψ.trans ψ'.symm, hψ.diffeomorph_trans hψ'.diffeomorph_symm, fun w => ?_, fun w => ?_,
    fun w => ?_⟩
  · change ψ'.symm (ψ (k (i₁ w))) = r₁ w
    rw [hψ₁, hφ₁, ← ψ'.symm_apply_apply (r₁ w), hψ₁', Function.comp_apply]
  · change ψ'.symm (ψ (k (i₂ w))) = r (l₂ w)
    rw [hψ₁, hφ₂, ← ψ'.symm_apply_apply (r (l₂ w)), hψ₂', hφ₂', hd₂]
  · change ψ'.symm (ψ (k₃ w)) = r (l₃ w)
    rw [hψ₂, ← ψ'.symm_apply_apply (r (l₃ w)), hψ₂', hφ₃', hd₃]

end BordismB.TwoBordism
