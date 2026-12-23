/-
The points at infinity of a complete structure and of a structure with geodesic boundary.
-/
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.GeodesicBoundary.Powers
import Canon.Lemmas.GarsideBaxter.HigherTeichmuller.Holonomy.EndMap

/-!
# The attracting points of a complete structure and of one with geodesic boundary

Two elements of the group of a compact surface attract to one point for a complete structure exactly
when they attract to one point, or to the two ends of a removed half disc, for a structure with
geodesic boundary.

## Main statements

* `GarsideBaxter.HigherTeichmuller.IsGeodesicComparison.crossValue_eq_zero_iff`
-/

open Filter Function Set Topology Matrix Teichmuller
open scoped MatrixGroups UpperHalfPlane

namespace GarsideBaxter.HigherTeichmuller

open Anosov

/-- **Unlinked pairs.**  Let the first and second, and the first and fourth, of four points of the
circle stay unlinked from the other two when they are so.  If the images of the first and the third
are unlinked from the other two, then so are these points. -/
theorem unlinked_of_unlinked {a b c d a' b' c' d' : Fin 2 → ℝ}
    (h1 : 0 < crossValue c a * crossValue d a * (crossValue c b * crossValue d b) →
      0 ≤ crossValue c' a' * crossValue d' a' * (crossValue c' b' * crossValue d' b'))
    (h2 : 0 < crossValue b a * crossValue c a * (crossValue b d * crossValue c d) →
      0 ≤ crossValue b' a' * crossValue c' a' * (crossValue b' d' * crossValue c' d'))
    (hpos : 0 < crossValue b' a' * crossValue d' a' * (crossValue b' c' * crossValue d' c'))
    (hac : crossValue a' c' ≠ 0) (hbd : crossValue b' d' ≠ 0) :
    0 ≤ crossValue b a * crossValue d a * (crossValue b c * crossValue d c) := by
  by_contra! hneg
  have key : ∀ a b c d : Fin 2 → ℝ, ∃ A C : ℝ, crossValue a c * crossValue b d = A + C ∧
      crossValue b a * crossValue d a * (crossValue b c * crossValue d c) = -(A * C) ∧
      crossValue c a * crossValue d a * (crossValue c b * crossValue d b) = (A + C) * C ∧
      crossValue b a * crossValue c a * (crossValue b d * crossValue c d) = A * (A + C) :=
    fun a b c d => ⟨crossValue a b * crossValue c d, crossValue a d * crossValue b c, by
      simp only [crossValue]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> ring⟩
  obtain ⟨A, C, -, e0, e1, e2⟩ := key a b c d
  obtain ⟨A', C', e', e0', e1', e2'⟩ := key a' b' c' d'
  rw [e1, e1'] at h1
  rw [e2, e2'] at h2
  rw [e0] at hneg
  rw [e0'] at hpos
  have h3 := mul_nonneg (h1 (by nlinarith [sq_nonneg C])) (h2 (by nlinarith [sq_nonneg A]))
  have h4 := mul_pos (sq_pos_of_ne_zero (e' ▸ mul_ne_zero hac hbd)) hpos
  linarith

/-- The points outside a half disc lie on one side of its geodesic. -/
theorem nonneg_of_discValue {P : SL(2, ℝ)} {v w v' w' : Fin 2 → ℝ} (hv : discValue P v = 0)
    (hw : discValue P w = 0) (hvw : crossValue v w ≠ 0) (hv' : discValue P v' ≤ 0)
    (hw' : discValue P w' ≤ 0) :
    0 ≤ crossValue v' v * crossValue w' v * (crossValue v' w * crossValue w' w) := by
  have hP : ∀ x y : Fin 2 → ℝ, crossValue x y =
      crossValue (((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x)
        (((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ y) := fun x y => by
    rw [crossValue_mulVec, (P⁻¹).2, one_mul]
  rw [hP v w] at hvw
  rw [hP v' v, hP w' v, hP v' w, hP w' w]
  simp only [discValue] at hv hw hv' hw'
  generalize ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v = v at *
  generalize ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w = w at *
  generalize ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ v' = v' at *
  generalize ((P⁻¹ : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ w' = w' at *
  have h := mul_nonneg_of_nonpos_of_nonpos hv' hw'
  simp only [crossValue] at hvw ⊢
  rcases mul_eq_zero.1 hv with hv | hv <;> rcases mul_eq_zero.1 hw with hw | hw <;>
    simp only [hv, hw, mul_zero, zero_mul, sub_zero, zero_sub] at hvw ⊢
  · exact (hvw rfl).elim
  · linarith [mul_nonneg (sq_nonneg (v 1 * w 0)) h]
  · linarith [mul_nonneg (sq_nonneg (v 0 * w 1)) h]
  · exact (hvw rfl).elim

variable {Γ : Type*} [Group Γ] {ρ₀ ρ₁ : Γ →* PSL(2, ℝ)} {Δ₀ Δ₁ : Subgroup SL(2, ℝ)} {γ δ : Γ}
  {a b v w : Fin 2 → ℝ} {X : Type*} [TopologicalSpace X] {p : ℍ → X} {ι S : Type*}
  [TopologicalSpace S] {P : ι → SL(2, ℝ)} {q : withoutHalfDiscs P → S} {f : ℍ → ℍ}

/-- The map `f` embeds the universal covering `p` of a complete hyperbolic structure into the
universal covering `q` of a structure with geodesic boundary, equivariantly for the holonomies `ρ₀`
and `ρ₁`. -/
structure IsGeodesicComparison (ρ₀ ρ₁ : Γ →* PSL(2, ℝ)) (Δ₀ Δ₁ : Subgroup SL(2, ℝ)) (p : ℍ → X)
    (q : withoutHalfDiscs P → S) (f : ℍ → ℍ) : Prop where
  /-- The complete structure. -/
  isDeckRep : IsDeckRep ρ₀ Δ₀ p
  /-- The holonomy of the structure with geodesic boundary. -/
  isFreeRep : IsFreeRep ρ₁ Δ₁
  /-- The structure with geodesic boundary. -/
  isGeodesicUniformization : IsGeodesicUniformization P Δ₁ q
  /-- The map is continuous. -/
  continuous : Continuous f
  /-- The map is injective. -/
  injective : Injective f
  /-- The map avoids the removed half discs. -/
  mem : ∀ z, f z ∈ withoutHalfDiscs P
  /-- The map is equivariant. -/
  apply_smul : ∀ γ (M N : SL(2, ℝ)), (M : PSL(2, ℝ)) = ρ₀ γ → (N : PSL(2, ℝ)) = ρ₁ γ →
    ∀ z, f (M • z) = N • f z

namespace IsGeodesicComparison

/-- **Unlinked attracting points have unlinked images.** -/
theorem mul_crossValue_nonneg (h : IsGeodesicComparison ρ₀ ρ₁ Δ₀ Δ₁ p q f) {n : ℕ} {γ : Fin n → Γ}
    {v w : Fin n → Fin 2 → ℝ} (hv : ∀ j, IsEnd ρ₀ (γ j) (v j)) (hw : ∀ j, IsEnd ρ₁ (γ j) (w j))
    (a b c d : Fin n) (hpos : 0 < crossValue (v b) (v a) * crossValue (v d) (v a) *
      (crossValue (v b) (v c) * crossValue (v d) (v c))) :
    0 ≤ crossValue (w b) (w a) * crossValue (w d) (w a) *
      (crossValue (w b) (w c) * crossValue (w d) (w c)) :=
  h.isDeckRep.mul_crossValue_nonneg h.isFreeRep h.continuous h.injective h.apply_smul
    (γ := γ ∘ ![a, b, c, d]) (a := v ∘ ![a, b, c, d]) (b := w ∘ ![a, b, c, d]) (fun _ => hv _)
    (fun _ => hw _) hpos

/-- **The points at infinity.**  Two elements attract to one point for the complete structure
exactly when they do so for the structure with geodesic boundary, or attract to the two ends of one
removed half disc. -/
theorem crossValue_eq_zero_iff [CompactSpace S] (h : IsGeodesicComparison ρ₀ ρ₁ Δ₀ Δ₁ p q f)
    (ha : IsEnd ρ₀ γ a) (hb : IsEnd ρ₀ δ b) (hv : IsEnd ρ₁ γ v) (hw : IsEnd ρ₁ δ w) :
    crossValue a b = 0 ↔
      crossValue v w = 0 ∨ ∃ i, discValue (P i) v = 0 ∧ discValue (P i) w = 0 := by
  have hq := h.isGeodesicUniformization
  have h₀ := h.isDeckRep
  have h₁ := h.isFreeRep
  have z : withoutHalfDiscs P := ⟨_, h.mem .I⟩
  have hswap : ∀ {x y : Fin 2 → ℝ}, crossValue x y ≠ 0 → crossValue y x ≠ 0 := fun h => by
    rw [crossValue_swap]
    exact neg_ne_zero.2 h
  constructor
  · intro hab
    by_contra! hno
    obtain ⟨c, rfl⟩ := exists_eq_smul_of_crossValue_eq_zero hb.1
      ((crossValue_swap _ _).trans (neg_eq_zero.2 hab))
    exact hno.1 (h₀.crossValue_eq_zero_of_isEnd h₁ h.continuous h.injective h.apply_smul ha
      (hb.smul fun hc => ha.1 (by rw [hc, zero_smul])) hv hw fun h =>
        ⟨hq.hasSideEnd h₁ hv hw h z fun i h1 => hno.2 i h1,
          hq.hasSideEnd h₁ hw hv (hswap h) z fun i h1 h2 => hno.2 i h2 h1⟩)
  have key : ∀ {γ δ a b v w}, IsEnd ρ₀ γ a → IsEnd ρ₀ δ b → IsEnd ρ₁ γ v → IsEnd ρ₁ δ w →
      crossValue a b ≠ 0 → crossValue v w ≠ 0 := fun ha hb hv hw =>
    mt (hq.crossValue_eq_zero_of_isEnd h₁ h₀.toIsFreeRep hv hw ha hb z)
  rintro (h0 | ⟨i, hi, hi'⟩)
  · exact hq.crossValue_eq_zero_of_isEnd h₁ h₀.toIsFreeRep hv hw ha hb z h0
  by_contra hab
  obtain ⟨α, ε, u, -, hu, hpos⟩ := h₀.hasSideEnd ha hb hab
  obtain ⟨β, ε', u', -, hu', hpos'⟩ := h₀.hasSideEnd hb ha (hswap hab)
  have hne : ∀ {γ v}, IsEnd ρ₀ γ v → γ ≠ 1 := fun h h1 => h.2.1 (by rw [h1, map_one])
  obtain ⟨v', hv'⟩ := h₁.exists_isEnd (hne hu)
  obtain ⟨w', hw'⟩ := h₁.exists_isEnd (hne hu')
  have hneg : crossValue u a * crossValue u' a * (crossValue u b * crossValue u' b) < 0 := by
    have h1 := mul_pos hpos hpos'
    rw [crossValue_swap a b, crossValue_swap u a, crossValue_swap u' b] at h1
    refine neg_of_mul_pos_right (a := -crossValue a b ^ 2) (by linarith) ?_
    exact neg_nonpos.2 (sq_nonneg _)
  obtain ⟨hua, hu'a⟩ := mul_ne_zero_iff.1 (left_ne_zero_of_mul hneg.ne)
  obtain ⟨hub, hu'b⟩ := mul_ne_zero_iff.1 (right_ne_zero_of_mul hneg.ne)
  have huu' : crossValue u u' ≠ 0 := fun h => hneg.not_ge <| by
    obtain ⟨c, rfl⟩ := exists_eq_smul_of_crossValue_eq_zero hu.1 h
    have h1 : ∀ x, crossValue (c • u) x = c * crossValue u x := fun x => by
      simp only [crossValue, Pi.smul_apply, smul_eq_mul]
      ring
    rw [h1, h1]
    linarith [mul_self_nonneg (c * (crossValue u a * crossValue u b))]
  have h4 : ∀ j, IsEnd ρ₀ (![γ, δ, α * ε * α⁻¹, β * ε' * β⁻¹] j) (![a, b, u, u'] j) := by
    simp [Fin.forall_fin_succ, *]
  have h5 : ∀ j, IsEnd ρ₁ (![γ, δ, α * ε * α⁻¹, β * ε' * β⁻¹] j) (![v, w, v', w'] j) := by
    simp [Fin.forall_fin_succ, *]
  refine hneg.not_ge (unlinked_of_unlinked (a' := v) (b' := v') (c' := w) (d' := w')
    (h.mul_crossValue_nonneg h4 h5 0 1 2 3) (h.mul_crossValue_nonneg h4 h5 0 2 3 1) ?_
    (key ha hb hv hw hab) (key hu hu' hv' hw' huu'))
  exact (nonneg_of_discValue hi hi' (key ha hb hv hw hab) (hq.discValue_nonpos h₁ hv' z i)
    (hq.discValue_nonpos h₁ hw' z i)).lt_of_ne (mul_ne_zero (mul_ne_zero (key hu ha hv' hv hua)
      (key hu' ha hw' hv hu'a)) (mul_ne_zero (key hu hb hv' hw hub) (key hu' hb hw' hw hu'b))).symm

end IsGeodesicComparison

end GarsideBaxter.HigherTeichmuller
