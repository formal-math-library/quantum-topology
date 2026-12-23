/-
Relative signs of linearised problems and their conjugates with weights.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Held.Constrained

/-!
# Relative signs and weights

Let two operators with conditions have conjugates which are close to invertible operators `T` and
`T'`.  Then they are invertible, and their relative sign is that of `T` and `T'`.

## Main definition

* `FurtherProofs.PropertyP.IsConjugateNear`: operators with conditions whose conjugates are close
  to a given one.

## Main results

* `FurtherProofs.PropertyP.relSign_eq_of_paths`: two paths of invertible operators.
* `FurtherProofs.PropertyP.IsConjugateNear.isInvertible_border`: they are invertible.
* `FurtherProofs.PropertyP.IsConjugateNear.relSign_border_eq`: their relative signs.
-/

open Function Set Filter Topology Module
open ContinuousLinearMap (IsFredholm)

namespace FurtherProofs.PropertyP

variable {E F V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W]

/-- The relative sign does not change along two paths of invertible operators. -/
theorem relSign_eq_of_paths [CompleteSpace E] {T T' : ℝ → E →L[ℝ] F} (hT : Continuous T)
    (hT' : Continuous T') (h : ∀ t ∈ Icc (0 : ℝ) 1, (T t).IsInvertible)
    (h' : ∀ t ∈ Icc (0 : ℝ) 1, (T' t).IsInvertible) (hTT : ∀ t, T' t - T t ∈ approximable E F) :
    relSign (T 0) (T' 0) = relSign (T 1) (T' 1) := by
  have h1 : ContinuousOn (fun t => relSign (T t) (T' t)) (Icc 0 1) := fun t ht => by
    refine (tendsto_const_nhds (x := relSign (T t) (T' t))).congr' ?_
    have h2 := (hT.prodMk hT').continuousAt.eventually
      (eventually_relSign_eq (h t ht) (h' t ht) (hTT t))
    filter_upwards [mem_nhdsWithin_of_mem_nhds h2] with s hs using (hs (hTT s)).symm
  exact isPreconnected_Icc.constant h1 (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one)

/-- Operators with conditions differ by an approximable operator if the operators do. -/
theorem border_sub_mem_approximable [FiniteDimensional ℝ V] {D D' : E →L[ℝ] F}
    (h : D' - D ∈ approximable E F) (l l' : E →L[ℝ] V) (m m' : W →L[ℝ] V) :
    border D' l' m' - border D l m ∈ approximable (E × W) (F × V) := by
  refine mem_approximable_prod ?_ (mem_approximable_of_finiteDimensional _ (.inr inferInstance))
  have h1 : .fst ℝ F V ∘L (border D' l' m' - border D l m) = (D' - D) ∘L .fst ℝ E W := by
    ext <;> simp
  exact h1 ▸ mem_approximable_comp h _

variable {D D₀ D₀' D₁ D' D₁' : E →L[ℝ] F} {v : E →L[ℝ] E} {u : F →L[ℝ] F} {R : E →L[ℝ] F}
  {l l₁ l' l₁' : E →L[ℝ] V} {m m₁ m' m₁' : W →L[ℝ] V} {c θ : ℝ}

/-- Segments of operators with conditions. -/
theorem continuous_border_segment (D D' : E →L[ℝ] F) (l l' : E →L[ℝ] V) (m m' : W →L[ℝ] V) :
    Continuous fun t : ℝ => border (D + t • D') (l + t • l') (m + t • m') :=
  continuous_border.comp (f := fun t : ℝ => (D + t • D', l + t • l', m + t • m')) (by fun_prop)

section Paths

variable [CompleteSpace E] [CompleteSpace W]

/-- The segment from an operator with conditions to one near it. -/
theorem isInvertible_border_segment {T : (E × W) ≃L[ℝ] F × V} (hT : border D₁ l m = T) (hc : 0 < c)
    (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖) (hDθ : ‖D - D₁‖ ≤ θ) (hθ : 2 * (c * θ) ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (border (D₁ + t • (D - D₁)) l m).IsInvertible := by
  obtain ⟨T', hT', -⟩ := exists_equiv_border_of_near (D' := D₁ + t • (D - D₁)) hT hc hTc (θ := θ)
    (by
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans hDθ) hθ
  exact ⟨T', hT'.symm⟩

variable [CompleteSpace F] [FiniteDimensional ℝ V]

/-- The segment from conditions to conditions near them. -/
theorem isInvertible_border_segment_conditions (h : (border D l m).IsInvertible)
    (hnear : ∀ x w, D x = 0 → ‖l₁ x + m₁ w - (l x + m w)‖ ≤ 1 / 2 * ‖l x + m w‖) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (border D (l + t • (l₁ - l)) (m + t • (m₁ - m))).IsInvertible :=
  isInvertible_border_of_near h fun x w hx => by
    have h4 : (l + t • (l₁ - l)) x + (m + t • (m₁ - m)) w - (l x + m w) =
        t • (l₁ x + m₁ w - (l x + m w)) := by
      simp
      module
    rw [h4, norm_smul, Real.norm_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (hnear x w hx)

end Paths

variable (D₀ D₁ v u R l m θ) in
/-- The conjugate of the operator `D` is close to `D₁`, and on the kernel of `D` the conditions `l₁`
and `m₁` are close to `l` and `m`. -/
structure IsConjugateNear (D : E →L[ℝ] F) (l₁ : E →L[ℝ] V) (m₁ : W →L[ℝ] V) : Prop where
  mem : D ∈ weightedOperators D₀ v u R
  norm_sub_le : ‖D + R - D₁‖ ≤ θ
  norm_conditions_sub_le (x : E) (w : W) :
    D x = 0 → ‖l₁ x + m₁ w - (l x + m w)‖ ≤ 1 / 2 * ‖l x + m w‖

/-- The operators are compared with another one in the same class. -/
theorem IsConjugateNear.of_mem (h : IsConjugateNear D₀' D₁ v u R l m θ D l₁ m₁)
    (h0 : D₀' ∈ weightedOperators D₀ v u R) : IsConjugateNear D₀ D₁ v u R l m θ D l₁ m₁ where
  mem := by
    refine ⟨?_, h.mem.2⟩
    rw [← sub_add_sub_cancel D D₀' D₀]
    exact add_mem h.mem.1 h0.1
  norm_sub_le := h.norm_sub_le
  norm_conditions_sub_le := h.norm_conditions_sub_le

variable [CompleteSpace E] [CompleteSpace F] [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
  (hv : Injective v) (hu : DenseRange u) (hF : IsFredholm D₀)
  (hi : D₀.toLinearMap.index = (finrank ℝ V : ℤ) - finrank ℝ W) (hc : 0 < c)
  (hθ : 2 * (c * θ) ≤ 1) {T T' : (E × W) ≃L[ℝ] F × V} (hT : border D₁ (l ∘L v) m = T)
  (hTc : ∀ y, ‖T.symm y‖ ≤ c * ‖y‖) (h : IsConjugateNear D₀ D₁ v u R l m θ D l₁ m₁)

include hv hu hF hi hc hθ hT hTc h

/-- **Operators with conditions and weights** are invertible if their conjugates are. -/
theorem IsConjugateNear.isInvertible_border : (border D l₁ m₁).IsInvertible := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  exact isInvertible_border_of_near (isInvertible_border_of_mem_weightedOperators hv hu hF hi hT hc
    hTc h.mem h.norm_sub_le hθ).1 h.norm_conditions_sub_le

/-- **Relative signs and weights.**  The relative sign of two linearised problems with conditions is
that of two operators near their conjugates. -/
theorem IsConjugateNear.relSign_border_eq (hvd : DenseRange v) (hT' : border D₁' (l' ∘L v) m' = T')
    (hTc' : ∀ y, ‖T'.symm y‖ ≤ c * ‖y‖)
    (h' : IsConjugateNear D₀ D₁' v u R l' m' θ D' l₁' m₁') (hD₁ : D₁' - D₁ ∈ approximable E F) :
    relSign (border D l₁ m₁) (border D' l₁' m₁') = relSign (T : E × W →L[ℝ] F × V) T' := by
  have := FiniteDimensional.complete ℝ V
  have := FiniteDimensional.complete ℝ W
  obtain ⟨hD, hDθ, hl⟩ := id h
  obtain ⟨hD', hDθ', hl'⟩ := id h'
  have h0 : D' - D ∈ approximable E F := by
    rw [← sub_sub_sub_cancel_right D' D D₀]
    exact sub_mem hD'.1 hD.1
  -- operators with the conditions `l`
  have h1 : ∀ t : ℝ, D₁' + t • (D' + R - D₁') - (D₁ + t • (D + R - D₁)) ∈ approximable E F :=
    fun t => by
      have h2 : D₁' + t • (D' + R - D₁') - (D₁ + t • (D + R - D₁)) =
          (1 - t) • (D₁' - D₁) + t • (D' - D) := by
        module
      exact h2 ▸ add_mem (Submodule.smul_mem _ _ hD₁) (Submodule.smul_mem _ _ h0)
  have h2 := relSign_eq_of_paths (T := fun t => border (D₁ + t • (D + R - D₁)) (l ∘L v) m)
    (T' := fun t => border (D₁' + t • (D' + R - D₁')) (l' ∘L v) m')
    (by simpa using continuous_border_segment D₁ (D + R - D₁) (l ∘L v) 0 m 0)
    (by simpa using continuous_border_segment D₁' (D' + R - D₁') (l' ∘L v) 0 m' 0)
    (fun t ht => isInvertible_border_segment hT hc hTc hDθ hθ ht)
    (fun t ht => isInvertible_border_segment hT' hc hTc' hDθ' hθ ht)
    fun t => border_sub_mem_approximable (h1 t) _ _ _ _
  have h3 := isInvertible_border_segment hT hc hTc hDθ hθ (right_mem_Icc.2 zero_le_one)
  have h3' := isInvertible_border_segment hT' hc hTc' hDθ' hθ (right_mem_Icc.2 zero_le_one)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h2 h3 h3'
  rw [hT, hT'] at h2
  -- the conditions
  have hk : ∀ x, (D + R) x = 0 → D (v x) = 0 := fun x hx => by
    rw [hD.2, ← add_apply, hx, map_zero]
  have hk' : ∀ x, (D' + R) x = 0 → D' (v x) = 0 := fun x hx => by
    rw [hD'.2, ← add_apply, hx, map_zero]
  have h4 : D' + R - (D + R) ∈ approximable E F := by rwa [add_sub_add_right_eq_sub]
  have h5 := relSign_eq_of_paths
    (T := fun t => border (D + R) (l ∘L v + t • (l₁ ∘L v - l ∘L v)) (m + t • (m₁ - m)))
    (T' := fun t => border (D' + R) (l' ∘L v + t • (l₁' ∘L v - l' ∘L v)) (m' + t • (m₁' - m')))
    (by simpa using continuous_border_segment (D + R) 0 (l ∘L v) (l₁ ∘L v - l ∘L v) m (m₁ - m))
    (by
      simpa using continuous_border_segment (D' + R) 0 (l' ∘L v) (l₁' ∘L v - l' ∘L v) m' (m₁' - m'))
    (fun t ht => isInvertible_border_segment_conditions h3 (fun x w hx => hl _ w (hk x hx)) ht)
    (fun t ht => isInvertible_border_segment_conditions h3' (fun x w hx => hl' _ w (hk' x hx)) ht)
    fun t => border_sub_mem_approximable h4 _ _ _ _
  have h6 := isInvertible_border_segment_conditions h3 (l₁ := l₁ ∘L v)
    (fun x w hx => hl _ w (hk x hx)) (right_mem_Icc.2 zero_le_one)
  simp only [zero_smul, add_zero, one_smul, add_sub_cancel] at h5 h6
  -- the operators themselves
  have h7 := h.isInvertible_border hv hu hF hi hc hθ hT hTc
  have h7' := h'.isInvertible_border hv hu hF hi hc hθ hT' hTc'
  rw [h2, h5]
  refine (relSign_eq_of_intertwined (v := v.prodMap (.id ℝ W)) (u := u.prodMap (.id ℝ V))
    (hv.prodMap injective_id) (hvd.prodMap denseRange_id) (fun x => ?_) (fun x => ?_) h7 h7' h6
    (border_sub_mem_approximable h0 _ _ _ _) (border_sub_mem_approximable h4 _ _ _ _)).symm
  · exact Prod.ext (hD.2 x.1) rfl
  · exact Prod.ext (hD'.2 x.1) rfl

end FurtherProofs.PropertyP
