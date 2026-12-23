/-
The two sides of a crossing brought to the ends of the slide.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.Compare
import Canon.Lemmas.HandleCalculus.Proofs.Morse.FieldBridge.Across.TwistExists

/-!
# From the sides of a crossing to the ends of the slide

In a twisted family a segment of parameters along which the moved circle misses the axis is one
step.  So the members which move the circle slightly to either side are one step from the two
members with straightened transition and tube, the moved circle on either side of the axis, and
at every crossing of a family so are, up to order, the fields on its two sides.

## Main results

* `HandleCalculus.Cerf.IsTwist.isFieldStep_segment`: segments without connections;
* `HandleCalculus.Cerf.IsCrossing.exists_corners`: the sides and the ends of the slide.
-/

noncomputable section

open Set Filter Function Relation Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] {m : ℕ} {g : M → ℝ} {a b : ℝ}
  {c : Fin m → ℂ × ℂ → M} {l k : Fin m} {v v' : ℝ}

/-- A segment of moderate parameters along which the moved circle misses the axis is one step. -/
theorem IsTwist.isFieldStep_segment {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
    {D : TwistData M} (T : IsTwist g a b X φ c l k v v' D) {p q : Fin 4 → ℝ}
    (hp : ∀ i, |p i| ≤ 1) (hq : ∀ i, |q i| ≤ 1)
    (hne : 0 < (-3 * p 1 + 6 * p 2) * (-3 * q 1 + 6 * q 2)) :
    IsFieldStep (D.field p) (D.field q) := by
  have hσ : ContDiff ℝ ∞ fun s : ℝ => (1 - s) • p + s • q :=
    ((contDiff_const.sub contDiff_id).smul contDiff_const).add (contDiff_id.smul contDiff_const)
  have h := (T.family.comp hσ).isFieldStep fun s hs l' k' e => by
    refine T.not_isConnection (fun i => ?_) ?_ l' k' e
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
      nlinarith [mul_le_mul_of_nonneg_left (hp i) (sub_nonneg.2 hs.2),
        mul_le_mul_of_nonneg_left (hq i) hs.1]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      intro h0
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hne with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        rcases hs.1.eq_or_lt with rfl | h3 <;> nlinarith [hs.1, hs.2]
  simpa using h

/-- **The sides of a crossing** are joined to the two members of a twisted family at the ends of
its slide, one to each. -/
theorem IsCrossing.exists_corners {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} {ψ : ℝ → ℝ → M → M}
    {u₀ : ℝ} {G : ℝ × ℂ → ℝ × ℂ} (C : IsCrossing g a b W ψ c u₀ l k v v' G) :
    ∃ D, IsTwist g a b (W u₀) (ψ u₀) c l k v v' D ∧ ∀ᶠ x in 𝓝[>] (0 : ℝ),
      (EqvGen IsFieldStep (W (u₀ + x)) (D.field ![1, 1, 0, 1]) ∧
        EqvGen IsFieldStep (W (u₀ - x)) (D.field ![1, 1, 1, 1])) ∨
      (EqvGen IsFieldStep (W (u₀ - x)) (D.field ![1, 1, 0, 1]) ∧
        EqvGen IsFieldStep (W (u₀ + x)) (D.field ![1, 1, 1, 1])) := by
  obtain ⟨D, T⟩ := C.exists_isTwist
  refine ⟨D, T, ?_⟩
  filter_upwards [T.eventually_isFieldStep_compare C,
    Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with x hcmp ⟨hx, hx2⟩
  have h1 : IsFieldStep (D.field (Pi.single 1 x)) (D.field ![1, 1, 0, 1]) :=
    T.isFieldStep_segment (fun i => by (fin_cases i <;> simp [abs_of_pos hx]); linarith)
      (fun i => by fin_cases i <;> simp) (by simp [hx])
  have h2 : IsFieldStep (D.field (Pi.single 2 x)) (D.field ![1, 1, 1, 1]) :=
    T.isFieldStep_segment (fun i => by (fin_cases i <;> simp [abs_of_pos hx]); linarith)
      (fun i => by fin_cases i <;> simp) (by simp; nlinarith)
  rcases hcmp with ⟨e1, e2⟩ | ⟨e1, e2⟩
  · exact .inl ⟨.trans _ _ _ (.rel _ _ e1) (.rel _ _ h1),
      .trans _ _ _ (.rel _ _ e2) (.rel _ _ h2)⟩
  · exact .inr ⟨.trans _ _ _ (.rel _ _ e1) (.rel _ _ h1),
      .trans _ _ _ (.rel _ _ e2) (.rel _ _ h2)⟩

end HandleCalculus.Cerf

end
