/-
Triangle moves of polygonal links by homeomorphisms of space.
-/
import Canon.Lemmas.PLAlexander.Move
import Canon.Lemmas.FurtherProofs.HaydenSundberg.LipschitzFamily

/-!
# Triangle moves and homeomorphisms

A triangle move of an embedded polygonal link is the effect of a homeomorphism of space that fixes
a given closed set away from the triangle.

## Main results

* `FurtherProofs.HaydenSundberg.exists_homeomorph_insert`
-/

open Set PolyLink

namespace FurtherProofs.HaydenSundberg

section Cone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Three nonnegative numbers with sum one. -/
private def weights : Set (ℝ × ℝ × ℝ) :=
  {x | 0 ≤ x.1 ∧ 0 ≤ x.2.1 ∧ 0 ≤ x.2.2 ∧ x.1 + x.2.1 + x.2.2 = 1}

private theorem isCompact_weights : IsCompact weights := by
  refine (isCompact_Icc (a := ((0, 0, 0) : ℝ × ℝ × ℝ)) (b := (1, 1, 1))).of_isClosed_subset ?_ ?_
  · have h1 : Continuous fun x : ℝ × ℝ × ℝ => x.2.1 := by fun_prop
    have h2 : Continuous fun x : ℝ × ℝ × ℝ => x.2.2 := by fun_prop
    exact (isClosed_le continuous_const continuous_fst).inter ((isClosed_le continuous_const
      h1).inter ((isClosed_le continuous_const h2).inter (isClosed_eq ((continuous_fst.add
        h1).add h2) continuous_const)))
  · rintro ⟨a, b, s⟩ ⟨h1, h2, h3, h4⟩
    simp only at h1 h2 h3 h4
    exact ⟨⟨h1, h2, h3⟩, by dsimp only; linarith, by dsimp only; linarith,
      by dsimp only; linarith⟩

/-- The points of a cone with two generators and of a ray outside it move apart at a positive
rate. -/
theorem exists_le_norm_of_cone {v w p : E} (h : ∀ a b s : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ s →
      a • v + b • w = s • p → a = 0 ∧ b = 0 ∧ s = 0) :
    ∃ c > 0, ∀ a b s : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ s →
      c * (a + b + s) ≤ ‖a • v + b • w - s • p‖ := by
  obtain ⟨c, hc, hcS⟩ := isCompact_weights.exists_forall_le' (a := 0)
    (f := fun x => ‖x.1 • v + x.2.1 • w - x.2.2 • p‖) (by fun_prop) fun x hx => norm_pos_iff.2
      fun h0 => by
        obtain ⟨h1, h2, h3⟩ := h _ _ _ hx.1 hx.2.1 hx.2.2.1 (sub_eq_zero.1 h0)
        have := hx.2.2.2
        rw [h1, h2, h3] at this
        norm_num at this
  refine ⟨c, hc, fun a b s ha hb hs => ?_⟩
  rcases (add_nonneg (add_nonneg ha hb) hs).eq_or_lt with h0 | h0
  · rw [← h0, mul_zero]
    exact norm_nonneg _
  · have h1 := hcS (a / (a + b + s), b / (a + b + s), s / (a + b + s))
      ⟨by positivity, by positivity, by positivity, by field_simp⟩
    have h2 : a • v + b • w - s • p = (a + b + s) • ((a / (a + b + s)) • v +
        (b / (a + b + s)) • w - (s / (a + b + s)) • p) := by
      simp only [smul_sub, smul_add, smul_smul, mul_div_cancel₀ _ h0.ne']
    rw [h2, norm_smul, Real.norm_of_nonneg h0.le, mul_comm]
    exact mul_le_mul_of_nonneg_left h1 h0.le

/-- Two independent vectors span a plane with comparable norms. -/
theorem exists_le_norm_of_pair {v w : E} (h : ∀ a b : ℝ, a • v + b • w = 0 → a = 0 ∧ b = 0) :
    ∃ c > 0, ∀ a b : ℝ, c * |a| ≤ ‖a • v + b • w‖ := by
  let f : ℝ × ℝ →ₗ[ℝ] E := (LinearMap.fst ℝ ℝ ℝ).smulRight v + (LinearMap.snd ℝ ℝ ℝ).smulRight w
  obtain ⟨K, hK, hf⟩ := f.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun x hx =>
    Prod.ext (h _ _ hx).1 (h _ _ hx).2)
  refine ⟨(K : ℝ)⁻¹, by positivity, fun a b => ?_⟩
  have h1 := hf.le_mul_dist (a, b) 0
  rw [map_zero, dist_zero_right, dist_zero_right] at h1
  rw [inv_mul_le_iff₀ (by positivity)]
  exact (norm_fst_le (a, b)).trans h1

end Cone

section Triangle

variable {A B C P P' : R3}

private theorem isCompact_triangle (A B C : R3) : IsCompact (triangle A B C) := by
  have h : triangle A B C = (fun x : ℝ × ℝ × ℝ => x.1 • A + x.2.1 • B + x.2.2 • C) '' weights := by
    ext p
    exact ⟨fun ⟨a, b, c, h1, h2, h3, h4, h5⟩ => ⟨(a, b, c), ⟨h1, h2, h3, h4⟩, h5.symm⟩,
      fun ⟨x, hx, h⟩ => ⟨_, _, _, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2, h.symm⟩⟩
  rw [h]
  exact isCompact_weights.image (by fun_prop)

/-- A triangle keeps a distance from a closed set that it does not meet. -/
private theorem exists_le_norm_of_disjoint {Q : Set R3} (hQ : IsClosed Q)
    (h : Disjoint (triangle A B C) Q) :
    ∃ r > 0, ∀ x ∈ triangle A B C, ∀ q ∈ Q, r ≤ ‖x - q‖ := by
  obtain ⟨r, hr, hr'⟩ := Metric.exists_pos_forall_lt_edist (isCompact_triangle A B C) hQ h
  refine ⟨r, hr, fun x hx q hq => ?_⟩
  have := hr' x hx q hq
  rw [edist_nndist, ENNReal.coe_lt_coe, ← NNReal.coe_lt_coe, coe_nndist, dist_eq_norm] at this
  exact this.le

/-- The vectors from a vertex of a triangle to the other two are independent. -/
theorem eq_zero_of_triangle (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) {a b : ℝ}
    (h : a • (B - A) + b • (C - A) = 0) : a = 0 ∧ b = 0 := by
  have hb : b = 0 := by
    by_contra hb
    refine hC (-a / b) (smul_right_injective R3 hb ?_)
    have h1 : b • (A + (-a / b) • (B - A)) = b • A - a • (B - A) := by
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hb, neg_smul, ← sub_eq_add_neg]
    simp only [h1]
    rw [smul_sub b C A, ← add_sub_assoc, sub_eq_zero] at h
    rw [← h]
    abel
  refine ⟨?_, hb⟩
  rw [hb, zero_smul, add_zero] at h
  exact (smul_eq_zero.1 h).resolve_right (sub_ne_zero.2 hAB.symm)

/-- The case of a segment that starts at a vertex. -/
private theorem exists_le_of_left (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (hP : A ≠ P')
    (h : ∀ x ∈ triangle A B C, x ∈ segment ℝ A P' → (x = A ∨ x = B) ∧ (x = A ∨ x = P')) :
    ∃ K, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → ∀ y ∈ segment ℝ A P',
      1 - |b - a| ≤ K * ‖a • A + b • B + c • C - y‖ := by
  obtain ⟨k, hk, hk'⟩ := exists_le_norm_of_cone (v := B - A) (w := C - A) (p := P' - A) (by
    intro a b s ha hb hs he
    rcases hs.eq_or_lt with h0 | h0
    · rw [← h0, zero_smul] at he
      exact ⟨(eq_zero_of_triangle hAB hC he).1, (eq_zero_of_triangle hAB hC he).2, h0.symm⟩
    · exfalso
      have hn : 0 < a + b + s := by positivity
      obtain ⟨x, hx⟩ : ∃ x, x = A + (s / (a + b + s)) • (P' - A) := ⟨_, rfl⟩
      have hx1 : x ∈ segment ℝ A P' := mem_segment_iff.2 ⟨_, by positivity,
        (div_le_one hn).2 (by linarith), hx⟩
      have hx2 : x ∈ triangle A B C := by
        refine ⟨s / (a + b + s), a / (a + b + s), b / (a + b + s), by positivity, by positivity,
          by positivity, by field_simp; ring, ?_⟩
        have h1 : (s / (a + b + s)) • (P' - A) =
            (a / (a + b + s)) • (B - A) + (b / (a + b + s)) • (C - A) := by
          rw [div_eq_inv_mul, mul_smul, ← he, smul_add, smul_smul, smul_smul, ← div_eq_inv_mul,
            ← div_eq_inv_mul]
        have h2 : s / (a + b + s) = 1 - a / (a + b + s) - b / (a + b + s) := by
          field_simp
          ring
        rw [hx, h1, h2]
        module
      have hxA : x ≠ A := fun h1 => by
        rw [h1, left_eq_add, smul_eq_zero] at hx
        exact hx.elim (fun h => (div_pos h0 hn).ne' h) fun h => hP (sub_eq_zero.1 h).symm
      obtain ⟨h1, h2⟩ := h x hx2 hx1
      have hB : P' = B := (h2.resolve_left hxA).symm.trans (h1.resolve_left hxA)
      subst hB
      obtain ⟨h3, -⟩ := h (midpoint ℝ A P') (segment_subset_triangle _ _ _
        (midpoint_mem_segment A P')) (midpoint_mem_segment A P')
      rcases h3 with h3 | h3
      · exact hP ((midpoint_eq_left_iff ℝ).1 h3)
      · exact hP ((midpoint_eq_right_iff ℝ).1 h3))
  refine ⟨2 / k, fun a b c ha hb hc habc y hy => ?_⟩
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hy
  have h1 : a • A + b • B + c • C - (A + s • (P' - A)) =
      b • (B - A) + c • (C - A) - s • (P' - A) := by
    rw [show a = 1 - b - c by linarith]
    module
  rw [h1, div_mul_eq_mul_div, le_div_iff₀ hk]
  have h2 := hk' b c s hb hc hs0
  have h3 := neg_le_abs (b - a)
  nlinarith [mul_nonneg hk.le hb, mul_nonneg hk.le hc, mul_nonneg hk.le hs0]

/-- The distance of the points of a triangle from a segment which meets the triangle only in ends of
the base is not small against the distance from these ends. -/
theorem exists_le_dist_segment (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) (hP : P ≠ P')
    (h : ∀ x ∈ triangle A B C, x ∈ segment ℝ P P' → (x = A ∨ x = B) ∧ (x = P ∨ x = P')) :
    ∃ K, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → ∀ y ∈ segment ℝ P P',
      1 - |b - a| ≤ K * ‖a • A + b • B + c • C - y‖ := by
  have hBA : ∀ t : ℝ, C ≠ B + t • (A - B) := fun t ht => hC (1 - t) (by rw [ht]; module)
  have hsw : ∀ x, x ∈ triangle B A C → x ∈ triangle A B C := fun x ⟨a, b, c, ha, hb, hc, h1, h2⟩ =>
    ⟨b, a, c, hb, ha, hc, by linarith, by rw [h2, add_comm (a • B)]⟩
  -- the cases of a common vertex
  have hleft : ∀ P P' : R3, P ≠ P' → (∀ x ∈ triangle A B C, x ∈ segment ℝ P P' →
      (x = A ∨ x = B) ∧ (x = P ∨ x = P')) → P ∈ triangle A B C →
      ∃ K, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → ∀ y ∈ segment ℝ P P',
        1 - |b - a| ≤ K * ‖a • A + b • B + c • C - y‖ := by
    intro P P' hP h hPT
    rcases (h P hPT (left_mem_segment ℝ P P')).1 with rfl | rfl
    · exact exists_le_of_left hAB hC hP h
    · obtain ⟨K, hK⟩ := exists_le_of_left hAB.symm hBA hP fun x hx hx' =>
        ⟨(h x (hsw x hx) hx').1.symm, (h x (hsw x hx) hx').2⟩
      refine ⟨K, fun a b c ha hb hc habc y hy => ?_⟩
      rw [abs_sub_comm, add_comm (a • A)]
      exact hK b a c hb ha hc (by linarith) y hy
  by_cases h1 : P ∈ triangle A B C
  · exact hleft P P' hP h h1
  by_cases h2 : P' ∈ triangle A B C
  · obtain ⟨K, hK⟩ := hleft P' P hP.symm (fun x hx hx' => by
      rw [segment_symm] at hx'
      exact ⟨(h x hx hx').1, (h x hx hx').2.symm⟩) h2
    exact ⟨K, fun a b c ha hb hc habc y hy => hK a b c ha hb hc habc y (by rwa [segment_symm])⟩
  · obtain ⟨r, hr, hr'⟩ := exists_le_norm_of_disjoint (A := A) (B := B) (C := C)
      (Q := segment ℝ P P') (by
        rw [segment_eq_image']
        exact (isCompact_Icc.image (by fun_prop)).isClosed) (disjoint_left.2 fun x hx hx' =>
          (h x hx hx').2.elim (fun e => h1 (e ▸ hx)) fun e => h2 (e ▸ hx))
    refine ⟨1 / r, fun a b c ha hb hc habc y hy => ?_⟩
    rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ hr]
    nlinarith [hr' _ ⟨a, b, c, ha, hb, hc, habc, rfl⟩ y hy, abs_nonneg (b - a)]

variable {n : ℕ} {L : PolyLink n} {i : Fin n} {l : List R3}

/-- **A triangle move** is the effect of a homeomorphism of space, which fixes a closed set away
from the triangle. -/
theorem exists_homeomorph_insert (hL : L.Embedded) (hrot : (L i).IsRotated (A :: B :: l))
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hT : ∀ x ∈ triangle A B C, x ∈ L.carrier → x ∈ segment ℝ A B) {Q : Set R3} (hQ : IsClosed Q)
    (hTQ : Disjoint (triangle A B C) Q) :
    ∃ H : R3 ≃ₜ R3, H '' L.carrier = carrier (Function.update L i (A :: C :: B :: l)) ∧
      ∀ q ∈ Q, H q = q := by
  have he := mem_edges_of_isRotated hrot
  have hAB : A ≠ B := hL.fst_ne_snd he
  -- the other edges and their distance from the triangle
  let rest : Set R3 := {x | ∃ e ∈ L.edges, e ≠ (A, B) ∧ x ∈ segment ℝ e.1 e.2}
  obtain ⟨K, hK⟩ : ∃ K, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c → a + b + c = 1 → ∀ y ∈ rest,
      1 - |b - a| ≤ K * ‖a • A + b • B + c • C - y‖ := by
    have h : ∀ e : {e // e ∈ L.edges ∧ e ≠ (A, B)}, ∃ K, ∀ a b c : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ c →
        a + b + c = 1 → ∀ y ∈ segment ℝ e.1.1 e.1.2,
          1 - |b - a| ≤ K * ‖a • A + b • B + c • C - y‖ := fun e =>
      exists_le_dist_segment hAB hC (hL.fst_ne_snd e.2.1) fun x hx hx' =>
        hL.inter _ he _ e.2.1 e.2.2.symm x (hT x hx ⟨_, e.2.1, hx'⟩) hx'
    choose K hK using h
    have : Finite {e // e ∈ L.edges ∧ e ≠ (A, B)} :=
      (L.finite_edges.subset fun e he => he.1).to_subtype
    obtain ⟨M, hM⟩ := (Set.finite_range K).bddAbove
    refine ⟨M, fun a b c ha hb hc habc y ⟨e, he, hne, hy⟩ => ?_⟩
    refine (hK ⟨e, he, hne⟩ a b c ha hb hc habc y hy).trans ?_
    gcongr
    exact hM (mem_range_self _)
  obtain ⟨r, hr, hrQ⟩ := exists_le_norm_of_disjoint hQ hTQ
  -- the base is pushed to the apex
  obtain ⟨w, hw⟩ : ∃ w, w = C - (1 / 2 : ℝ) • (A + B) := ⟨_, rfl⟩
  obtain ⟨k, hk, hkw⟩ := exists_le_norm_of_pair (v := B - A) (w := w) fun a b h => by
    have h1 : (a - b / 2) • (B - A) + b • (C - A) = 0 := by
      rw [← h, hw]
      module
    obtain ⟨h2, h3⟩ := eq_zero_of_triangle hAB hC h1
    exact ⟨by linarith, h3⟩
  let f : ℝ → Icc (0 : ℝ) 1 ⊕ rest → R3 := fun u => Sum.elim
    (fun s => A + (s : ℝ) • (B - A) + (u * (1 - |2 * (s : ℝ) - 1|)) • w) Subtype.val
  have hf : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s : Icc (0 : ℝ) 1, ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧
      a + b + c = 1 ∧ b - a = 2 * s - 1 ∧ f u (.inl s) = a • A + b • B + c • C := by
    intro u hu s
    have h1 := neg_le_abs (2 * (s : ℝ) - 1)
    have h2 := le_abs_self (2 * (s : ℝ) - 1)
    have h3 : |2 * (s : ℝ) - 1| ≤ 1 := abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
    refine ⟨1 - s - u * (1 - |2 * (s : ℝ) - 1|) / 2, s - u * (1 - |2 * (s : ℝ) - 1|) / 2,
      u * (1 - |2 * (s : ℝ) - 1|), ?_, ?_, mul_nonneg hu.1 (by linarith), by ring, by ring, ?_⟩
    · nlinarith [mul_le_of_le_one_left (show 0 ≤ 1 - |2 * (s : ℝ) - 1| by linarith) hu.2]
    · nlinarith [mul_le_of_le_one_left (show 0 ≤ 1 - |2 * (s : ℝ) - 1| by linarith) hu.2]
    · show A + (s : ℝ) • (B - A) + (u * (1 - |2 * (s : ℝ) - 1|)) • w = _
      rw [hw]
      module
  have hrest : ∀ u ∈ Icc (0 : ℝ) 1, ∀ (s : Icc (0 : ℝ) 1) (y : rest),
      1 - |2 * (s : ℝ) - 1| ≤ K * ‖f u (.inl s) - y‖ := fun u hu s y => by
    obtain ⟨a, b, c, ha, hb, hc, h1, h2, h3⟩ := hf u hu s
    rw [h3, ← h2]
    exact hK a b c ha hb hc h1 y y.2
  have hpos : ∀ s : Icc (0 : ℝ) 1, 0 ≤ 1 - |2 * (s : ℝ) - 1| := fun s =>
    sub_nonneg.2 (abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩)
  have hd : ∀ u v (s : Icc (0 : ℝ) 1), f v (.inl s) - f u (.inl s) =
      ((v - u) * (1 - |2 * (s : ℝ) - 1|)) • w := fun u v s => by
    show A + (s : ℝ) • (B - A) + (v * _) • w - (A + (s : ℝ) • (B - A) + (u * _) • w) = _
    module
  obtain ⟨M, hM0, hM1, hM2, hM3⟩ : ∃ M : ℝ, 0 ≤ M ∧ ‖w‖ ≤ M ∧ K * ‖w‖ ≤ M ∧ 2 * ‖w‖ / k ≤ M :=
    ⟨max (max ‖w‖ (K * ‖w‖)) (2 * ‖w‖ / k), (norm_nonneg w).trans ((le_max_left _ _).trans
      (le_max_left _ _)), (le_max_left _ _).trans (le_max_left _ _),
      (le_max_right _ _).trans (le_max_left _ _), le_max_right _ _⟩
  have hlr : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v (s : Icc (0 : ℝ) 1) (y : rest),
      ‖f v (.inl s) - f u (.inl s)‖ ≤ M * |v - u| * ‖f u (.inl s) - y‖ := fun u hu v s y => by
    rw [hd, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos s)]
    calc |v - u| * (1 - |2 * (s : ℝ) - 1|) * ‖w‖
        ≤ |v - u| * (K * ‖f u (.inl s) - y‖) * ‖w‖ := by
          gcongr
          exact hrest u hu s y
      _ = K * ‖w‖ * |v - u| * ‖f u (.inl s) - y‖ := by ring
      _ ≤ _ := by gcongr
  have key : ∃ H : R3 ≃ₜ R3, (∀ x, H (f 0 x) = f 1 x) ∧ ∀ q ∈ Q, H q = q := by
    refine exists_homeomorph_of_family (C := M) hr (fun u hu v _ x y => ?_)
      (fun u _ v _ x => ?_) fun x => ?_
    · rcases x with s | x <;> rcases y with s' | y
      · have h1 : f v (.inl s) - f u (.inl s) - (f v (.inl s') - f u (.inl s')) =
            ((v - u) * (|2 * (s' : ℝ) - 1| - |2 * (s : ℝ) - 1|)) • w := by
          rw [hd, hd]
          module
        have h2 : f u (.inl s) - f u (.inl s') = ((s : ℝ) - s') • (B - A) +
            (u * (|2 * (s' : ℝ) - 1| - |2 * (s : ℝ) - 1|)) • w := by
          show A + (s : ℝ) • (B - A) + (u * _) • w - (A + (s' : ℝ) • (B - A) + (u * _) • w) = _
          module
        have h3 : |(|2 * (s' : ℝ) - 1| - |2 * (s : ℝ) - 1|)| ≤ 2 * |(s : ℝ) - s'| := by
          refine (abs_abs_sub_abs_le_abs_sub _ _).trans (le_of_eq ?_)
          rw [← abs_sub_comm (s' : ℝ) s, ← abs_two, ← abs_mul]
          congr 1
          ring
        have h4 := hkw ((s : ℝ) - s') (u * (|2 * (s' : ℝ) - 1| - |2 * (s : ℝ) - 1|))
        rw [← h2] at h4
        rw [h1, norm_smul, Real.norm_eq_abs, abs_mul]
        calc |v - u| * |(|2 * (s' : ℝ) - 1| - |2 * (s : ℝ) - 1|)| * ‖w‖
            ≤ |v - u| * (2 * (‖f u (.inl s) - f u (.inl s')‖ / k)) * ‖w‖ := by
              gcongr
              refine h3.trans ?_
              gcongr
              rwa [le_div_iff₀' hk]
          _ = 2 * ‖w‖ / k * |v - u| * ‖f u (.inl s) - f u (.inl s')‖ := by ring
          _ ≤ _ := by gcongr
      · show ‖f v (.inl s) - f u (.inl s) - ((y : R3) - y)‖ ≤ _
        rw [sub_self, sub_zero]
        exact hlr u hu v s y
      · show ‖(x : R3) - x - (f v (.inl s') - f u (.inl s'))‖ ≤ _
        rw [sub_self, zero_sub, norm_neg, norm_sub_rev (f u _)]
        exact hlr u hu v s' x
      · show ‖(x : R3) - x - ((y : R3) - y)‖ ≤ _
        rw [sub_self, sub_self, sub_self, norm_zero]
        positivity
    · rcases x with s | x
      · rw [hd, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (hpos s)]
        calc |v - u| * (1 - |2 * (s : ℝ) - 1|) * ‖w‖ ≤ |v - u| * 1 * M := by
              gcongr
              linarith [abs_nonneg (2 * (s : ℝ) - 1)]
          _ = _ := by ring
      · show ‖(x : R3) - x‖ ≤ _
        rw [sub_self, norm_zero]
        positivity
    · rcases x with s | x
      · refine .inr fun u hu q hq => hrQ _ ?_ q hq
        obtain ⟨a, b, c, ha, hb, hc, h1, -, h3⟩ := hf u hu s
        exact ⟨a, b, c, ha, hb, hc, h1, h3⟩
      · exact .inl fun _ _ => rfl
  obtain ⟨H, hH, hHQ⟩ := key
  have h0 : range (f 0) = L.carrier := by
    ext x
    constructor
    · rintro ⟨s | ⟨y, e, he', -, hy⟩, rfl⟩
      · refine ⟨(A, B), he, mem_segment_iff.2 ⟨s, s.2.1, s.2.2, ?_⟩⟩
        show A + (s : ℝ) • (B - A) + (0 * _) • w = _
        rw [zero_mul, zero_smul, add_zero]
      · exact ⟨e, he', hy⟩
    · rintro ⟨e, he', hx⟩
      by_cases h : e = (A, B)
      · subst h
        obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hx
        refine ⟨.inl ⟨s, hs0, hs1⟩, ?_⟩
        show A + s • (B - A) + (0 * _) • w = _
        rw [zero_mul, zero_smul, add_zero]
      · exact ⟨.inr ⟨x, e, he', h, hx⟩, rfl⟩
  have h1 : range (f 1) = carrier (Function.update L i (A :: C :: B :: l)) := by
    ext x
    constructor
    · rintro ⟨s | ⟨y, e, he', hne, hy⟩, rfl⟩
      · have hx : f 1 (.inl s) = A + (s : ℝ) • (B - A) + (1 - |2 * (s : ℝ) - 1|) • w := by
          show A + (s : ℝ) • (B - A) + (1 * _) • w = _
          rw [one_mul]
        rcases le_total (2 * (s : ℝ) - 1) 0 with h | h
        · refine ⟨(A, C), (mem_edges_insert hL hrot C).2 (.inl rfl), mem_segment_iff.2
            ⟨2 * s, by linarith [s.2.1], by linarith, ?_⟩⟩
          rw [hx, abs_of_nonpos h, hw]
          module
        · refine ⟨(C, B), (mem_edges_insert hL hrot C).2 (.inr (.inl rfl)), mem_segment_iff.2
            ⟨2 * s - 1, h, by linarith [s.2.2], ?_⟩⟩
          rw [hx, abs_of_nonneg h, hw]
          module
      · exact ⟨e, (mem_edges_insert hL hrot C).2 (.inr (.inr ⟨he', hne⟩)), hy⟩
    · rintro ⟨e, he', hx⟩
      rcases (mem_edges_insert hL hrot C).1 he' with rfl | rfl | ⟨he', hne⟩
      · obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff.1 hx
        refine ⟨.inl ⟨t / 2, by linarith, by linarith⟩, ?_⟩
        show A + (t / 2) • (B - A) + (1 * (1 - |2 * (t / 2) - 1|)) • w = _
        rw [abs_of_nonpos (by linarith), hw]
        module
      · obtain ⟨t, ht0, ht1, rfl⟩ := mem_segment_iff.1 hx
        refine ⟨.inl ⟨(1 + t) / 2, by linarith, by linarith⟩, ?_⟩
        show A + ((1 + t) / 2) • (B - A) + (1 * (1 - |2 * ((1 + t) / 2) - 1|)) • w = _
        rw [abs_of_nonneg (by linarith), hw]
        module
      · exact ⟨.inr ⟨x, e, he', hne, hx⟩, rfl⟩
  refine ⟨H, ?_, hHQ⟩
  rw [← h0, ← h1, ← range_comp]
  exact congrArg range (funext hH)

end Triangle

end FurtherProofs.HaydenSundberg
