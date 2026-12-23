/-
The map to the circle that is dual to a surface with parallel copies.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Copies
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The height of parallel copies

A space is made by gluing top to bottom so that the image of the top is several parallel copies of a
surface.  The map to the circle that turns once while the height rises from bottom to top is a power
of a map that is dual to one of the copies.

## Main result

* `InstantonKnot.IsSplit.exists_isDual`
-/

open Set Topology Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {S X Y Z : Type*} [TopologicalSpace S] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {e : X → ℝ} {q : X → Y} {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S}
  {Ψ : Y ≃ Z} {m : ℕ}

/-- The height of the space and the slabs above the top of the space. -/
def storey (e : X → ℝ) (m : ℕ) : X ⊕ Icc (-1 : ℝ) 1 × Fin m × S → ℝ :=
  Sum.elim (fun x => (e x - 1) / 2) fun w => w.2.1 + (1 + w.1) / 2

/-- **The height of parallel copies** is a power of a map dual to one of them. -/
theorem IsSplit.exists_isDual [CompactSpace S] [CompactSpace X] [T2Space Y] [T2Space Z]
    (h : IsSplit e q u) (he : Continuous e) (hq : IsFolding e q) (hr : IsReglued u v φ Ψ)
    (hm : 0 < m) (he1 : ∀ x, e x ∈ Icc (-1 : ℝ) 1) :
    ∃ θ : C(Z, Circle), IsDual (fun z => (θ z : ℂ)) v ∧
      ∀ x, θ (copies e q u v φ Ψ m x) ^ (m + 1) =
        Circle.exp (Real.pi * (1 + copiesHeight e id m x)) := by
  have hF := h.isFolding_copies he hq hr hm rfl rfl (fun t ht h => h) (fun t ht h => h)
  have hQ : IsQuotientMap (⟨_, hF.continuous⟩ : C(X ⊕ Icc (-1 : ℝ) 1 × Fin m × S, Z)) :=
    hF.continuous.isClosedMap.isQuotientMap hF.continuous hF.surjective
  have hc : Continuous (storey (S := S) e m) := by
    refine Continuous.sumElim (by fun_prop) ?_
    have : Continuous fun j : Fin m => (j : ℝ) := continuous_of_discreteTopology
    fun_prop
  let Θ : C(X ⊕ Icc (-1 : ℝ) 1 × Fin m × S, Circle) :=
    ⟨fun x => Circle.exp (2 * Real.pi * storey e m x / (m + 1 : ℕ)), by fun_prop⟩
  have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
  have hm1 : (m + 1 : ℝ) ≠ 0 := by positivity
  have hv := hr.isOpenEmbedding_target.injective
  have hslab : ∀ (t : Icc (-1 : ℝ) 1) (j : Fin m) (p : S), copies e q u v φ Ψ m (.inr (t, j, p)) =
      v (p, (j + (1 + t) / 2) / m) := fun _ _ _ => rfl
  have hmem : ∀ x, e x = 1 ∨ e x = -1 → ∃ p, q x = u (p, 0) := fun x hx => by
    have h3 : q x ∈ range fun p => u (p, 0) := by
      rw [h.range_eq]
      rcases hx with hx | hx
      exacts [mem_image_of_mem q hx, hq.top_eq_bottom ▸ mem_image_of_mem q hx]
    exact h3.imp fun p => Eq.symm
  -- the two sides of one surface
  have key : ∀ x x', copies e q u v φ Ψ m x = copies e q u v φ Ψ m x' →
      copiesHeight e id m x = 1 → copiesHeight e id m x' = -1 → Θ x = Θ x' := by
    rintro (x | ⟨t, j, p⟩) (x' | ⟨t', j', p'⟩) hx h1 h2
    · obtain ⟨p, hp⟩ := hmem x (.inl h1)
      obtain ⟨p', hp'⟩ := hmem x' (.inr h2)
      rw [h.copies_top hr hp h1, h.copies_bottom hp' h2] at hx
      exact absurd (Prod.mk.inj (hv hx)).2 zero_ne_one
    · obtain ⟨p, hp⟩ := hmem x (.inl h1)
      rw [h.copies_top hr hp h1, hslab, show (t' : ℝ) = -1 from h2] at hx
      have h3 := (Prod.mk.inj (hv hx)).2
      have h4 : (j' : ℝ) = 0 := by
        field_simp at h3
        linarith
      simp only [Θ, ContinuousMap.coe_mk, storey, Sum.elim_inl, Sum.elim_inr, h4,
        show e x = 1 from h1, show (t' : ℝ) = -1 from h2]
      norm_num
    · obtain ⟨p, hp⟩ := hmem x' (.inr h2)
      rw [h.copies_bottom hp h2, hslab, show (t : ℝ) = 1 from h1] at hx
      have h3 := (Prod.mk.inj (hv hx)).2
      have h4 : (j : ℝ) = m - 1 := by
        field_simp at h3
        linarith
      simp only [Θ, ContinuousMap.coe_mk, storey, Sum.elim_inl, Sum.elim_inr, h4,
        show e x' = -1 from h2, show (t : ℝ) = 1 from h1]
      rw [Circle.exp_eq_exp]
      refine ⟨1, ?_⟩
      push_cast
      field_simp
      ring
    · rw [hslab, hslab, show (t : ℝ) = 1 from h1, show (t' : ℝ) = -1 from h2] at hx
      have h3 := (Prod.mk.inj (hv hx)).2
      have h4 : (j' : ℝ) = j + 1 := by
        field_simp at h3
        linarith
      simp only [Θ, ContinuousMap.coe_mk, storey, Sum.elim_inr, h4,
        show (t' : ℝ) = -1 from h2, show (t : ℝ) = 1 from h1]
      norm_num
  have hΘ : FactorsThrough Θ (⟨_, hF.continuous⟩ : C(X ⊕ Icc (-1 : ℝ) 1 × Fin m × S, Z)) := by
    intro x x' hx
    rcases h.copies_eq (g := id) hq hr hm rfl rfl hx with h1 | h1 | h1
    · rcases x with x | w <;> rcases x' with x' | w'
      · simp only [Θ, ContinuousMap.coe_mk, storey, Sum.elim_inl, h1.1]
      · exact h1.elim
      · exact h1.elim
      · rw [show w = w' from h1]
    · exact key x x' hx h1.1 h1.2
    · exact (key x' x hx.symm h1.2 h1.1).symm
  have hθ : ∀ x, hQ.lift Θ hΘ (copies e q u v φ Ψ m x) = Θ x := fun x =>
    DFunLike.congr_fun (hQ.lift_comp Θ hΘ) x
  refine ⟨hQ.lift Θ hΘ, ⟨by fun_prop, fun y => Circle.norm_coe _, fun y => ?_, fun p => ?_,
    fun p => ?_⟩, fun x => ?_⟩
  · rw [Circle.coe_eq_one]
    constructor
    · obtain ⟨x, rfl⟩ := hF.surjective y
      rw [hθ]
      intro h1
      obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 h1
      have h2 : storey e m x = n * (m + 1) := by
        push_cast at hn
        field_simp at hn
        linarith
      have h0 : (0 : ℝ) < m := Nat.cast_pos.2 hm
      have hn0 : -1 ≤ storey e m x → storey e m x ≤ m → n = 0 := fun h3 h4 => by
        have h5 : (n : ℝ) < 1 := by nlinarith
        have h6 : (-1 : ℝ) < n := by nlinarith
        have h7 : n < 1 := by exact_mod_cast h5
        have h8 : -1 < n := by exact_mod_cast h6
        omega
      rcases x with x | ⟨t, j, p⟩
      · have h3 := he1 x
        simp only [storey, Sum.elim_inl] at h2 hn0
        rw [hn0 (by linarith [h3.1]) (by linarith [h3.2]), Int.cast_zero, zero_mul] at h2
        have h4 : e x = 1 := by linarith
        obtain ⟨p, hp⟩ := hmem x (.inl h4)
        exact ⟨p, (h.copies_top hr hp h4).symm⟩
      · have h3 := t.2
        have h4 : (j + 1 : ℝ) ≤ m := by exact_mod_cast j.2
        simp only [storey, Sum.elim_inr] at h2 hn0
        have h5 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
        rw [hn0 (by linarith [h3.1]) (by linarith [h3.2]), Int.cast_zero, zero_mul] at h2
        exact ⟨p, by rw [hslab, h2, zero_div]⟩
    · rintro ⟨p, rfl⟩
      have h1 := hθ (.inr (⟨-1, by norm_num⟩, ⟨0, hm⟩, p))
      rw [hslab] at h1
      simpa [Θ, storey] using h1
  · have h1 : (0 : ℝ) < 1 / (2 * m) := by positivity
    filter_upwards [Ioo_mem_nhdsGT h1] with t ht
    have h2 : t * (2 * m) < 1 := (lt_div_iff₀ (by positivity)).1 ht.2
    have h3 : 0 < t * (2 * m) := mul_pos ht.1 (by positivity)
    have h4 := hθ (.inr (⟨t * (2 * m) - 1, by constructor <;> linarith⟩, ⟨0, hm⟩, p))
    have h5 : copies e q u v φ Ψ m (.inr (⟨t * (2 * m) - 1, by constructor <;> linarith⟩,
        ⟨0, hm⟩, p)) = v (p, t) := by
      rw [hslab]
      refine congrArg v (Prod.ext rfl ?_)
      simp only [Nat.cast_zero]
      field_simp
      ring
    rw [h5] at h4
    rw [h4]
    simp only [Θ, ContinuousMap.coe_mk, storey, Sum.elim_inr, Circle.coe_exp]
    rw [Complex.exp_ofReal_mul_I_im]
    have h6 : (1 : ℝ) < (m + 1 : ℕ) := by
      push_cast
      linarith [show (0 : ℝ) < m from Nat.cast_pos.2 hm]
    have h7 := Real.pi_pos
    refine Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos (by positivity) ?_) (by positivity)) ?_
    · push_cast
      linarith
    · rw [div_lt_iff₀ (by positivity)]
      push_cast at h6 ⊢
      nlinarith [mul_lt_mul_of_pos_left h2 h7, mul_lt_mul_of_pos_left h6 h7]
  · have h1 := Real.pi_pos
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨x, hx⟩ := hq.surjective (u (p, t))
    have h2 := h.pos_of_neg x p t hx ht
    have h3 : e x ≠ 1 := fun h3 => by
      obtain ⟨p', hp⟩ := hmem x (.inl h3)
      exact ht.ne (Prod.mk.inj (h.isOpenEmbedding.injective (hx.symm.trans hp))).2
    have h4 : e x < 1 := (he1 x).2.lt_of_ne h3
    rw [← (h.copies_of_pos hr hx h2).2, hθ]
    simp only [Θ, ContinuousMap.coe_mk, storey, Sum.elim_inl, Circle.coe_exp]
    rw [Complex.exp_ofReal_mul_I_im]
    refine Real.sin_neg_of_neg_of_neg_pi_lt (div_neg_of_neg_of_pos
      (mul_neg_of_pos_of_neg (by positivity) (by linarith)) (by positivity)) ?_
    rw [lt_div_iff₀ (by positivity)]
    push_cast
    nlinarith [mul_pos h1 h2, mul_nonneg h1.le (Nat.cast_nonneg (α := ℝ) m)]
  · rw [hθ]
    simp only [Θ, ContinuousMap.coe_mk]
    rw [← Circle.exp_nsmul, Circle.exp_eq_exp]
    rcases x with x | ⟨t, j, p⟩
    · refine ⟨-1, ?_⟩
      simp only [storey, copiesHeight, Sum.elim_inl, nsmul_eq_mul]
      push_cast
      field_simp
      ring
    · refine ⟨j, ?_⟩
      simp only [storey, copiesHeight, Sum.elim_inr, nsmul_eq_mul, id]
      push_cast
      field_simp
      ring

end FurtherProofs.InstantonKnot
