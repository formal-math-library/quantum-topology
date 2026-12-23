/-
Parallel copies of a surface as a stack of floors.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Copies
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Stack

/-!
# Parallel copies as floors

A space is made from some pieces by gluing top to bottom, is cut along the image of the top, and is
glued again with slabs in between.  The slabs and one of the pieces, a product with an interval, are
floors over the surface.  They are a stack over a band which the gluing map carries from the bottom
of the piece to its top.

## Main definitions

* `InstantonKnot.floors j m`: the slabs and the piece as floors.
* `InstantonKnot.regroup`: the slabs are joined to the piece.

## Main results

* `InstantonKnot.IsSplit.isStack`: they are a stack.
-/

open Set Topology Filter Function

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {M S T P Y Z : Type*} [TopologicalSpace M] [TopologicalSpace S] [TopologicalSpace T]
  [TopologicalSpace P] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The piece and the slabs as floors over the surface, the piece being the lowest one. -/
def floors (j : T → S) (m : ℕ) : T ⊕ Fin m × S → S × Circle :=
  Sum.elim (fun y => (j y, 1)) fun p => (p.2, Circle.exp (2 * Real.pi * (p.1 + 1) / (m + 1 : ℕ)))

/-- The slabs are joined to the piece. -/
def regroup : M ⊕ Icc (-1 : ℝ) 1 × (T ⊕ P) ≃ₜ (M ⊕ Icc (-1 : ℝ) 1 × T) ⊕ Icc (-1 : ℝ) 1 × P :=
  ((Homeomorph.refl M).sumCongr .prodSumDistrib).trans (Homeomorph.sumAssoc _ _ _).symm

theorem regroup_inl (m : M) : regroup (T := T) (P := P) (.inl m) = .inl (.inl m) := rfl

theorem regroup_inr_inl (t : Icc (-1 : ℝ) 1) (y : T) :
    regroup (M := M) (P := P) (.inr (t, .inl y)) = .inl (.inr (t, y)) := rfl

theorem regroup_inr_inr (t : Icc (-1 : ℝ) 1) (p : P) :
    regroup (M := M) (T := T) (.inr (t, .inr p)) = .inr (t, p) := rfl

/-- A folding after a homeomorphism. -/
theorem IsFolding.comp_homeomorph {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {e : X → ℝ} {q : X → Z} (h : IsFolding e q) (F : X' ≃ₜ X) : IsFolding (e ∘ F) (q ∘ F) where
  continuous := h.continuous.comp F.continuous
  surjective := h.surjective.comp F.surjective
  height x x' := h.height _ _
  top_eq_bottom := by
    have h1 : ∀ a : ℝ, F '' {x | (e ∘ F) x = a} = {x | e x = a} := fun a =>
      image_preimage_eq {x | e x = a} F.surjective
    rw [image_comp, image_comp, h1, h1, h.top_eq_bottom]

/-- Two roots of unity in the circle. -/
theorem exp_div_eq_exp_div_iff {k : ℕ} (hk : 0 < k) {a b : ℤ} :
    Circle.exp (2 * Real.pi * a / k) = Circle.exp (2 * Real.pi * b / k) ↔ (k : ℤ) ∣ a - b := by
  have h0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.2 hk).ne'
  have h1 := Real.pi_ne_zero
  rw [Circle.exp_eq_exp]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    have h2 : (a : ℝ) = b + n * k := by
      field_simp at hn
      linarith
    have h3 : a = b + n * k := by exact_mod_cast h2
    rw [h3]
    ring
  · rintro ⟨n, hn⟩
    have h2 : (a : ℝ) = b + k * n := by exact_mod_cast (sub_eq_iff_eq_add'.1 hn)
    refine ⟨n, ?_⟩
    rw [h2]
    field_simp

/-- The roots of unity in the circle. -/
theorem exists_fin_of_pow_eq_one {m : ℕ} {ζ : Circle} (hζ : ζ ^ (m + 1) = 1) :
    ζ = 1 ∨ ∃ i : Fin m, ζ = Circle.exp (2 * Real.pi * (i + 1) / (m + 1 : ℕ)) := by
  obtain ⟨x, rfl⟩ := Circle.exp_surjective ζ
  rw [← Circle.exp_nsmul, Circle.exp_eq_one] at hζ
  obtain ⟨n, hn⟩ := hζ
  have h0 : (m + 1 : ℝ) ≠ 0 := by positivity
  have h1 : x = 2 * Real.pi * n / (m + 1 : ℕ) := by
    rw [nsmul_eq_mul] at hn
    push_cast at hn ⊢
    field_simp
    linarith
  have h2 : Circle.exp x = Circle.exp (2 * Real.pi * (n % (m + 1 : ℕ) : ℤ) / (m + 1 : ℕ)) := by
    rw [h1, exp_div_eq_exp_div_iff m.succ_pos]
    exact Int.dvd_self_sub_emod
  have h3 := Int.emod_nonneg n (b := (m + 1 : ℕ)) (by positivity)
  have h4 := Int.emod_lt_of_pos n (b := (m + 1 : ℕ)) (by positivity)
  rcases h3.eq_or_lt with h5 | h5
  · left
    rw [h2, ← h5]
    simp
  · refine .inr ⟨⟨(n % (m + 1 : ℕ)).toNat - 1, by omega⟩, h2.trans ?_⟩
    congr 4
    have h6 : (n % (m + 1 : ℕ)) = ((n % (m + 1 : ℕ)).toNat - 1 : ℕ) + 1 := by omega
    exact_mod_cast h6

/-- Different roots of unity. -/
theorem eq_of_exp_div_eq {k : ℕ} {a b : ℤ} (hab : |a - b| < k)
    (h : Circle.exp (2 * Real.pi * a / k) = Circle.exp (2 * Real.pi * b / k)) : a = b :=
  sub_eq_zero.1 (Int.eq_zero_of_abs_lt_dvd ((exp_div_eq_exp_div_iff
    (by exact_mod_cast (abs_nonneg _).trans_lt hab)).1 h) hab)

theorem exp_ne_one {m : ℕ} (i : Fin m) :
    Circle.exp (2 * Real.pi * (i + 1) / (m + 1 : ℕ)) ≠ 1 := fun h => by
  have := i.2
  have := eq_of_exp_div_eq (k := m + 1) (a := i + 1) (b := 0) (abs_lt.2 ⟨by omega, by omega⟩)
    (by simpa using h)
  omega

omit [TopologicalSpace S] [TopologicalSpace T] in
/-- Different floors have different numbers. -/
theorem injective_floors {j : T → S} (hj : Injective j) {m : ℕ} : Injective (floors j m) := by
  rintro (y | ⟨i, p⟩) (y' | ⟨i', p'⟩) h
  · exact congrArg Sum.inl (hj (Prod.mk.inj h).1)
  · exact absurd (Prod.mk.inj h).2.symm (exp_ne_one i')
  · exact absurd (Prod.mk.inj h).2 (exp_ne_one i)
  · have := i.2
    have := i'.2
    have h3 := eq_of_exp_div_eq (k := m + 1) (a := i + 1) (b := i' + 1)
      (abs_lt.2 ⟨by omega, by omega⟩) (by simpa using (Prod.mk.inj h).2)
    obtain rfl : i = i' := Fin.ext (by omega)
    exact congrArg Sum.inr (Prod.ext rfl (Prod.mk.inj h).1)

omit [TopologicalSpace S] [TopologicalSpace T] in
/-- The floors are numbered by the roots of unity. -/
theorem range_floors (j : T → S) (m : ℕ) :
    range (floors j m) = {p | p.2 ^ (m + 1) = 1 ∧ (p.1 ∈ range j ∨ p.2 ≠ 1)} := by
  ext ⟨p, ζ⟩
  constructor
  · rintro ⟨y | ⟨i, p⟩, h⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      exact ⟨one_pow _, .inl (mem_range_self y)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      refine ⟨?_, .inr (exp_ne_one i)⟩
      rw [← Circle.exp_nsmul, Circle.exp_eq_one]
      refine ⟨i + 1, ?_⟩
      push_cast [nsmul_eq_mul]
      have : (m + 1 : ℝ) ≠ 0 := by positivity
      field_simp
  · rintro ⟨h1, h2⟩
    rcases exists_fin_of_pow_eq_one h1 with h3 | ⟨i, h3⟩
    · obtain ⟨y, hy⟩ := h2.resolve_right (not_not.2 h3)
      exact ⟨.inl y, Prod.ext hy h3.symm⟩
    · exact ⟨.inr (i, p), Prod.ext rfl h3.symm⟩

theorem continuous_floors {j : T → S} (hj : Continuous j) (m : ℕ) : Continuous (floors j m) := by
  refine (hj.prodMk continuous_const).sumElim ?_
  have : Continuous fun j : Fin m => (j : ℝ) := continuous_of_discreteTopology
  exact continuous_snd.prodMk (Circle.exp.continuous.comp (by fun_prop))

variable {f : M → ℝ} {g : ℝ → ℝ} {E : M → Icc (-1 : ℝ) 1 × T → Prop}
  {q : M ⊕ Icc (-1 : ℝ) 1 × T → Y} {u : S × ℝ → Y} {v : S × ℝ → Z} {φ : S ≃ₜ S} {Ψ : Y ≃ Z}
  {j j' : T → S} {b : Circle × ℝ → S} {m : ℕ}

/-- The height of the pieces and the slabs. -/
theorem copiesHeight_regroup (y : M ⊕ Icc (-1 : ℝ) 1 × (T ⊕ Fin m × S)) :
    copiesHeight (piecesHeight f g) g m (regroup y) = piecesHeight f g y := by
  rcases y with x | ⟨t, y | y⟩ <;> rfl

/-- **The piece and the slabs are a stack of floors** over a band which the gluing map carries from
the bottom of the piece to its top. -/
theorem IsSplit.isStack [CompactSpace S] [T2Space S] [CompactSpace T] [T2Space Y]
    (h : IsSplit (piecesHeight f g) q u) (he : Continuous (piecesHeight (T := T) f g))
    (hq : IsFolding (piecesHeight f g) q)
    (hE : ∀ y y', piecesHeight f g y = piecesHeight f g y' → (q y = q y' ↔ GluedBy E y y'))
    (hr : IsReglued u v φ Ψ) (hm : 0 < m) (hg : ∀ t ∈ Icc (-1 : ℝ) 1, g t = t)
    (hj : Continuous j) (hj' : Injective j)
    (h1 : ∀ y, q (.inr (⟨1, by norm_num⟩, y)) = u (j y, 0))
    (h2 : ∀ y, q (.inr (⟨-1, by norm_num⟩, y)) = u (j' y, 0))
    (hb : ∀ y, j y ∈ range b → φ (j' y) = j y) (hbE : ∀ m p, E m p → j p.2 ∉ range b) :
    IsStack f g (fun x p => ∃ y, p.2 = .inl y ∧ E x (p.1, y))
      (copies (piecesHeight f g) q u v φ Ψ m ∘ regroup) (floors j m) (m + 1) b (range j) := by
  have hg1 := hg 1 (by norm_num)
  have hg2 := hg (-1) (by norm_num)
  have hF := h.isFolding_copies he hq hr hm hg1 hg2 (fun t ht h => (hg t ht).symm.trans h)
    (fun t ht h => (hg t ht).symm.trans h)
  refine ⟨?_, fun y y' hy => ?_, ?_, ?_, range_floors j m, ?_⟩
  · convert hF.comp_homeomorph regroup using 1
    exact funext fun y => (copiesHeight_regroup y).symm
  · constructor
    · intro h3
      have h4 : CopiesGlued (piecesHeight f g) q (regroup y) (regroup y') := by
        rcases h.copies_eq hq hr hm hg1 hg2 h3 with h4 | h4 | h4
        · exact h4
        · rw [copiesHeight_regroup, copiesHeight_regroup, hy] at h4
          linarith [h4.1.symm.trans h4.2]
        · rw [copiesHeight_regroup, copiesHeight_regroup, hy] at h4
          linarith [h4.1.symm.trans h4.2]
      rcases y with x | ⟨t, y | y⟩ <;> rcases y' with x' | ⟨t', y' | y'⟩
      · exact (hE (.inl x) (.inl x') h4.1).1 h4.2
      · exact ⟨y', rfl, (hE (.inl x) (.inr (t', y')) h4.1).1 h4.2⟩
      · exact h4.elim
      · exact ⟨y, rfl, (hE (.inr (t, y)) (.inl x') h4.1).1 h4.2⟩
      · have h5 : (t, y) = (t', y') := (hE (.inr (t, y)) (.inr (t', y')) h4.1).1 h4.2
        exact Prod.ext (Prod.mk.inj h5).1 (congrArg Sum.inl (Prod.mk.inj h5).2)
      · exact h4.elim
      · exact h4.elim
      · exact h4.elim
      · have h5 : (t, y) = (t', y') := h4
        exact Prod.ext (Prod.mk.inj h5).1 (congrArg Sum.inr (Prod.mk.inj h5).2)
    · have key : ∀ x (t : Icc (-1 : ℝ) 1) y, f x = g t → E x (t, y) →
          copies (piecesHeight f g) q u v φ Ψ m (.inl (.inl x)) =
            copies (piecesHeight f g) q u v φ Ψ m (.inl (.inr (t, y))) := fun x t y h3 h4 => by
        have h5 := (hE (.inl x) (.inr (t, y)) h3).2 h4
        have h6 : piecesHeight (T := T) f g (.inl x) = piecesHeight f g (.inr (t, y)) := h3
        simp only [copies, Sum.elim_inl, h5, h6]
      intro h3
      rcases y with x | ⟨t, y⟩ <;> rcases y' with x' | ⟨t', y'⟩
      · exact congrArg _ (congrArg Sum.inl h3)
      · obtain ⟨z, rfl, h4⟩ := h3
        exact key x t' z hy h4
      · obtain ⟨z, rfl, h4⟩ := h3
        exact (key x' t z hy.symm h4).symm
      · exact congrArg _ (congrArg Sum.inr h3)
  · rintro x p ⟨y, hy, hp⟩
    rw [hy]
    exact hbE x _ hp
  · exact ((continuous_floors hj m).isClosedEmbedding (injective_floors hj')).isEmbedding
  · have hm0 : (m : ℝ) ≠ 0 := (Nat.cast_pos.2 hm).ne'
    -- the next number
    have hnext : ∀ a : ℝ, Circle.exp (2 * Real.pi * a / (m + 1 : ℕ)) *
        Circle.exp (2 * Real.pi / (m + 1 : ℕ)) = Circle.exp (2 * Real.pi * (a + 1) / (m + 1 : ℕ)) :=
      fun a => by
        rw [← Circle.exp_add]
        congr 1
        ring
    have hnum : ∀ a b : ℤ, |a - b| < (m + 1 : ℕ) → Circle.exp (2 * Real.pi * a / (m + 1 : ℕ)) =
        Circle.exp (2 * Real.pi * b / (m + 1 : ℕ)) → a = b := fun a b => eq_of_exp_div_eq
    rintro (y | ⟨i, p⟩) (y' | ⟨i', p'⟩) h3 h4 h5
    · refine absurd ?_ (exp_ne_one ⟨0, hm⟩)
      simpa [floors] using h5.symm
    · obtain rfl : p' = j y := h4
      have h6 := hnum (i' + 1) 1 (abs_lt.2 ⟨by omega, by omega⟩) (by simpa [floors] using h5)
      have h7 : (i' : ℝ) = 0 := by exact_mod_cast (show (i' : ℤ) = 0 by omega)
      refine (h.copies_top hr (h1 y) hg1).trans (congrArg v (Prod.ext rfl ?_))
      simp [h7]
    · obtain rfl : j y' = p := h4
      have h6 := hnum (i + 2) (m + 1) (abs_lt.2 ⟨by omega, by omega⟩) <| by
        have h6 : (m + 1 : ℝ) ≠ 0 := by positivity
        have h7 : Circle.exp (2 * Real.pi * (i + 1 + 1) / (m + 1 : ℕ)) = 1 :=
          (hnext (i + 1)).symm.trans h5.symm
        rw [add_assoc (i : ℝ), one_add_one_eq_two] at h7
        push_cast at h7 ⊢
        rw [h7, mul_div_cancel_right₀ _ h6, Circle.exp_two_pi]
      have h7 : (i + 1 : ℝ) = m := by exact_mod_cast (show (i + 1 : ℤ) = m by omega)
      refine Eq.trans (congrArg v (Prod.ext ?_ ?_)) (h.copies_bottom (h2 y') hg2).symm
      · exact (hb y' h3).symm
      · norm_num [h7, hm0]
    · obtain rfl : p' = p := h4
      have h6 := hnum (i' + 1) (i + 2) (abs_lt.2 ⟨by omega, by omega⟩) <| by
        have h7 : Circle.exp (2 * Real.pi * (i' + 1) / (m + 1 : ℕ)) =
          Circle.exp (2 * Real.pi * (i + 1 + 1) / (m + 1 : ℕ)) := h5.trans (hnext (i + 1))
        rw [add_assoc (i : ℝ), one_add_one_eq_two] at h7
        exact_mod_cast h7
      have h7 : (i' : ℝ) = i + 1 := by exact_mod_cast (show (i' : ℤ) = i + 1 by omega)
      refine congrArg v (Prod.ext rfl ?_)
      norm_num [h7]

end FurtherProofs.InstantonKnot
