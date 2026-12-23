import Canon.Lemmas.FloerLinks.Webster.BraidingSurjective
import Canon.Lemmas.Garside.Inversion

/-!
# Diagrams with crossing red strands, split below their first crossing

Every diagram of `B_π` is a sum of products of one crossing of red strands over a diagram of a
shorter permutation.  The products are associative, so the spans of the products along two
factorisations are comparable where a common middle factor is itself spanned by products.

## Main definitions

* `FloerLinks.Webster.braidingMul`: the product into a permutation that is equal to `τ * σ`.
* `FloerLinks.Webster.mulRange`: the span of its values.

## Main results

* `FloerLinks.Webster.braidingMul_assoc`: associativity.
* `FloerLinks.Webster.eq_top_of_forall_descent`: the splitting below the first crossing.
-/

noncomputable section

universe u v

namespace FloerLinks.Webster

open KLR KLR.WStendhalDiagram
open KLRAlgebra (lo hi)

variable {I : Type u} {k : Type v} [CommRing k] (Q : I → I → MvPolynomial (Fin 2) k) {l : ℕ}
  {lam lam₁ lam₂ : Fin l → I → ℕ} {ν : Multiset I} {σ τ ρ π π₁ π₂ : Equiv.Perm (Fin l)}

/-- The product of diagrams, for labels and permutations that are equal to those of the
composite. -/
def braidingMul (e : τ * σ = π) (hl : lam₁ = lam ∘ ⇑σ⁻¹)
    (hlen : inversions π = inversions σ + inversions τ) :
    BraidingBimodule Q lam σ ν →ₗ[k] BraidingBimodule Q lam₁ τ ν →ₗ[k]
      BraidingBimodule Q lam π ν := by
  subst e hl
  exact composeBraiding hlen Q

/-- The value on the classes of a list over lists. -/
theorem braidingMul_toSpan (e : τ * σ = π) (hl : lam₁ = lam ∘ ⇑σ⁻¹)
    (hlen : inversions π = inversions σ + inversions τ) {D : List (Piece lam ν)}
    {c t : StendhalTriple lam ν} (hD : IsStack D c t) (hr : IsReducedFor σ D)
    (z : Raw lam₁ ν →₀ k) :
    braidingMul Q e hl hlen (braidingClass Q lam σ ν (toSpan σ (Finsupp.single (c, D, t) 1)))
        (braidingClass Q lam₁ τ ν (toSpan τ z)) =
      braidingClass Q lam π ν (toSpan π (overRaw D t z)) := by
  subst e hl
  show composeBraiding hlen Q _ _ = _
  rw [toSpan_of hD hr, composeBraiding_class]
  exact congrArg _ (composeSpan_toSpan_right hlen _ t D hD hr z)

/-- The product of diagrams in lists of pieces. -/
theorem braidingMul_toSpan_single (e : τ * σ = π) (hl : lam₁ = lam ∘ ⇑σ⁻¹)
    (hlen : inversions π = inversions σ + inversions τ) {D : List (Piece lam ν)}
    {c t : StendhalTriple lam ν} (hD : IsStack D c t) (hr : IsReducedFor σ D)
    (E : List (Piece lam₁ ν)) (a b : StendhalTriple lam₁ ν) (hb : b.relabel lam = c) :
    braidingMul Q e hl hlen (braidingClass Q lam σ ν (toSpan σ (Finsupp.single (c, D, t) 1)))
        (braidingClass Q lam₁ τ ν (toSpan τ (Finsupp.single (a, E, b) 1))) =
      braidingClass Q lam π ν
        (toSpan π (Finsupp.single (a.relabel lam, D ++ E.map (relabelPiece lam), t) 1)) := by
  rw [braidingMul_toSpan Q e hl hlen hD hr, overRaw, LinearMap.comp_apply, relabelRaw_single]
  simp only [prepend, Finsupp.linearCombination_single, one_smul]
  rw [if_pos (by rw [hb]; exact hD)]

variable (ν) in
/-- The span of the products. -/
def mulRange (e : τ * σ = π) (lam : Fin l → I → ℕ)
    (hlen : inversions π = inversions σ + inversions τ) :
    Submodule k (BraidingBimodule Q lam π ν) :=
  Submodule.map₂ (braidingMul Q e (lam := lam) rfl hlen) ⊤ ⊤

/-- A product lies in the span. -/
theorem braidingMul_mem_mulRange (e : τ * σ = π) (hl : lam₁ = lam ∘ ⇑σ⁻¹)
    (hlen : inversions π = inversions σ + inversions τ) (x : BraidingBimodule Q lam σ ν)
    (y : BraidingBimodule Q lam₁ τ ν) : braidingMul Q e hl hlen x y ∈ mulRange Q ν e lam hlen := by
  subst hl
  exact Submodule.apply_mem_map₂ _ trivial trivial

/-- The span is that of the products into the composite. -/
theorem mulRange_rfl (hlen : inversions (τ * σ) = inversions σ + inversions τ) :
    mulRange Q ν rfl lam hlen = braidingProduct lam ν Q hlen :=
  le_antisymm (Submodule.map₂_le.2 fun x _ y _ => Submodule.subset_span ⟨(x, y), rfl⟩)
    (Submodule.span_le.2 (by
      rintro _ ⟨⟨x, y⟩, rfl⟩
      exact Submodule.apply_mem_map₂ _ trivial trivial))

/-- Where the span is everything for the composite, so it is for an equal permutation. -/
theorem mulRange_eq_top_of_braidingProduct (e : τ * σ = π)
    (hlen : inversions π = inversions σ + inversions τ)
    (h : braidingProduct lam ν Q (show inversions (τ * σ) = inversions σ + inversions τ from
      e ▸ hlen) = ⊤) : mulRange Q ν e lam hlen = ⊤ := by
  subst e
  rw [mulRange_rfl, h]

/-- **The products are associative.** -/
theorem braidingMul_assoc (e₁ : τ * σ = π₁) (e₂ : ρ * τ = π₂) (e₃ : ρ * π₁ = π)
    (e₄ : π₂ * σ = π) (hl₁ : lam₁ = lam ∘ ⇑σ⁻¹) (hl₂ : lam₂ = lam₁ ∘ ⇑τ⁻¹)
    (hl₃ : lam₂ = lam ∘ ⇑π₁⁻¹) (h₁ : inversions π₁ = inversions σ + inversions τ)
    (h₂ : inversions π₂ = inversions τ + inversions ρ)
    (h₃ : inversions π = inversions π₁ + inversions ρ)
    (h₄ : inversions π = inversions σ + inversions π₂) (x : BraidingBimodule Q lam σ ν)
    (y : BraidingBimodule Q lam₁ τ ν) (z : BraidingBimodule Q lam₂ ρ ν) :
    braidingMul Q e₃ hl₃ h₃ (braidingMul Q e₁ hl₁ h₁ x y) z =
      braidingMul Q e₄ hl₁ h₄ x (braidingMul Q e₂ hl₂ h₂ y z) := by
  obtain ⟨x, rfl⟩ := braidingClass_surjective Q x
  obtain ⟨y, rfl⟩ := braidingClass_surjective Q y
  obtain ⟨z, rfl⟩ := braidingClass_surjective Q z
  induction x using WStendhalModule.induction_linear with
  | zero => simp
  | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  | smul i c =>
    simp only [map_smul, LinearMap.smul_apply]
    refine congrArg (c • ·) ?_
    induction y using WStendhalModule.induction_linear with
    | zero => simp
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | smul j c =>
      simp only [map_smul, LinearMap.smul_apply]
      refine congrArg (c • ·) ?_
      induction z using WStendhalModule.induction_linear with
      | zero => simp
      | add p q hp hq => simp only [map_add, hp, hq]
      | smul m c =>
        simp only [map_smul]
        refine congrArg (c • ·) ?_
        obtain ⟨D, hD, hDr, hi⟩ := exists_of_eq_toSpan (k := k) i
        obtain ⟨E, hE, hEr, hj⟩ := exists_of_eq_toSpan (k := k) j
        obtain ⟨F, hF, hFr, hm⟩ := exists_of_eq_toSpan (k := k) m
        rw [hi, hj, hm, braidingMul_toSpan Q e₁ hl₁ h₁ hD hDr,
          braidingMul_toSpan Q e₂ hl₂ h₂ hE hEr, braidingMul_toSpan Q e₄ hl₁ h₄ hD hDr]
        simp only [overRaw, LinearMap.comp_apply, relabelRaw_single, prepend,
          Finsupp.linearCombination_single, one_smul]
        by_cases hjb : IsStack D ((j.2.1).relabel lam) i.2.1
        · have hDE : IsStack (D ++ E.map (relabelPiece lam))
              ((j.1.relabel lam₁).relabel lam) i.2.1 := hjb.append (isStack_relabel.2 hE)
          have hDEr : IsReducedFor π₁ (D ++ E.map (relabelPiece lam)) := by
            subst e₁
            exact (isReducedFor_append_iff_right h₁ hDr).2 (isReducedFor_relabel.2 hEr)
          rw [if_pos hjb, braidingMul_toSpan Q e₃ hl₃ h₃ hDE hDEr]
          simp only [overRaw, LinearMap.comp_apply, relabelRaw_single, prepend,
            Finsupp.linearCombination_single, one_smul]
          by_cases hmj : IsStack E ((m.2.1).relabel lam₁) j.2.1
          · rw [if_pos hmj, relabelRaw_single, Finsupp.linearCombination_single, one_smul,
              if_pos hjb, if_pos (hjb.append (isStack_relabel.2 hmj))]
            simp only [List.append_assoc, List.map_append, List.map_map]
            refine congrArg (fun F => braidingClass Q lam π ν (toSpan π
              (Finsupp.single (_, D ++ (E.map (relabelPiece lam) ++ F), _) 1))) ?_
            refine List.map_congr_left fun p _ => ?_
            rcases p with (⟨a, s⟩ | ⟨a, s⟩ | ⟨m, s, t⟩ | ⟨m, s, t⟩) | ⟨m, s⟩ <;> rfl
          · rw [if_neg hmj, map_zero, map_zero, map_zero, if_neg, map_zero, map_zero]
            intro h
            exact hmj (isStack_relabel.1 ((isStack_append_iff_right hjb).1 h))
        · rw [if_neg hjb, map_zero, map_zero, map_zero, LinearMap.zero_apply]
          by_cases hmj : IsStack E ((m.2.1).relabel lam₁) j.2.1
          · rw [if_pos hmj, relabelRaw_single, Finsupp.linearCombination_single, one_smul,
              if_neg hjb, map_zero, map_zero]
          · rw [if_neg hmj, map_zero, map_zero, map_zero, map_zero]

section Compare

variable (e₁ : τ * σ = π₁) (e₂ : ρ * τ = π₂) (e₃ : ρ * π₁ = π) (e₄ : π₂ * σ = π)
  (h₁ : inversions π₁ = inversions σ + inversions τ)
  (h₂ : inversions π₂ = inversions τ + inversions ρ)
  (h₃ : inversions π = inversions π₁ + inversions ρ)
  (h₄ : inversions π = inversions σ + inversions π₂)

include e₂ h₂ in
/-- If the first factor is spanned by products, so is the product along the finer splitting. -/
theorem mulRange_le_of_first (h : mulRange Q ν e₁ lam h₁ = ⊤) :
    mulRange Q ν e₃ lam h₃ ≤ mulRange Q ν e₄ lam h₄ := by
  have hl₂ : lam ∘ ⇑π₁⁻¹ = (lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹ := by subst e₁; rfl
  refine Submodule.map₂_le.2 fun x _ z _ => ?_
  refine Submodule.mem_comap.1 ((Submodule.map₂_le.2 fun p _ q _ => ?_ : mulRange Q ν e₁ lam h₁ ≤
    (mulRange Q ν e₄ lam h₄).comap ((braidingMul Q e₃ rfl h₃).flip z))
      (h.ge (Submodule.mem_top (R := k))))
  rw [Submodule.mem_comap, LinearMap.flip_apply,
    braidingMul_assoc Q e₁ e₂ e₃ e₄ rfl hl₂ rfl h₁ h₂ h₃ h₄]
  exact braidingMul_mem_mulRange Q e₄ rfl h₄ _ _

include e₁ h₁ in
/-- If the second factor is spanned by products, so is the product along the finer splitting. -/
theorem mulRange_le_of_second (h : mulRange Q ν e₂ (lam ∘ ⇑σ⁻¹) h₂ = ⊤) :
    mulRange Q ν e₄ lam h₄ ≤ mulRange Q ν e₃ lam h₃ := by
  have hl₂ : (lam ∘ ⇑σ⁻¹) ∘ ⇑τ⁻¹ = lam ∘ ⇑π₁⁻¹ := by subst e₁; rfl
  refine Submodule.map₂_le.2 fun x _ z _ => ?_
  refine Submodule.mem_comap.1 ((Submodule.map₂_le.2 fun p _ q _ => ?_ :
    mulRange Q ν e₂ (lam ∘ ⇑σ⁻¹) h₂ ≤
      (mulRange Q ν e₃ lam h₃).comap (braidingMul Q e₄ rfl h₄ x))
        (h.ge (Submodule.mem_top (R := k))))
  rw [Submodule.mem_comap, ← braidingMul_assoc Q e₁ e₂ e₃ e₄ rfl rfl hl₂ h₁ h₂ h₃ h₄]
  exact braidingMul_mem_mulRange Q e₃ hl₂ h₃ _ _

end Compare

/-- A transposition of neighbours adds at most one inversion. -/
theorem inversions_mul_redSwap_le (v : Equiv.Perm (Fin l)) (m : Fin (l - 1)) :
    inversions (v * redSwap m) ≤ inversions v + 1 := by
  cases l with
  | zero => exact m.elim0
  | succ n =>
    have e : ∀ v : Equiv.Perm (Fin (n + 1)), inversions v = Garside.Perm.invCount v := fun v =>
      congrArg Finset.card (Finset.ext fun q => by simp [Garside.Perm.mem_inversions])
    have h := Garside.Perm.invCount_mul_le v (redSwap m)
    rwa [← e, ← e, ← e, inversions_redSwap] at h

/-- The crossings of a stack are at least the inversions of its permutation. -/
theorem inversions_redPerm_inv_le (D : List (Piece lam ν)) :
    inversions (redPerm D)⁻¹ ≤ (D.map Piece.redCount).sum := by
  induction D with
  | nil =>
    rw [redPerm, List.map_nil, List.prod_nil, inv_one, inversions,
      Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun x _ h => ?_)]
    · exact Nat.zero_le _
    · exact lt_asymm h.1 h.2
  | cons p D ih =>
    rw [redPerm, List.map_cons, List.prod_cons, mul_inv_rev, ← redPerm, List.map_cons,
      List.sum_cons]
    rcases p with p | ⟨m, s⟩
    · show inversions ((redPerm D)⁻¹ * (1 : Equiv.Perm (Fin l))⁻¹) ≤ 0 + _
      rw [inv_one, mul_one, zero_add]
      exact ih
    · show inversions ((redPerm D)⁻¹ * (redSwap m)⁻¹) ≤ 1 + _
      rw [Equiv.swap_inv]
      exact (inversions_mul_redSwap_le (redPerm D)⁻¹ m).trans (by omega)

/-- **Every diagram splits below its first crossing of red strands.** -/
theorem eq_top_of_forall_descent (hπ : inversions π ≠ 0)
    {V : Submodule k (BraidingBimodule Q lam π ν)}
    (h : ∀ (m : Fin (l - 1)) (e : π * redSwap m * redSwap m = π)
      (hlen : inversions π = inversions (redSwap m) + inversions (π * redSwap m)),
      mulRange Q ν e lam hlen ≤ V) : V = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨y, rfl⟩ := braidingClass_surjective Q x
  induction y using WStendhalModule.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add p q hp hq => rw [map_add]; exact add_mem (hp trivial) (hq trivial)
  | smul i c =>
    rw [map_smul]
    refine Submodule.smul_mem _ c ?_
    obtain ⟨L, hL, hr, hi⟩ := exists_of_eq_toSpan (k := k) i
    rw [hi]
    generalize i.1.relabel lam = s at hL ⊢
    generalize i.2.1 = T at hL ⊢
    obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero hπ
    obtain ⟨U, m, v, E, rfl, hE⟩ := exists_black_split L (hr.2.trans hN)
    obtain ⟨c₁, hU, hX, rfl, hE'⟩ := IsStack.split hL
    have hperm : redPerm E = (π * redSwap m)⁻¹ := by
      have h1 := hr.1
      rw [redPerm_append, redPerm_map_inl, one_mul, redPerm, List.map_cons, List.prod_cons] at h1
      rw [mul_inv_rev, Equiv.swap_inv, ← h1, ← mul_assoc]
      show redPerm E = redSwap m * redSwap m * redPerm E
      rw [Equiv.swap_mul_self, one_mul]
    have e : π * redSwap m * redSwap m = π := by rw [mul_assoc, Equiv.swap_mul_self, mul_one]
    have hle := inversions_redPerm_inv_le E
    rw [hperm, inv_inv, hE] at hle
    have hge : inversions π ≤ inversions (π * redSwap m) + 1 := by
      simpa only [e] using inversions_mul_redSwap_le (π * redSwap m) m
    have hlen : inversions π = inversions (redSwap m) + inversions (π * redSwap m) := by
      rw [inversions_redSwap]; omega
    refine h m e hlen ?_
    have hD : IsStack (U.map Sum.inl ++ [redCross m v]) v T :=
      hU.append (show IsStack [redCross m v] v v from ⟨hX, rfl, rfl⟩)
    have hDr : IsReducedFor (redSwap m) (U.map Sum.inl ++ [redCross m v]) := by
      refine ⟨?_, ?_⟩
      · rw [redPerm_append, redPerm_map_inl, one_mul]
        simp [redPerm, redCross, Piece.redPerm]
      · rw [List.map_append, List.sum_append, sum_redCount_map_inl, inversions_redSwap]
        simp [redCross, Piece.redCount]
    have key := braidingMul_toSpan_single Q (lam₁ := lam ∘ ⇑(redSwap m)⁻¹) (τ := π * redSwap m)
      e rfl hlen hD hDr (E.map (relabelPiece _)) (s.relabel _) (v.relabel _) rfl
    have hmap : (E.map (relabelPiece (lam ∘ ⇑(redSwap m)⁻¹))).map (relabelPiece lam) = E := by
      simp [List.map_map, Function.comp_def, relabelPiece_relabelPiece]
    rw [hmap] at key
    simp only [List.append_assoc, List.singleton_append] at key
    exact key ▸ braidingMul_mem_mulRange Q e rfl hlen _ _

end FloerLinks.Webster

end
