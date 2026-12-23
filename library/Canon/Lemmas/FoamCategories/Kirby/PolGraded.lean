import Canon.Lemmas.FoamCategories.Kirby.PolValues
import Canon.Lemmas.FoamCategories.Kirby.SatelliteUniqueness.GeneratorSpan
import Canon.Lemmas.FoamCategories.Kirby.DottedTLVanishing
import Mathlib.Algebra.Polynomial.Laurent

/-!
# The degrees of the dotted Temperley–Lieb category

The value of `FoamCat.DottedTL.pol` on `n` parallel strands is graded: the monomial of a subset
`s` of the strands has degree `2 |s| - n`, the strands in `s` counting `1` and the others `-1`.

## Main results

* `FoamCat.DottedTL.dot_dot_switch`: dots on two neighbouring strands are a dotted cap followed
  by a dotted cup.
* `FoamCat.DottedTL.sum_T_weight`: the graded rank of `n` strands is `(q + q⁻¹)ⁿ`.
* `FoamCat.ShiftedDottedTL.weight_of_flat_ne_zero`: morphisms of degree `d` raise degrees by `d`.
* `FoamCat.ShiftedDottedTL.mem_span_undotted`: morphisms of degree zero are combinations of
  diagrams of cups and caps.
-/

noncomputable section

namespace FoamCat

open CategoryTheory PresentedBicategory LaurentPolynomial

variable {k : Type} [CommRing k]

namespace DottedTL

/-- Dots on two neighbouring strands are a dotted cap followed by a dotted cup. -/
theorem dot_dot_switch {n m : ℕ} {a b a₁ b₁ a₂ b₂ : ℕ} (ha₁ : a₁ = a) (hb₁ : b₁ = b + 1)
    (ha₂ : a₂ = a + 1) (hb₂ : b₂ = b)
    (h₁ : a₁ + DottedTLGen.dot.dom + b₁ = n) (h₂ : a₁ + DottedTLGen.dot.cod + b₁ = n)
    (h₃ : a₂ + DottedTLGen.dot.dom + b₂ = n) (h₄ : a₂ + DottedTLGen.dot.cod + b₂ = n)
    (h₅ : a + DottedTLGen.cap.dom + b = n) (h₆ : a + DottedTLGen.cap.cod + b = m)
    (h₇ : a + DottedTLGen.cup.dom + b = m) (h₈ : a + DottedTLGen.cup.cod + b = n) :
    gen (k := k) .dot a₁ b₁ h₁ h₂ ≫ gen .dot a₂ b₂ h₃ h₄ =
      (gen .dot a₁ b₁ h₁ h₂ ≫ gen .cap a b h₅ h₆) ≫
        (gen .cup a b h₇ h₈ ≫ gen .dot a₁ b₁ h₁ h₂) := by
  have h := congrArg (gen (k := k) .dot a₁ b₁ h₁ h₂ ≫ ·)
    (neck_cut (k := k) ha₁ hb₁ ha₂ hb₂ h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈)
  simp only [Preadditive.comp_add] at h
  rw [dot_dot_self, reassoc_of% dot_dot_self (k := k) h₁ h₂, Limits.zero_comp, zero_add,
    zero_add] at h
  rw [h, Category.assoc]

/-- The number of strands of a set with one more strand in front. -/
theorem weight_cons {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    Kirby.Pol.weight (Fin.cons b x : Fin (n + 1) → Bool) =
      (if b then 1 else 0) + Kirby.Pol.weight x := by
  simp only [Kirby.Pol.weight, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]

/-- **The graded rank of `n` parallel strands is `(q + q⁻¹)ⁿ`.** -/
theorem sum_T_weight (n : ℕ) :
    ∑ s : Fin n → Bool, (T (2 * (Kirby.Pol.weight s : ℤ) - n) : LaurentPolynomial ℤ) =
      (T 1 + T (-1)) ^ n := by
  induction n with
  | zero => simp [Kirby.Pol.weight]
  | succ n ih =>
    rw [← (Fin.consEquiv fun _ => Bool).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool,
      pow_succ', ← ih, add_mul, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> refine Finset.sum_congr rfl fun x _ => ?_ <;>
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, weight_cons, ← T_add] <;> congr 1 <;> simp <;> ring

/-- A generator among parallel strands raises degrees by its degree. -/
theorem weight_of_flat_gen_ne_zero (g : DottedTLGen) : ∀ (a b : ℕ) {n m : ℕ}
    (hn : a + g.dom + b = n) (hm : a + g.cod + b = m) (F : (pol k).obj (obj k n)) (w : ℤ),
    (∀ x, flat n F x ≠ 0 → 2 * (Kirby.Pol.weight x : ℤ) - n = w) →
      ∀ y, flat m ((pol k).map (gen g a b hn hm) F) y ≠ 0 →
        2 * (Kirby.Pol.weight y : ℤ) - m = w + g.degree := by
  intro a
  induction a with
  | zero =>
    intro b n m hn hm F w hF y hy
    rcases g with _ | _ | _
    · obtain rfl : n = b + 1 := by simp [DottedTLGen.dom] at hn; omega
      obtain rfl : m = b + 1 := by simp [DottedTLGen.cod] at hm; omega
      rw [flat_succ, slice_dot_zero] at hy
      by_cases h0 : y 0 = true
      · rw [if_pos h0] at hy
        have := hF (Fin.cons false (Fin.tail y)) (by rwa [flat_succ, Fin.cons_zero, Fin.tail_cons])
        rw [← Fin.cons_self_tail y, h0, weight_cons]
        rw [weight_cons] at this
        simp [DottedTLGen.degree] at this ⊢
        omega
      · rw [if_neg h0, map_zero] at hy
        exact absurd rfl hy
    · obtain rfl : b = n := by simp [DottedTLGen.dom] at hn; omega
      obtain rfl : m = b + 1 + 1 := by simp [DottedTLGen.cod] at hm; omega
      rw [flat_succ, flat_succ, slice_cup_zero] at hy
      by_cases h0 : y 0 = Fin.tail y 0
      · rw [if_pos h0, map_zero] at hy
        exact absurd rfl hy
      · rw [if_neg h0] at hy
        have := hF _ hy
        rw [← Fin.cons_self_tail y, weight_cons, ← Fin.cons_self_tail (Fin.tail y), weight_cons]
        revert h0
        cases y 0 <;> cases Fin.tail y 0 <;> simp [DottedTLGen.degree] <;> omega
    · obtain rfl : n = b + 1 + 1 := by simp [DottedTLGen.dom] at hn; omega
      obtain rfl : b = m := by simp [DottedTLGen.cod] at hm; omega
      rw [pol_cap_zero, map_add, Pi.add_apply] at hy
      obtain h | h : flat b (slice (slice F true) false) y ≠ 0 ∨
          flat b (slice (slice F false) true) y ≠ 0 := by
        by_contra h
        rw [not_or, not_not, not_not] at h
        rw [h.1, h.2, add_zero] at hy
        exact hy rfl
      all_goals
        have := hF (Fin.cons _ (Fin.cons _ y))
          (by rwa [flat_succ, flat_succ, Fin.cons_zero, Fin.tail_cons, Fin.cons_zero,
            Fin.tail_cons])
        simp [weight_cons, DottedTLGen.degree] at this ⊢
        omega
  | succ a ih =>
    intro b n m hn hm F w hF y hy
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [flat_succ, slice_gen_succ g a b (by omega) (by omega)] at hy
    have := ih b _ _ (slice F (y 0)) (w - if y 0 then 1 else -1) (fun x hx => ?_) _ hy
    · rw [← Fin.cons_self_tail y, weight_cons]
      revert this
      cases y 0 <;> simp <;> omega
    · have := hF (Fin.cons (y 0) x) (by rwa [flat_succ, Fin.cons_zero, Fin.tail_cons])
      rw [weight_cons] at this
      revert this
      cases y 0 <;> simp <;> omega

end DottedTL

namespace ShiftedDottedTL

open DottedTL

/-- **A morphism of degree `d` raises degrees by `d`.** -/
theorem weight_of_flat_ne_zero {t s : ℤ} {n m : ℕ} (f : obj k t n ⟶ obj k s m) :
    ∀ (F : (pol k).obj (DottedTL.obj k n)) (w : ℤ),
      (∀ x, flat n F x ≠ 0 → 2 * (Kirby.Pol.weight x : ℤ) - n = w) →
        ∀ y, flat m ((pol k).map f.1 F) y ≠ 0 →
          2 * (Kirby.Pol.weight y : ℤ) - m = w + (t - s) := by
  induction f using hom_induction with
  | id t n =>
    intro F w hF y hy
    rw [show (pol k).map (𝟙 (obj k t n) : obj k t n ⟶ obj k t n).1 =
      𝟙 _ from (pol k).map_id _] at hy
    simpa using hF y hy
  | zero t s n m =>
    intro F w hF y hy
    rw [show (0 : obj k t n ⟶ obj k s m).1 = 0 from rfl, Functor.map_zero] at hy
    simp at hy
  | add t s n m f g hf hg =>
    intro F w hF y hy
    rw [show (f + g).1 = f.1 + g.1 from rfl, Functor.map_add] at hy
    change flat m (((pol k).map f.1).hom F + ((pol k).map g.1).hom F) y ≠ 0 at hy
    rw [map_add, Pi.add_apply] at hy
    rcases ne_or_eq (flat m ((pol k).map f.1 F) y) 0 with h | h
    · exact hf F w hF y h
    · rw [h, zero_add] at hy
      exact hg F w hF y hy
  | smul t s n m c f hf =>
    intro F w hF y hy
    rw [show (c • f).1 = c • f.1 from rfl, Functor.map_smul] at hy
    change flat m (c • ((pol k).map f.1).hom F) y ≠ 0 at hy
    rw [map_smul, Pi.smul_apply, smul_eq_mul] at hy
    exact hf F w hF y fun h => hy (by rw [h, mul_zero])
  | gen t u s n n' m g a b hn hn' hd f hf =>
    intro F w hF y hy
    rw [show (ShiftedDottedTL.gen g a b hn hn' hd ≫ f).1 = DottedTL.gen g a b hn hn' ≫ f.1 from rfl,
      Functor.map_comp] at hy
    have := hf _ (w + g.degree) (weight_of_flat_gen_ne_zero g a b hn hn' F w hF) y hy
    omega

/-- **Morphisms of degree zero are combinations of diagrams of cups and caps.** -/
theorem mem_span_undotted {t s : ℤ} {n m : ℕ} (f : obj k t n ⟶ obj k s m) (hts : t = s) :
    f.1 ∈ Submodule.span k {g : DottedTL.obj k n ⟶ DottedTL.obj k m |
      ∃ d hd, (∀ l ∈ d, l.2.1 ≠ DottedTLGen.dot) ∧ g = DottedTL.hom d hd} := by
  induction f using hom_induction with
  | id t n =>
    exact Submodule.subset_span ⟨[], rfl, fun l hl => absurd hl (List.not_mem_nil),
      (id_eq_cell _).trans (cell_congr (by simp [diagram]))⟩
  | zero t s n m => exact Submodule.zero_mem _
  | add t s n m f g hf hg => exact Submodule.add_mem _ (hf hts) (hg hts)
  | smul t s n m c f hf => exact Submodule.smul_mem _ c (hf hts)
  | gen t u s n n' m g a b hn hn' hd f hf =>
    by_cases hg : g = DottedTLGen.dot
    · subst hg
      rw [eq_zero_of_degree (Or.inr (by simp [DottedTLGen.degree] at hd; omega)) f,
        Limits.comp_zero]
      exact Submodule.zero_mem _
    · have hu : u = s := by
        rcases g with _ | _ | _ <;> simp [DottedTLGen.degree] at hd hg <;> omega
      refine Submodule.span_induction (p := fun x _ => DottedTL.gen g a b hn hn' ≫ x ∈ _)
        ?_ ?_ ?_ ?_ (hf hu)
      · rintro _ ⟨d, hd', hd₀, rfl⟩
        refine Submodule.subset_span ⟨_, _, ?_, hom_comp (isDiag_layer hn hn') hd'⟩
        intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · rw [List.mem_singleton.1 hl]
          exact hg
        · exact hd₀ l hl
      · rw [Limits.comp_zero]
        exact Submodule.zero_mem _
      · intro x y _ _ hx hy
        rw [Preadditive.comp_add]
        exact Submodule.add_mem _ hx hy
      · intro c x _ hx
        rw [Linear.comp_smul]
        exact Submodule.smul_mem _ c hx

end ShiftedDottedTL

end FoamCat

end
