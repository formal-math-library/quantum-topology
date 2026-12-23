/-
A full twist of the strands on a foot of a standing 1-handle disappears.
-/
import Canon.Lemmas.FurtherNotions.KirbyAssembly.Steps
import Canon.Lemmas.FurtherNotions.KirbyHandles.TurnedBundle
import Canon.Lemmas.FurtherNotions.KirbySteps.TurnStep
import Canon.Lemmas.FurtherNotions.RelativeHandlebody.Placing

/-!
# Full twists on a foot

A framed tangle in place is turned once above the right foot of the last standing 1-handle.  The
relative 2-handlebodies built from it do not change up to isotopy, and the undotted tangle gets a
full twist of the strands on this foot.

## Main results

* `FurtherNotions.KirbyHandles.NormalForm.alike_turn`: the step between normal forms.
-/

open CategoryTheory MonoidalCategory Set
open FurtherNotions.AdjoinedStates FurtherNotions.RelativeHandlebody

namespace FurtherNotions.RelativeHandlebody

variable {a c s t m : ℕ} {k : ℕ → ℕ} {S : FramedTangleB a c}

/-- The lower ends of a placed framed tangle over a foot of a standing handle. -/
theorem IsPlaced.mem_carrier_iff (hS : IsPlaced s t m k S) {i : ℕ} (hi : i < m) (b : Bool) {x : ℝ}
    (hx : |x - ((2 * (s + i) + b.toNat : ℕ) + 1 / 2)| < 3 / 8) :
    (x, 0, 0) ∈ S.carrier ↔
      ∃ j < k i, x = (2 * (s + i) + b.toNat : ℕ) + 1 / 2 + offset (k i) j := by
  have hhalf : raise (-1 / 2) !₂[x, 0, 1] = !₂[x, 0, 1 / 2] := by
    ext j
    fin_cases j <;> simp [raise]
    norm_num
  have hlegs {i' n : ℕ} {z : ℝ} (hz : 3 / 8 ≤ z) : !₂[x, 0, z] ∈ legs i' n 1 ↔
      ∃ j < n, ∃ b' : Bool, x = (2 * i' + b'.toNat : ℕ) + 1 / 2 + offset n j := by
    have h0 : 0 < z := by linarith
    simp only [legs, mem_ofPred_eq, Matrix.cons_val, Matrix.cons_val_zero, spread_of_ge hz, mul_one,
      h0, abs_zero, zero_le_one, true_and, Bool.exists_bool, Bool.toNat_false, Bool.toNat_true]
    refine exists_congr fun j => and_congr_right fun _ => or_congr ?_ ?_
    · simp
    · push_cast
      rw [show (2 : ℝ) * i' + 3 / 2 = 2 * i' + 1 + 1 / 2 by ring]
  have key {i' n j : ℕ} {b' : Bool} (hj : j < n)
      (e : x = (2 * i' + b'.toNat : ℕ) + 1 / 2 + offset n j) : i' = s + i ∧ b' = b := by
    have h3 := abs_le.1 (abs_offset_le hj)
    have h4 : |((2 * i' + b'.toNat : ℕ) : ℝ) - (2 * (s + i) + b.toNat : ℕ)| < 1 := by
      rw [abs_lt] at hx ⊢
      constructor <;> linarith [hx.1, hx.2, h3.1, h3.2]
    have h6 : |((2 * i' + b'.toNat : ℕ) : ℤ) - (2 * (s + i) + b.toNat : ℕ)| < 1 := by
      exact_mod_cast h4
    have := Int.abs_lt_one_iff.1 h6
    cases b <;> cases b' <;> simp at this ⊢ <;> omega
  rw [hS.bottom]
  constructor
  · rintro ⟨-, ⟨i', hi', h⟩ | ⟨i', hi', h⟩⟩
    · obtain ⟨j, hj, b', e⟩ := (hlegs (by norm_num)).1 h
      obtain ⟨h1, -⟩ := key hj e
      omega
    · rw [hhalf] at h
      obtain ⟨j, hj, b', e⟩ := (hlegs (by norm_num)).1 h
      obtain ⟨h1, rfl⟩ := key hj e
      obtain rfl : i' = i := by omega
      exact ⟨j, hj, e⟩
  · rintro ⟨j, hj, e⟩
    refine ⟨le_rfl, Or.inr ⟨i, hi, ?_⟩⟩
    rw [hhalf]
    exact (hlegs (by norm_num)).2 ⟨j, hj, b, e⟩

/-- The strands of a placed framed tangle over a foot of a standing handle. -/
theorem IsPlaced.length_eq (hS : IsPlaced s t m k S) {i : ℕ} (hi : i < m) (b : Bool)
    {Lc cable Rc : List (ℝ × Bool)} {φ : ℝ → ℝ} {ζ : ℝ}
    (h : S.IsSpunCollar Lc cable Rc ((2 * (s + i) + b.toNat : ℕ) + 1 / 2) (3 / 8) φ ζ)
    (hmem : ∀ x, (x, 0, 0) ∈ S.carrier ↔ ∃ σ, (x, σ) ∈ Lc ++ cable ++ Rc) :
    cable.length = k i := by
  have hsort : (cable.map Prod.fst).Pairwise (· < ·) :=
    List.pairwise_map.2 (List.pairwise_append.1 (List.pairwise_append.1 h.sorted).1).2.1
  have e : (cable.map Prod.fst).toFinset = (Finset.range (k i)).image
      fun j => ((2 * (s + i) + b.toNat : ℕ) + 1 / 2 + offset (k i) j : ℝ) := by
    ext x
    simp only [List.mem_toFinset, List.mem_map, Prod.exists, exists_and_right, exists_eq_right,
      Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨σ, hσ⟩
      obtain ⟨j, hj, e⟩ := (hS.mem_carrier_iff hi b (h.cable_mem _ hσ)).1
        ((hmem x).2 ⟨σ, by simp [hσ]⟩)
      exact ⟨j, hj, e.symm⟩
    · rintro ⟨j, hj, rfl⟩
      have h3 := abs_offset_le hj
      have hx : |((2 * (s + i) + b.toNat : ℕ) + 1 / 2 + offset (k i) j : ℝ) -
          ((2 * (s + i) + b.toNat : ℕ) + 1 / 2)| < 3 / 8 := by
        rw [add_sub_cancel_left]
        linarith
      obtain ⟨σ, hσ⟩ := (hmem _).1 ((hS.mem_carrier_iff hi b hx).2 ⟨j, hj, rfl⟩)
      rw [abs_lt] at hx
      simp only [List.mem_append] at hσ
      obtain (hσ | hσ) | hσ := hσ
      · linarith [(h.left_mem _ hσ).2]
      · exact ⟨σ, hσ⟩
      · linarith [(h.right_mem _ hσ).1]
  rw [← List.length_map Prod.fst, ← List.toFinset_card_of_nodup (hsort.imp fun h => h.ne), e,
    Finset.card_image_of_injective _ fun j j' h => offset_injective (add_left_cancel h),
    Finset.card_range]

/-- No strands of a placed framed tangle start to the right of the last foot. -/
theorem IsPlaced.right_eq_nil (hS : IsPlaced s t (m + 1) k S) {Lc cable Rc : List (ℝ × Bool)}
    {φ : ℝ → ℝ} {ζ : ℝ}
    (h : S.IsSpunCollar Lc cable Rc ((2 * (s + m) + true.toNat : ℕ) + 1 / 2) (3 / 8) φ ζ)
    (hmem : ∀ x, (x, 0, 0) ∈ S.carrier ↔ ∃ σ, (x, σ) ∈ Lc ++ cable ++ Rc) : Rc = [] := by
  refine List.eq_nil_iff_forall_not_mem.2 fun q hq => ?_
  obtain ⟨P, -, hP, hP'⟩ := exists_finset_lowerLegs s (m + 1) k
  have h1 := (hS.bottom q.1).1 ((hmem q.1).2 ⟨q.2, by simp [hq]⟩)
  obtain ⟨-, -, N, hN, -⟩ := exists_of_mem_lowerLegs zero_le_one h1
  have h2 := (hP _ ((hP' _).2 h1)).2
  have h3 := (h.right_mem _ hq).1
  have hN : |q.1 - (N + 1 / 2)| ≤ 3 / 16 := hN
  rw [abs_le] at hN
  push_cast [Bool.toNat_true] at h2 h3
  have h4 : (N : ℝ) < 2 * (s + m) + 2 := by linarith
  have h5 : N < 2 * (s + m) + 2 := by exact_mod_cast h4
  have h6 : (N : ℝ) ≤ 2 * (s + m) + 1 := by exact_mod_cast Nat.lt_succ_iff.1 h5
  linarith

end FurtherNotions.RelativeHandlebody

namespace FurtherNotions.KirbyHandles

open Undotted

variable {s t : ℕ}

/-- Two ways of grouping the lower ends draw the same framed tangles. -/
theorem Undotted.draws_associator {a c : ℕ} {X Y Z B : Undotted} {S : FramedTangleB a c}
    {T : X ⊗ (Y ⊗ Z) ⟶ B} : Draws ((α_ X Y Z).hom ≫ T) S ↔ Draws T S := by
  have key {A A' : Undotted} (e : A = A') (T : A' ⟶ B) : Draws (eqToHom e ≫ T) S ↔ Draws T S := by
    subst e
    rw [eqToHom_refl, Category.id_comp]
  rw [PROB.Presented.associator_eq, eqToIso.hom, key]

/-- **A full twist of the strands on a foot disappears.** -/
theorem NormalForm.alike_turn (l : List ℕ) (n : ℕ)
    (T : withStates legs (bundle (2 * s)) l ⊗ legs n ⟶ bundle (2 * t)) :
    Alike (s := s) (t := t) ⟨n :: l, _ ◁ (bundle n ◁ curl n) ≫ T⟩ ⟨n :: l, T⟩ := by
  obtain ⟨a, c, S, hT, hS, hw⟩ := NormalForm.exists_isPlaced (s := s) (t := t) ⟨n :: l, T⟩
  obtain ⟨S', Lc, cable, Rc, ζ, ε₀, hε₀, hcol, hmem, hword, hcl, hturn⟩ :=
    exists_turn hS hw (i := l.length) (Nat.lt_succ_self _) true (-1)
  obtain rfl : Rc = [] := hS.right_eq_nil hcol hmem
  have hn : (cable.map Prod.snd).length = n := by
    rw [List.length_map, hS.length_eq (Nat.lt_succ_self _) true hcol hmem]
    simp [NormalForm.legNumber]
  have hF := TangleB.FramedHom.isClassOf_mk S (v := Lc.map Prod.snd ++ (cable.map Prod.snd ++ []))
    ⟨hword, rfl⟩
  rw [neg_neg, zpow_one] at hcl
  have hS' : Draws (withStates legs (bundle (2 * s)) l ◁ (bundle n ◁ curl n) ≫ T) S' := by
    rw [← draws_associator, ← associator_naturality_right_assoc]
    exact Draws.turn_last hF (hcl _ _ hF) rfl hn (draws_associator.2 hT)
  obtain ⟨ε₁, hε₁, hthin⟩ := exists_isThin hS.hasBlackboardEnds
  have hε := hthin (min ε₀ ε₁) (lt_min hε₀ hε₁) (min_le_right _ _)
  obtain ⟨W, hW, htr⟩ := hS.exists_isBuiltFrom hε
  obtain ⟨W', hWW', hW'⟩ := hturn W _ hW hε (min_le_left _ _) htr
  exact ⟨W', W, ⟨a, c, S', hS', hW'⟩, ⟨a, c, S, hT, hW⟩, .symm _ _ (.rel _ _ (Or.inl hWW'))⟩

end FurtherNotions.KirbyHandles
