/-
The weights of centres are well-founded.
-/
import Canon.Lemmas.FurtherNotions.WeightFiltration.Resolution.Centre
import Mathlib.Data.Set.Card
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.LinearCombination

/-!
# The weights of centres

Weighted blow-ups make the lists of weights of the centres bigger in the lexicographic order.  This
comes to an end, since the weights of a chain are found one after the other by division: when a
chain begins with the weights `w₁, …, w_i`, only finitely many numbers above a given positive one
can come next.

## Main results

* `FurtherNotions.WeightFiltration.IsChain.isWeightList`
* `FurtherNotions.WeightFiltration.wellFoundedOn_isWeightList`
-/

namespace FurtherNotions.WeightFiltration

/-- `IsWeightList C v`: a chain of a set with weights in `C` can have the list of weights `v`, as
far as arithmetic goes.  The first weight `w` divides a member of `C`, and the next weights come
from the positive differences of members of `C` and multiples of `w`. -/
inductive IsWeightList : Set ℚ → List ℚ → Prop
  | nil {C : Set ℚ} : IsWeightList C []
  | cons {C : Set ℚ} {w : ℚ} {v : List ℚ} : 0 < w → (∃ c ∈ C, ∃ n : ℕ, c = (n + 1) * w) →
      IsWeightList {b | 0 < b ∧ ∃ c ∈ C, ∃ n : ℕ, b = c - n * w} v → IsWeightList C (w :: v)

/-- The weights of a chain satisfy the arithmetic of `IsWeightList`. -/
theorem IsChain.isWeightList {A : Type*} [CommRing A] [Algebra ℚ A] {P : List A} {E : Set (ℚ × A)}
    {l : List (A × ℚ)} (h : IsChain P E l) {C : Set ℚ} (hE : ∀ p ∈ E, 0 < p.1 ∧ p.1 ∈ C) :
    IsWeightList C (l.map Prod.snd) := by
  induction h generalizing C with
  | nil => exact .nil
  | @cons P E y w l hw hy _ _ _ ih =>
    have key : ∀ {c : ℚ} {g : A}, derived P w E c g → 0 < c ∧ ∃ b ∈ C, ∃ n : ℕ, c = b - n * w := by
      intro c g hg
      induction hg with
      | of h => exact ⟨(hE _ h).1, _, (hE _ h).2, 0, by simp⟩
      | deriv D _ hc _ ih =>
        obtain ⟨-, b, hb, n, rfl⟩ := ih
        exact ⟨sub_pos.2 hc, b, hb, n + 1, by push_cast; ring⟩
    obtain ⟨-, b, hb, n, hn⟩ := key hy
    exact .cons hw ⟨b, hb, n, by linear_combination -hn⟩ (ih fun p hp => ⟨(key hp).1, key hp⟩)

/-- A set of numbers is well-founded for `>` if each member is exceeded by finitely many. -/
theorem wellFoundedOn_gt_of_finite {s : Set ℚ} (h : ∀ w ∈ s, {x ∈ s | w < x}.Finite) :
    s.WellFoundedOn (· > ·) := by
  refine Subrelation.wf (fun {x y} hxy => ?_)
    (measure fun w : s => {x ∈ s | (w : ℚ) < x}.ncard).wf
  exact Set.ncard_lt_ncard ⟨fun z hz => ⟨hz.1, lt_trans hxy hz.2⟩,
    fun hsub => lt_irrefl _ (hsub (a := x) ⟨x.2, hxy⟩).2⟩ (h y y.2)

/-- Only finitely many positive numbers come from a finite set by subtracting multiples of a
positive number. -/
theorem finite_sub_mul {C : Set ℚ} (hC : C.Finite) {w : ℚ} (hw : 0 < w) :
    {b | 0 < b ∧ ∃ c ∈ C, ∃ n : ℕ, b = c - n * w}.Finite := by
  refine (hC.biUnion fun c _ => (Set.finite_lt_nat ⌈c / w⌉₊).image fun n : ℕ => c - n * w).subset ?_
  rintro _ ⟨hb, c, hc, n, rfl⟩
  exact Set.mem_biUnion hc ⟨n, Nat.lt_ceil.2 ((lt_div_iff₀ hw).2 (sub_pos.1 hb)), rfl⟩

/-- **The weights of chains are well-founded**: a strictly increasing sequence of lists of weights
of bounded length, for chains of sets with weights in a finite set, comes to an end. -/
theorem wellFoundedOn_isWeightList {C : Set ℚ} (hC : C.Finite) (n : ℕ) :
    {v | IsWeightList C v ∧ v.length ≤ n}.WellFoundedOn (· > ·) := by
  induction n generalizing C with
  | zero =>
    refine ((Set.finite_singleton []).subset fun v hv => ?_).wellFoundedOn
    exact List.length_eq_zero_iff.1 (Nat.le_zero.1 hv.2)
  | succ n ih =>
    refine (Set.WellFoundedOn.prod_lex_of_wellFoundedOn_fiber (rα := (· > ·)) (rβ := (· > ·))
      (f := fun v : List ℚ => v.headD 0) (g := List.tail) ?_ fun w => ?_).mono' ?_
    · rw [← Set.wellFoundedOn_image]
      refine (Set.WellFoundedOn.insert (s := {w | 0 < w ∧ ∃ c ∈ C, ∃ n : ℕ, c = (n + 1) * w})
        (wellFoundedOn_gt_of_finite fun w hw => ?_) 0).subset ?_
      · refine (hC.biUnion fun c _ => (Set.finite_lt_nat ⌈c / w⌉₊).image
          fun n : ℕ => c / (n + 1)).subset ?_
        rintro x ⟨⟨hx, c, hc, n, rfl⟩, hwx⟩
        refine Set.mem_biUnion hc ⟨n, Nat.lt_ceil.2 ((lt_div_iff₀ hw.1).2 ?_), ?_⟩
        · nlinarith
        · field_simp
      · rintro _ ⟨v, ⟨hv, -⟩, rfl⟩
        cases hv with
        | nil => exact .inl rfl
        | cons hw hc _ => exact .inr ⟨hw, hc⟩
    · rw [← Set.wellFoundedOn_image]
      rcases le_or_gt w 0 with hw | hw
      · refine ((Set.finite_singleton []).subset ?_).wellFoundedOn
        rintro _ ⟨v, ⟨⟨hv, -⟩, hvw⟩, rfl⟩
        cases hv with
        | nil => rfl
        | cons hw' _ _ => exact absurd hw' (not_lt.2 (hvw.le.trans hw))
      · refine (ih (finite_sub_mul hC hw)).subset ?_
        rintro _ ⟨v, ⟨⟨hv, hn⟩, hvw⟩, rfl⟩
        cases hv with
        | nil => exact ⟨.nil, Nat.zero_le _⟩
        | cons _ _ hv =>
          obtain rfl : _ = w := hvw
          exact ⟨hv, Nat.le_of_succ_le_succ hn⟩
    · rintro v ⟨hv, -⟩ v' ⟨hv', -⟩ hlt
      cases hv with
      | nil => exact absurd hlt (List.not_lt_nil _)
      | cons hw _ _ =>
        cases hv' with
        | nil => exact .left _ _ hw
        | cons _ _ _ =>
          rcases List.cons_lt_cons_iff.1 hlt with h | ⟨rfl, h⟩
          · exact .left _ _ h
          · exact .right _ h

end FurtherNotions.WeightFiltration
