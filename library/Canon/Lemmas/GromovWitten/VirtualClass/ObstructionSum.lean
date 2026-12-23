/-
The obstructions of sums of line bundles of degree -1 over the fixed maps.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.ObstructionBundle
import Canon.Lemmas.GromovWitten.FixedMaps.TorusBundleClasses
import Canon.Lemmas.GromovWitten.VirtualClass.AssemblyBranch

/-!
# The spaces `H¹(C, f^* O(-1))` over the fixed maps

A torus acts on the sphere and on copies of the line bundle `O(-1)`.  This file computes the rank
and the weights of the bundle of the sums of the spaces `H¹(C, f^* O(-1))` over the fixed maps with
a given graph.  The weights are fractions, and every common multiple of the degrees of the covers is
a common denominator.

## Main definitions

* `GromovWitten.FixedMaps.TorusBundle.changeWeight`: a torus bundle with other weights.
* `GromovWitten.FixedMaps.obstructionSum`: the bundle of the spaces `H¹(C, f^* O(-1)) ^ ι`.

## Main results

* `GromovWitten.FixedMaps.rank_obstructionSum`: its rank.
* `GromovWitten.FixedMaps.exists_weight_obstructionSum`: its weights.
* `GromovWitten.FixedMaps.eulerClass_obstructionSum_add_mul`: its Euler class for other weights.
-/

open Finset GromovWitten.TorusKnotBrane

noncomputable section

namespace GromovWitten.FixedMaps

namespace TorusBundle

variable {V : Type} {g n : V → ℕ}

/-- The rank of a direct sum. -/
theorem rank_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) : (pi B).rank = ∑ k, (B k).rank :=
  Fintype.sum_sigma _

/-- The rank of a direct sum of two bundles. -/
theorem rank_sum (B B' : TorusBundle g n) : (B.sum B').rank = B.rank + B'.rank := by
  rw [sum, rank_pi, Fintype.sum_bool, add_comm]
  rfl

/-- The rank of one summand. -/
theorem rank_single (v : V) {ι : Type} [Fintype ι] (E : CurveBundle (g v) (n v) fun _ : ι => 1)
    (a : ℂ) : (single v E a).rank = Fintype.card ι :=
  Fintype.sum_unique (ι := Unit) _

/-- The same bundle, with the weights multiplied by the number `t` and moved by the number `s`. -/
def changeWeight (B : TorusBundle g n) (s t : ℂ) : TorusBundle g n :=
  { B with weight := fun i => s + B.weight i * t }

variable (hg : ∀ v, 2 < 2 * g v + n v) (s t : ℂ)

theorem eulerClass_changeWeight_pi {κ : Type} [Fintype κ] (B : κ → TorusBundle g n) :
    ((pi B).changeWeight s t).eulerClass hg = ∏ k, ((B k).changeWeight s t).eulerClass hg :=
  eulerClass_pi hg fun k => (B k).changeWeight s t

theorem eulerClass_changeWeight_sum (B B' : TorusBundle g n) :
    ((B.sum B').changeWeight s t).eulerClass hg =
      (B.changeWeight s t).eulerClass hg * (B'.changeWeight s t).eulerClass hg := by
  rw [sum, eulerClass_changeWeight_pi, Fintype.prod_bool, mul_comm]
  rfl

end TorusBundle

variable {g d h n a b e : ℕ}

/-- The rank of the bundle of the spaces `H¹(C, f^*O(-1))`. -/
theorem rank_obstructionBundle (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) (t w : ℂ) :
    (obstructionBundle Γ (![] : Fin 0 → _) t w (-1)).rank + 1 = g + d := by
  classical
  simp only [obstructionBundle, TorusBundle.rank_sum, TorusBundle.rank_pi, TorusBundle.rank_single]
  have hsum {p : Fin a ⊕ Fin b → Prop} [DecidablePred p] [Fintype {v // p v}]
      (f : Fin a ⊕ Fin b → ℕ) : ∑ v : {v // p v}, f v = ∑ v, if p v then f v else 0 := by
    rw [← sum_filter]
    exact (sum_subtype _ (by simp) f).symm
  have h1 : ∀ v : CurveVertex Γ (![] : Fin 0 → _), Fintype.card (Fin (Γ.genus v.1) ⊕
      laterMarks (endMarks Γ ![] v.1 (numPoints Γ ![] v.1))) =
        (Γ.genus v.1 : ℕ) + ((coverEnds Γ (![] : Fin 0 → _) v.1).card - 1) := fun v => by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe, card_laterMarks,
      card_endMarks Γ _ v.2]
  have h2 : ∀ k, ∑ _ : Ioo (0 : ℤ) (-(-1) * (Γ.degree k : ℕ)), Fintype.card Unit =
      (Γ.degree k : ℕ) - 1 := fun k => by
    rw [sum_const, card_univ, Fintype.card_coe, Int.card_Ioo, Fintype.card_unit, smul_eq_mul]
    omega
  have h3 : ∑ v, (coverEnds Γ (![] : Fin 0 → _) v).card = e * 2 := by
    refine (card_eq_sum_card_fiberwise (s := univ) (t := univ) fun _ _ => mem_univ _).symm.trans ?_
    simp
  simp only [h1, h2]
  rw [hsum fun v => (Γ.genus v : ℕ) + ((coverEnds Γ (![] : Fin 0 → _) v).card - 1),
    hsum fun _ => Fintype.card Unit, ← add_assoc, ← sum_add_distrib]
  have h4 : ∀ v, (if ¬ IsPoint Γ (![] : Fin 0 → _) v then
      (Γ.genus v : ℕ) + ((coverEnds Γ (![] : Fin 0 → _) v).card - 1) else 0) +
      (if IsPoint Γ (![] : Fin 0 → _) v ∧ (coverEnds Γ (![] : Fin 0 → _) v).card = 2 then
        Fintype.card Unit else 0) + 1 =
          (Γ.genus v : ℕ) + (coverEnds Γ (![] : Fin 0 → _) v).card := fun v => by
    obtain ⟨s, hs⟩ := exists_slotVertex_eq (Γ := Γ) (m := (![] : Fin 0 → _))
      ⟨0, pos_of_fixedGraph hd Γ⟩ v
    have h5 : 0 < (coverEnds Γ (![] : Fin 0 → _) v).card := card_pos.2 ⟨s, mem_coverEnds.2 hs⟩
    simp only [IsPoint, length_slots_eq_card, Fintype.card_unit]
    split_ifs <;> omega
  have h5 := sum_congr (rfl : univ = univ) fun v _ => h4 v
  rw [sum_add_distrib, sum_add_distrib (f := fun v => (Γ.genus v : ℕ)), h3, sum_const, card_univ,
    Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, smul_eq_mul, mul_one] at h5
  have h6 : ∑ k, ((Γ.degree k : ℕ) - 1 + 1) = ∑ k, (Γ.degree k : ℕ) :=
    sum_congr rfl fun k _ => Nat.sub_add_cancel (Γ.degree_pos k)
  rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Γ.degree_sum] at h6
  have h7 := Γ.genus_eq
  omega

variable {ι : Type} [Fintype ι] (Γ : FixedGraph g d h a b e) (m : Fin n → Fin a ⊕ Fin b)

/-- The bundle of the spaces `H¹(C, f^* O(-1)) ^ ι` over the maps with a numbered graph, with the
weight `u k` of the torus on the fibre over `0` of the copy `k` of `O(-1)`. -/
abbrev obstructionSum (t : ℂ) (u : ι → ℂ) :
    TorusBundle (fun v => (Γ.genus v : ℕ)) (numPoints Γ m) :=
  .pi fun k => obstructionBundle Γ m t (u k) (-1)

/-- The **rank** of the bundle. -/
theorem rank_obstructionSum (hd : 0 < d) (Γ : FixedGraph g d 0 a b e) (t : ℂ) (u : ι → ℂ) :
    (obstructionSum Γ (![] : Fin 0 → _) t u).rank = Fintype.card ι * (g + d - 1) := by
  rw [TorusBundle.rank_pi, sum_congr rfl fun i _ =>
    Nat.eq_sub_of_add_eq (rank_obstructionBundle hd Γ t (u i)), sum_const, card_univ, smul_eq_mul]

variable {Γ m}

/-- The Euler class for other weights of the torus. -/
theorem eulerClass_obstructionSum_add_mul (s t : ℂ) (u : ι → ℂ) :
    (obstructionSum Γ m t fun k => s + u k * t).eulerClass (two_lt_numPoints Γ m) =
      ((obstructionSum Γ m 1 u).changeWeight s t).eulerClass (two_lt_numPoints Γ m) := by
  have h : ∀ u i, frameWeight t (s + u * t) (-1) i = s + frameWeight 1 u (-1) i * t :=
    fun u i => by cases i <;> simp [frameWeight, add_mul, add_assoc]
  have h1 : ∀ (u : ℂ) (r : ℤ) k, s + u * t + r * (t / (Γ.degree k : ℕ)) =
      s + (u + r * (1 / (Γ.degree k : ℕ))) * t := fun u r k => by ring
  rw [TorusBundle.eulerClass_pi, TorusBundle.eulerClass_changeWeight_pi]
  refine prod_congr rfl fun k _ => ?_
  simp only [obstructionBundle, TorusBundle.eulerClass_sum, TorusBundle.eulerClass_changeWeight_sum,
    TorusBundle.eulerClass_pi, TorusBundle.eulerClass_changeWeight_pi, h, h1]
  rfl

/-- **The weights are fractions**: every common multiple of the degrees of the covers is a common
denominator. -/
theorem exists_weight_obstructionSum {M : ℤ} (hM : ∀ k, ((Γ.degree k : ℕ) : ℤ) ∣ M) (w : ι → ℤ)
    (y : (obstructionSum Γ m 1 fun k => (w k : ℂ)).index) :
    ∃ K : ℤ, (K : ℂ) = M * (obstructionSum Γ m 1 fun k => (w k : ℂ)).weight y := by
  have h : ∀ (w : ℤ) s, ∃ K : ℤ, (K : ℂ) = M * frameWeight 1 w (-1) s := fun w s =>
    ⟨M * if s then w + 1 else w, by cases s <;> simp [frameWeight]⟩
  rcases y with ⟨i, _ | _, v⟩
  · exact h (w i) _
  rcases v with ⟨_ | _, v⟩
  · exact h (w i) _
  obtain ⟨k, r, -⟩ := v
  obtain ⟨l, hl⟩ := hM k
  refine ⟨M * w i + r * l, ?_⟩
  change _ = M * ((w i : ℂ) + (r : ℤ) * (1 / (Γ.degree k : ℕ)))
  have h2 : ((Γ.degree k : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Γ.degree_pos k).ne'
  rw [hl]
  push_cast
  field_simp

end GromovWitten.FixedMaps
