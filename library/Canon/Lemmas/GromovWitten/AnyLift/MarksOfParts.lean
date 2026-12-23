/-
The flags of a vertex of localisation as sums of marked points.
-/
import Canon.Lemmas.GromovWitten.AnyLift.Marks

/-!
# Flags as sums of marked points

At a stable vertex a flag of parameter `y` is the sum over the powers `ψ^j` of the cotangent class of
marked points with the coefficients `y^(-j-1)`.

## Main results

* `GromovWitten.AnyLift.markedNumber_eq_sum`: a stable vertex, with any bound of the exponents.
* `GromovWitten.AnyLift.markedNumber_cons`, `GromovWitten.AnyLift.markedVertex_cons`: one flag as
  a sum of marked points.
-/

noncomputable section

open Finset TopologicalVertex.HodgeSide

namespace GromovWitten.AnyLift

/-- A sum over bounded exponents keeps its value for a larger bound if no larger exponents count. -/
theorem sum_fin_eq_sum_fin {R : Type*} [AddCommMonoid R] {m N N' : ℕ} (h : N ≤ N')
    {F : (Fin m → ℕ) → R} (hF : ∀ e j, N ≤ e j → F e = 0) :
    ∑ e : Fin m → Fin N, F (fun j => e j) = ∑ e : Fin m → Fin N', F fun j => e j := by
  refine Fintype.sum_of_injective (fun e j => Fin.castLE h (e j))
    (fun e e' he => funext fun j => Fin.castLE_injective h (congrFun he j)) _ _ (fun e he => ?_)
    fun e => rfl
  by_contra h0
  exact he ⟨fun j => ⟨e j, not_le.1 fun hj => h0 (hF _ j hj)⟩, rfl⟩

/-- The values of a family with one more member in front. -/
theorem map_univ_cons {A : Type*} {m : ℕ} (x : A) (v : Fin m → A) :
    univ.val.map (Fin.cons x v : Fin (m + 1) → A) = x ::ₘ univ.val.map v := by
  rw [Fin.univ_val_map, List.ofFn_cons, ← Multiset.cons_coe, ← Fin.univ_val_map]

variable {K : Type*} [Field K] [Algebra ℚ K]

/-- **A stable vertex**, with any sufficient bound of the exponents. -/
theorem markedNumber_eq_sum {g m N : ℕ} (w : Fin 3 → K) (z : Fin m → K) (k : Multiset ℕ)
    (h : 2 < 2 * g + m + k.card) (hN : 3 * g + m + k.card ≤ N + 2) :
    markedNumber g w z k = (∏ i, w i) ^ (((m + k.card : ℕ) : ℤ) - 1) *
      ∑ e : Fin m → Fin N, (∏ j, (z j)⁻¹ ^ ((e j : ℕ) + 1)) *
        hodgeNumber g (univ.val.map (fun j => (e j : ℕ)) + k)
          (∏ i, dualHodgePolynomial g (w i)) := by
  have hF {n : ℕ} (hn : 3 * g + m + k.card ≤ n + 2) (e : Fin m → ℕ) (j : Fin m) (hj : n ≤ e j) :
      (∏ j, (z j)⁻¹ ^ (e j + 1)) * hodgeNumber g (univ.val.map e + k)
        (∏ i, dualHodgePolynomial g (w i)) = 0 := by
    have hs : e j ≤ (univ.val.map e).sum :=
      Multiset.single_le_sum (fun _ _ => Nat.zero_le _) _ (Multiset.mem_map_of_mem e (mem_univ j))
    rw [hodgeNumber_prod_dualHodgePolynomial_eq_zero, mul_zero]
    simp only [Multiset.card_add, Multiset.card_map, card_val, card_univ, Fintype.card_fin,
      Multiset.sum_add]
    omega
  have hs {n : ℕ} (hn : 3 * g + m + k.card ≤ n + 2) := (le_total N n).elim
    (fun h => sum_fin_eq_sum_fin h (hF hN)) fun h => (sum_fin_eq_sum_fin h (hF hn)).symm
  rw [hs (n := 3 * g + m + k.card + 1) (by omega), markedNumber]
  split_ifs with h1 h2
  · subst h1
    rw [flagNumber_eq_sum _ _ _ fun hg => by rw [Multiset.card_zero] at h; omega]
    simp only [Multiset.card_zero, add_zero]
    rfl
  · omega
  · rfl

/-- **One flag as a sum of marked points** at a stable vertex. -/
theorem markedNumber_cons {g m N : ℕ} (w : Fin 3 → K) (y : K) (z : Fin m → K) (k : Multiset ℕ)
    (h : 1 < 2 * g + m + k.card) (hN : 3 * g + m + k.card ≤ N + 1) :
    markedNumber g w (Fin.cons y z : Fin (m + 1) → K) k =
      ∑ j ∈ range N, y⁻¹ ^ (j + 1) * markedNumber g w z (j ::ₘ k) := by
  rw [markedNumber_eq_sum (N := N) _ _ _ (by omega) (by omega),
    ← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range
      fun j => y⁻¹ ^ (j + 1) * markedNumber g w z (j ::ₘ k), mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [markedNumber_eq_sum (N := N) _ _ _ (by rw [Multiset.card_cons]; omega)
    (by rw [Multiset.card_cons]; omega), mul_left_comm, mul_sum _ _ (y⁻¹ ^ _), Multiset.card_cons]
  refine congrArg₂ (· * ·) ?_ (sum_congr rfl fun e _ => ?_)
  · rw [add_right_comm, add_assoc]
  have hj : (fun i => ((Fin.consEquiv fun _ => Fin N) (j, e) i : ℕ)) =
      Fin.cons (j : ℕ) fun i => (e i : ℕ) := funext fun i => Fin.cases rfl (fun _ => rfl) i
  rw [hj, map_univ_cons, Multiset.cons_add, Multiset.add_cons, Fin.prod_univ_succ, mul_assoc]
  rfl

/-- One flag of a stable vertex as a sum of marked points. -/
theorem markedVertex_cons {g N : ℕ} (w : Fin 3 → K) (p : Fin 3 × ℕ) (L : Multiset (Fin 3 × ℕ))
    (k : Multiset ℕ) (h : 1 < 2 * g + L.card + k.card) (hN : 3 * g + L.card + k.card ≤ N + 1) :
    markedVertex g w (p ::ₘ L) k =
      ∑ j ∈ range N, (flagParameter w p)⁻¹ ^ (j + 1) * markedVertex g w L (j ::ₘ k) := by
  have hL : p ::ₘ L = univ.val.map (Fin.cons p fun j : Fin L.toList.length => L.toList[j] :
      Fin (L.toList.length + 1) → Fin 3 × ℕ) := by
    rw [map_univ_cons, map_univ_toList]
  rw [hL, markedVertex_map]
  refine (congrArg (fun z => markedNumber g w z k) (funext fun i => ?_)).trans
    (markedNumber_cons w (flagParameter w p) (fun j => flagParameter w L.toList[j]) k
      (by rwa [Multiset.length_toList]) (by rwa [Multiset.length_toList]))
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

end GromovWitten.AnyLift
