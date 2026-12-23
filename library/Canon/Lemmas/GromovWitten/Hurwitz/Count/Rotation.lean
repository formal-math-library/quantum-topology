/-
The factorisations of a rotation into transpositions, as words.
-/
import Canon.Lemmas.GromovWitten.Hurwitz.Count.Transitive
import Canon.Lemmas.GromovWitten.Hurwitz.Cover.Basic

/-!
# Factorisations of a rotation

The transitive factorisations of the rotation with cycles of given lengths are counted by the
cumulants of the series of factorisations.

## Main results

* `GromovWitten.coeff_cumulant_factorizationSeries_eq_factorisations`.
-/

open Finset Homfly.TorusKnot
open scoped Nat

noncomputable section

namespace GromovWitten

variable {n : ℕ} (μ : Fin n → ℕ)

/-- The factorisations are the words of transpositions. -/
theorem ncard_transitiveFactorizations (r : ℕ) :
    (transitiveFactorizations r (rotation μ)).ncard = (factorisations μ r).ncard := by
  have h : transitiveFactorizations r (rotation μ) =
      (fun τ : Fin r → Equiv.Perm (Σ i, Fin (μ i)) => List.ofFn τ) '' factorisations μ r := by
    ext v
    constructor
    · rintro ⟨rfl, h1, h2, h3⟩
      refine ⟨v.get, ⟨fun j => h1 _ (List.get_mem v j), by rw [List.ofFn_get, h2], ?_⟩,
        List.ofFn_get v⟩
      rwa [show Set.range v.get = {τ | τ ∈ v} from Set.ext fun τ => List.mem_iff_get.symm]
    · rintro ⟨τ, ⟨h1, h2, h3⟩, rfl⟩
      refine ⟨List.length_ofFn, fun x hx => ?_, h2, ?_⟩
      · obtain ⟨j, rfl⟩ := (List.mem_ofFn' _ _).1 hx
        exact h1 j
      · rwa [show {x | x ∈ List.ofFn τ} = Set.range τ from Set.ext fun x => List.mem_ofFn' _ _]
  rw [h, Set.ncard_image_of_injective _ List.ofFn_injective]

/-- The length of a cycle of the rotation. -/
theorem card_filter_fst_eq (i : Fin n) : #{x : Σ i, Fin (μ i) | x.1 = i} = μ i := by
  have h : ({x : Σ i, Fin (μ i) | x.1 = i} : Finset _) =
      univ.map ⟨Sigma.mk i, sigma_mk_injective⟩ := by
    ext ⟨j, a⟩
    simp only [mem_filter_univ, mem_map, mem_univ, true_and]
    exact ⟨fun h => by subst h; exact ⟨a, rfl⟩, fun ⟨b, hb⟩ => (congrArg Sigma.fst hb).symm⟩
  rw [h, card_map, card_univ, Fintype.card_fin]

/-- The cycles of the rotation. -/
theorem sameCycle_rotation_iff (x y : Σ i, Fin (μ i)) :
    (rotation μ).SameCycle x y ↔ x.1 = y.1 := by
  have hr : ∀ (j : ℕ) (x : Σ i, Fin (μ i)),
      (rotation μ)^[j] x = ⟨x.1, (finRotate _)^[j] x.2⟩ := fun j x => by
    induction j with
    | zero => rfl
    | succ j ih => rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']; rfl
  constructor
  · intro h
    obtain ⟨j, rfl⟩ := h.exists_nat_pow_eq
    rw [Equiv.Perm.coe_pow, hr]
  · obtain ⟨i, a⟩ := x
    obtain ⟨i', b⟩ := y
    rintro (rfl : i = i')
    have := a.neZero
    refine ⟨(b - a : Fin (μ i)).1, ?_⟩
    rw [zpow_natCast, Equiv.Perm.coe_pow, hr, ← finCycle_eq_finRotate_iterate]
    exact congrArg (Sigma.mk i) (add_sub_cancel a b)

/-- **The factorisations of the rotation** are counted by the cumulants of the series of
factorisations. -/
theorem coeff_cumulant_factorizationSeries_eq_factorisations (w : Fin (n + 1) → ℕ+) (r : ℕ) :
    (cumulant factorizationSeries (w 0) (List.ofFn (Fin.tail w))).coeff r =
      (factorisations (fun i => (w i : ℕ)) r).ncard / (r ! : ℂ) := by
  rw [← ncard_transitiveFactorizations]
  exact coeff_cumulant_factorizationSeries_eq_ncard (c := Sigma.fst)
    (fun x y => (sameCycle_rotation_iff _ x y).symm)
    (fun i => (card_filter_fst_eq (fun i => (w i : ℕ)) i).symm) r

end GromovWitten
