/-
Homotopy inverses of the maps of bounded free complexes that are isomorphisms on the homology.
-/
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel

/-!
# Homotopy inverses

Let `C'` be a free module with a finite basis and with a differential that raises a degree of the
basis vectors by one.  A chain map to `C'` that induces an isomorphism of the homologies has a right
inverse up to chain homotopy (`Published3.exists_rightHomotopyInverse`).  The reason is that chain
maps from `C'` to an exact complex are null-homotopic (`Published3.exists_nullHomotopy`).
-/

namespace Published3

variable {R X X' M : Type*} [CommRing R] [Fintype X] [DecidableEq X] [Fintype X'] [DecidableEq X']
  [AddCommGroup M] [Module R M]

/-- Two linear maps agree at a function if they agree at the basis vectors of its support. -/
theorem eq_of_eq_single {f g : (X → R) →ₗ[R] M} {c : X → R}
    (h : ∀ x, c x ≠ 0 → f (Pi.single x 1) = g (Pi.single x 1)) : f c = g c := by
  have hc (k : (X → R) →ₗ[R] M) : k c = ∑ x, c x • k (Pi.single x 1) := by
    conv_lhs => rw [← Finset.univ_sum_single c, map_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
  rw [hc f, hc g]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : c x = 0
  · rw [hx, zero_smul, zero_smul]
  · rw [h x hx]

/-- A chain map from a bounded free complex to an exact complex is null-homotopic. -/
theorem exists_nullHomotopy (d : Module.End R (X → R)) (hd : ∀ c, d (d c) = 0) (deg : X → ℤ)
    (hdeg : ∀ x y, d (Pi.single x 1) y ≠ 0 → deg y = deg x + 1) (δ : Module.End R M)
    (hδ : ∀ m, δ m = 0 → ∃ n, δ n = m) (f : (X → R) →ₗ[R] M) (hf : ∀ c, δ (f c) = f (d c)) :
    ∃ s : (X → R) →ₗ[R] M, ∀ c, δ (s c) + s (d c) = f c := by
  obtain ⟨N, hN⟩ : ∃ N : ℤ, ∀ x, deg x ≤ N := by
    obtain ⟨N, hN⟩ := (Set.finite_range deg).bddAbove
    exact ⟨N, fun x => hN ⟨x, rfl⟩⟩
  obtain ⟨L, hL⟩ : ∃ L : ℤ, ∀ x, L ≤ deg x := by
    obtain ⟨L, hL⟩ := (Set.finite_range deg).bddBelow
    exact ⟨L, fun x => hL ⟨x, rfl⟩⟩
  have key (n : ℕ) : ∃ s : (X → R) →ₗ[R] M, ∀ c : X → R, (∀ x, c x ≠ 0 → N - n < deg x) →
      δ (s c) + s (d c) = f c := by
    induction n with
    | zero =>
      refine ⟨0, fun c hc => ?_⟩
      have h0 : c = 0 := funext fun x => by
        by_contra hx
        exact absurd (hN x) (by simpa using hc x hx)
      simp [h0]
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      have hm (x : X) : ∃ m, deg x = N - n → δ m = f (Pi.single x 1) - s (d (Pi.single x 1)) := by
        by_cases hx : deg x = N - n
        · have h1 := hs (d (Pi.single x 1)) fun y hy => by rw [hdeg x y hy]; omega
          rw [hd, map_zero, add_zero] at h1
          obtain ⟨m, hm⟩ := hδ (f (Pi.single x 1) - s (d (Pi.single x 1)))
            (by rw [map_sub, hf, h1, sub_self])
          exact ⟨m, fun _ => hm⟩
        · exact ⟨0, fun h => absurd h hx⟩
      choose m hm using hm
      let s' : (X → R) →ₗ[R] M :=
        (Pi.basisFun R X).constr R fun x => if deg x = N - n then m x else s (Pi.single x 1)
      have hs' (x : X) : s' (Pi.single x 1) = if deg x = N - n then m x else s (Pi.single x 1) := by
        have h := (Pi.basisFun R X).constr_basis R
          (fun x => if deg x = N - n then m x else s (Pi.single x 1)) x
        rwa [Pi.basisFun_apply] at h
      have hss (c : X → R) (hc : ∀ x, c x ≠ 0 → deg x ≠ N - n) : s' c = s c :=
        eq_of_eq_single fun x hx => by rw [hs', if_neg (hc x hx)]
      refine ⟨s', fun c hc => ?_⟩
      refine eq_of_eq_single (f := δ ∘ₗ s' + s' ∘ₗ d) fun x hx => ?_
      have hx' := hc x hx
      rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
        hss (d (Pi.single x 1)) fun y hy => by rw [hdeg x y hy]; push_cast at hx'; omega, hs']
      split_ifs with h
      · rw [hm x h, sub_add_cancel]
      · refine hs _ fun y hy => ?_
        obtain rfl : y = x := by
          by_contra hyx
          exact hy (Pi.single_eq_of_ne hyx _)
        push_cast at hx'
        omega
  obtain ⟨s, hs⟩ := key (N - L + 1).toNat
  exact ⟨s, fun c => hs c fun x _ => by have := hL x; omega⟩

/-- **Homotopy inverses.**  A chain map `e` to a bounded free complex that is injective and
surjective on the homology has a right inverse up to chain homotopy. -/
theorem exists_rightHomotopyInverse {C : Type*} [AddCommGroup C] [Module R C] (d : Module.End R C)
    (d' : Module.End R (X' → R)) (hd' : ∀ c, d' (d' c) = 0) (deg : X' → ℤ)
    (hdeg : ∀ x y, d' (Pi.single x 1) y ≠ 0 → deg y = deg x + 1) (e : C →ₗ[R] (X' → R))
    (he : ∀ c, e (d c) = d' (e c)) (hinj : ∀ c, d c = 0 → (∃ b, d' b = e c) → ∃ b, d b = c)
    (hsurj : ∀ c', d' c' = 0 → ∃ c, d c = 0 ∧ ∃ b, d' b = c' - e c) :
    ∃ (e' : (X' → R) →ₗ[R] C) (h : Module.End R (X' → R)), (∀ c, e' (d' c) = d (e' c)) ∧
      ∀ c, e (e' c) - c = d' (h c) + h (d' c) := by
  let δ : Module.End R (C × (X' → R)) :=
    (-(d ∘ₗ LinearMap.fst R C (X' → R))).prod
      (e ∘ₗ LinearMap.fst R C (X' → R) + d' ∘ₗ LinearMap.snd R C (X' → R))
  have hδ' (c : C) (c' : X' → R) : δ (c, c') = (-d c, e c + d' c') := rfl
  have hδ (m : C × (X' → R)) (hm : δ m = 0) : ∃ n, δ n = m := by
    obtain ⟨c, c'⟩ := m
    rw [hδ', Prod.mk_eq_zero, neg_eq_zero] at hm
    obtain ⟨b, rfl⟩ := hinj c hm.1 ⟨-c', by rw [map_neg, ← add_eq_zero_iff_neg_eq', hm.2]⟩
    obtain ⟨a, ha, a', ha'⟩ := hsurj (c' + e b) (by rw [map_add, ← he, add_comm, hm.2])
    refine ⟨(a - b, a'), ?_⟩
    rw [hδ', map_sub, map_sub, ha, zero_sub, neg_neg, ha', sub_add_sub_cancel',
      add_sub_cancel_right]
  obtain ⟨s, hs⟩ := exists_nullHomotopy d' hd' deg hdeg δ hδ (LinearMap.inr R C (X' → R))
    fun c => by
      rw [LinearMap.inr_apply, LinearMap.inr_apply, hδ', map_zero, map_zero, neg_zero, zero_add]
  refine ⟨LinearMap.fst R C (X' → R) ∘ₗ s, -(LinearMap.snd R C (X' → R) ∘ₗ s), fun c => ?_,
    fun c => ?_⟩
  · have h := congrArg Prod.fst (hs c)
    rw [Prod.fst_add] at h
    exact (neg_add_eq_zero.1 h).symm
  · have h := congrArg Prod.snd (hs c)
    rw [Prod.snd_add] at h
    have h' : e (s c).1 + d' (s c).2 + (s (d' c)).2 = c := h
    show e (s c).1 - c = d' (-(s c).2) + -(s (d' c)).2
    rw [map_neg]
    nth_rw 2 [← h']
    abel

end Published3
