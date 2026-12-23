/-
Functors on the multiplicities of the cables of one class.
-/
import Canon.Lasagna.CabledHomology
import Mathlib.Algebra.Algebra.Subalgebra.Lattice
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Order.DirectedInverseSystem

/-!
# Functors on the multiplicities of one class

The cables `L(k⁺, k⁻)` with `k⁺ - k⁻ = α` are ordered by `(k⁺, k⁻)`, and further pairs of parallels
of opposite directions lead from each of them to all those above it.  So a functor on this directed
set is given by maps for one further pair of parallels that commute with each other.

## Main results

* `Lasagna.Multiplicity.induction_addPair`: induction on the pairs of parallels.
* `Lasagna.Multiplicity.existsUnique_directedSystem`: the functor.
-/

open scoped DirectSum

namespace Lasagna

namespace Multiplicity

variable {m : ℕ} {α : Fin m → ℤ}

/-- A further pair of parallels leads up in the order. -/
theorem le_addPair (b : Multiplicity α) (i : Fin m) : b ≤ b.addPair i :=
  ⟨le_self_add, le_self_add⟩

/-- What holds at a cable and is kept by further pairs of parallels holds above it. -/
theorem induction_addPair {c : Multiplicity α} {P : ∀ c', c ≤ c' → Prop}
    (refl : P c le_rfl)
    (step : ∀ b i (h : c ≤ b), P b h → P (b.addPair i) (h.trans (b.le_addPair i)))
    {c' : Multiplicity α} (h : c ≤ c') : P c' h := by
  obtain ⟨n, hn⟩ : ∃ n : ℕ, ∑ i, (c'.1.1 i - c.1.1 i) = n := ⟨_, rfl⟩
  induction n generalizing c' with
  | zero =>
    have e : ∀ i, c'.1.1 i = c.1.1 i := fun i => by
      have h₁ : c'.1.1 i - c.1.1 i = 0 := (Finset.sum_eq_zero_iff.1 hn) i (Finset.mem_univ i)
      have h₂ : c.1.1 i ≤ c'.1.1 i := h.1 i
      omega
    obtain rfl : c' = c := Subtype.ext (Prod.ext (funext e) (funext fun i => by
      have := e i
      have := c.2 i
      have := c'.2 i
      omega))
    exact refl
  | succ n ih =>
    obtain ⟨i, -, hi⟩ : ∃ i ∈ Finset.univ, c'.1.1 i - c.1.1 i ≠ 0 :=
      Finset.exists_ne_zero_of_sum_ne_zero (by omega)
    -- the cable with one pair less along the `i`-th component
    obtain ⟨b, rfl, hcb⟩ : ∃ b : Multiplicity α, b.addPair i = c' ∧ c ≤ b := by
      have h₁ : ∀ j, c.1.1 j ≤ c'.1.1 j := h.1
      have h₂ : ∀ j, c.1.2 j ≤ c'.1.2 j := h.2
      have h₃ : ∀ j, (Pi.single i 1 : Fin m → ℕ) j ≤ c'.1.1 j - c.1.1 j := fun j => by
        rcases eq_or_ne j i with rfl | hj
        · rw [Pi.single_eq_same]; omega
        · rw [Pi.single_eq_of_ne hj]; omega
      refine ⟨⟨(c'.1.1 - Pi.single i 1, c'.1.2 - Pi.single i 1), fun j => ?_⟩,
        Subtype.ext (Prod.ext (funext fun j => ?_) (funext fun j => ?_)), fun j => ?_, fun j => ?_⟩
      all_goals
        have := c.2 j
        have := c'.2 j
        have := h₁ j
        have := h₂ j
        have := h₃ j
        simp only [Multiplicity.addPair, Lasagna.addPair, Pi.add_apply, Pi.sub_apply]
        omega
    refine step b i hcb (ih hcb ?_)
    have hj : ∀ j, (b.addPair i).1.1 j - c.1.1 j =
        (b.1.1 j - c.1.1 j) + (Pi.single i 1 : Fin m → ℕ) j := fun j => by
      have : c.1.1 j ≤ b.1.1 j := hcb.1 j
      simp only [Multiplicity.addPair, Lasagna.addPair, Pi.add_apply]
      omega
    simpa [hj, Finset.sum_add_distrib, Pi.single_apply] using hn

open scoped IsMulCommutative in
/-- **A functor on the multiplicities of a class** is given by its maps for one further pair of
parallels.  They may be chosen freely as long as they commute. -/
theorem existsUnique_directedSystem {R : Type*} [CommRing R] {U : Multiplicity α → Type*}
    [∀ k, AddCommGroup (U k)] [∀ k, Module R (U k)] (f : ∀ k i, U k →ₗ[R] U (k.addPair i))
    (hf : ∀ k i j v, DirectSum.of U _ (f (k.addPair i) j (f k i v)) =
      DirectSum.of U _ (f (k.addPair j) i (f k j v))) :
    ∃! φ : ∀ k k', k ≤ k' → U k →ₗ[R] U k',
      DirectedSystem U (fun k k' h => φ k k' h) ∧ ∀ k i h, φ k (k.addPair i) h = f k i := by
  classical
  -- the maps as commuting endomorphisms of the sum of all modules
  let F (i : Fin m) : Module.End R (⨁ k, U k) :=
    DirectSum.toModule R _ _ fun k => (DirectSum.lof R _ U (k.addPair i)).comp (f k i)
  have hF : ∀ i k v, F i (DirectSum.of U k v) = DirectSum.of U (k.addPair i) (f k i v) :=
    fun i k v => DirectSum.toModule_lof R k v
  have := Algebra.isMulCommutative_adjoin R (s := Set.range F) (by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    refine DirectSum.linearMap_ext R fun k => LinearMap.ext fun v => ?_
    change F i (F j (DirectSum.of U k v)) = F j (F i (DirectSum.of U k v))
    rw [hF, hF, hF, hF, hf])
  let G (i : Fin m) : Algebra.adjoin R (Set.range F) := ⟨F i, Algebra.subset_adjoin ⟨i, rfl⟩⟩
  let P (k k' : Multiplicity α) : Algebra.adjoin R (Set.range F) :=
    ∏ i, G i ^ (k'.1.1 i - k.1.1 i)
  have P_self : ∀ k, P k k = 1 := fun k => by simp [P]
  have P_mul : ∀ {k k' k'' : Multiplicity α}, k ≤ k' → k' ≤ k'' → P k k'' = P k' k'' * P k k' :=
    fun {k k' k''} h h' => by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have h₁ : k.1.1 i ≤ k'.1.1 i := h.1 i
      have h₂ : k'.1.1 i ≤ k''.1.1 i := h'.1 i
      rw [← pow_add]
      congr 1
      omega
  have P_addPair : ∀ k i, P k (k.addPair i) = G i := fun k i => by
    have e : ∀ j, (k.addPair i).1.1 j - k.1.1 j = if j = i then 1 else 0 := fun j => by
      simp [Multiplicity.addPair, Lasagna.addPair, Pi.single_apply]
    simp [P, e]
  have hP : ∀ k k' (h : k ≤ k'), ∃ g : U k →ₗ[R] U k', ∀ v,
      (P k k' : Module.End R (⨁ k, U k)) (DirectSum.of U k v) = DirectSum.of U k' (g v) :=
    fun k k' h => induction_addPair (P := fun k' _ => ∃ g : U k →ₗ[R] U k', ∀ v,
        (P k k' : Module.End R (⨁ k, U k)) (DirectSum.of U k v) = DirectSum.of U k' (g v))
      ⟨LinearMap.id, fun v => by rw [P_self]; rfl⟩
      (fun b i hb ⟨g, hg⟩ => ⟨f b i ∘ₗ g, fun v => by
        rw [P_mul hb (b.le_addPair i), P_addPair]
        exact (congrArg (F i) (hg v)).trans (hF i b (g v))⟩) h
  choose φ hφ using hP
  have inj : ∀ k, Function.Injective (DirectSum.of U k) := fun k => DirectSum.of_injective k
  refine existsUnique_of_exists_of_unique ⟨φ, ⟨fun k v => inj k ?_, fun k'' k' k h h' v =>
    inj k'' ?_⟩, fun k i h => LinearMap.ext fun v => inj _ ?_⟩ fun ψ χ ⟨hψ, hψ'⟩ ⟨hχ, hχ'⟩ =>
      funext fun k => funext fun k' => funext fun h => LinearMap.ext fun v => ?_
  · rw [← hφ, P_self]
    rfl
  · rw [← hφ, ← hφ, ← hφ k k'', P_mul h h']
    rfl
  · rw [← hφ, P_addPair]
    exact hF i k v
  · refine induction_addPair (P := fun k' h => ψ k k' h v = χ k k' h v)
      ((hψ.map_self v).trans (hχ.map_self v).symm) (fun b i hb e => ?_) h
    rw [← hψ.map_map hb (b.le_addPair i), ← hχ.map_map hb (b.le_addPair i), e, hψ', hχ']

end Multiplicity

end Lasagna
