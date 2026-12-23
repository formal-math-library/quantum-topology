/-
Operators that add a point to the finite sets which name a basis.
-/
import Mathlib.Algebra.CharZero.Defs
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-!
# Dots on a basis

A basis is named by the finite subsets of a finite set, and the operator of a point adds it to the
sets without it and kills the others.  Maps that commute with all operators but two, and before or
after which those two agree, are known up to a factor.

## Main results

* `FurtherNotions.exists_eq_smul_pair`: vectors on which two operators agree.
* `FurtherNotions.apply_of_exchange`: the map that exchanges two points.
* `FurtherNotions.exists_apply_of_pair`: the map that adds a pair.
-/

namespace FurtherNotions

variable {k V α : Type*} [Field k] [AddCommGroup V] [Module k V] [DecidableEq α]
  {X : α → Module.End k V} {b : Module.Basis (Finset α) k V}

/-- The exchange of a point of a set with one outside. -/
theorem map_swap_insert {x y : α} {t : Finset α} (hx : x ∉ t) (hy : y ∉ t) :
    (insert x t).map (Equiv.swap x y).toEmbedding = insert y t := by
  ext z
  rw [Finset.mem_map_equiv, Equiv.symm_swap, Finset.mem_insert, Finset.mem_insert]
  rcases eq_or_ne z x with rfl | hzx
  · simp [hx, hy, eq_comm]
  · rcases eq_or_ne z y with rfl | hzy
    · simp
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]
      simp [hzx, hzy]

/-- The exchange of two points which are both in a set or both outside. -/
theorem map_swap_of_iff {x y : α} {t : Finset α} (h : x ∈ t ↔ y ∈ t) :
    t.map (Equiv.swap x y).toEmbedding = t := by
  ext z
  rw [Finset.mem_map_equiv, Equiv.symm_swap]
  rcases eq_or_ne z x with rfl | hzx
  · rw [Equiv.swap_apply_left, h]
  · rcases eq_or_ne z y with rfl | hzy
    · rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne hzx hzy]

/-- The coordinates after an operator. -/
theorem repr_dot (hX : ∀ a s, X a (b s) = if a ∈ s then 0 else b (insert a s)) (a : α) (y : V)
    (t : Finset α) : b.repr (X a y) t = if a ∈ t then b.repr y (t.erase a) else 0 := by
  have h : b.coord t ∘ₗ X a = if a ∈ t then b.coord (t.erase a) else 0 := b.ext fun s => by
    rw [LinearMap.comp_apply, hX]
    by_cases hs : a ∈ s
    · have : s ≠ t.erase a := fun e => Finset.notMem_erase a t (e ▸ hs)
      split_ifs <;> simp [this]
    · rw [if_neg hs]
      by_cases ht : a ∈ t
      · have : insert a s = t ↔ s = t.erase a :=
          ⟨fun e => by rw [← e, Finset.erase_insert hs], fun e => by rw [e, Finset.insert_erase ht]⟩
        simp [ht, Finsupp.single_apply, this]
      · have : insert a s ≠ t := fun e => ht (e ▸ Finset.mem_insert_self a s)
        simp [ht, this]
  have := LinearMap.congr_fun h y
  split_ifs at this ⊢ <;> simpa using this

/-- **Vectors on which two operators agree**, among those of the single points. -/
theorem exists_eq_smul_pair (hX : ∀ a s, X a (b s) = if a ∈ s then 0 else b (insert a s)) {p q : α}
    (hpq : p ≠ q) {y : V} (hy : ∀ s, s.card ≠ 1 → b.repr y s = 0) (h : X q y = X p y) :
    ∃ μ : k, y = μ • (b {p} + b {q}) := by
  have hc := fun t => (repr_dot hX q y t).symm.trans
    ((congrArg (fun v => b.repr v t) h).trans (repr_dot hX p y t))
  have hq : b.repr y {q} = b.repr y {p} := by
    have := hc {p, q}
    simp only [Finset.mem_insert, Finset.mem_singleton, or_true, true_or, if_true] at this
    rw [Finset.erase_insert (by simpa using hpq), Finset.pair_comm,
      Finset.erase_insert (by simpa using hpq.symm)] at this
    exact this.symm
  refine ⟨b.repr y {p}, b.ext_elem fun s => ?_⟩
  simp only [map_smul, map_add, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply,
    Finsupp.single_apply, smul_eq_mul]
  by_cases hs : s.card = 1
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 hs
    simp only [Finset.singleton_inj]
    by_cases hap : p = a
    · subst hap
      simp [hpq.symm]
    · by_cases haq : q = a
      · subst haq
        simp [hpq, hq]
      · have := hc {p, a}
        simp only [Finset.mem_insert, Finset.mem_singleton, true_or, if_true, hpq.symm, haq,
          or_self, if_false] at this
        rw [Finset.erase_insert (by simpa using hap)] at this
        simp [hap, haq, ← this]
  · have hp : ({p} : Finset α) ≠ s := fun e => hs (by rw [← e, Finset.card_singleton])
    have hq' : ({q} : Finset α) ≠ s := fun e => hs (by rw [← e, Finset.card_singleton])
    simp [hy s hs, hp, hq']

/-- **The exchange of two points.** -/
theorem apply_of_exchange [CharZero k]
    (hX : ∀ a s, X a (b s) = if a ∈ s then 0 else b (insert a s)) {p q : α}
    (hpq : p ≠ q) {E : Module.End k V} (hin : E * X q = E * X p) (hout : X q * E = X p * E)
    (hold : ∀ a, a ≠ p → a ≠ q → E * X a = X a * E) (hsq : E * E = (2 : k) • E) (hE : E ≠ 0)
    (h0 : ∀ s, s.card ≠ 0 → b.repr (E (b ∅)) s = 0)
    (h1 : ∀ s, s.card ≠ 1 → b.repr (E (b {p})) s = 0) (s : Finset α) :
    E (b s) = if p ∈ s ↔ q ∈ s then 0 else b s + b (s.map (Equiv.swap p q).toEmbedding) := by
  have hadd : ∀ {a s}, a ∉ s → b (insert a s) = X a (b s) := fun h => by rw [hX, if_neg h]
  have hE0 : E (b ∅) = 0 := b.ext_elem fun s => by
    by_cases hs : s.card = 0
    · have h := congrArg (fun v => b.repr v {q}) (LinearMap.congr_fun hout (b ∅))
      simp only [Module.End.mul_apply, repr_dot hX, Finset.mem_singleton, if_true, hpq,
        if_false] at h
      rw [Finset.card_eq_zero.1 hs]
      simpa using h
    · simpa using h0 s hs
  obtain ⟨μ, hμ⟩ := exists_eq_smul_pair hX hpq h1 (LinearMap.congr_fun hout (b {p}))
  have hEq : E (b {q}) = E (b {p}) := by
    have h := LinearMap.congr_fun hin (b ∅)
    simpa [hX] using h
  have hEpq : E (b {p, q}) = 0 := by
    have h := LinearMap.congr_fun hin (b {q})
    simp only [Module.End.mul_apply, hX, Finset.mem_singleton, if_true, hpq, if_false,
      map_zero] at h
    exact h.symm
  have key : ∀ t : Finset α, p ∉ t → q ∉ t → E (b t) = 0 ∧
      E (b (insert p t)) = μ • (b (insert p t) + b (insert q t)) ∧
      E (b (insert q t)) = μ • (b (insert p t) + b (insert q t)) ∧
      E (b (insert p (insert q t))) = 0 := fun t => by
    induction t using Finset.induction_on with
    | empty => exact fun _ _ => ⟨hE0, hμ, hEq.trans hμ, hEpq⟩
    | insert a t ha ih =>
      intro hp hq
      simp only [Finset.mem_insert, not_or] at hp hq
      obtain ⟨i0, i1, i2, i3⟩ := ih hp.2 hq.2
      have hc : ∀ v, E (X a v) = X a (E v) :=
        LinearMap.congr_fun (hold a (Ne.symm hp.1) (Ne.symm hq.1))
      have hap : a ∉ insert p t := by simp [Ne.symm hp.1, ha]
      have haq : a ∉ insert q t := by simp [Ne.symm hq.1, ha]
      have hapq : a ∉ insert p (insert q t) := by simp [Ne.symm hp.1, Ne.symm hq.1, ha]
      rw [Finset.insert_comm q a, Finset.insert_comm p a, Finset.insert_comm p a, hadd ha, hadd hap,
        hadd haq, hadd hapq, hc, hc, hc, hc, i0, i1, i2, i3]
      simp
  have hfin : ∀ s : Finset α, E (b s) =
      μ • if p ∈ s ↔ q ∈ s then 0 else b s + b (s.map (Equiv.swap p q).toEmbedding) := fun s => by
    by_cases hp : p ∈ s <;> by_cases hq : q ∈ s
    · have h := (key ((s.erase p).erase q) (by simp) (by simp)).2.2.2
      rw [Finset.insert_erase (by simp [hpq.symm, hq]), Finset.insert_erase hp] at h
      simp [hp, hq, h]
    · have h := (key (s.erase p) (by simp) (by simp [hq])).2.1
      rw [← map_swap_insert (x := p) (y := q) (by simp) (by simp [hq]), Finset.insert_erase hp] at h
      simp [hp, hq, h]
    · have h := (key (s.erase q) (by simp [hp]) (by simp)).2.2.1
      rw [← map_swap_insert (x := q) (y := p) (by simp) (by simp [hp]), Finset.insert_erase hq,
        add_comm, Equiv.swap_comm] at h
      simp [hp, hq, h]
    · have h := (key s hp hq).1
      simp [hp, hq, h]
  have hμ0 : μ ≠ 0 := fun h => hE (b.ext fun s => by simp [hfin, h])
  have hμ1 : μ = 1 := by
    have h := LinearMap.congr_fun hsq (b {p})
    rw [Module.End.mul_apply, hμ, map_smul, map_add, hμ, hEq, hμ, LinearMap.smul_apply, hμ] at h
    have h' := congrArg (fun v => b.repr v {p}) h
    simp only [map_smul, map_add, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.add_apply,
      Finsupp.single_apply, Finset.singleton_inj, hpq.symm, if_true, if_false, add_zero,
      smul_eq_mul, mul_one] at h'
    exact mul_right_cancel₀ hμ0 (mul_left_cancel₀ (two_ne_zero' k) (by linear_combination h'))
  rw [hfin, hμ1, one_smul]

variable {V' α' : Type*} [AddCommGroup V'] [Module k V'] [DecidableEq α']
  {X' : α' → Module.End k V'} {b' : Module.Basis (Finset α') k V'}

/-- **The addition of a pair.** -/
theorem exists_apply_of_pair (hX : ∀ a s, X a (b s) = if a ∈ s then 0 else b (insert a s))
    (hX' : ∀ a s, X' a (b' s) = if a ∈ s then 0 else b' (insert a s)) {p q : α'} (hpq : p ≠ q)
    (f : α ↪ α') (hp : ∀ a, f a ≠ p) (hq : ∀ a, f a ≠ q) {β : V →ₗ[k] V'} (hβ : β ≠ 0)
    (hold : ∀ a, β ∘ₗ X a = X' (f a) ∘ₗ β) (hout : X' q ∘ₗ β = X' p ∘ₗ β)
    (h0 : ∀ s, s.card ≠ 1 → b'.repr (β (b ∅)) s = 0) :
    ∃ μ : k, μ ≠ 0 ∧ ∀ s, X' p (β (b s)) = μ • b' (insert p (insert q (s.map f))) := by
  obtain ⟨μ, hμ⟩ := exists_eq_smul_pair hX' hpq h0 (LinearMap.congr_fun hout (b ∅))
  have hps : ∀ s : Finset α, p ∉ s.map f := fun s h => by
    obtain ⟨a, -, e⟩ := Finset.mem_map.1 h
    exact hp a e
  have hqs : ∀ s : Finset α, q ∉ s.map f := fun s h => by
    obtain ⟨a, -, e⟩ := Finset.mem_map.1 h
    exact hq a e
  have key : ∀ s, β (b s) = μ • (b' (insert p (s.map f)) + b' (insert q (s.map f))) := fun s => by
    induction s using Finset.induction_on with
    | empty => exact hμ
    | insert a s ha ih =>
      have h1 : f a ∉ insert p (s.map f) := by simp [hp a, ha]
      have h2 : f a ∉ insert q (s.map f) := by simp [hq a, ha]
      have e1 := LinearMap.congr_fun (hold a) (b s)
      simp only [LinearMap.comp_apply, hX, if_neg ha, ih, map_smul, map_add, hX', if_neg h1,
        if_neg h2] at e1
      rw [e1, Finset.map_insert, Finset.insert_comm p, Finset.insert_comm q]
  refine ⟨μ, fun h => hβ (b.ext fun s => by simp [key, h]), fun s => ?_⟩
  rw [key, map_smul, map_add, hX', hX', if_pos (by simp), if_neg (by simp [hpq, hps]), zero_add]

end FurtherNotions
