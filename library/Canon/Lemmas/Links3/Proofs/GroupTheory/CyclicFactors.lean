/-
The finite cyclic factors of a free product are unique.
-/
import Canon.Lemmas.GroupTheory.FreeProductConjugate
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.FreeGroup.Basic

/-!
# The cyclic factors of a free product

Let a group be the free product of a free group and finite cyclic groups.  Then every element of
finite order is conjugate into a cyclic factor, and two such decompositions with the same free
factor have the same cyclic factors, up to conjugation and order.

## Main results

* `Published3.Links.CyclicFactors.exists_isConj_zpow`
* `Published3.Links.CyclicFactors.exists_perm`
-/

open Monoid Subgroup

namespace Published3.Links.CyclicFactors

variable {Q : Type} [Group Q] {n r : ℕ}

/-- The homomorphism from a cyclic group with a given value at the generator. -/
def ofPowEqOne {m : ℕ} (x : Q) (hx : x ^ m = 1) : Multiplicative (ZMod m) →* Q :=
  AddMonoidHom.toMultiplicativeLeft (ZMod.lift m ⟨zmultiplesHom (Additive Q) (.ofMul x), by
    simpa using congrArg Additive.ofMul hx⟩)

/-- The values of the homomorphism. -/
theorem ofPowEqOne_ofAdd {m : ℕ} (x : Q) (hx : x ^ m = 1) (k : ℤ) :
    ofPowEqOne x hx (.ofAdd (k : ZMod m)) = x ^ k := by
  show Additive.toMul (ZMod.lift m _ (k : ZMod m)) = _
  rw [ZMod.lift_coe]
  rfl

/-- The value at the generator. -/
theorem ofPowEqOne_one {m : ℕ} (x : Q) (hx : x ^ m = 1) : ofPowEqOne x hx (.ofAdd 1) = x := by
  simpa using ofPowEqOne_ofAdd x hx 1

section Conj

variable {f : FreeGroup (Fin n) →* Q} {c : Fin r → Q} {α : Fin r → ℕ} (hc : ∀ k, c k ^ α k = 1)
  (hgen : closure (Set.range f ∪ Set.range c) = ⊤)
  (hfree : ∀ (G : Type) [Group G] (φ : FreeGroup (Fin n) →* G) (C : Fin r → G),
    (∀ k, C k ^ α k = 1) → ∃ Φ : Q →* G, Φ.comp f = φ ∧ ∀ k, Φ (c k) = C k)
include hc hfree

/-- The cyclic groups have the orders `α k`. -/
theorem orderOf_eq (k : Fin r) : orderOf (c k) = α k := by
  classical
  refine Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one (hc k)) ?_
  obtain ⟨Φ, -, hΦ⟩ := hfree (Multiplicative (ZMod (α k))) 1
    (fun i => if i = k then .ofAdd 1 else 1) fun i => by
      split_ifs with h
      · rw [h, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
      · rw [one_pow]
  have h := orderOf_map_dvd Φ (c k)
  rwa [hΦ, if_pos rfl, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one] at h

omit hfree in
include hgen in
/-- The homomorphism that sends the letters and the generators of the cyclic groups to those of the
free product is an isomorphism. -/
theorem bijective_of_comp_eq
    {Φ : Q →* Coprod (FreeGroup (Fin n)) (CoprodI fun i => Multiplicative (ZMod (α i)))}
    (hf : Φ.comp f = Coprod.inl)
    (hΦ : ∀ i, Φ (c i) = Coprod.inr (CoprodI.of (i := i) (.ofAdd 1))) : Function.Bijective Φ := by
  let Θ : Coprod (FreeGroup (Fin n)) (CoprodI fun i => Multiplicative (ZMod (α i))) →* Q :=
    Coprod.lift f (CoprodI.lift fun i => ofPowEqOne (c i) (hc i))
  have h₁ : Θ.comp Φ = .id Q := MonoidHom.eq_of_eqOn_dense hgen (by
    rintro _ (⟨w, rfl⟩ | ⟨i, rfl⟩)
    · exact (congrArg Θ (DFunLike.congr_fun hf w)).trans (Coprod.lift_apply_inl _ _ w)
    · simp only [MonoidHom.comp_apply, hΦ, Θ, Coprod.lift_apply_inr, CoprodI.lift_of]
      exact ofPowEqOne_one _ (hc i))
  have h₂ : Φ.comp Θ = .id _ := by
    refine Coprod.hom_ext ?_ (CoprodI.ext_hom _ _ fun i => MonoidHom.ext fun a => ?_)
    · rw [MonoidHom.comp_assoc, Coprod.lift_comp_inl, hf, MonoidHom.id_comp]
    · obtain ⟨m, hm⟩ := ZMod.intCast_surjective a.toAdd
      obtain rfl : Multiplicative.ofAdd (m : ZMod (α i)) = a := hm ▸ ofAdd_toAdd a
      simp only [MonoidHom.comp_apply, Θ, Coprod.lift_apply_inr, CoprodI.lift_of,
        ofPowEqOne_ofAdd, map_zpow, hΦ, MonoidHom.id_apply]
      rw [← map_zpow, ← map_zpow, ← ofAdd_zsmul, zsmul_one]
  exact Function.bijective_iff_has_inverse.2
    ⟨Θ, DFunLike.congr_fun h₁, DFunLike.congr_fun h₂⟩

include hgen

/-- **Torsion in a free product** of a free group and finite cyclic groups is conjugate into the
cyclic groups. -/
theorem exists_isConj_zpow {x : Q} (hx : IsOfFinOrder x) (hx1 : x ≠ 1) :
    ∃ (k : Fin r) (m : ℤ), IsConj (c k ^ m) x := by
  classical
  let β : Fin r ⊕ Fin n → ℕ := Sum.elim α 0
  let y : Fin r ⊕ Fin n → Q := Sum.elim c fun i => f (.of i)
  have hy : ∀ i, y i ^ β i = 1 := by rintro (k | i) <;> simp [y, β, hc]
  let θ : CoprodI (fun i => Multiplicative (ZMod (β i))) →* Q :=
    CoprodI.lift fun i => ofPowEqOne (y i) (hy i)
  obtain ⟨ψ, hψf, hψc⟩ := hfree (CoprodI fun i => Multiplicative (ZMod (β i)))
    (FreeGroup.lift fun i => CoprodI.of (i := Sum.inr i) (.ofAdd 1))
    (fun k => CoprodI.of (i := Sum.inl k) (.ofAdd 1)) fun k => by
      rw [← map_pow, ← ofAdd_nsmul, nsmul_eq_mul, mul_one]
      exact (congrArg (fun a : ZMod (α k) => CoprodI.of (M := fun i => Multiplicative (ZMod (β i)))
        (i := .inl k) (.ofAdd a)) (ZMod.natCast_self _)).trans (map_one _)
  have hθψ : ∀ z, θ (ψ z) = z := by
    refine DFunLike.congr_fun (f := θ.comp ψ) (g := .id Q)
      (MonoidHom.eq_of_eqOn_dense hgen ?_)
    have hf : (θ.comp ψ).comp f = f := FreeGroup.ext_hom _ _ fun i => by
      rw [MonoidHom.comp_assoc, hψf]
      simp only [MonoidHom.comp_apply, FreeGroup.lift_apply_of, θ, CoprodI.lift_of]
      exact ofPowEqOne_one _ (hy (.inr i))
    rintro _ (⟨w, rfl⟩ | ⟨k, rfl⟩)
    · exact DFunLike.congr_fun hf w
    · simp only [MonoidHom.comp_apply, hψc, θ, CoprodI.lift_of]
      exact ofPowEqOne_one _ (hy (.inl k))
  rcases isEmpty_or_nonempty (Fin r ⊕ Fin n) with he | _
  · refine absurd ?_ hx1
    rw [← hθψ x, show θ = 1 from CoprodI.ext_hom _ _ fun i => he.elim i]
    rfl
  obtain ⟨i, a, u, hu⟩ := CoprodI.exists_conj_of_isOfFinOrder (ψ.isOfFinOrder hx)
  obtain ⟨m, hm⟩ := ZMod.intCast_surjective a.toAdd
  have ha : θ (CoprodI.of a) = y i ^ m := by
    simp only [θ, CoprodI.lift_of]
    rw [← ofAdd_toAdd a, ← hm, ofPowEqOne_ofAdd]
  have key : x = θ u * y i ^ m * (θ u)⁻¹ := by
    rw [← hθψ x, hu, map_mul, map_mul, map_inv, ha]
  rcases i with k | i
  · exact ⟨k, m, isConj_iff.2 ⟨θ u, key.symm⟩⟩
  · -- a free generator has infinite order
    have hfin : IsOfFinOrder a := by
      have h := ψ.isOfFinOrder hx
      rw [hu] at h
      obtain ⟨l, hl, h⟩ := isOfFinOrder_iff_pow_eq_one.1 h
      rw [conj_pow, conj_eq_one_iff, ← map_pow] at h
      exact isOfFinOrder_iff_pow_eq_one.2
        ⟨l, hl, CoprodI.of_injective (M := fun i => Multiplicative (ZMod (β i))) _
          (h.trans (map_one _).symm)⟩
    obtain ⟨l, hl, h⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
    have h0 : (l : ℤ) * m = 0 := by
      have := congrArg Multiplicative.toAdd h
      rw [toAdd_pow, ← hm, toAdd_one, nsmul_eq_mul] at this
      exact this
    have hm0 : m = 0 := (mul_eq_zero.1 h0).resolve_left (by exact_mod_cast hl.ne')
    exact absurd (by rw [key, hm0]; simp) hx1

end Conj

/-- **The cyclic factors are unique.** Let a group be the free product of a free group and finite
cyclic groups in two ways, with the same free factor, and let the groups of the second way be not
trivial.  Up to order and conjugation the generators of the cyclic groups of one way are generators
of those of the other. -/
theorem exists_perm {n' : ℕ} {f : FreeGroup (Fin n) →* Q} {c : Fin r → Q} {α : Fin r → ℕ}
    (hc : ∀ k, c k ^ α k = 1) (hgen : closure (Set.range f ∪ Set.range c) = ⊤)
    (hfree : ∀ (G : Type) [Group G] (φ : FreeGroup (Fin n) →* G) (C : Fin r → G),
      (∀ k, C k ^ α k = 1) → ∃ Φ : Q →* G, Φ.comp f = φ ∧ ∀ k, Φ (c k) = C k)
    {f' : FreeGroup (Fin n') →* Q} {c' : Fin r → Q} {α' : Fin r → ℕ}
    (hc' : ∀ k, c' k ^ α' k = 1) (hgen' : closure (Set.range f' ∪ Set.range c') = ⊤)
    (hfree' : ∀ (G : Type) [Group G] (φ : FreeGroup (Fin n') →* G) (C : Fin r → G),
      (∀ k, C k ^ α' k = 1) → ∃ Φ : Q →* G, Φ.comp f' = φ ∧ ∀ k, Φ (c' k) = C k)
    (hf : f.range = f'.range) (hα : ∀ k, 0 < α k) (hα' : ∀ k, 2 ≤ α' k) :
    ∃ σ : Equiv.Perm (Fin r), ∀ i, α' (σ i) = α i ∧
      ∃ m : ℤ, IsUnit (m : ZMod (α i)) ∧ IsConj (c' (σ i)) (c i ^ m) := by
  classical
  -- the homomorphisms onto the cyclic groups of the second way
  have hχ : ∀ k, ∃ Φ : Q →* Multiplicative (ZMod (α' k)), (∀ w, Φ (f w) = 1) ∧
      Φ (c' k) = .ofAdd 1 ∧ ∀ i, i ≠ k → Φ (c' i) = 1 := fun k => by
    obtain ⟨Φ, h₁, h₂⟩ := hfree' (Multiplicative (ZMod (α' k))) 1
      (fun i => if i = k then .ofAdd 1 else 1) fun i => by
        split_ifs with h
        · rw [h, ← ofAdd_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul, ofAdd_zero]
        · rw [one_pow]
    refine ⟨Φ, fun w => ?_, by simp [h₂], fun i hi => by simp [h₂, hi]⟩
    obtain ⟨w', hw'⟩ : f w ∈ f'.range := hf ▸ ⟨w, rfl⟩
    rw [← hw', ← MonoidHom.comp_apply, h₁, MonoidHom.one_apply]
  choose χ hχf hχc hχi using hχ
  have hone : ∀ k, Multiplicative.ofAdd (1 : ZMod (α' k)) ≠ 1 := fun k h => by
    have : Fact (1 < α' k) := ⟨hα' k⟩
    exact one_ne_zero (α := ZMod (α' k)) (Multiplicative.ofAdd.injective h)
  -- each of them is not trivial at one generator of the first way
  have hs : ∀ k, ∃ i, χ k (c i) ≠ 1 := fun k => by
    by_contra! h
    have : χ k = 1 := MonoidHom.eq_of_eqOn_dense hgen (by
      rintro _ (⟨w, rfl⟩ | ⟨i, rfl⟩)
      exacts [hχf k w, h i])
    exact hone k (by rw [← hχc, this, MonoidHom.one_apply])
  choose s hs using hs
  have hconj : ∀ k, ∃ m : ℤ, IsConj (c' k ^ m) (c (s k)) := fun k => by
    obtain ⟨i, m, h⟩ := exists_isConj_zpow hc' hgen' hfree'
      (isOfFinOrder_iff_pow_eq_one.2 ⟨_, hα (s k), hc _⟩)
      (fun h => hs k (by rw [h, map_one]))
    obtain rfl : i = k := by
      by_contra hi
      have := (χ k).map_isConj h
      rw [map_zpow, hχi k i hi, one_zpow] at this
      exact hs k (isConj_one_right.1 this)
    exact ⟨m, h⟩
  have hne : ∀ k k', k' ≠ k → χ k (c (s k')) = 1 := fun k k' hk => by
    obtain ⟨m, h⟩ := hconj k'
    have := (χ k).map_isConj h
    rwa [map_zpow, hχi k k' hk, one_zpow, isConj_one_right] at this
  have hbij : Function.Bijective s := Finite.injective_iff_bijective.1 fun k k' h => by
    by_contra hk
    exact hs k (h ▸ hne k k' (Ne.symm hk))
  refine ⟨(Equiv.ofBijective s hbij).symm, fun i => ?_⟩
  obtain ⟨k, rfl⟩ := hbij.2 i
  rw [Equiv.ofBijective_symm_apply_apply s hbij k]
  obtain ⟨m, hm⟩ := hconj k
  -- so that generator goes to a generator
  obtain ⟨l, hl⟩ : Multiplicative.ofAdd 1 ∈ zpowers (χ k (c (s k))) := by
    rw [← hχc]
    refine show c' k ∈ (zpowers (χ k (c (s k)))).comap (χ k) from ?_
    refine (closure_le _).2 ?_ (hgen ▸ mem_top (c' k))
    rintro _ (⟨w, rfl⟩ | ⟨i, rfl⟩)
    · exact mem_comap.2 (hχf k w ▸ one_mem _)
    · obtain ⟨k', rfl⟩ := hbij.2 i
      by_cases hk : k' = k
      · exact hk ▸ mem_zpowers _
      · exact mem_comap.2 (hne k k' hk ▸ one_mem _)
  have hml : ((m * l : ℤ) : ZMod (α' k)) = 1 := by
    have h := isConj_iff_eq.1 ((χ k).map_isConj hm)
    rw [map_zpow, hχc] at h
    simp only [← h, ← ofAdd_zsmul] at hl
    have := Multiplicative.ofAdd.injective hl
    simpa [mul_comm] using this
  obtain ⟨g, hg⟩ := isConj_iff.1 hm
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (m * l) _).1 (by rw [hml, Int.cast_one])
  have hgl : g * c' k * g⁻¹ = c (s k) ^ l := by
    rw [← hg, conj_zpow, ← zpow_mul, eq_add_of_sub_eq' ht, zpow_add, zpow_mul, zpow_natCast, hc',
      one_zpow, zpow_one, mul_one]
  have hord : α' k = α (s k) := by
    rw [← orderOf_eq hc' hfree', ← orderOf_eq hc hfree]
    refine Nat.dvd_antisymm ?_ ?_
    · refine orderOf_dvd_of_pow_eq_one (conj_eq_one_iff (a := g).1 ?_)
      rw [← conj_pow, hgl, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
        pow_orderOf_eq_one, one_zpow]
    · refine orderOf_dvd_of_pow_eq_one ?_
      rw [← hg, conj_pow, conj_eq_one_iff, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul,
        zpow_natCast, pow_orderOf_eq_one, one_zpow]
  refine ⟨hord, l, ?_, isConj_iff.2 ⟨g, hgl⟩⟩
  rw [← hord]
  exact IsUnit.of_mul_eq_one (m : ZMod (α' k)) (by rw [← hml]; push_cast; ring)

end Published3.Links.CyclicFactors
