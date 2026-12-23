/-
Exceptional fibres of two Seifert pieces that correspond in a common completion.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Roots
import Mathlib.Combinatorics.Hall.Basic

/-!
# Matched exceptional fibres

Let two bordered Seifert groups lie in one group, such as the completion of one of them, and let the
elements of each that generate their own centraliser and have a power in common with the fibre
correspond, up to conjugation.  Then the cones of the two groups are matched: corresponding cones
have the same multiplicity, and their exceptional fibres are conjugate in the large group, up to
their directions.

## Main definitions

* `UniversalPairing.IsExceptional`: the elements.

## Main results

* `UniversalPairing.exists_equiv_roots`: the cones are matched.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered Function

namespace UniversalPairing

/-- A bijection of two sets, each with two directions, that respects a relation of the sets gives a
bijection of the sets that respects it. -/
theorem exists_equiv_of_equiv_prod {ι κ : Type*} [Finite ι] [Finite κ] (E : ι × ℤˣ ≃ κ × ℤˣ)
    {r : ι → κ → Prop} (hr : ∀ a, r a.1 (E a).1) : ∃ τ : ι ≃ κ, ∀ i, r i (τ i) := by
  classical
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite κ
  have h2 : 0 < Fintype.card ℤˣ := Fintype.card_pos
  obtain ⟨f, hf, hfr⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).1 fun S => by
    refine Nat.le_of_mul_le_mul_right ?_ h2
    rw [← Finset.card_univ, ← Finset.card_product, ← Finset.card_product,
      ← Finset.card_map E.toEmbedding]
    refine Finset.card_le_card fun b hb => ?_
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.1 hb
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, a.1,
      (Finset.mem_product.1 ha).1, hr a⟩, Finset.mem_univ _⟩
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨hf, ?_⟩), hfr⟩
  refine Nat.eq_of_mul_eq_mul_right h2 ?_
  rw [← Fintype.card_prod, ← Fintype.card_prod, Fintype.card_congr E]

variable {ε ε' : Bool} {g g' q q' n n' : ℕ} {α : Fin q → ℕ} {α' : Fin q' → ℕ} {β : Fin q → ℤ}
  {β' : Fin q' → ℤ}

/-- **Exceptional elements** of a bordered Seifert group: they generate their own centraliser, and
have a power in common with the fibre. -/
structure IsExceptional (y : BorderedGroup ε g n α β) : Prop where
  /-- The element generates its centraliser. -/
  centralizer_le : Subgroup.centralizer {y} ≤ Subgroup.zpowers y
  /-- The power in common with the fibre. -/
  exists_zpow : ∃ k : ℤ, k ≠ 0 ∧ y ^ k ∈ Subgroup.zpowers fibre

namespace IsConeRoot

variable {i j : Fin q} {x : Fin q → BorderedGroup ε g n α β}

/-- Powers of an exceptional fibre that are equal have the same exponent. -/
theorem zpow_injective {i : Fin q} {x : BorderedGroup ε g n α β} (hL : IsLarge ε g n α)
    (h : IsConeRoot i x) : Injective fun k : ℤ => x ^ k := fun k l hkl => by
  have h1 : x ^ (k - l) = 1 := by rw [zpow_sub, show x ^ k = x ^ l from hkl, mul_inv_cancel]
  have hα : ∀ i, α i ≠ 0 := fun i => by have := hL.two_le i; omega
  exact sub_eq_zero.1 (fibre_zpow_eq_one hα hL.bordered (by
    rw [← h.pow_eq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, h1, one_zpow]))

theorem zpow_notMem (hL : IsLarge ε g n α) (h : IsConeRoot i (x i)) (s : ℤˣ) :
    x i ^ (s : ℤ) ∉ Subgroup.zpowers fibre := fun h1 => by
  have h2 := (h.zpow_mem_iff hL.bordered).1 h1
  have h3 := Int.isUnit_iff.1 (isUnit_of_dvd_unit h2 s.isUnit)
  have := hL.two_le i
  omega

/-- The exceptional fibres and their inverses are exceptional elements. -/
theorem isExceptional (hL : IsLarge ε g n α) (h : IsConeRoot i (x i))
    (hco : IsCoprime (α i : ℤ) (β i)) (s : ℤˣ) : IsExceptional (x i ^ (s : ℤ)) where
  centralizer_le := by
    refine le_of_eq ?_
    rcases Int.units_eq_one_or s with rfl | rfl
    · rw [Units.val_one, zpow_one, h.centralizer_eq hL.bordered hco (hL.two_le i)]
    · rw [Units.val_neg, Units.val_one, zpow_neg_one, Subgroup.zpowers_inv,
        ← h.centralizer_eq hL.bordered hco (hL.two_le i)]
      ext y
      simp only [Subgroup.mem_centralizer_singleton_iff]
      exact Commute.inv_right_iff
  exists_zpow := ⟨α i, by have := hL.two_le i; omega, by
    rw [← zpow_mul, mul_comm, zpow_mul, zpow_natCast, h.pow_eq]
    exact zpow_mem (Subgroup.mem_zpowers _) _⟩

/-- **The exceptional fibres and their inverses are not conjugate.** -/
theorem eq_and_eq (hL : IsLarge ε g n α) (hco : ∀ i, IsCoprime (α i : ℤ) (β i))
    (hx : ∀ i, IsConeRoot i (x i)) {s t : ℤˣ} {z : BorderedGroup ε g n α β}
    (hz : z * x i ^ (s : ℤ) * z⁻¹ = x j ^ (t : ℤ)) : i = j ∧ s = t := by
  obtain ⟨rfl, k, hk⟩ := (hx i).eq_and_mem_zpowers hL.bordered (hx j) (hco i) (hco j)
    ((hx i).zpow_notMem hL s) hz
  refine ⟨rfl, Units.ext ((hx i).zpow_injective hL ?_)⟩
  change x i ^ (s : ℤ) = x i ^ (t : ℤ)
  rw [← hz, ← show x i ^ k = z from hk, ((Commute.refl (x i)).zpow_zpow k s).eq,
    mul_inv_cancel_right]

end IsConeRoot

section Matched

variable {Γ : Type*} [Group Γ] {i : BorderedGroup ε g n α β →* Γ}
  {j : BorderedGroup ε' g' n' α' β' →* Γ} {p : Γ}

/-- Corresponding elements have corresponding powers in common with the fibre. -/
theorem zpow_mem_of_conj (hj : Injective j) {s : ℤˣ}
    (hs : j (fibre ^ (s : ℤ)) = p * i fibre * p⁻¹) {u : BorderedGroup ε g n α β}
    {u' : BorderedGroup ε' g' n' α' β'} (hu : j u' = p * i u * p⁻¹) {k : ℤ}
    (hk : u ^ k ∈ Subgroup.zpowers fibre) : u' ^ k ∈ Subgroup.zpowers fibre := by
  obtain ⟨m, hm⟩ := hk
  refine ⟨s * m, hj ?_⟩
  calc j (fibre ^ (s * m : ℤ)) = j (fibre ^ (s : ℤ)) ^ m := by rw [zpow_mul, map_zpow]
    _ = p * i (u ^ k) * p⁻¹ := by rw [hs, conj_zpow, ← map_zpow, ← show fibre ^ m = u ^ k from hm]
    _ = j (u' ^ k) := by rw [map_zpow j, hu, conj_zpow, map_zpow i]

/-- **The cones are matched** when the exceptional elements correspond up to conjugation.  The
elements `p` of the set `S` match the groups. -/
theorem exists_equiv_roots (hi : Injective i) (hj : Injective j) (hL : IsLarge ε g n α)
    (hL' : IsLarge ε' g' n' α') (hco : ∀ i, IsCoprime (α i : ℤ) (β i))
    (hco' : ∀ i, IsCoprime (α' i : ℤ) (β' i)) {x : Fin q → BorderedGroup ε g n α β}
    {x' : Fin q' → BorderedGroup ε' g' n' α' β'} (hx : ∀ i, IsConeRoot i (x i))
    (hx' : ∀ i, IsConeRoot i (x' i)) {S : Set Γ}
    (hS : ∀ p ∈ S, ∃ s : ℤˣ, j (fibre ^ (s : ℤ)) = p * i fibre * p⁻¹)
    {M : BorderedGroup ε g n α β → BorderedGroup ε' g' n' α' β' → Prop}
    (hM : ∀ {u u'}, M u u' → ∃ p ∈ S, j u' = p * i u * p⁻¹)
    (hconj : ∀ {u u'}, M u u' → ∀ z z', M (z * u * z⁻¹) (z' * u' * z'⁻¹))
    (hright : ∀ u, IsExceptional u → ∃ u', IsExceptional u' ∧ M u u')
    (hleft : ∀ u', IsExceptional u' → ∃ u, IsExceptional u ∧ M u u')
    (horbit : ∀ {u v w'}, M u w' → M v w' → ∃ z, z * u * z⁻¹ = v)
    (horbit' : ∀ {w u' v'}, M w u' → M w v' → ∃ z, z * u' * z⁻¹ = v') :
    ∃ τ : Fin q ≃ Fin q', ∀ l, α' (τ l) = α l ∧
      ∃ s : ℤˣ, ∃ p ∈ S, j (x' (τ l) ^ (s : ℤ)) = p * i (x l) * p⁻¹ := by
  -- the exceptional fibres with a direction correspond
  have h1 : ∀ a : Fin q × ℤˣ, ∃ b : Fin q' × ℤˣ, M (x a.1 ^ (a.2 : ℤ)) (x' b.1 ^ (b.2 : ℤ)) :=
    fun a => by
      obtain ⟨u', ⟨hc, k, hk, hu⟩, h⟩ := hright _ ((hx a.1).isExceptional hL (hco _) a.2)
      obtain ⟨l, z, e, rfl⟩ := exists_conj_root_of_centralizer_le hL' hx' hk hu hc
      refine ⟨(l, e), ?_⟩
      have := hconj h 1 z⁻¹
      simpa [mul_assoc] using this
  have h2 : ∀ b : Fin q' × ℤˣ, ∃ a : Fin q × ℤˣ, M (x a.1 ^ (a.2 : ℤ)) (x' b.1 ^ (b.2 : ℤ)) :=
    fun b => by
      obtain ⟨u, ⟨hc, k, hk, hu⟩, h⟩ := hleft _ ((hx' b.1).isExceptional hL' (hco' _) b.2)
      obtain ⟨l, z, e, rfl⟩ := exists_conj_root_of_centralizer_le hL hx hk hu hc
      refine ⟨(l, e), ?_⟩
      have := hconj h z⁻¹ 1
      simpa [mul_assoc] using this
  choose f hf using h1
  have h3 : Bijective f := by
    refine ⟨fun a b hab => ?_, fun b => ?_⟩
    · obtain ⟨z, hz⟩ := horbit (hf a) (hab ▸ hf b)
      obtain ⟨h4, h5⟩ := IsConeRoot.eq_and_eq hL hco hx hz
      exact Prod.ext h4 h5
    · obtain ⟨a, ha⟩ := h2 b
      obtain ⟨z, hz⟩ := horbit' (hf a) ha
      obtain ⟨h4, h5⟩ := IsConeRoot.eq_and_eq hL' hco' hx' hz
      exact ⟨a, Prod.ext h4 h5⟩
  obtain ⟨τ, hτ⟩ := exists_equiv_of_equiv_prod (Equiv.ofBijective f h3)
    (r := fun l l' => ∃ s : ℤˣ, ∃ p ∈ S, j (x' l' ^ (s : ℤ)) = p * i (x l) * p⁻¹) fun a => by
      obtain ⟨p, hp, h⟩ := hM (hf a)
      refine ⟨(f a).2 * a.2, p, hp, ?_⟩
      rw [Units.val_mul, zpow_mul, map_zpow, Equiv.ofBijective_apply, h, conj_zpow, ← map_zpow,
        ← zpow_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, zpow_one]
  refine ⟨τ, fun l => ⟨?_, hτ l⟩⟩
  obtain ⟨s, p, hp, h⟩ := hτ l
  obtain ⟨t, ht⟩ := hS p hp
  have hback : ∀ {u u'}, j u' = p * i u * p⁻¹ → i u = p⁻¹ * j u' * p⁻¹⁻¹ := fun {u u'} h => by
    rw [h]
    group
  have ht' : i (fibre ^ (t : ℤ)) = p⁻¹ * j fibre * p⁻¹⁻¹ := hback (by
    rw [map_zpow, ← conj_zpow, ← ht, ← map_zpow, ← zpow_mul, ← Units.val_mul, Int.units_mul_self,
      Units.val_one, zpow_one])
  refine Nat.dvd_antisymm (Int.natCast_dvd_natCast.1 ?_) (Int.natCast_dvd_natCast.1 ?_)
  · have h4 := zpow_mem_of_conj hj ht h (((hx l).zpow_mem_iff hL.bordered).2 dvd_rfl)
    rw [← zpow_mul, (hx' _).zpow_mem_iff hL'.bordered] at h4
    exact s.isUnit.dvd_mul_left.1 h4
  · refine ((hx l).zpow_mem_iff hL.bordered).1 (zpow_mem_of_conj hi ht' (hback h) ?_)
    rw [← zpow_mul, (hx' _).zpow_mem_iff hL'.bordered]
    exact dvd_mul_left _ _

end Matched

end UniversalPairing
