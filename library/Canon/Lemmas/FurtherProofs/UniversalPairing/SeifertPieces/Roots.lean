/-
The exceptional fibres of bordered Seifert groups.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.ConeOrders
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.CyclicWord
import Canon.Lemmas.FurtherProofs.UniversalPairing.SeifertPieces.Dihedral

/-!
# The exceptional fibres of a bordered Seifert group

The fibre and the generator of a cone are powers of one element, the exceptional fibre.  Modulo the
fibre the group is a free product of cyclic groups, so an element that has a power in common with
the fibre is itself a power of the fibre or a conjugate of a power of an exceptional fibre, and the
exceptional fibres are, up to conjugation and direction, the elements of this kind that generate
their own centraliser.

## Main definitions

* `UniversalPairing.IsConeRoot`: the exceptional fibre of a cone.

## Main results

* `UniversalPairing.exists_isConeRoot`: there is one.
* `UniversalPairing.IsConeRoot.eq_and_mem_zpowers`: exceptional fibres are not conjugate.
* `UniversalPairing.exists_conj_root`: elements that have a power in common with the fibre.
-/

open NormalSurfaces.SeifertClass LowDimensionalTopology.SeifertBordered Monoid

namespace UniversalPairing

variable {ε : Bool} {g q n : ℕ} {α : Fin q → ℕ} {β : Fin q → ℤ}

/-- **The exceptional fibre of a cone**: the fibre and the generator of the cone are its powers. -/
structure IsConeRoot (i : Fin q) (x : BorderedGroup ε g n α β) : Prop where
  /-- The fibre. -/
  pow_eq : x ^ α i = fibre
  /-- The generator of the cone. -/
  zpow_eq : x ^ (-β i) = coneElement i

/-- **Cones with coprime invariants have exceptional fibres.** -/
theorem exists_isConeRoot {i : Fin q} (h : IsCoprime (α i : ℤ) (β i)) :
    ∃ x : BorderedGroup ε g n α β, IsConeRoot i x := by
  obtain ⟨u, v, huv⟩ := h
  have hc : Commute (fibre : BorderedGroup ε g n α β) (coneElement i) := by
    have h := conj_fibre_bordered (coneElement i : BorderedGroup ε g n α β)
    rw [show sign (coneElement i : BorderedGroup ε g n α β) = 1 from (sign_of _).trans rfl,
      Units.val_one, zpow_one] at h
    exact (mul_inv_eq_iff_eq_mul.1 h).symm
  have hp : (coneElement i : BorderedGroup ε g n α β) ^ (α i : ℤ) = fibre ^ (-β i) := by
    rw [zpow_natCast, coneElement_pow]
  refine ⟨fibre ^ u * coneElement i ^ (-v), ?_, ?_⟩
  · rw [← zpow_natCast, (hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm (-v),
      zpow_mul (coneElement i), hp, ← zpow_mul, ← zpow_add,
      show u * α i + -β i * -v = 1 by linear_combination huv, zpow_one]
  · rw [(hc.zpow_zpow _ _).mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm u, zpow_mul fibre, ← hp,
      ← zpow_mul, ← zpow_add, show (α i : ℤ) * u + -v * -β i = 1 by linear_combination huv,
      zpow_one]

namespace IsConeRoot

variable {i j : Fin q} {x x' : BorderedGroup ε g n α β}

theorem fibre_mem (h : IsConeRoot i x) : fibre ∈ Subgroup.zpowers x :=
  ⟨α i, (zpow_natCast _ _).trans h.pow_eq⟩

/-- The factor of the cone contains the exceptional fibre. -/
theorem exists_map_eq {m : ℕ} {x : BorderedGroup ε g (m + 1) α β} (h : IsConeRoot i x)
    (hco : IsCoprime (α i : ℤ) (β i)) {ρ : BorderedGroup ε g (m + 1) α β →* FactorProduct ε g m α}
    (hker : ρ.ker = Subgroup.zpowers fibre)
    (hρ : ∀ x, ρ (PresentedGroup.of (some (factorGen x))) = factorUnit x) :
    ∃ a, ρ x = CoprodI.of (i := .inl i) a := by
  obtain ⟨u, v, huv⟩ := hco
  have h1 : x = (x ^ (-β i)) ^ (-v) * fibre ^ u := by
    rw [← h.pow_eq, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add,
      show -β i * -v + α i * u = 1 by linear_combination huv, zpow_one]
  refine ⟨.ofAdd 1 ^ (-v), ?_⟩
  have h2 : ρ fibre = 1 := MonoidHom.mem_ker.1 (hker ▸ Subgroup.mem_zpowers fibre)
  rw [h1, h.zpow_eq, map_mul, map_zpow, map_zpow, map_zpow, h2, one_zpow, mul_one]
  exact congrArg (· ^ (-v)) (hρ (.inl i))

/-- **Exceptional fibres are not conjugate**, and an element that conjugates a power of one that is
no power of the fibre to a power of it is a power of it. -/
theorem eq_and_mem_zpowers (hn : 0 < n) (h : IsConeRoot i x) (h' : IsConeRoot j x')
    (hi : IsCoprime (α i : ℤ) (β i)) (hj : IsCoprime (α j : ℤ) (β j)) {a b : ℤ}
    (ha : x ^ a ∉ Subgroup.zpowers fibre) {z : BorderedGroup ε g n α β}
    (hz : z * x ^ a * z⁻¹ = x' ^ b) : i = j ∧ z ∈ Subgroup.zpowers x := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ρ, -, hker, hρ⟩ := exists_toFreeProduct ε g m α β
  obtain ⟨c, hc⟩ := h.exists_map_eq hi hker hρ
  obtain ⟨d, hd⟩ := h'.exists_map_eq hj hker hρ
  have h1 := congrArg ρ hz
  rw [map_mul, map_mul, map_inv, map_zpow, map_zpow, hc, hd, ← map_zpow, ← map_zpow] at h1
  have h2 : c ^ a ≠ 1 := fun h2 => ha (by
    rw [← hker, MonoidHom.mem_ker, map_zpow, hc, ← map_zpow, h2, map_one])
  obtain ⟨h3, w, hw⟩ :=
    LowDimensionalTopology.FreeProduct.eq_and_mem_range_of_conj h2 h1
  refine ⟨Sum.inl.inj h3, ?_⟩
  obtain ⟨e, -, he⟩ := exists_zpow_factorUnit (.inl i) w
  have h4 : x ^ (-β i * -e) * z ∈ Subgroup.zpowers fibre := by
    rw [← hker, MonoidHom.mem_ker, zpow_mul, h.zpow_eq, map_mul, map_zpow, ← hw, he,
      show ρ (coneElement i) = factorUnit (.inl i) from hρ (.inl i), zpow_neg, inv_mul_cancel]
  exact (Subgroup.mul_mem_cancel_left _ (zpow_mem (Subgroup.mem_zpowers x) _)).1
    (Subgroup.zpowers_le.2 h.fibre_mem h4)

/-- The powers of an exceptional fibre that are powers of the fibre. -/
theorem zpow_mem_iff (hn : 0 < n) (h : IsConeRoot i x) {a : ℤ} :
    x ^ a ∈ Subgroup.zpowers fibre ↔ (α i : ℤ) ∣ a := by
  refine ⟨fun ha => ?_, fun ⟨b, hb⟩ => ⟨b, ?_⟩⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    obtain ⟨ρ, -, hker, hρ⟩ := exists_toFreeProduct ε g m α β
    rw [← orderOf_factorUnit_inl (ε := ε) (g := g) (m := m) (α := α) i,
      orderOf_dvd_iff_zpow_eq_one, ← hρ, ← map_zpow, ← MonoidHom.mem_ker, hker]
    change coneElement i ^ a ∈ _
    rw [← h.zpow_eq, ← zpow_mul, mul_comm, zpow_mul]
    exact zpow_mem ha _
  · rw [hb, zpow_mul, zpow_natCast, h.pow_eq]

/-- **Exceptional fibres generate their centralisers.** -/
theorem centralizer_eq (hn : 0 < n) (h : IsConeRoot i x) (hco : IsCoprime (α i : ℤ) (β i))
    (h2 : 2 ≤ α i) : Subgroup.centralizer {x} = Subgroup.zpowers x := by
  refine le_antisymm (fun y hy => ?_) (Subgroup.zpowers_le.2
    (Subgroup.mem_centralizer_singleton_iff.2 rfl))
  refine (h.eq_and_mem_zpowers hn h hco hco (a := 1) (b := 1) (fun h1 => ?_) ?_).2
  · have := Int.le_of_dvd one_pos ((h.zpow_mem_iff hn).1 h1)
    omega
  · rw [zpow_one, Subgroup.mem_centralizer_singleton_iff.1 hy, mul_inv_cancel_right]

end IsConeRoot

/-- **Elements that have a power in common with the fibre** are powers of the fibre or conjugates of
powers of exceptional fibres. -/
theorem exists_conj_root (hn : 0 < n) {x : Fin q → BorderedGroup ε g n α β}
    (hx : ∀ i, IsConeRoot i (x i)) {y : BorderedGroup ε g n α β} {k : ℤ} (hk : k ≠ 0)
    (hy : y ^ k ∈ Subgroup.zpowers fibre) :
    y ∈ Subgroup.zpowers fibre ∨ ∃ i z, ∃ e : ℤ, y = z * x i ^ e * z⁻¹ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ρ, hsurj, hker, hρ⟩ := exists_toFreeProduct ε g m α β
  have hfin : IsOfFinOrder (ρ y) := isOfFinOrder_iff_zpow_eq_one.2
    ⟨k, hk, by rwa [← map_zpow, ← MonoidHom.mem_ker, hker]⟩
  rcases isEmpty_or_nonempty (Fin q ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) with hE | hE
  · refine .inl (hker ▸ MonoidHom.mem_ker.2 ?_)
    exact CoprodI.induction_on (ρ y) rfl (fun i => hE.elim i) fun a b ha hb => by
      rw [ha, hb, mul_one]
  obtain ⟨i, a, u, hu⟩ := CoprodI.exists_conj_of_isOfFinOrder hfin
  obtain ⟨z, rfl⟩ := hsurj u
  rcases i with i | i
  · obtain ⟨e, -, he⟩ := exists_zpow_factorUnit (.inl i) a
    right
    have h1 : x i ^ (-β i * -e) * (z⁻¹ * y * z) ∈ Subgroup.zpowers fibre := by
      rw [← hker, MonoidHom.mem_ker, zpow_mul, (hx i).zpow_eq, map_mul, map_zpow, map_mul, map_mul,
        map_inv, hu, he, show ρ (coneElement i) = factorUnit (.inl i) from hρ (.inl i), zpow_neg]
      group
    obtain ⟨d, hd⟩ := (Subgroup.mul_mem_cancel_left _ (zpow_mem (Subgroup.mem_zpowers (x i)) _)).1
      (Subgroup.zpowers_le.2 (hx i).fibre_mem h1)
    exact ⟨i, z, d, by rw [show x i ^ d = _ from hd]; group⟩
  · left
    have ha : IsOfFinOrder a := by
      have h2 := (MulAut.conj (ρ z)⁻¹).toMonoidHom.isOfFinOrder hfin
      rw [hu] at h2
      simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply, inv_inv] at h2
      rw [show ∀ w : FactorProduct ε g m α, (ρ z)⁻¹ * (ρ z * w * (ρ z)⁻¹) * ρ z = w from
        fun w => by group] at h2
      exact (CoprodI.of_injective (M := fun x => Multiplicative
        (ZMod (factorOrder ε g m α x))) (Sum.inr i)).isOfFinOrder_iff.1 h2
    rw [← hker, MonoidHom.mem_ker, hu, show a = 1 from
      IsOfFinOrder.eq_one' (G := Multiplicative ℤ) ha, map_one, mul_one, mul_inv_cancel]

/-- **The elements that generate their own centraliser** and have a power in common with the fibre
are the conjugates of the exceptional fibres and of their inverses. -/
theorem exists_conj_root_of_centralizer_le (hL : IsLarge ε g n α)
    {x : Fin q → BorderedGroup ε g n α β} (hx : ∀ i, IsConeRoot i (x i))
    {y : BorderedGroup ε g n α β} {k : ℤ} (hk : k ≠ 0) (hy : y ^ k ∈ Subgroup.zpowers fibre)
    (hc : Subgroup.centralizer {y} ≤ Subgroup.zpowers y) :
    ∃ i z, ∃ e : ℤˣ, y = z * x i ^ (e : ℤ) * z⁻¹ := by
  have hα : ∀ i, α i ≠ 0 := fun i => by have := hL.two_le i; omega
  rcases exists_conj_root hL.bordered hx hk hy with h | ⟨i, z, e, rfl⟩
  · exfalso
    have h1 : periph (⟨0, hL.bordered⟩ : Fin n) ∈ Subgroup.zpowers y := hc (by
      obtain ⟨m, rfl⟩ := h
      exact Subgroup.mem_centralizer_singleton_iff.2 ((commute_periph_fibre _).zpow_right m).eq)
    obtain ⟨m, hm⟩ := Subgroup.zpowers_le.2 h h1
    have := (periph_fibre_zpow_eq_one hα (.inr hL) (j := ⟨0, hL.bordered⟩) (p := 1) (q := -m) (by
      rw [zpow_one, zpow_neg, ← show fibre ^ m = _ from hm, mul_inv_cancel])).1
    omega
  · have h1 : z * x i * z⁻¹ ∈ Subgroup.zpowers (z * x i ^ e * z⁻¹) := hc (by
      rw [Subgroup.mem_centralizer_singleton_iff, ← conj_zpow]
      exact ((Commute.refl _).zpow_right e).eq)
    obtain ⟨m, hm⟩ := h1
    replace hm : z * x i ^ (e * m) * z⁻¹ = z * x i * z⁻¹ := by rw [← hm, zpow_mul, ← conj_zpow]
    have h2 : x i ^ (e * m - 1) = 1 := by
      rw [zpow_sub_one, mul_left_cancel (mul_right_cancel hm), mul_inv_cancel]
    have h3 : e * m - 1 = 0 := fibre_zpow_eq_one hα hL.bordered (by
      rw [← (hx i).pow_eq, ← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, h2, one_zpow])
    obtain ⟨u, rfl⟩ := IsUnit.of_mul_eq_one m (by omega : e * m = 1)
    exact ⟨i, z, u, rfl⟩

end UniversalPairing
