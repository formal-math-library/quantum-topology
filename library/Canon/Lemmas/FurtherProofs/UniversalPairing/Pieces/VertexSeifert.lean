/-
Commensurators in the groups of bordered Seifert fibrations.
-/
import Canon.Lemmas.LowDimensionalTopology.SeifertBordered.Squares
import Canon.Lemmas.FurtherProofs.UniversalPairing.Pieces.VertexFreeProduct

/-!
# The fibre of a bordered Seifert group

Over a large base the commutators of squares do not all commute, and the fibre is normal.  If no
power of an element is a power of the fibre, then the squares of the elements that conjugate a
power of it to a power of it commute up to powers of the fibre, so their commutators commute.  So
the fibre is the only element, up to common powers, with a large commensurator.

## Main results

* `UniversalPairing.exists_not_commute_commutator_bordered`
* `UniversalPairing.commute_commutator_of_conj_zpow_bordered`
-/

open Monoid Monoid.CoprodI LowDimensionalTopology.SeifertBordered
open scoped commutatorElement

namespace UniversalPairing

/-- Two squares whose commutator is a reduced word that avoids a factor at both ends have
conjugates with a commutator that does not commute with it. -/
theorem exists_not_commute_of_neWord {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {i i' j : ι}
    (w : NeWord G i i') (hij : i ≠ j) (hi'j : i' ≠ j) {z : G j} (hz : z ≠ 1) {a b : CoprodI G}
    (h : ⁅a * a, b * b⁆ = w.prod) :
    ∃ c d : CoprodI G, ¬ Commute ⁅a * a, b * b⁆ ⁅c * c, d * d⁆ := by
  refine ⟨of z * a * (of z)⁻¹, of z * b * (of z)⁻¹, ?_⟩
  have := not_commute_neWord_conj w hij hi'j hz
  rw [← h] at this
  convert this using 1
  simp only [commutatorElement_def]
  group

variable {ε : Bool} {g r n m : ℕ} {α : Fin r → ℕ} {β : Fin r → ℤ}

/-- The free product of a large base has a factor of more than two elements and another one, or
three factors. -/
theorem exists_factors (hL : IsLarge ε g (m + 1) α) :
    (∃ x y, x ≠ y ∧ (factorOrder ε g m α x = 0 ∨ 3 ≤ factorOrder ε g m α x)) ∨
      ∃ x y z : Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit), x ≠ y ∧ x ≠ z ∧ y ≠ z := by
  have hnt : Nontrivial (Fin r ⊕ (Fin m ⊕ Fin g × cond ε Bool Unit)) := by
    have h1 := hL.sphere
    have h2 := hL.projective
    have h3 := hL.crosscap
    cases ε
    · have := h2 rfl
      have := h3 rfl
      change Nontrivial (Fin r ⊕ (Fin m ⊕ Fin g × Unit))
      rw [← Fintype.one_lt_card_iff_nontrivial]
      simp
      omega
    · have := h1 rfl
      change Nontrivial (Fin r ⊕ (Fin m ⊕ Fin g × Bool))
      rw [← Fintype.one_lt_card_iff_nontrivial]
      simp
      omega
  by_cases h : ∃ x, factorOrder ε g m α x = 0 ∨ 3 ≤ factorOrder ε g m α x
  · obtain ⟨x, hx⟩ := h
    obtain ⟨y, hy⟩ := exists_ne x
    exact Or.inl ⟨x, y, hy.symm, hx⟩
  · push Not at h
    have hm : m = 0 := by
      by_contra hm
      exact (h (.inr (.inl ⟨0, by omega⟩))).1 rfl
    have hg : g = 0 := by
      by_contra hg
      cases ε
      · exact (h (.inr (.inr (⟨0, by omega⟩, ())))).1 rfl
      · exact (h (.inr (.inr (⟨0, by omega⟩, true)))).1 rfl
    have hε : ε = true := by
      by_contra hε
      have := hL.crosscap (by simpa using hε)
      omega
    have h3 := hL.sphere hε hg
    have hr : 3 ≤ r := by
      by_contra hr
      obtain ⟨i, hi⟩ := hL.notTwoTwo hε hg (by omega) (by omega)
      exact absurd (h (.inl i)).2 (by simpa [factorOrder] using hi)
    exact Or.inr ⟨.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩, by simp, by simp,
      by simp⟩

/-- **The commutators of squares do not all commute** over a large bordered base. -/
theorem exists_not_commute_commutator_bordered (hL : IsLarge ε g n α) :
    ∃ a b c d : BorderedGroup ε g n α β, ¬ Commute ⁅a * a, b * b⁆ ⁅c * c, d * d⁆ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hL.bordered
  obtain ⟨ρ, hρ, -, -⟩ := exists_toFreeProduct ε g m α β
  suffices h : ∃ a b c d : FactorProduct ε g m α, ¬ Commute ⁅a * a, b * b⁆ ⁅c * c, d * d⁆ by
    obtain ⟨a, b, c, d, habcd⟩ := h
    obtain ⟨a', rfl⟩ := hρ a
    obtain ⟨b', rfl⟩ := hρ b
    obtain ⟨c', rfl⟩ := hρ c
    obtain ⟨d', rfl⟩ := hρ d
    exact ⟨a', b', c', d', fun h => habcd (by
      simpa only [map_mul, map_commutatorElement] using h.map ρ)⟩
  have hne : ∀ x, factorOrder ε g m α x ≠ 1 := by
    rintro (i | x)
    · have := hL.two_le i
      simp [factorOrder]
      omega
    · simp [factorOrder]
  let M := fun x => Multiplicative (ZMod (factorOrder ε g m α x))
  let u : ∀ x, M x := fun x => Multiplicative.ofAdd 1
  have hu : ∀ x, u x ≠ 1 := fun x => factorGen_ne_one (hne x)
  let U : ∀ x, NeWord M x x := fun x => NeWord.singleton (u x) (hu x)
  rcases exists_factors hL with ⟨x, y, hxy, hx⟩ | ⟨x, y, z, hxy, hxz, hyz⟩
  · let X : NeWord M x x := NeWord.singleton (u x * u x) (factorGen_mul_self_ne_one hx)
    let p : CoprodI M := of (u x)
    let q : CoprodI M := of (u y)
    obtain ⟨c, d, h⟩ := exists_not_commute_of_neWord (a := p) (b := p⁻¹ * q * p * q⁻¹ * p)
      (((((((((U x).append hxy (U y)).append hxy.symm X).append hxy (U y).inv).append hxy.symm
        X.inv).append hxy (U y)).append hxy.symm X.inv).append hxy (U y).inv).append hxy.symm (U x))
      hxy hxy (hu y) (by
        simp only [NeWord.append_prod, NeWord.inv_prod, NeWord.prod_singleton, map_mul, U, X,
          commutatorElement_def, p, q]
        group)
    exact ⟨_, _, c, d, h⟩
  · let p : CoprodI M := of (u x) * of (u y)
    let q : CoprodI M := of (u z)
    let W := ((U x).append hxy (U y)).append hxy.symm ((U x).append hxy (U y))
    obtain ⟨c, d, h⟩ := exists_not_commute_of_neWord (a := p) (b := q * p * q⁻¹)
      (((((((W.append hyz (U z)).append hxz.symm W).append hyz (U z).inv).append hyz.symm
        W.inv).append hxz (U z)).append hyz.symm W.inv).append hxz (U z).inv)
      hxy hyz.symm (hu y) (by
        simp only [NeWord.append_prod, NeWord.inv_prod, NeWord.prod_singleton, U, W,
          commutatorElement_def, p, q]
        group)
    exact ⟨_, _, c, d, h⟩

/-- **Commensurators in bordered Seifert groups.**  If no non-trivial power of an element is a
power of the fibre, then the commutators of the squares of the elements that conjugate a power of
it to a power of it commute. -/
theorem commute_commutator_of_conj_zpow_bordered (hn : 0 < n) {h : BorderedGroup ε g n α β}
    (hh : ∀ m k : ℤ, m ≠ 0 → h ^ m ≠ fibre ^ k) {S : Set (BorderedGroup ε g n α β)}
    (hS : ∀ a ∈ S, ∃ m k : ℤ, m ≠ 0 ∧ a * h ^ m * a⁻¹ = h ^ k) {a b c d : BorderedGroup ε g n α β}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S) :
    Commute ⁅a * a, b * b⁆ ⁅c * c, d * d⁆ := by
  classical
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨ρ, -, hker, -⟩ := exists_toFreeProduct ε g m α β
  have hu : ∀ k : ℤ, k ≠ 0 → ρ h ^ k ≠ 1 := fun k hk e => by
    rw [← map_zpow, ← MonoidHom.mem_ker, hker] at e
    obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 e
    exact hh k l hk hl.symm
  have key {a b} (ha : a ∈ S) (hb : b ∈ S) : ⁅a * a, b * b⁆ ∈ Subgroup.zpowers fibre := by
    obtain ⟨k, l, hk, e⟩ := hS a ha
    obtain ⟨k', l', hk', e'⟩ := hS b hb
    have h1 := congrArg ρ e
    have h2 := congrArg ρ e'
    simp only [map_mul, map_zpow, map_inv] at h1 h2
    have := commute_sq_of_conj_zpow_coprodI (fun _ a b => Commute.all a b) hu hk hk' h1 h2
    rw [← hker, MonoidHom.mem_ker, map_commutatorElement, map_mul, map_mul,
      commutatorElement_eq_one_iff_commute]
    exact this
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (key ha hb)
  obtain ⟨l, hl⟩ := Subgroup.mem_zpowers_iff.1 (key hc hd)
  rw [← hk, ← hl]
  exact (Commute.refl _).zpow_zpow k l

end UniversalPairing
