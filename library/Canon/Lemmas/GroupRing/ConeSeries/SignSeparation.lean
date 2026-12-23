import Canon.Lemmas.GroupRing.ConeSeries.Separation

/-!
# Series determined up to one sign by their rank one images

Where a series has a single term of least level, it has one on a whole open cone.  So two
non-zero series have non-zero images along a common level, and two series whose images agree up
to a sign along every level of an open cone agree up to a single sign.

* `GroupRing.eq_or_eq_neg_of_forall_mapSeries`: the statement.
-/

open Filter

namespace GroupRing

variable {L R : Type*} [AddCommGroup L]

/-- A single least term persists on an open cone. -/
theorem IsOpenCone.setOf_least_term [Zero R] {U : Set (L →+ ℤ)} {f : L → R} (hU : IsOpenCone U)
    (hf : ∀ φ ∈ U, IsFiniteBelow φ f) (g : L) :
    IsOpenCone {φ ∈ U | ∀ g', f g' ≠ 0 → g' ≠ g → φ g < φ g'} := by
  rintro φ ⟨hφ, hg⟩ ψ
  obtain ⟨N₀, hN₀⟩ := (hU φ hφ ψ).exists_forall_of_atTop
  obtain ⟨B, hB⟩ := (hf _ (hN₀ N₀ le_rfl)).exists_lower_bound
  refine eventually_atTop.2 ⟨N₀ + ((N₀ • φ + ψ) g - B).natAbs + 1, fun N hN => ?_⟩
  refine ⟨hN₀ N (by omega), fun g' hg' hne => ?_⟩
  have h1 : 1 ≤ φ g' - φ g := by have := hg g' hg' hne; omega
  have h2 := hB g' hg'
  simp only [AddMonoidHom.add_apply, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at h2 hN ⊢
  have h3 : (N₀ : ℤ) * φ g + ψ g - B < (N : ℤ) - N₀ := by omega
  nlinarith [mul_le_mul_of_nonneg_left h1 (show (0 : ℤ) ≤ (N : ℤ) - N₀ by omega)]

variable [Module.Free ℤ L] [Module.Finite ℤ L]

/-- Two series which are not zero have, along some level of the cone, images which are not
zero. -/
theorem exists_mapSeries_ne_zero_and [AddCommGroup R] {U : Set (L →+ ℤ)} {a b : L → R}
    (hU : IsOpenCone U) (hne : U.Nonempty) (ha : ∀ φ ∈ U, IsFiniteBelow φ a)
    (hb : ∀ φ ∈ U, IsFiniteBelow φ b) (ha₀ : a ≠ 0) (hb₀ : b ≠ 0) :
    ∃ φ ∈ U, mapSeries φ a ≠ 0 ∧ mapSeries φ b ≠ 0 := by
  obtain ⟨ga, hga⟩ := Function.ne_iff.1 ha₀
  obtain ⟨φ₀, hφ₀⟩ := hne
  obtain ⟨φ₁, hφ₁, g, hg, huniq⟩ := exists_unique_least_term hU ha hφ₀ hga
  have hmem : φ₁ ∈ {φ ∈ U | ∀ g', a g' ≠ 0 → g' ≠ g → φ g < φ g'} := ⟨hφ₁, huniq⟩
  obtain ⟨gb, hgb⟩ := Function.ne_iff.1 hb₀
  obtain ⟨φ, ⟨hφ, hleast⟩, g', hg', huniq'⟩ := exists_unique_least_term
    (hU.setOf_least_term ha g) (fun ψ hψ => hb ψ hψ.1) hmem hgb
  refine ⟨φ, hφ, fun h => hg ?_, fun h => hg' ?_⟩
  · rw [← mapSeries_eq_apply (π := φ) (f := a) (a₀ := g) fun x hx hxg => ?_, h, Pi.zero_apply]
    by_contra hne'
    exact (hleast x hx hne').ne hxg.symm
  · rw [← mapSeries_eq_apply (π := φ) (f := b) (a₀ := g') fun x hx hxg => ?_, h, Pi.zero_apply]
    by_contra hne'
    exact (huniq' x hx hne').ne hxg.symm

/-- **Series on an open cone are determined up to a sign by their rank one images up to
signs.** -/
theorem eq_or_eq_neg_of_forall_mapSeries [AddCommGroup R] {U : Set (L →+ ℤ)} {f f' : L → R}
    (hU : IsOpenCone U) (hne : U.Nonempty) (hf : ∀ φ ∈ U, IsFiniteBelow φ f)
    (hf' : ∀ φ ∈ U, IsFiniteBelow φ f')
    (h : ∀ φ ∈ U, mapSeries φ f = mapSeries φ f' ∨ mapSeries φ f = -mapSeries φ f') :
    f = f' ∨ f = -f' := by
  by_contra hcon
  push Not at hcon
  obtain ⟨φ, hφ, h1, h2⟩ := exists_mapSeries_ne_zero_and hU hne
    (fun φ hφ => (hf φ hφ).sub (hf' φ hφ)) (fun φ hφ => (hf φ hφ).add (hf' φ hφ))
    (sub_ne_zero.2 hcon.1) (fun h0 => hcon.2 (eq_neg_of_add_eq_zero_left h0))
  have hfin : ∀ {k : L → R}, IsFiniteBelow φ k → ∀ b,
      (Function.support k ∩ φ ⁻¹' {b}).Finite := fun hk b =>
    hk.finite_fibre_of_factor (ψ := id) b
  rcases h φ hφ with h' | h'
  · exact h1 (by rw [mapSeries_sub (hfin (hf φ hφ)) (hfin (hf' φ hφ)), h', sub_self])
  · exact h2 (by rw [mapSeries_add (hfin (hf φ hφ)) (hfin (hf' φ hφ)), h', neg_add_cancel])

end GroupRing
