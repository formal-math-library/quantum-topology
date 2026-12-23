/-
Isotropic systems all of whose triangles are equilateral: the grid.
-/
import Canon.Lemmas.LieSuper.Kac.IsotropicSystem

/-!
# The grid shape of an isotropic system

In an isotropic system in which three members that are pairwise not orthogonal always have equal
pairings, the non-zero pairings take two opposite values `s` and `-s`.  Members with pairing `s`
lie in a row, members with pairing `-s` in a column, and the system is a grid: its members are
the vectors `γ i k = p i + r k - x₀`, where the `p i` form the column and the `r k` the row of a
member `x₀`, with `(γ i k, γ j l) = s ([i = j] - [k = l])`.  This is the shape of the odd roots
`ε i - δ k` of `sl(m | n)`.

## Main statements

* `LieSuperalgebraB.IsIsotropicSystem.exists_grid`: the grid of an isotropic system whose
  triangles are equilateral.
-/

namespace LieSuperalgebraB

/-- A finite non-empty set is the set of values of an injective family indexed by some
`Fin (n + 1)`. -/
private theorem exists_fin_of_finite {α : Type*} {S : Set α} (hS : S.Finite) (hne : S.Nonempty) :
    ∃ (n : ℕ) (f : Fin (n + 1) → α), Function.Injective f ∧ ∀ v, v ∈ S ↔ ∃ i, v = f i := by
  classical
  have hcard : hS.toFinset.card ≠ 0 :=
    Finset.card_ne_zero.mpr (hS.toFinset_nonempty.mpr hne)
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hcard
  refine ⟨n, fun i => ((Finset.equivFinOfCardEq hn).symm i : α), fun i j hij => ?_, fun v => ?_⟩
  · exact (Finset.equivFinOfCardEq hn).symm.injective (Subtype.ext hij)
  · constructor
    · intro hv
      exact ⟨Finset.equivFinOfCardEq hn ⟨v, hS.mem_toFinset.mpr hv⟩, by simp⟩
    · rintro ⟨i, rfl⟩
      exact hS.mem_toFinset.mp ((Finset.equivFinOfCardEq hn).symm i).2

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V]

namespace IsIsotropicSystem

variable {B : LinearMap.BilinForm K V} {X : Set V} [CharZero K]

/-- In an isotropic system with equilateral triangles, having a given non-zero pairing is
transitive on distinct members. -/
private theorem form_eq_of_form_eq (h : IsIsotropicSystem B X)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, B x y ≠ 0 → B y z ≠ 0 → B x z ≠ 0 → B x y = B y z)
    {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (hxy : B x y ≠ 0)
    (hyz : B y z = B x y) (hne : x ≠ z) : B x z = B x y := by
  have e1 := h.symm y x
  have e2 := h.symm z x
  by_cases hxz : B x z = 0
  · have hc := (h.corner hy hx hz (by rwa [e1]) (by rwa [hyz]) hxz hne).1
    exact absurd (by grind) hxy
  · have ht := htri z hz x hx y hy (by rwa [e2]) hxy (by rw [h.symm z y, hyz]; exact hxy)
    rw [← ht, e2]

/-- In an isotropic system with equilateral triangles, two members with opposite non-zero
pairings with a member `x` are orthogonal, and complete a rectangle with `x`. -/
private theorem rect (h : IsIsotropicSystem B X)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, B x y ≠ 0 → B y z ≠ 0 → B x z ≠ 0 → B x y = B y z)
    {x y z : V} (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) {s : K} (hs : s ≠ 0) (hxy : B x y = s)
    (hxz : B x z = -s) : B y z = 0 ∧ y + z - x ∈ X := by
  have e1 := h.symm y x
  have hxy0 : B x y ≠ 0 := by rwa [hxy]
  have hxz0 : B x z ≠ 0 := by rw [hxz]; exact neg_ne_zero.mpr hs
  have hyz : B y z = 0 := by
    by_contra hyz
    have ht := htri y hy x hx z hz (by rwa [e1]) hxz0 hyz
    exact absurd (by grind) hs
  have hne : y ≠ z := by
    rintro rfl
    exact absurd (by grind) hs
  exact ⟨hyz, (h.corner hx hy hz hxy0 hxz0 hyz hne).2⟩

/-- **The grid.**  An isotropic system in which three members that are pairwise not orthogonal
always have equal pairings consists of vectors `γ i k` with
`γ i k + γ j l = γ i l + γ j k` and `(γ i k, γ j l) = s ([i = j] - [k = l])`; the scalar `s` is
not zero if the system has two members that are not orthogonal. -/
theorem exists_grid (h : IsIsotropicSystem B X) (hne : X.Nonempty)
    (htri : ∀ x ∈ X, ∀ y ∈ X, ∀ z ∈ X, B x y ≠ 0 → B y z ≠ 0 → B x z ≠ 0 → B x y = B y z) :
    ∃ (M N : ℕ) (γ : Fin (M + 1) → Fin (N + 1) → V) (s : K),
      (∀ i j k l, γ i k + γ j l = γ i l + γ j k) ∧
      (∀ i j k l, B (γ i k) (γ j l) =
        s * ((if i = j then 1 else 0) - (if k = l then 1 else 0))) ∧
      (∀ v, v ∈ X ↔ ∃ i k, v = γ i k) ∧ ((∃ x ∈ X, ∃ y ∈ X, B x y ≠ 0) → s ≠ 0) := by
  classical
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀₀ := h.isotropic x₀ hx₀
  by_cases hadj : ∃ x ∈ X, ∃ y ∈ X, B x y ≠ 0
  swap
  · -- no two members are paired: a single member
    have hX : X ⊆ {x₀} := h.connected {x₀} ⟨x₀, hx₀, rfl⟩
      fun x hx _ y hy hxy => absurd ⟨x, hx, y, hy, hxy⟩ hadj
    refine ⟨0, 0, fun _ _ => x₀, 0, fun _ _ _ _ => rfl, fun _ _ _ _ => ?_, fun v => ?_,
      fun hh => absurd hh hadj⟩
    · rw [hx₀₀, zero_mul]
    · exact ⟨fun hv => ⟨0, 0, hX hv⟩, by rintro ⟨_, _, rfl⟩; exact hx₀⟩
  obtain ⟨x₁, hx₁, y₁, hy₁, hs⟩ := hadj
  obtain ⟨s, hsdef⟩ : ∃ s : K, B x₁ y₁ = s := ⟨_, rfl⟩
  rw [hsdef] at hs
  -- the pairings at a member with a pairing `t ≠ 0` are `0`, `t`, `-t`
  have hloc : ∀ x ∈ X, ∀ y ∈ X, ∀ t : K, B x y = t → t ≠ 0 → ∀ u ∈ X,
      B x u = 0 ∨ B x u = t ∨ B x u = -t := by
    intro x hx y hy t hxy ht u hu
    by_cases hxu : B x u = 0
    · exact Or.inl hxu
    by_cases hyu : B y u = 0
    · by_cases hyu' : y = u
      · subst hyu'
        exact Or.inr (Or.inl hxy)
      · exact Or.inr (Or.inr (by
          rw [(h.corner hx hy hu (by rwa [hxy]) hxu hyu hyu').1, hxy]))
    · have ht' := htri y hy x hx u hu (by rw [h.symm, hxy]; exact ht) hxu hyu
      exact Or.inr (Or.inl (by rw [← ht', h.symm, hxy]))
  -- all pairings are `0`, `s`, `-s`
  have hval : ∀ x ∈ X, ∀ y ∈ X, B x y = 0 ∨ B x y = s ∨ B x y = -s := by
    have hS : X ⊆ {x | ∀ y ∈ X, B x y = 0 ∨ B x y = s ∨ B x y = -s} := by
      refine h.connected _ ⟨x₁, hx₁, fun y hy => hloc x₁ hx₁ y₁ hy₁ s hsdef hs y hy⟩ ?_
      intro x hx hxS y hy hxy u hu
      rcases hxS y hy with h0 | h1 | h1
      · exact absurd h0 hxy
      · exact hloc y hy x hx s (by rw [h.symm, h1]) hs u hu
      · rcases hloc y hy x hx (-s) (by rw [h.symm, h1]) (neg_ne_zero.mpr hs) u hu with
          h3 | h3 | h3
        · exact Or.inl h3
        · exact Or.inr (Or.inr h3)
        · exact Or.inr (Or.inl (by rw [h3, neg_neg]))
    exact fun x hx => hS hx
  -- the column and the row of `x₀`
  obtain ⟨M, P, hPinj, hP⟩ := exists_fin_of_finite
    (S := {p | p ∈ X ∧ (p = x₀ ∨ B x₀ p = -s)}) (h.finite.subset fun p hp => hp.1)
    ⟨x₀, hx₀, Or.inl rfl⟩
  obtain ⟨N, R, hRinj, hR⟩ := exists_fin_of_finite
    (S := {r | r ∈ X ∧ (r = x₀ ∨ B x₀ r = s)}) (h.finite.subset fun r hr => hr.1)
    ⟨x₀, hx₀, Or.inl rfl⟩
  have hPX : ∀ i, P i ∈ X := fun i => ((hP (P i)).mpr ⟨i, rfl⟩).1
  have hRX : ∀ k, R k ∈ X := fun k => ((hR (R k)).mpr ⟨k, rfl⟩).1
  have hP0 : ∀ i, B x₀ (P i) = if P i = x₀ then 0 else -s := by
    intro i
    by_cases hi : P i = x₀
    · rw [if_pos hi, hi, hx₀₀]
    · rw [if_neg hi]
      exact ((hP (P i)).mpr ⟨i, rfl⟩).2.resolve_left hi
  have hR0 : ∀ k, B x₀ (R k) = if R k = x₀ then 0 else s := by
    intro k
    by_cases hk : R k = x₀
    · rw [if_pos hk, hk, hx₀₀]
    · rw [if_neg hk]
      exact ((hR (R k)).mpr ⟨k, rfl⟩).2.resolve_left hk
  have hPP : ∀ i j, B (P i) (P j) = if i = j then 0 else -s := by
    intro i j
    by_cases hij : i = j
    · rw [if_pos hij, hij, h.isotropic _ (hPX j)]
    rw [if_neg hij]
    have hne : P i ≠ P j := fun hh => hij (hPinj hh)
    by_cases hi : P i = x₀
    · rw [hi, hP0 j, if_neg fun hh => hne (hi.trans hh.symm)]
    by_cases hj : P j = x₀
    · rw [hj, h.symm, hP0 i, if_neg hi]
    · have h1 : B (P i) x₀ = -s := by rw [h.symm, hP0 i, if_neg hi]
      have h2 : B x₀ (P j) = -s := by rw [hP0 j, if_neg hj]
      rw [h.form_eq_of_form_eq htri (hPX i) hx₀ (hPX j) (by rw [h1]; exact neg_ne_zero.mpr hs)
        (by rw [h2, h1]) hne, h1]
  have hRR : ∀ k l, B (R k) (R l) = if k = l then 0 else s := by
    intro k l
    by_cases hkl : k = l
    · rw [if_pos hkl, hkl, h.isotropic _ (hRX l)]
    rw [if_neg hkl]
    have hne : R k ≠ R l := fun hh => hkl (hRinj hh)
    by_cases hk : R k = x₀
    · rw [hk, hR0 l, if_neg fun hh => hne (hk.trans hh.symm)]
    by_cases hl : R l = x₀
    · rw [hl, h.symm, hR0 k, if_neg hk]
    · have h1 : B (R k) x₀ = s := by rw [h.symm, hR0 k, if_neg hk]
      have h2 : B x₀ (R l) = s := by rw [hR0 l, if_neg hl]
      rw [h.form_eq_of_form_eq htri (hRX k) hx₀ (hRX l) (by rwa [h1]) (by rw [h2, h1]) hne, h1]
  have hPR : ∀ i k, B (P i) (R k) =
      (if R k = x₀ then 0 else s) - (if P i = x₀ then 0 else s) := by
    intro i k
    by_cases hi : P i = x₀
    · rw [hi, hR0 k, if_pos rfl, sub_zero]
    by_cases hk : R k = x₀
    · rw [hk, h.symm, hP0 i, if_neg hi, if_pos rfl, if_neg hi, zero_sub]
    · rw [if_neg hi, if_neg hk, sub_self, h.symm]
      exact (h.rect htri hx₀ (hRX k) (hPX i) hs (by rw [hR0 k, if_neg hk])
        (by rw [hP0 i, if_neg hi])).1
  have hγX : ∀ i k, P i + R k - x₀ ∈ X := by
    intro i k
    by_cases hi : P i = x₀
    · rw [hi, add_sub_cancel_left]
      exact hRX k
    by_cases hk : R k = x₀
    · rw [hk, add_sub_cancel_right]
      exact hPX i
    · have hr := (h.rect htri hx₀ (hRX k) (hPX i) hs (by rw [hR0 k, if_neg hk])
        (by rw [hP0 i, if_neg hi])).2
      rwa [add_comm] at hr
  have hgram : ∀ i j k l, B (P i + R k - x₀) (P j + R l - x₀) =
      s * ((if i = j then 1 else 0) - (if k = l then 1 else 0)) := by
    intro i j k l
    have e1 : B (R k) (P j) = B (P j) (R k) := h.symm _ _
    have e2 : B (P i) x₀ = B x₀ (P i) := h.symm _ _
    have e3 : B (R k) x₀ = B x₀ (R k) := h.symm _ _
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, e1, e2, e3, hPP,
      hRR, hPR, hP0, hR0, hx₀₀]
    split_ifs <;> ring
  obtain ⟨i₀, hi₀⟩ := (hP x₀).mp ⟨hx₀, Or.inl rfl⟩
  obtain ⟨k₀, hk₀⟩ := (hR x₀).mp ⟨hx₀, Or.inl rfl⟩
  -- every member is in the grid
  have hsub : X ⊆ {v | ∃ i k, v = P i + R k - x₀} := by
    refine h.connected _ ⟨x₀, hx₀, i₀, k₀, by rw [← hi₀, ← hk₀, add_sub_cancel_right]⟩ ?_
    rintro w hw ⟨i, k, rfl⟩ u hu hwu
    have hwP : B (P i + R k - x₀) (P i) = if R k = x₀ then 0 else s := by
      have e1 : B (R k) (P i) = B (P i) (R k) := h.symm _ _
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, e1, hPP, hPR,
        hP0, if_true]
      split_ifs <;> ring
    have hwR : B (P i + R k - x₀) (R k) = if P i = x₀ then 0 else -s := by
      simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, hRR, hPR, hR0,
        if_true]
      split_ifs <;> ring
    rcases hval _ hw u hu with h0 | h1 | h1
    · exact absurd h0 hwu
    · -- `u` is in the row of `w`, which is the row of `P i`
      by_cases hup : u = P i
      · exact ⟨i, k₀, by rw [hup, ← hk₀, add_sub_cancel_right]⟩
      have hupv : B u (P i) = s := by
        by_cases hk : R k = x₀
        · rw [hk, add_sub_cancel_right] at h1
          rw [h.symm, h1]
        · rw [if_neg hk] at hwP
          rw [h.form_eq_of_form_eq htri hu hw (hPX i) (by rw [h.symm, h1]; exact hs)
            (by rw [hwP, h.symm, h1]) hup, h.symm, h1]
      by_cases hi : P i = x₀
      · obtain ⟨k', hk'⟩ := (hR u).mp ⟨hu, Or.inr (by rw [← hi, h.symm, hupv])⟩
        exact ⟨i, k', by rw [hi, ← hk', add_sub_cancel_left]⟩
      · have hr := h.rect htri (hPX i) hu hx₀ hs (by rw [h.symm, hupv])
          (by rw [h.symm, hP0 i, if_neg hi])
        have hrow : B x₀ (u + x₀ - P i) = s := by
          simp only [map_add, map_sub, hx₀₀, hP0 i, if_neg hi]
          rw [h.symm x₀ u, hr.1]
          ring
        obtain ⟨k', hk'⟩ := (hR _).mp ⟨hr.2, Or.inr hrow⟩
        exact ⟨i, k', by rw [← hk']; abel⟩
    · -- `u` is in the column of `w`, which is the column of `R k`
      by_cases hur : u = R k
      · exact ⟨i₀, k, by rw [hur, ← hi₀, add_sub_cancel_left]⟩
      have hurv : B u (R k) = -s := by
        by_cases hi : P i = x₀
        · rw [hi, add_sub_cancel_left] at h1
          rw [h.symm, h1]
        · rw [if_neg hi] at hwR
          rw [h.form_eq_of_form_eq htri hu hw (hRX k)
            (by rw [h.symm, h1]; exact neg_ne_zero.mpr hs) (by rw [hwR, h.symm, h1]) hur,
            h.symm, h1]
      by_cases hk : R k = x₀
      · obtain ⟨i', hi'⟩ := (hP u).mp ⟨hu, Or.inr (by rw [← hk, h.symm, hurv])⟩
        exact ⟨i', k, by rw [hk, ← hi', add_sub_cancel_right]⟩
      · have hr := h.rect htri (hRX k) hx₀ hu hs (by rw [h.symm, hR0 k, if_neg hk])
          (by rw [h.symm, hurv])
        have hcol : B x₀ (x₀ + u - R k) = -s := by
          simp only [map_add, map_sub, hx₀₀, hR0 k, if_neg hk, hr.1]
          ring
        obtain ⟨i', hi'⟩ := (hP _).mp ⟨hr.2, Or.inr hcol⟩
        exact ⟨i', k, by rw [← hi']; abel⟩
  refine ⟨M, N, fun i k => P i + R k - x₀, s, fun i j k l => ?_, hgram,
    fun v => ⟨fun hv => hsub hv, ?_⟩, fun _ => hs⟩
  · change P i + R k - x₀ + (P j + R l - x₀) = P i + R l - x₀ + (P j + R k - x₀)
    abel
  · rintro ⟨i, k, rfl⟩
    exact hγX i k

end IsIsotropicSystem

end LieSuperalgebraB
