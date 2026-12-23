import Canon.Lemmas.KnotFloer.PlusCone.ReducedEuler
import Canon.Published3.HeegaardFloer.ReducedEuler

/-!
# The reduced Euler characteristic of a plus module

In the proofs `HasReducedEuler P χ` reads the reduced Euler characteristic `χ` of a graded module
over `F₂[U]` from the alternating sums of the dimensions of its pieces, less the number of degrees
of the tower. Officially `reducedEuler P d` is the Euler characteristic of the quotient by the
tower. They agree for the modules with finite pieces and a single tower, such as the Floer homology
`HF⁺` of a rational homology sphere.

## Main result

* `Published3.Links.ReducedEuler.hasReducedEuler_iff`
-/

open Polynomial KnotFloer.PlusCone KnotFloer.SurgeryFormula

namespace Published3.Links.ReducedEuler

variable {V : Type*} [AddCommGroup V] [Module (ZMod 2)[X] V] {P : ℤ → AddSubgroup V}

/-- The tower consists of the elements that are divisible by every power of `U`. -/
theorem mem_towerPart_iff {v : V} :
    v ∈ towerPart (ZMod 2) V ↔ ∀ N : ℕ, ∃ g, (X ^ N : (ZMod 2)[X]) • g = v := by
  simp [towerPart]

/-- The powers of `U` lower the degree. -/
theorem pow_smul_mem (hP : IsPlusType P) (N : ℕ) {k : ℤ} {v : V} (hv : v ∈ P k) :
    (X ^ N : (ZMod 2)[X]) • v ∈ P (k - 2 * N) := by
  induction N with
  | zero => simpa using hv
  | succ N ih =>
    have h := hP.X_smul_mem _ _ ih
    rw [smul_smul, ← pow_succ'] at h
    convert h using 2
    push_cast
    ring

/-- An element of degree `k` that is divisible by `U ^ N` is `U ^ N` times an element of degree
`k + 2 N`. -/
theorem exists_mem_pow_smul_eq (hP : IsPlusType P) {N : ℕ} {k : ℤ} {g : V}
    (hg : (X ^ N : (ZMod 2)[X]) • g ∈ P k) :
    ∃ g' ∈ P (k + 2 * N), (X ^ N : (ZMod 2)[X]) • g' = (X ^ N : (ZMod 2)[X]) • g := by
  classical
  let := hP.isInternal.chooseDecomposition
  have key : ∀ g : V, (DirectSum.decompose P ((X ^ N : (ZMod 2)[X]) • g) k : V) =
      (X ^ N : (ZMod 2)[X]) • (DirectSum.decompose P g (k + 2 * N) : V) := fun g => by
    induction g using DirectSum.Decomposition.inductionOn P with
    | zero => simp
    | @homogeneous i v =>
      have hv := pow_smul_mem hP N v.2
      by_cases hi : i = k + 2 * N
      · subst hi
        rw [add_sub_cancel_right] at hv
        rw [DirectSum.decompose_of_mem_same P hv, DirectSum.decompose_of_mem_same P v.2]
      · rw [DirectSum.decompose_of_mem_ne P hv (by omega), DirectSum.decompose_of_mem_ne P v.2 hi,
          smul_zero]
    | add v w hv hw => simp [DirectSum.decompose_add, smul_add, hv, hw]
  exact ⟨_, SetLike.coe_mem _, by rw [← key, DirectSum.decompose_of_mem_same P hg]⟩

/-- The degrees of the tower go up in steps of two. -/
theorem add_two_mem_towerDegrees {k : ℤ} (h : k ∈ towerDegrees (ZMod 2) P) :
    k + 2 ∈ towerDegrees (ZMod 2) P := fun N => by
  obtain ⟨g, hg, hne⟩ := h (N + 1)
  refine ⟨g, by convert hg using 2; push_cast; ring, fun h0 => hne ?_⟩
  rw [pow_succ', mul_smul, h0, smul_zero]

section

variable {r ℓ : ℤ} (hℓ : ∀ k ≥ ℓ, Nat.card (P k) = if Even (k - r) then 2 else 1)

include hℓ

omit [Module (ZMod 2)[X] V] in
/-- In high degrees there is at most one non-zero element, and only in every second degree. -/
theorem eq_of_ne_zero {k : ℤ} (hk : ℓ ≤ k) {a b : V} (ha : a ∈ P k) (hb : b ∈ P k) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) : a = b ∧ Even (k - r) := by
  have h := hℓ k hk
  split_ifs at h with he
  · obtain ⟨c, -, hc⟩ := (Nat.card_eq_two_iff' (0 : P k)).1 h
    have h1 := hc ⟨a, ha⟩ fun e => ha0 (congrArg Subtype.val e)
    have h2 := hc ⟨b, hb⟩ fun e => hb0 (congrArg Subtype.val e)
    exact ⟨congrArg Subtype.val (h1.trans h2.symm), he⟩
  · have := (Nat.card_eq_one_iff_unique.1 h).1
    exact absurd (congrArg Subtype.val (Subsingleton.elim (⟨a, ha⟩ : P k) 0)) ha0

/-- The tower has the parity of `r`. -/
theorem even_of_mem_towerDegrees {k : ℤ} (h : k ∈ towerDegrees (ZMod 2) P) : Even (k - r) := by
  obtain ⟨g, hg, hne⟩ := h (ℓ - k).toNat
  have hg0 : g ≠ 0 := fun h0 => hne (by rw [h0, smul_zero])
  have := (eq_of_ne_zero hℓ (by omega) hg hg hg0 hg0).2
  rw [add_sub_right_comm, Int.even_add] at this
  exact this.2 (even_two_mul _)

/-- The tower has two elements in its degrees and one in the others. -/
theorem card_tower (hP : IsPlusType P) (k : ℤ) [Decidable (k ∈ towerDegrees (ZMod 2) P)] :
    Nat.card {x : P k // (x : V) ∈ towerPart (ZMod 2) V} =
      if k ∈ towerDegrees (ZMod 2) P then 2 else 1 := by
  have hlift : ∀ x : P k, (x : V) ∈ towerPart (ZMod 2) V → ∀ N : ℕ, ∃ g ∈ P (k + 2 * N),
      (X ^ N : (ZMod 2)[X]) • g = (x : V) := fun x hx N => by
    obtain ⟨g, hg⟩ := mem_towerPart_iff.1 hx N
    obtain ⟨g', hg', h⟩ := exists_mem_pow_smul_eq hP (N := N) (k := k) (g := g)
      (by rw [hg]; exact x.2)
    exact ⟨g', hg', h.trans hg⟩
  split_ifs with h
  · set N₀ := (ℓ - k).toNat
    have hN₀ : ℓ ≤ k + 2 * N₀ := by omega
    obtain ⟨g₀, hg₀, hne⟩ := h N₀
    have hg₀0 : g₀ ≠ 0 := fun h0 => hne (by rw [h0, smul_zero])
    have hmem : (X ^ N₀ : (ZMod 2)[X]) • g₀ ∈ towerPart (ZMod 2) V :=
      mem_towerPart_iff.2 fun N => by
      obtain ⟨g, hg, hgne⟩ := h (N + N₀)
      rw [pow_add, mul_smul, smul_comm] at hgne
      have h1 := pow_smul_mem hP N hg
      rw [show k + 2 * ((N + N₀ : ℕ) : ℤ) - 2 * N = k + 2 * N₀ by push_cast; ring] at h1
      rw [(eq_of_ne_zero hℓ hN₀ hg₀ h1 hg₀0 fun h0 => hgne (by rw [h0, smul_zero])).1]
      exact ⟨_, smul_comm _ _ _⟩
    refine (Nat.card_eq_two_iff' ⟨0, zero_mem _⟩).2 ⟨⟨⟨_, by
      simpa using pow_smul_mem hP N₀ hg₀⟩, hmem⟩, fun h0 => hne ?_, fun y hy => ?_⟩
    · exact congrArg (fun x => x.1.1) h0
    · obtain ⟨g, hg, hgy⟩ := hlift y.1 y.2 N₀
      have hg0 : g ≠ 0 := fun h0 => hy (Subtype.ext (Subtype.ext (by
        rw [← hgy, h0, smul_zero]; rfl)))
      exact Subtype.ext (Subtype.ext (by rw [← hgy, (eq_of_ne_zero hℓ hN₀ hg hg₀ hg0 hg₀0).1]))
  · refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun x y => ?_⟩, ⟨⟨0, zero_mem _⟩⟩⟩
    have key : ∀ x : {x : P k // (x : V) ∈ towerPart (ZMod 2) V}, (x.1 : V) = 0 := fun x => by
      by_contra h0
      refine h fun N => ?_
      obtain ⟨g, hg, hgx⟩ := hlift x.1 x.2 N
      exact ⟨g, hg, hgx ▸ h0⟩
    exact Subtype.ext (Subtype.ext ((key x).trans (key y).symm))

/-- The dimension of a piece is that of its image modulo the tower, and one more in the degrees of
the tower. -/
theorem pieceRank_eq (hP : IsPlusType P) (k : ℤ) [Finite (P k)]
    [Decidable (k ∈ towerDegrees (ZMod 2) P)] :
    pieceRank P k = (if k ∈ towerDegrees (ZMod 2) P then 1 else 0) +
      Nat.log 2 (Nat.card ((P k).map (towerPart (ZMod 2) V).mkQ.toAddMonoidHom)) := by
  let f : P k →+ V ⧸ towerPart (ZMod 2) V :=
    (towerPart (ZMod 2) V).mkQ.toAddMonoidHom.comp (P k).subtype
  have hr : f.range = (P k).map (towerPart (ZMod 2) V).mkQ.toAddMonoidHom := by
    rw [AddMonoidHom.range_comp, AddSubgroup.range_subtype]
  have hk : Nat.card f.ker = if k ∈ towerDegrees (ZMod 2) P then 2 else 1 := by
    rw [← card_tower hℓ hP k]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun x => Submodule.Quotient.mk_eq_zero _)
  have hc := f.ker.card_mul_index
  rw [AddSubgroup.index_ker, hk, hr] at hc
  have : Finite ((P k).map (towerPart (ZMod 2) V).mkQ.toAddMonoidHom) :=
    hr ▸ Finite.of_surjective _ f.rangeRestrict_surjective
  rw [pieceRank, ← hc]
  split_ifs
  · rw [mul_comm, Nat.log_mul_base one_lt_two Nat.card_pos.ne', add_comm]
  · rw [one_mul, zero_add]

/-- The degrees of the tower are every second one from the lowest on. -/
theorem mem_towerDegrees_iff {d : ℤ} (hd : IsLeast (towerDegrees (ZMod 2) P) d) (k : ℤ) :
    k ∈ towerDegrees (ZMod 2) P ↔ ∃ j : ℕ, k = d + 2 * j := by
  constructor
  · intro hk
    have h1 := even_of_mem_towerDegrees hℓ hk
    have h2 := even_of_mem_towerDegrees hℓ hd.1
    have h3 := hd.2 hk
    obtain ⟨a, ha⟩ := h1
    obtain ⟨b, hb⟩ := h2
    exact ⟨(a - b).toNat, by omega⟩
  · rintro ⟨j, rfl⟩
    induction j with
    | zero => simpa using hd.1
    | succ j ih =>
      have := add_two_mem_towerDegrees ih
      convert this using 1
      push_cast
      ring

/-- The tower has `m + 1` degrees from `d - 2 m` to `d + 2 m`. -/
theorem sum_tower {d : ℤ} (hd : IsLeast (towerDegrees (ZMod 2) P) d) (m : ℕ)
    [DecidablePred (· ∈ towerDegrees (ZMod 2) P)] :
    ∑ k ∈ Finset.Icc (d - 2 * m) (d + 2 * m), ((k - d).negOnePow : ℤ) *
      (if k ∈ towerDegrees (ZMod 2) P then 1 else 0 : ℕ) = m + 1 := by
  have hinj : Function.Injective fun j : ℕ => d + 2 * j := fun i j h => by
    simp only at h
    omega
  rw [← Finset.sum_subset (s₁ := (Finset.range (m + 1)).map ⟨_, hinj⟩)]
  · rw [Finset.sum_map, Finset.sum_congr rfl (g := fun _ => (1 : ℤ)) fun j _ => ?_]
    · simp
    · rw [Function.Embedding.coeFn_mk, if_pos ((mem_towerDegrees_iff hℓ hd _).2 ⟨j, rfl⟩),
        add_sub_cancel_left, Int.negOnePow_two_mul]
      simp
  · intro k hk
    simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk] at hk
    obtain ⟨j, hj, rfl⟩ := hk
    rw [Finset.mem_Icc]
    omega
  · intro k hk hk'
    rw [if_neg fun h => hk' ?_]
    · simp
    · obtain ⟨j, rfl⟩ := (mem_towerDegrees_iff hℓ hd k).1 h
      rw [Finset.mem_Icc] at hk
      simp only [Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
      exact ⟨j, by omega, rfl⟩

/-- **The two reduced Euler characteristics agree** for a module with finite pieces, of which those
of high degree have alternately two and one elements: it has the characteristic `χ` in the proofs
exactly when `χ` is the official one, for the lowest degree of the tower. -/
theorem hasReducedEuler_iff (hP : IsPlusType P) [∀ k, Finite (P k)] (χ : ℤ) :
    HasReducedEuler P χ ↔
      ∃ d, IsLeast (towerDegrees (ZMod 2) P) d ∧ reducedEuler P d = χ := by
  classical
  have key : ∀ d, IsLeast (towerDegrees (ZMod 2) P) d → ∃ M : ℕ, ∀ m ≥ M,
      ∑ k ∈ Finset.Icc (d - 2 * m) (d + 2 * m), ((k - d).negOnePow : ℤ) * pieceRank P k =
        reducedEuler P d + m + 1 := by
    intro d hd
    obtain ⟨b, hb⟩ := hP.exists_bot
    refine ⟨(max (d - b) (ℓ - d)).toNat, fun m hm => ?_⟩
    rw [reducedEuler, finsum_eq_sum_of_support_subset (s := Finset.Icc (d - 2 * m) (d + 2 * m)),
      add_assoc, ← sum_tower hℓ hd m, ← Finset.sum_add_distrib]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [pieceRank_eq hℓ hP k]
      push_cast
      ring
    · intro k hk
      by_contra hk'
      rw [Finset.coe_Icc, Set.mem_Icc, not_and_or, not_le, not_le] at hk'
      have h := pieceRank_eq hℓ hP k
      suffices pieceRank P k ≤ if k ∈ towerDegrees (ZMod 2) P then 1 else 0 from
        hk (mul_eq_zero_of_right _ (Nat.cast_eq_zero.2 (by omega)))
      rcases hk' with hk' | hk'
      · rw [pieceRank_eq_zero (hb k (by omega))]
        exact Nat.zero_le _
      · rw [pieceRank, hℓ k (by omega)]
        by_cases he : Even (k - r)
        · obtain ⟨i, hi⟩ := he
          obtain ⟨j, hj⟩ := even_of_mem_towerDegrees hℓ hd.1
          rw [if_pos ((mem_towerDegrees_iff hℓ hd k).2 ⟨(i - j).toNat, by omega⟩), if_pos ⟨i, hi⟩]
          exact (Nat.log_pow one_lt_two 1).le
        · rw [if_neg he]
          simp
  constructor
  · rintro ⟨d, hd, M, hM⟩
    obtain ⟨M', hM'⟩ := key d hd
    have := (hM (max M M') (le_max_left _ _)).symm.trans (hM' (max M M') (le_max_right _ _))
    exact ⟨d, hd, by omega⟩
  · rintro ⟨d, hd, rfl⟩
    exact ⟨d, hd, key d hd⟩

end

end Published3.Links.ReducedEuler
