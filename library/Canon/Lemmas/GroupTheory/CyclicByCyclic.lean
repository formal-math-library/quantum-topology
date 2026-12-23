import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Int.GCD
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination

/-!
# Extensions of `ℤ` by `ℤ` and their cyclic quotients

A group in which every element is `h ^ m * a ^ i` in one way, with `a * h * a⁻¹ = h ^ σ`, maps to
any pair with the same relation.  A copy of `ℤ²` through `h` on which no two homomorphisms to `ℤ`
are independent forces `σ = -1`, and then the quotients by its vectors are dihedral, so cyclic
only next to one primitive vector.

## Main results

* `Group.exists_hom_of_normalForm`: the homomorphisms.
* `Group.exists_primitive_of_normalForm`: the vector.
-/

namespace Group

variable {G : Type*} [Group G] {h a : G} {σ : ℤ}

/-- Powers of `a` carry `h` to itself or to `h ^ σ`. -/
theorem zpow_conj_eq_zpow (hσ : σ * σ = 1) (ha : a * h * a⁻¹ = h ^ σ) (i : ℤ) :
    a ^ i * h * (a ^ i)⁻¹ = h ^ σ ^ i.natAbs := by
  have ha' : a⁻¹ * h * a⁻¹⁻¹ = h ^ σ := by
    calc a⁻¹ * h * a⁻¹⁻¹ = a⁻¹ * (h ^ σ) ^ σ * a⁻¹⁻¹ := by rw [← zpow_mul, hσ, zpow_one]
      _ = (a⁻¹ * h ^ σ * a⁻¹⁻¹) ^ σ := conj_zpow.symm
      _ = h ^ σ := by rw [show a⁻¹ * h ^ σ * a⁻¹⁻¹ = h by rw [← ha]; group]
  have key : ∀ b : G, b * h * b⁻¹ = h ^ σ → ∀ k : ℕ, b ^ k * h * (b ^ k)⁻¹ = h ^ σ ^ k := by
    intro b hb k
    induction k with
    | zero => simp
    | succ k ih =>
      calc b ^ (k + 1) * h * (b ^ (k + 1))⁻¹ = b * (b ^ k * h * (b ^ k)⁻¹) * b⁻¹ := by group
        _ = h ^ σ ^ (k + 1) := by rw [ih, ← conj_zpow, hb, ← zpow_mul, pow_succ']
  rcases Int.natAbs_eq i with e | e <;> conv_lhs => rw [e]
  · rw [zpow_natCast]; exact key a ha _
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact key a⁻¹ ha' _

/-- The product of two elements in normal form. -/
theorem normalForm_mul (hσ : σ * σ = 1) (ha : a * h * a⁻¹ = h ^ σ) (m i m' i' : ℤ) :
    h ^ m * a ^ i * (h ^ m' * a ^ i') = h ^ (m + σ ^ i.natAbs * m') * a ^ (i + i') := by
  rw [zpow_add, zpow_mul, ← zpow_conj_eq_zpow hσ ha i, conj_zpow, zpow_add]
  group

/-- **Homomorphisms out of the extension.** -/
theorem exists_hom_of_normalForm (hσ : σ * σ = 1) (ha : a * h * a⁻¹ = h ^ σ)
    (hnf : ∀ g, ∃! p : ℤ × ℤ, h ^ p.1 * a ^ p.2 = g) {H : Type*} [Group H] {A B : H}
    (hB : B * A * B⁻¹ = A ^ σ) :
    ∃ Φ : G →* H, ∀ m i : ℤ, Φ (h ^ m * a ^ i) = A ^ m * B ^ i := by
  choose p hp huniq using hnf
  have hval : ∀ m i : ℤ, p (h ^ m * a ^ i) = (m, i) := fun m i => (huniq _ (m, i) rfl).symm
  refine ⟨MonoidHom.mk' (fun g => A ^ (p g).1 * B ^ (p g).2) fun g g' => ?_, fun m i => ?_⟩
  · have hg : g * g' =
        h ^ ((p g).1 + σ ^ (p g).2.natAbs * (p g').1) * a ^ ((p g).2 + (p g').2) := by
      rw [← normalForm_mul hσ ha, hp, hp]
    rw [hg, hval, ← normalForm_mul hσ hB]
  · show A ^ (p (h ^ m * a ^ i)).1 * B ^ (p (h ^ m * a ^ i)).2 = _
    rw [hval]

/-- **The vector of the dihedral quotients.** If `ℤ²` maps injectively through `h` and no two
homomorphisms to `ℤ` are independent on it, some primitive vector `v` has determinant at most `1`
in absolute value with every vector whose quotient is cyclic. -/
theorem exists_primitive_of_normalForm (hσ : σ * σ = 1) (ha : a * h * a⁻¹ = h ^ σ)
    (hnf : ∀ g, ∃! p : ℤ × ℤ, h ^ p.1 * a ^ p.2 = g)
    {U : Multiplicative (ℤ × ℤ) →* G} (hU : Function.Injective U) (hh : h ∈ U.range)
    (hdep : ∀ φ φ' : G →* Multiplicative ℤ,
      (φ (U (.ofAdd (1, 0)))).toAdd * (φ' (U (.ofAdd (0, 1)))).toAdd -
        (φ (U (.ofAdd (0, 1)))).toAdd * (φ' (U (.ofAdd (1, 0)))).toAdd = 0) :
    ∃ v : ℤ × ℤ, IsCoprime v.1 v.2 ∧ ∀ c : ℤ × ℤ,
      IsCyclic (G ⧸ Subgroup.normalClosure {U (.ofAdd c)}) →
        (c.1 * v.2 - c.2 * v.1).natAbs ≤ 1 := by
  choose p hp huniq using hnf
  have hnf : ∀ g, ∃! p : ℤ × ℤ, h ^ p.1 * a ^ p.2 = g := fun g => ⟨p g, hp g, huniq g⟩
  have hval : ∀ m i : ℤ, p (h ^ m * a ^ i) = (m, i) := fun m i => (huniq _ (m, i) rfl).symm
  set e₁ := U (.ofAdd (1, 0))
  set e₂ := U (.ofAdd (0, 1))
  have hnz : ∀ z : ℤ × ℤ, U (.ofAdd z) = 1 → z = 0 := fun z hz =>
    Multiplicative.ofAdd.injective (hU (hz.trans (map_one U).symm))
  have hcomm : ∀ z w, Commute (U z) (U w) := fun z w => (Commute.all z w).map U
  obtain ⟨z₀, hz₀⟩ := hh
  have hε : ∀ z, σ ^ (p (U z)).2.natAbs = 1 := fun z => by
    have h1 : U z * h * (U z)⁻¹ = h := by
      rw [← hz₀, (hcomm z z₀).eq, mul_inv_cancel_right]
    have h2 : a ^ (p (U z)).2 * h * (a ^ (p (U z)).2)⁻¹ = h := by
      calc a ^ (p (U z)).2 * h * (a ^ (p (U z)).2)⁻¹
          = (h ^ (p (U z)).1)⁻¹ * (h ^ (p (U z)).1 * a ^ (p (U z)).2 * h *
              (h ^ (p (U z)).1 * a ^ (p (U z)).2)⁻¹) * h ^ (p (U z)).1 := by group
        _ = h := by rw [show h ^ (p (U z)).1 * a ^ (p (U z)).2 = U z from hp (U z), h1]; group
    rw [zpow_conj_eq_zpow hσ ha] at h2
    have h3 := congrArg p (show h ^ σ ^ (p (U z)).2.natAbs * a ^ (0 : ℤ) =
      h ^ (1 : ℤ) * a ^ (0 : ℤ) by rw [h2, zpow_one])
    rw [hval, hval] at h3
    exact congrArg Prod.fst h3
  have hadd : ∀ z w, p (U (z * w)) = p (U z) + p (U w) := fun z w => by
    have : U (z * w) = h ^ ((p (U z)).1 + (p (U w)).1) * a ^ ((p (U z)).2 + (p (U w)).2) := by
      rw [map_mul]
      conv_lhs => rw [← hp (U z), ← hp (U w)]
      rw [normalForm_mul hσ ha, hε, one_mul]
    rw [this, hval]
    rfl
  let π : ℤ × ℤ →+ ℤ × ℤ :=
    AddMonoidHom.mk' (fun z => p (U (.ofAdd z))) fun z w =>
      (congrArg (fun q => p (U q)) (ofAdd_add z w)).trans (hadd _ _)
  obtain ⟨m₁, i₁, h1⟩ : ∃ m i, p e₁ = (m, i) := ⟨_, _, rfl⟩
  obtain ⟨m₂, i₂, h2⟩ : ∃ m i, p e₂ = (m, i) := ⟨_, _, rfl⟩
  have hpU : ∀ z : ℤ × ℤ, p (U (.ofAdd z)) = (z.1 * m₁ + z.2 * m₂, z.1 * i₁ + z.2 * i₂) := by
    intro z
    show π z = _
    rw [show z = z.1 • ((1, 0) : ℤ × ℤ) + z.2 • ((0, 1) : ℤ × ℤ) by ext <;> simp, map_add,
      map_zsmul, map_zsmul, show π (1, 0) = (m₁, i₁) from h1, show π (0, 1) = (m₂, i₂) from h2]
    ext <;> simp
  have hσ' : σ = 1 ∨ σ = -1 := (mul_self_eq_one_iff.1 hσ)
  rcases hσ' with rfl | rfl
  · -- in the abelian case two homomorphisms are independent
    exfalso
    obtain ⟨φ, hφ⟩ := exists_hom_of_normalForm hσ ha hnf
      (A := Multiplicative.ofAdd (1 : ℤ)) (B := (1 : Multiplicative ℤ)) (by simp)
    obtain ⟨φ', hφ'⟩ := exists_hom_of_normalForm hσ ha hnf
      (A := (1 : Multiplicative ℤ)) (B := Multiplicative.ofAdd (1 : ℤ)) (by simp)
    have hd := hdep φ φ'
    conv at hd => lhs; rw [← hp e₁, ← hp e₂, hφ, hφ, hφ', hφ', h1, h2]
    simp at hd
    have h0 : ∀ z : ℤ × ℤ, z.1 * m₁ + z.2 * m₂ = 0 → z.1 * i₁ + z.2 * i₂ = 0 → z = 0 :=
      fun z hm hi => hnz z (by rw [← hp (U (.ofAdd z)), hpU, hm, hi, zpow_zero, zpow_zero, one_mul])
    obtain ⟨hi2, hi1⟩ := Prod.ext_iff.1 (h0 (i₂, -i₁) (by linear_combination hd) (by ring))
    obtain rfl : i₂ = 0 := hi2
    obtain rfl : i₁ = 0 := neg_eq_zero.1 hi1
    obtain ⟨hm2, hm1⟩ := Prod.ext_iff.1 (h0 (m₂, -m₁) (by ring) (by ring))
    obtain rfl : m₁ = 0 := neg_eq_zero.1 hm1
    exact one_ne_zero (congrArg Prod.fst (h0 (1, 0) (by simp) (by simp)))
  · -- in the other case the quotients are dihedral
    have hone : z₀.toAdd.1 * m₁ + z₀.toAdd.2 * m₂ = 1 := by
      have h3 := hpU z₀.toAdd
      rw [ofAdd_toAdd, hz₀, show p h = ((1 : ℤ), (0 : ℤ)) by simpa using hval 1 0] at h3
      exact (congrArg Prod.fst h3).symm
    refine ⟨(-m₂, m₁), ⟨-z₀.toAdd.2, z₀.toAdd.1, by linear_combination hone⟩, fun c hcyc => ?_⟩
    set x := c.1 * m₁ + c.2 * m₂ with hx
    rw [show c.1 * m₁ - c.2 * -m₂ = x by rw [hx]; ring]
    by_contra hne
    obtain ⟨Φ, hΦ⟩ := exists_hom_of_normalForm hσ ha hnf
      (A := (DihedralGroup.r 1 : DihedralGroup x.natAbs)) (B := DihedralGroup.sr 0)
      (by rw [DihedralGroup.inv_sr, zpow_neg_one, DihedralGroup.inv_r]; simp)
    have heven : Even (p (U (.ofAdd c))).2 := by
      rw [← Int.natAbs_even, ← neg_one_pow_eq_one_iff_even (R := ℤ) (by norm_num)]
      exact hε _
    have hkill : Φ (U (.ofAdd c)) = 1 := by
      conv_lhs => rw [← hp (U (.ofAdd c)), hΦ]
      obtain ⟨k, hk⟩ := heven
      rw [hk, ← two_mul, zpow_mul, zpow_ofNat, sq, DihedralGroup.sr_mul_self, one_zpow, mul_one,
        DihedralGroup.r_one_zpow, DihedralGroup.one_def, hpU]
      exact congrArg _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 Int.natAbs_dvd_self)
    let Q := QuotientGroup.lift _ Φ (Subgroup.normalClosure_le_normal
      (Set.singleton_subset_iff.2 hkill))
    have hsurj : Function.Surjective Q := fun d => by
      have hr : ∀ m : ℤ, Φ (h ^ m * a ^ (0 : ℤ)) = DihedralGroup.r (m : ZMod x.natAbs) :=
          fun m => by
        rw [hΦ, zpow_zero, mul_one, DihedralGroup.r_one_zpow]
      rcases d with k | k <;> obtain ⟨m, rfl⟩ := ZMod.intCast_surjective k
      · exact ⟨QuotientGroup.mk (h ^ m * a ^ (0 : ℤ)), hr m⟩
      · refine ⟨QuotientGroup.mk (h ^ (-m) * a ^ (1 : ℤ)), ?_⟩
        show Φ _ = _
        rw [hΦ, zpow_one, DihedralGroup.r_one_zpow, DihedralGroup.r_mul_sr]
        simp
    exact DihedralGroup.not_isCyclic (n := x.natAbs) (by omega) (isCyclic_of_surjective Q hsurj)

end Group
