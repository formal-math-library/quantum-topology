/-
The characters of the torus of the small quantum group and the double braiding.
-/
import Canon.Lemmas.FurtherTheorems.PuncturedSurface.ExtremalBraiding
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# The characters of the torus of the small quantum group

If the double braiding is non-degenerate on the weights modulo `ℓ`, every character `y ↦ q^⟨y, μ⟩`
of the weight lattice is the double braiding `q^(2 B (x, y))` with a weight `x`, which may be taken
dominant or antidominant.

* `FurtherTheorems.PuncturedSurface.exists_bicharacter_sq_eq`.
-/

open QuantumGroup ChainFactorization

noncomputable section

namespace FurtherTheorems.PuncturedSurface

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The simple roots are not zero. -/
theorem root_ne_zero (i : I) : G.root i ≠ 0 := fun h => by
  have h1 := G.coroot_root i i
  rw [h, map_zero, G.cartan.cartan_diag] at h1
  exact two_ne_zero h1.symm

/-- `K_i` is not trivial on the root `α_i`. -/
theorem kValue_root_ne_one (hq : G.IsFrobeniusOrder q) (i : I) : kValue G q i (G.root i) ≠ 1 := by
  intro h
  have h2 : G.rootPairing i (G.root i) = ((G.cartan.d i * 2 : ℕ) : ℤ) := by
    rw [G.rootPairing_root, G.cartan.cartan_diag]
    push_cast
    ring
  rw [kValue, h2, zpow_natCast, ← orderOf_dvd_iff_pow_eq_one] at h
  have h3 : orderOf q ∣ 2 := (hq.coprime i).dvd_of_dvd_mul_left h
  have h4 := Nat.le_of_dvd two_pos h3
  have h5 := hq.one_lt
  have h6 := hq.odd
  rw [le_antisymm h4 h5] at h6
  exact absurd h6 (by decide)

/-- The character `q^(2 B (x, ·))`. -/
def doubleCharacter (D : RibbonDatum G ℂ q) : Λ →+ Λ →+ Additive ℂˣ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => Additive.ofMul (D.bicharacter x y ^ 2))
    fun y z => by rw [(bicharacter_add D x y z).2, mul_pow, ofMul_mul])
    fun x y => AddMonoidHom.ext fun z => congrArg Additive.ofMul <|
      (congrArg (· ^ 2) (bicharacter_add D x y z).1).trans (mul_pow _ _ 2)

variable {D : RibbonDatum G ℂ q}

/-- The values of the bicharacter are `ℓ`-th roots of unity. -/
theorem bicharacter_pow_orderOf (hD : D.qRoot ^ orderOf q = 1) (x y : Λ) :
    D.bicharacter x y ^ orderOf q = 1 := by
  rw [RibbonDatum.bicharacter, ← zpow_natCast, zpow_comm, zpow_natCast, hD, one_zpow]

/-- Every character of the torus is a double braiding. -/
theorem exists_bicharacter_sq_eq (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1)
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z) (μ : Λ →+ ℤ) :
    ∃ x : Λ, ∀ y, D.bicharacter x y ^ 2 = q ^ μ y := by
  let ε := Module.Free.chooseBasis ℤ Λ
  have hℓ : NeZero (orderOf q) := ⟨(zero_lt_one.trans hq.one_lt).ne'⟩
  -- two weights with the same characters on the basis are equal modulo `ℓ`
  have hker : ∀ x, (∀ j, D.bicharacter x (ε j) ^ 2 = 1) → ∃ z, x = orderOf q • z := fun x hx => by
    refine hf x fun y => ?_
    have h : (doubleCharacter D x).toIntLinearMap = 0 := ε.ext fun j => by
      exact congrArg Additive.ofMul (hx j)
    exact congrArg Additive.toMul (LinearMap.congr_fun h y)
  let w : (Module.Free.ChooseBasisIndex ℤ Λ → Fin (orderOf q)) → Λ := fun c =>
    ∑ j, (c j : ℕ) • ε j
  have hroot : ∀ x y, ∃ m : Fin (orderOf q), D.bicharacter x y ^ 2 = q ^ (m : ℕ) := fun x y => by
    have h1 : ((D.bicharacter x y ^ 2 : ℂˣ) : ℂ) ^ orderOf q = 1 := by
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm, pow_mul,
        bicharacter_pow_orderOf hD, one_pow, Units.val_one]
    obtain ⟨i, hi, h⟩ :=
      (IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)).eq_pow_of_pow_eq_one h1
    exact ⟨⟨i, hi⟩, Units.ext (h.symm.trans (Units.val_pow_eq_pow_val _ _).symm)⟩
  choose m hm using hroot
  let F : (Module.Free.ChooseBasisIndex ℤ Λ → Fin (orderOf q)) →
    Module.Free.ChooseBasisIndex ℤ Λ → Fin (orderOf q) := fun c j => m (w c) (ε j)
  have hF : Function.Injective F := fun c c' h => by
    obtain ⟨z, hz⟩ := hker (w c - w c') fun j => by
      have h1 := congrArg Additive.toMul
        (DFunLike.congr_fun (map_sub (doubleCharacter D) (w c) (w c')) (ε j))
      refine h1.trans ?_
      change D.bicharacter (w c) (ε j) ^ 2 / D.bicharacter (w c') (ε j) ^ 2 = 1
      rw [hm, hm, div_eq_one, show m (w c) (ε j) = m (w c') (ε j) from congrFun h j]
    have hrepr : ∀ (c : Module.Free.ChooseBasisIndex ℤ Λ → Fin (orderOf q)) j,
        ε.repr (w c) j = (c j : ℕ) := fun c j => by
      simp [w, map_sum, Finsupp.single_apply]
    refine funext fun j => Fin.ext ?_
    have h1 := congrArg (fun x => ε.repr x j) hz
    simp only [map_sub, Finsupp.sub_apply, hrepr, map_nsmul, Finsupp.smul_apply, nsmul_eq_mul] at h1
    have h2 : ((c j : ℕ) : ℤ) ≡ (c' j : ℕ) [ZMOD orderOf q] :=
      (Int.modEq_iff_dvd.2 ⟨_, h1⟩).symm
    exact Nat.ModEq.eq_of_lt_of_lt (Int.natCast_modEq_iff.1 h2) (c j).2 (c' j).2
  have hℓ0 : (orderOf q : ℤ) ≠ 0 := Int.natCast_ne_zero.2 hℓ.ne
  obtain ⟨c, hc⟩ := Finite.surjective_of_injective hF fun j => ⟨(μ (ε j) % orderOf q).toNat,
    (Int.toNat_lt (Int.emod_nonneg _ hℓ0)).2 (Int.emod_lt_of_pos _ (by positivity))⟩
  refine ⟨w c, fun y => ?_⟩
  have h : (doubleCharacter D (w c)).toIntLinearMap =
      ((zmultiplesHom (Additive ℂˣ) (Additive.ofMul q)).comp μ).toIntLinearMap := ε.ext fun j => by
    have h1 : (m (w c) (ε j) : ℕ) = (μ (ε j) % orderOf q).toNat :=
      congrArg Fin.val (congrFun hc j)
    refine congrArg Additive.ofMul ?_
    rw [hm, h1, ← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg _ hℓ0), zpow_mod_orderOf]
    rfl
  exact congrArg Additive.toMul (LinearMap.congr_fun h y)

/-- A weight moved by multiples of `ℓ` into the chambers. -/
theorem exists_add_nsmul_dominant (ℓ : ℕ) (hℓ : 0 < ℓ) (x : Λ) :
    (∃ z : Λ, ∀ i, 0 ≤ G.coroot i (x + ℓ • z)) ∧ ∃ z : Λ, ∀ i, G.coroot i (x + ℓ • z) ≤ 0 := by
  let ρ : Λ := ∑ i, G.cartan.twoRho i • G.root i
  let N : ℤ := ∑ i, |G.coroot i x|
  have hN : ∀ i, |G.coroot i x| ≤ N := fun i =>
    Finset.single_le_sum (fun j _ => abs_nonneg (G.coroot j x)) (Finset.mem_univ i)
  have hN0 : 0 ≤ N := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hc : ∀ (i : I) (n : ℤ), G.coroot i (x + ℓ • n • ρ) = G.coroot i x + ℓ * (n * 2) := by
    intro i n
    rw [map_add, map_nsmul, map_zsmul, G.coroot_sum_twoRho_smul_root, nsmul_eq_mul, smul_eq_mul]
  have hℓ' : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ
  refine ⟨⟨N • ρ, fun i => ?_⟩, (-N) • ρ, fun i => ?_⟩
  · rw [hc]
    nlinarith [hN i, neg_abs_le (G.coroot i x), mul_nonneg (sub_nonneg.2 hℓ') hN0]
  · rw [hc]
    nlinarith [hN i, le_abs_self (G.coroot i x), mul_nonneg (sub_nonneg.2 hℓ') hN0]

/-- The bicharacter does not see the multiples of `ℓ`. -/
theorem bicharacter_add_nsmul (hD : D.qRoot ^ orderOf q = 1) (x y z : Λ) :
    D.bicharacter (x + orderOf q • z) y = D.bicharacter x y := by
  have h : D.bicharacter (orderOf q • z) y = D.bicharacter z y ^ orderOf q := by
    rw [RibbonDatum.bicharacter, RibbonDatum.bicharacter, map_nsmul, AddMonoidHom.nsmul_apply,
      nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast]
  rw [(bicharacter_add D x _ y).1, h, bicharacter_pow_orderOf hD, mul_one]

/-- Every character of the torus is the double braiding with a dominant weight. -/
theorem exists_dominant_bicharacter_sq_eq (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1)
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z) (μ : Λ →+ ℤ) :
    ∃ x : Λ, (∀ i, 0 ≤ G.coroot i x) ∧ ∀ y, D.bicharacter x y ^ 2 = q ^ μ y := by
  obtain ⟨x, hx⟩ := exists_bicharacter_sq_eq hq hD hf μ
  obtain ⟨z, hz⟩ := (exists_add_nsmul_dominant (G := G) _ (zero_lt_one.trans hq.one_lt) x).1
  exact ⟨_, hz, fun y => by rw [bicharacter_add_nsmul hD, hx]⟩

/-- Every character of the torus is the double braiding with an antidominant weight. -/
theorem exists_antidominant_bicharacter_sq_eq (hq : G.IsFrobeniusOrder q)
    (hD : D.qRoot ^ orderOf q = 1)
    (hf : ∀ x : Λ, (∀ y, D.bicharacter x y ^ 2 = 1) → ∃ z, x = orderOf q • z) (μ : Λ →+ ℤ) :
    ∃ x : Λ, (∀ i, G.coroot i x ≤ 0) ∧ ∀ y, D.bicharacter x y ^ 2 = q ^ μ y := by
  obtain ⟨x, hx⟩ := exists_bicharacter_sq_eq hq hD hf μ
  obtain ⟨z, hz⟩ := (exists_add_nsmul_dominant (G := G) _ (zero_lt_one.trans hq.one_lt) x).2
  exact ⟨_, hz, fun y => by rw [bicharacter_add_nsmul hD, hx]⟩

/-- A character whose square is `q^⟨·, μ⟩` is of the same form. -/
theorem exists_bicharacter_eq (hq : G.IsFrobeniusOrder q) (hD : D.qRoot ^ orderOf q = 1) {x : Λ}
    {μ : Λ →+ ℤ} (h : ∀ y, D.bicharacter x y ^ 2 = q ^ μ y) :
    ∃ m : Λ →+ ℤ, ∀ y, D.bicharacter x y = q ^ m y := by
  obtain ⟨k, hk⟩ := hq.odd
  refine ⟨(k + 1) • μ, fun y => ?_⟩
  rw [AddMonoidHom.nsmul_apply, nsmul_eq_mul, mul_comm, zpow_mul, zpow_natCast, ← h, ← pow_mul,
    show 2 * (k + 1) = orderOf q + 1 by omega, pow_succ, bicharacter_pow_orderOf hD, one_mul]

end FurtherTheorems.PuncturedSurface

end
