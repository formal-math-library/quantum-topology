/-
The Iwahori–Weyl group of `SL₂` and its length function.
-/
import Canon.GroupTheory.Coxeter.Bruhat
import Canon.GroupTheory.Coxeter.Examples
import Canon.Lemmas.RootSystem.SlTwoReal

/-!
# The Iwahori–Weyl group of `SL₂`

For the root datum `RootDatumSl2.sl2` the coweight lattice is `ℤ`, with `⟨α, v⟩ = 2 v`, and the
Iwahori–Weyl group is the group of all affine automorphisms `v ↦ e v + k` of `ℤ`
(`RootDatumSl2.affineMap e k`, `e = ±1`). Its length is `|2k|` for `e = 1` and `|2k - 1|` for
`e = -1`, and with the reflections `v ↦ -v` and `v ↦ 1 - v` it is a Coxeter system of infinite
dihedral type whose length function is that length.
-/

namespace RootDatumSl2

open RootPairing

/-- The root datum of `SL₂` is reduced: its roots are `±2`. -/
instance sl2_isReduced : sl2.IsReduced :=
  ⟨fun i j _ => by
    rcases units_int_cases i with rfl | rfl <;> rcases units_int_cases j with rfl | rfl <;>
      simp [sl2]⟩

/-- The affine automorphism `v ↦ e v + k` of `ℤ`, for a unit `e`. -/
def affineMap (e : ℤˣ) (k : ℤ) : ℤ ≃ᵃ[ℤ] ℤ :=
  AffineEquiv.constVAdd ℤ ℤ k * (LinearEquiv.smulOfUnit e).toAffineEquiv

/-- The values of `affineMap e k`. -/
@[simp] theorem affineMap_apply (e : ℤˣ) (k v : ℤ) : affineMap e k v = k + e * v := rfl

/-- The linear part of `affineMap e k` is multiplication by `e`. -/
@[simp] theorem affineMap_linear_apply (e : ℤˣ) (k v : ℤ) : (affineMap e k).linear v = e * v :=
  rfl

/-- The composite of two maps `affineMap e k`. -/
theorem affineMap_mul (e e' : ℤˣ) (k k' : ℤ) :
    affineMap e k * affineMap e' k' = affineMap (e * e') (k + e * k') := by
  ext v
  simp only [AffineEquiv.coe_mul, Function.comp_apply, affineMap_apply, Units.val_mul]
  ring

/-- `affineMap 1 0` is the identity. -/
theorem affineMap_one_zero : affineMap 1 0 = 1 := by
  ext v
  simp

/-- `affineMap e k` determines `e` and `k`. -/
theorem affineMap_injective {e e' : ℤˣ} {k k' : ℤ} (h : affineMap e k = affineMap e' k') :
    e = e' ∧ k = k' := by
  have h0 := congrArg (fun x : ℤ ≃ᵃ[ℤ] ℤ => x 0) h
  have h1 := congrArg (fun x : ℤ ≃ᵃ[ℤ] ℤ => x 1) h
  simp only [affineMap_apply, mul_zero, add_zero, mul_one] at h0 h1
  exact ⟨Units.ext (by omega), h0⟩

/-- Every affine automorphism of `ℤ` is `v ↦ e v + k` for a unit `e`. -/
theorem exists_eq_affineMap (x : ℤ ≃ᵃ[ℤ] ℤ) : ∃ e k, x = affineMap e k := by
  have hu : IsUnit (x.linear 1) := by
    refine IsUnit.of_mul_eq_one (x.linear.symm 1) ?_
    have h := x.linear.apply_symm_apply 1
    rw [← mul_one (x.linear.symm 1), ← smul_eq_mul, map_smul, smul_eq_mul] at h
    rw [mul_comm]
    exact h
  obtain ⟨e, he⟩ := hu
  refine ⟨e, x 0, AffineEquiv.ext fun v => ?_⟩
  have hv : x v = x.linear v + x 0 := by
    have := x.toAffineMap.map_vadd 0 v
    simpa using this
  rw [hv, affineMap_apply, he, ← mul_one v, ← smul_eq_mul, map_smul, smul_eq_mul]
  ring

/-- The pairing `⟨α, v⟩ = 2 u v` of the root `u` of `sl2` with a coweight `v`. -/
theorem sl2_root' (u : ℤˣ) (v : ℤ) : sl2.root' u v = 2 * u * v := by
  simp [sl2, RootPairing.root']

/-- The reflection of the coweights of `sl2` is `v ↦ -v`. -/
theorem sl2_coreflection (u : ℤˣ) : (sl2.coreflection u).toAffineEquiv = affineMap (-1) 0 := by
  ext v
  change sl2.coreflection u v = _
  rw [coreflection_apply, sl2_root']
  rcases units_int_cases u with rfl | rfl <;> simp [sl2] <;> ring

/-- The affine reflection `s_{α,n}` of the coweights of `sl2` is `v ↦ n u - v`. -/
theorem sl2_flip_affineReflection (u : ℤˣ) (n : ℤ) :
    sl2.flip.affineReflection u n = affineMap (-1) (n * u) := by
  ext v
  rw [affineReflection_apply, ← coreflection_eq_flip_reflection, coreflection_apply, sl2_root']
  rcases units_int_cases u with rfl | rfl <;> simp [sl2] <;> ring

/-- The Iwahori–Weyl group of `sl2` is the group of all affine automorphisms of `ℤ`. -/
theorem mem_iwahoriWeylGroup (x : ℤ ≃ᵃ[ℤ] ℤ) : x ∈ sl2.iwahoriWeylGroup := by
  obtain ⟨e, k, rfl⟩ := exists_eq_affineMap x
  have hk : AffineEquiv.constVAdd ℤ ℤ k ∈ sl2.iwahoriWeylGroup :=
    Subgroup.subset_closure (Or.inl ⟨k, rfl⟩)
  have hs : affineMap (-1) 0 ∈ sl2.iwahoriWeylGroup :=
    Subgroup.subset_closure (Or.inr ⟨1, sl2_coreflection 1⟩)
  rcases units_int_cases e with rfl | rfl
  · have h : affineMap 1 k = AffineEquiv.constVAdd ℤ ℤ k := by
      ext v
      simp
    rw [h]
    exact hk
  · have h : affineMap (-1) k = AffineEquiv.constVAdd ℤ ℤ k * affineMap (-1) 0 := by
      ext v
      simp
    rw [h]
    exact Subgroup.mul_mem _ hk hs

/-- The length of `v ↦ e v + k` in the Iwahori–Weyl group of `sl2`: `|2k|` if `e = 1` and
`|2k - 1|` if `e = -1`. -/
theorem iwahoriLength_affineMap (e : ℤˣ) (k : ℤ) :
    sl2.iwahoriLength sl2Base (affineMap e k) =
      if e = 1 then (2 * k).natAbs else (2 * k - 1).natAbs := by
  classical
  unfold iwahoriLength
  rw [filter_isPos_sl2Base, Finset.sum_singleton]
  have hc : (∃ j, sl2Base.IsPos j ∧
      ∀ v, sl2.root' 1 ((affineMap e k).linear v) = sl2.root' j v) ↔ e = 1 := by
    constructor
    · rintro ⟨j, hj, h⟩
      rw [sl2Base_isPos_iff] at hj
      subst hj
      have h1 := h 1
      simp only [sl2_root', affineMap_linear_apply, Units.val_one, mul_one] at h1
      exact Units.ext (by simpa using h1)
    · rintro rfl
      exact ⟨1, (sl2Base_isPos_iff 1).2 rfl, fun v => by simp⟩
  rw [if_congr hc rfl rfl]
  simp only [sl2_root', affineMap_apply, Units.val_one, mul_one, mul_zero, add_zero]

/-- The simple affine reflections of `SL₂` in its Iwahori–Weyl group: `v ↦ -v` (index `0`) and
`v ↦ 1 - v` (index `1`). -/
def simpleAffine (i : Fin 2) : sl2.iwahoriWeylGroup :=
  ⟨affineMap (-1) (i : ℕ), mem_iwahoriWeylGroup _⟩

/-- The value of `simpleAffine`. -/
theorem coe_simpleAffine (i : Fin 2) :
    (simpleAffine i : ℤ ≃ᵃ[ℤ] ℤ) = affineMap (-1) (i : ℕ) := rfl

/-- The simple affine reflections are involutions. -/
theorem simpleAffine_mul_self (i : Fin 2) : simpleAffine i * simpleAffine i = 1 := by
  apply Subtype.ext
  apply AffineEquiv.ext
  intro v
  rw [Subgroup.coe_mul, coe_simpleAffine, AffineEquiv.coe_mul, Function.comp_apply,
    affineMap_apply, affineMap_apply, Subgroup.coe_one, AffineEquiv.coe_one, id_eq]
  simp only [Units.val_neg, Units.val_one]
  ring

/-- The homomorphism from the infinite dihedral group `⟨σ₀, σ₁ | σ₀² = σ₁² = 1⟩` to the
Iwahori–Weyl group of `SL₂` that sends `σ_i` to `simpleAffine i`. -/
def ofInfiniteDihedral : CoxeterMatrix.infiniteDihedral.Group →* sl2.iwahoriWeylGroup :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.lift ⟨simpleAffine, fun i i' => by
    by_cases h : i = i'
    · subst h
      simp [CoxeterMatrix.infiniteDihedral, simpleAffine_mul_self]
    · simp [CoxeterMatrix.infiniteDihedral, h]⟩

/-- The generator `σ_i` of the infinite dihedral group. -/
abbrev dihedralSimple (i : Fin 2) : CoxeterMatrix.infiniteDihedral.Group :=
  CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple i

/-- `ofInfiniteDihedral` on the generators. -/
theorem ofInfiniteDihedral_simple (i : Fin 2) :
    ofInfiniteDihedral (dihedralSimple i) = simpleAffine i :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The powers of the translation `v ↦ v + 1`. -/
theorem affineMap_one_one_zpow (k : ℤ) : affineMap 1 1 ^ k = affineMap 1 k := by
  have hinv : (affineMap 1 1)⁻¹ = affineMap 1 (-1) := by
    rw [inv_eq_iff_eq_inv, eq_inv_iff_mul_eq_one, affineMap_mul, ← affineMap_one_zero]
    congr 1
  induction k using Int.induction_on with
  | zero => rw [zpow_zero, affineMap_one_zero]
  | succ n ih => rw [zpow_add_one, ih, affineMap_mul, Units.val_one, one_mul, one_mul]
  | pred n ih =>
    rw [zpow_sub_one, ih, hinv, affineMap_mul, Units.val_one, one_mul, one_mul, sub_eq_add_neg]

/-- `ofInfiniteDihedral` on the powers of `σ₁ σ₀`: the translations. -/
theorem coe_ofInfiniteDihedral_zpow (k : ℤ) :
    (ofInfiniteDihedral ((dihedralSimple 1 * dihedralSimple 0) ^ k) : ℤ ≃ᵃ[ℤ] ℤ) =
      affineMap 1 k := by
  have h : affineMap (-1) ((1 : Fin 2) : ℕ) * affineMap (-1) ((0 : Fin 2) : ℕ) = affineMap 1 1 := by
    ext v
    simp
  rw [map_zpow, map_mul, ofInfiniteDihedral_simple, ofInfiniteDihedral_simple, Subgroup.coe_zpow,
    Subgroup.coe_mul, coe_simpleAffine, coe_simpleAffine, h, affineMap_one_one_zpow]

/-- `ofInfiniteDihedral` on the elements `(σ₁ σ₀) ^ k σ₀`: the reflections. -/
theorem coe_ofInfiniteDihedral_zpow_mul (k : ℤ) :
    (ofInfiniteDihedral ((dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0) :
      ℤ ≃ᵃ[ℤ] ℤ) = affineMap (-1) k := by
  rw [map_mul, Subgroup.coe_mul, coe_ofInfiniteDihedral_zpow, ofInfiniteDihedral_simple,
    coe_simpleAffine]
  ext v
  simp

/-- In the infinite dihedral group, `σ₀ (σ₁ σ₀) ^ k = (σ₁ σ₀) ^ (-k) σ₀`. -/
theorem dihedralSimple_zero_mul_zpow (k : ℤ) :
    dihedralSimple 0 * (dihedralSimple 1 * dihedralSimple 0) ^ k =
      (dihedralSimple 1 * dihedralSimple 0) ^ (-k) * dihedralSimple 0 := by
  have hs : ∀ i, dihedralSimple i * dihedralSimple i = 1 := fun i => by simp
  have h0 : (dihedralSimple 0)⁻¹ = dihedralSimple 0 := inv_eq_of_mul_eq_one_right (hs 0)
  have h1 : (dihedralSimple 1)⁻¹ = dihedralSimple 1 := inv_eq_of_mul_eq_one_right (hs 1)
  have hc : dihedralSimple 0 * (dihedralSimple 1 * dihedralSimple 0) * (dihedralSimple 0)⁻¹ =
      (dihedralSimple 1 * dihedralSimple 0)⁻¹ := by
    rw [mul_inv_rev, h0, h1, mul_assoc, mul_assoc, hs 0, mul_one]
  have h2 := conj_zpow (a := dihedralSimple 0) (b := dihedralSimple 1 * dihedralSimple 0) (i := k)
  rw [hc, inv_zpow', h0] at h2
  rw [h2, mul_assoc (dihedralSimple 0 * _), hs 0, mul_one]

/-- Every element of the infinite dihedral group is `(σ₁ σ₀) ^ k` or `(σ₁ σ₀) ^ k σ₀`. -/
theorem exists_eq_zpow_or (w : CoxeterMatrix.infiniteDihedral.Group) :
    ∃ k : ℤ, w = (dihedralSimple 1 * dihedralSimple 0) ^ k ∨
      w = (dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0 := by
  have hs : ∀ i, dihedralSimple i * dihedralSimple i = 1 := fun i => by simp
  have h1 : ∀ x, dihedralSimple 1 * x =
      dihedralSimple 1 * dihedralSimple 0 * (dihedralSimple 0 * x) := fun x => by
    rw [mul_assoc, ← mul_assoc (dihedralSimple 0), hs 0, one_mul]
  induction w using CoxeterMatrix.infiniteDihedral.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_simple_left w i ih =>
    obtain ⟨k, rfl | rfl⟩ := ih <;> fin_cases i
    · exact ⟨-k, Or.inr (dihedralSimple_zero_mul_zpow k)⟩
    · refine ⟨1 - k, Or.inr ?_⟩
      change dihedralSimple 1 * (dihedralSimple 1 * dihedralSimple 0) ^ k = _
      rw [h1, dihedralSimple_zero_mul_zpow, ← mul_assoc, ← zpow_one_add, sub_eq_add_neg]
    · refine ⟨-k, Or.inl ?_⟩
      change dihedralSimple 0 * ((dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0) = _
      rw [← mul_assoc, dihedralSimple_zero_mul_zpow, mul_assoc, hs 0, mul_one]
    · refine ⟨1 - k, Or.inl ?_⟩
      change dihedralSimple 1 * ((dihedralSimple 1 * dihedralSimple 0) ^ k * dihedralSimple 0) = _
      rw [h1, ← mul_assoc (dihedralSimple 0), dihedralSimple_zero_mul_zpow, mul_assoc (_ ^ (-k)),
        hs 0, mul_one, ← zpow_one_add, sub_eq_add_neg]

/-- `ofInfiniteDihedral` is injective. -/
theorem ofInfiniteDihedral_injective : Function.Injective ofInfiniteDihedral := by
  refine (injective_iff_map_eq_one _).2 fun w hw => ?_
  have hw' : (ofInfiniteDihedral w : ℤ ≃ᵃ[ℤ] ℤ) = affineMap 1 0 := by
    rw [hw, affineMap_one_zero]
    rfl
  obtain ⟨k, rfl | rfl⟩ := exists_eq_zpow_or w
  · rw [coe_ofInfiniteDihedral_zpow] at hw'
    rw [(affineMap_injective hw').2, zpow_zero]
  · rw [coe_ofInfiniteDihedral_zpow_mul] at hw'
    exact absurd (affineMap_injective hw').1 (by decide)

/-- `ofInfiniteDihedral` is surjective. -/
theorem ofInfiniteDihedral_surjective : Function.Surjective ofInfiniteDihedral := by
  rintro ⟨x, hx⟩
  obtain ⟨e, k, rfl⟩ := exists_eq_affineMap x
  rcases units_int_cases e with rfl | rfl
  · exact ⟨_, Subtype.ext (coe_ofInfiniteDihedral_zpow k)⟩
  · exact ⟨_, Subtype.ext (coe_ofInfiniteDihedral_zpow_mul k)⟩

/-- The Coxeter system of infinite dihedral type on the Iwahori–Weyl group of `SL₂`, with the
simple reflections `v ↦ -v` and `v ↦ 1 - v`. -/
noncomputable def coxeterSystem :
    CoxeterSystem CoxeterMatrix.infiniteDihedral sl2.iwahoriWeylGroup :=
  ⟨(MulEquiv.ofBijective ofInfiniteDihedral
    ⟨ofInfiniteDihedral_injective, ofInfiniteDihedral_surjective⟩).symm⟩

/-- The simple reflections of `coxeterSystem`. -/
theorem coxeterSystem_simple (i : Fin 2) : coxeterSystem.simple i = simpleAffine i :=
  ofInfiniteDihedral_simple i

/-- The product of a simple affine reflection with `v ↦ e v + k`. -/
theorem coe_simple_mul (i : Fin 2) (x : sl2.iwahoriWeylGroup) {e : ℤˣ} {k : ℤ}
    (hx : (x : ℤ ≃ᵃ[ℤ] ℤ) = affineMap e k) :
    ((coxeterSystem.simple i * x : sl2.iwahoriWeylGroup) : ℤ ≃ᵃ[ℤ] ℤ) =
      affineMap (-e) ((i : ℕ) - k) := by
  rw [Subgroup.coe_mul, coxeterSystem_simple, coe_simpleAffine, hx]
  ext v
  simp only [AffineEquiv.coe_mul, Function.comp_apply, affineMap_apply, Units.val_neg,
    Units.val_one]
  ring

/-- Multiplication by a simple affine reflection raises the length by at most one. -/
theorem iwahoriLength_simple_mul_le (i : Fin 2) (x : sl2.iwahoriWeylGroup) :
    sl2.iwahoriLength sl2Base (coxeterSystem.simple i * x : sl2.iwahoriWeylGroup) ≤
      sl2.iwahoriLength sl2Base x + 1 := by
  obtain ⟨e, k, hx⟩ := exists_eq_affineMap (x : ℤ ≃ᵃ[ℤ] ℤ)
  rw [coe_simple_mul i x hx, hx, iwahoriLength_affineMap, iwahoriLength_affineMap]
  rcases units_int_cases e with rfl | rfl <;> fin_cases i <;> simp <;> omega

/-- An element of length zero of the Iwahori–Weyl group of `SL₂` is the identity. -/
theorem eq_one_of_iwahoriLength_eq_zero (x : sl2.iwahoriWeylGroup)
    (h : sl2.iwahoriLength sl2Base x = 0) : x = 1 := by
  obtain ⟨e, k, hx⟩ := exists_eq_affineMap (x : ℤ ≃ᵃ[ℤ] ℤ)
  rw [hx, iwahoriLength_affineMap] at h
  apply Subtype.ext
  rw [hx, Subgroup.coe_one, ← affineMap_one_zero]
  rcases units_int_cases e with rfl | rfl
  · simp only [if_true] at h
    rw [show k = 0 by omega]
  · simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false] at h
    omega

/-- An element of positive length of the Iwahori–Weyl group of `SL₂` is shortened by one of the
two simple affine reflections. -/
theorem exists_iwahoriLength_simple_mul_add_one (x : sl2.iwahoriWeylGroup)
    (h : 0 < sl2.iwahoriLength sl2Base x) :
    ∃ i, sl2.iwahoriLength sl2Base (coxeterSystem.simple i * x : sl2.iwahoriWeylGroup) + 1 =
      sl2.iwahoriLength sl2Base x := by
  obtain ⟨e, k, hx⟩ := exists_eq_affineMap (x : ℤ ≃ᵃ[ℤ] ℤ)
  rw [hx, iwahoriLength_affineMap] at h
  have key : ∀ i : Fin 2, sl2.iwahoriLength sl2Base
      (coxeterSystem.simple i * x : sl2.iwahoriWeylGroup) =
        if -e = 1 then (2 * ((i : ℕ) - k)).natAbs else (2 * ((i : ℕ) - k) - 1).natAbs :=
    fun i => by rw [coe_simple_mul i x hx, iwahoriLength_affineMap]
  rw [hx, iwahoriLength_affineMap]
  rcases units_int_cases e with rfl | rfl
  · simp only [if_true] at h ⊢
    rcases lt_or_gt_of_ne (show k ≠ 0 by omega) with hk | hk
    · refine ⟨0, ?_⟩
      rw [key]
      simp
      omega
    · refine ⟨1, ?_⟩
      rw [key]
      simp
      omega
  · simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false] at h ⊢
    rcases le_or_gt k 0 with hk | hk
    · refine ⟨0, ?_⟩
      rw [key]
      simp
      omega
    · refine ⟨1, ?_⟩
      rw [key]
      simp
      omega

/-- The Coxeter length of `coxeterSystem` is the length of the Iwahori–Weyl group of `SL₂`. -/
theorem coxeterSystem_length (x : sl2.iwahoriWeylGroup) :
    coxeterSystem.length x = sl2.iwahoriLength sl2Base x := by
  apply le_antisymm
  · generalize hn : sl2.iwahoriLength sl2Base x = n
    induction n using Nat.strong_induction_on generalizing x with
    | _ n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [eq_one_of_iwahoriLength_eq_zero x hn, coxeterSystem.length_one]
      · obtain ⟨i, hi⟩ := exists_iwahoriLength_simple_mul_add_one x (hn ▸ hpos)
        have h1 := ih _ (by omega) (coxeterSystem.simple i * x) rfl
        have h2 := coxeterSystem.length_mul_le (coxeterSystem.simple i) (coxeterSystem.simple i * x)
        rw [coxeterSystem.simple_mul_simple_cancel_left, coxeterSystem.length_simple] at h2
        omega
  · obtain ⟨ω, hω, rfl⟩ := coxeterSystem.exists_isReduced x
    rw [hω]
    clear hω
    induction ω with
    | nil =>
      rw [coxeterSystem.wordProd_nil, Subgroup.coe_one, ← affineMap_one_zero,
        iwahoriLength_affineMap]
      simp
    | cons i ω ih =>
      rw [coxeterSystem.wordProd_cons, List.length_cons]
      exact (iwahoriLength_simple_mul_le i _).trans (Nat.succ_le_succ ih)

/-- The elements of length one of the Iwahori–Weyl group of `SL₂` that are affine reflections
are `v ↦ -v` and `v ↦ 1 - v`. -/
theorem iwahoriLength_eq_one_and_reflection_iff (s : sl2.iwahoriWeylGroup) :
    (sl2.iwahoriLength sl2Base s = 1 ∧
        ∃ u n, (s : ℤ ≃ᵃ[ℤ] ℤ) = sl2.flip.affineReflection u n) ↔
      s = simpleAffine 0 ∨ s = simpleAffine 1 := by
  obtain ⟨e, k, hs⟩ := exists_eq_affineMap (s : ℤ ≃ᵃ[ℤ] ℤ)
  simp only [Subtype.ext_iff, coe_simpleAffine, hs, iwahoriLength_affineMap,
    sl2_flip_affineReflection]
  constructor
  · rintro ⟨hl, u, n, h⟩
    obtain ⟨rfl, rfl⟩ := affineMap_injective h
    simp only [show (-1 : ℤˣ) ≠ 1 by decide, if_false] at hl
    have hk : n * u = 0 ∨ n * u = 1 := by omega
    rcases hk with hk | hk
    · exact Or.inl (by rw [hk]; rfl)
    · exact Or.inr (by rw [hk]; rfl)
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := affineMap_injective h
      exact ⟨by decide, 1, 0, by simp⟩
    · obtain ⟨rfl, rfl⟩ := affineMap_injective h
      exact ⟨by decide, 1, 1, by simp⟩

/-- An affine reflection of the coweights of `sl2` has odd length. -/
theorem iwahoriLength_flip_affineReflection_odd (u : ℤˣ) (n : ℤ) :
    sl2.iwahoriLength sl2Base (sl2.flip.affineReflection u n) % 2 = 1 := by
  rw [sl2_flip_affineReflection, iwahoriLength_affineMap,
    if_neg (show (-1 : ℤˣ) ≠ 1 by decide)]
  omega

/-- The reflection `v ↦ k - v` in the Iwahori–Weyl group of `SL₂`. -/
def reflection (k : ℤ) : sl2.iwahoriWeylGroup :=
  ⟨affineMap (-1) k, mem_iwahoriWeylGroup _⟩

/-- The value of `reflection`. -/
theorem coe_reflection (k : ℤ) : (reflection k : ℤ ≃ᵃ[ℤ] ℤ) = affineMap (-1) k := rfl

/-- The reflection `v ↦ k - v` has length `|2k - 1|`. -/
theorem iwahoriLength_reflection (k : ℤ) :
    sl2.iwahoriLength sl2Base (reflection k) = (2 * k - 1).natAbs := by
  rw [coe_reflection, iwahoriLength_affineMap, if_neg (by decide)]

/-- The translation `v ↦ v + k` in the Iwahori–Weyl group of `SL₂`. -/
def translation (k : ℤ) : sl2.iwahoriWeylGroup :=
  ⟨affineMap 1 k, mem_iwahoriWeylGroup _⟩

/-- The value of `translation`. -/
theorem coe_translation (k : ℤ) : (translation k : ℤ ≃ᵃ[ℤ] ℤ) = affineMap 1 k := rfl

/-- Translations compose by adding. -/
theorem translation_mul (k m : ℤ) : translation k * translation m = translation (k + m) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_translation, coe_translation, coe_translation, affineMap_mul, one_mul,
    Units.val_one, one_mul]

/-- The translation by `k` has length `|2k|`. -/
theorem iwahoriLength_translation (k : ℤ) :
    sl2.iwahoriLength sl2Base (translation k) = (2 * k).natAbs := by
  rw [coe_translation, iwahoriLength_affineMap, if_pos rfl]

/-- `v ↦ 1 - v` after `v ↦ -v` is the translation by `1`. -/
theorem simpleAffine_one_mul_zero : simpleAffine 1 * simpleAffine 0 = translation 1 := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_simpleAffine, coe_simpleAffine, coe_translation, affineMap_mul]
  rfl

/-- `v ↦ -v` after `v ↦ 1 - v` is the translation by `-1`. -/
theorem simpleAffine_zero_mul_one : simpleAffine 0 * simpleAffine 1 = translation (-1) := by
  apply Subtype.ext
  rw [Subgroup.coe_mul, coe_simpleAffine, coe_simpleAffine, coe_translation, affineMap_mul]
  rfl

/-- The simple affine reflections of `SL₂` have length one. -/
theorem iwahoriLength_simpleAffine (i : Fin 2) :
    sl2.iwahoriLength sl2Base (simpleAffine i) = 1 :=
  ((iwahoriLength_eq_one_and_reflection_iff (simpleAffine i)).2
    (by fin_cases i <;> simp)).1

end RootDatumSl2
