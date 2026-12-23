/-
The plus homology of a complex with two generators.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.HomogeneousGenerator

/-!
# Two towers with an infinite cyclic plus homology

A complex with two generators `u`, `v` whose arrows go from `u` to `v`, with the count one or minus
one in multiplicity one and none below, has an infinite cyclic plus homology: the tower of `v` is
bounded by that of `u`, and what is left is the bottom of the latter.

## Main results

* `FurtherProofs.ContactClass.IsFreeGenerator.nonempty_equiv`: a free generator.
* `FurtherProofs.ContactClass.nonempty_equiv_of_two_towers`: the two towers.
-/

open HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Levels

variable {R G : Type*} [CommRing R] {L : Set ℤ} {c : G → G → ℤ → R}

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  classical
  have hu : (⋃ y : G, (fun k : ℤ => (y, k)) ''
      {k : ℤ | k ∈ L ∧ c x y ((i : ℤ) - k) ≠ 0}).Finite :=
    Set.finite_iUnion fun y => (hfin x y i i.2).image _
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine (hu.preimage (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_).subset fun p hp => ?_
    · intro p _ q _ h
      have h1 := Prod.ext_iff.1 h
      exact Prod.ext h1.1 (Subtype.ext h1.2)
    · have hne : c x p.1 ((i : ℤ) - p.2) ≠ 0 := fun h0 => Function.mem_support.1 hp
        (show Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) = 0 by rw [h0, Finsupp.single_zero])
      exact Set.mem_preimage.2 (Set.mem_iUnion.2 ⟨p.1, (p.2 : ℤ), ⟨p.2.2, hne⟩, rfl⟩)
  have hd : levelDifferential c L (Finsupp.single (x, i) r) =
      r • ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) := by
    simp only [levelDifferential, Finsupp.linearCombination_single]
  have h1 : (∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2))) (y, k) =
      ∑ᶠ p : G × L, Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) :=
    AddMonoidHom.map_finsum (Finsupp.applyAddHom (y, k) : (G × L →₀ R) →+ R) hs
  have h0 : ∀ p : G × L, p ≠ (y, k) →
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2)) (y, k) = 0 :=
    fun p hp => by rw [Finsupp.single_apply, if_neg hp]
  rw [hd, Finsupp.smul_apply, smul_eq_mul, h1]
  exact congrArg (r * ·) ((finsum_eq_single _ _ h0).trans Finsupp.single_eq_same)

/-- On levels bounded below the sums of the differential are finite. -/
private theorem finite_of_bddBelow (hneg : ∀ x y n, n < 0 → c x y n = 0) (hL : BddBelow L)
    (x y : G) (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite := by
  obtain ⟨m, hm⟩ := hL
  refine (Set.finite_Icc m i).subset fun k hk => ⟨hm hk.1, ?_⟩
  by_contra h
  exact hk.2 (hneg x y _ (by omega))

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

/-- `U` on a generator that it does not kill. -/
private theorem lowerLevel_single_of_mem (p : G × L) (r : R) (h : (p.2 : ℤ) - 1 ∈ L) :
    lowerLevel R G L (Finsupp.single p r) =
      Finsupp.single (p.1, (⟨(p.2 : ℤ) - 1, h⟩ : L)) r := by
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_pos h]
  change r • Finsupp.single (p.1, (⟨(p.2 : ℤ) - 1, h⟩ : L)) (1 : R) = _
  rw [Finsupp.smul_single, smul_eq_mul, mul_one]

/-- `U` on a generator that it kills. -/
private theorem lowerLevel_single_of_notMem (p : G × L) (r : R) (h : (p.2 : ℤ) - 1 ∉ L) :
    lowerLevel R G L (Finsupp.single p r) = 0 := by
  simp only [lowerLevel, Finsupp.linearCombination_single]
  rw [dif_neg h, smul_zero]

/-- A coordinate of `U`. -/
private theorem lowerLevel_apply_of_mem (v : G × L →₀ R) (y : G) (k : L) (hk : (k : ℤ) + 1 ∈ L) :
    lowerLevel R G L v (y, k) = v (y, (⟨(k : ℤ) + 1, hk⟩ : L)) := by
  classical
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.add_apply]
  | single p r =>
    by_cases hi : (p.2 : ℤ) - 1 ∈ L
    · rw [lowerLevel_single_of_mem p r hi, Finsupp.single_apply, Finsupp.single_apply]
      refine if_congr ⟨fun e => ?_, fun e => ?_⟩ rfl rfl
      · have h1 : p.1 = y := (congrArg (fun q : G × L => q.1) e :)
        have h2 : (p.2 : ℤ) - 1 = k := (congrArg (fun q : G × L => (q.2 : ℤ)) e :)
        exact Prod.ext h1 (Subtype.ext (show (p.2 : ℤ) = (k : ℤ) + 1 by omega))
      · have h1 : p.1 = y := (congrArg (fun q : G × L => q.1) e :)
        have h2 : (p.2 : ℤ) = (k : ℤ) + 1 := (congrArg (fun q : G × L => (q.2 : ℤ)) e :)
        exact Prod.ext h1 (Subtype.ext (show (p.2 : ℤ) - 1 = k by omega))
    · rw [lowerLevel_single_of_notMem p r hi, Finsupp.coe_zero, Pi.zero_apply,
        Finsupp.single_apply, if_neg]
      intro e
      have h2 : (p.2 : ℤ) = (k : ℤ) + 1 := (congrArg (fun q : G × L => (q.2 : ℤ)) e :)
      exact hi (by rw [h2, add_sub_cancel_right]; exact k.2)

/-- On `+` the variable commutes with the differential. -/
private theorem commute_plus [Finite G] (hneg : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel R G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  have hfin := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  have h : lowerLevel R G Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels =
      levelDifferential c Flavour.plus.levels ∘ₗ lowerLevel R G Flavour.plus.levels := by
    refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, k⟩ => ?_
    have hk0 : (0 : ℤ) ≤ k := k.2
    have hk : (k : ℤ) + 1 ∈ Flavour.plus.levels := (mP _).2 (by omega)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, lowerLevel_apply_of_mem _ y k hk,
      levelDifferential_single_apply hfin]
    by_cases hi : (i : ℤ) - 1 ∈ Flavour.plus.levels
    · rw [lowerLevel_single_of_mem (x, i) r hi, levelDifferential_single_apply hfin]
      change r * c x y ((i : ℤ) - ((k : ℤ) + 1)) = r * c x y ((i : ℤ) - 1 - k)
      rw [show (i : ℤ) - ((k : ℤ) + 1) = (i : ℤ) - 1 - k by omega]
    · have hi0 : ¬ (0 : ℤ) ≤ (i : ℤ) - 1 := hi
      rw [lowerLevel_single_of_notMem (x, i) r hi, map_zero, Finsupp.coe_zero, Pi.zero_apply]
      exact mul_eq_zero_of_right _
        (hneg _ _ _ (show (i : ℤ) - ((k : ℤ) + 1) < 0 by omega))
  exact h

end Levels

/-- A homology with a free generator is infinite cyclic. -/
theorem IsFreeGenerator.nonempty_equiv {M : Type*} [AddCommGroup M] {U δ : Module.End ℤ M} {g : M}
    (hg : IsFreeGenerator δ g) (h : Commute U δ) : Nonempty (polynomialHomology U δ ≃+ ℤ) := by
  have hn : ∀ n : ℤ, n • cycleClass h g hg.cycle = cycleClass h (n • g)
      (by rw [map_zsmul, hg.cycle, smul_zero]) := fun n => by
    rw [← C_smul_cycleClass h n hg.cycle, eq_intCast (Polynomial.C : ℤ →+* ℤ[X]),
      Int.cast_smul_eq_zsmul]
  refine ⟨(AddEquiv.ofBijective (zmultiplesHom _ (cycleClass h g hg.cycle))
    ⟨(injective_iff_map_eq_zero _).2 fun n h0 => ?_, fun v => ?_⟩).symm⟩
  · rw [zmultiplesHom_apply, hn] at h0
    obtain ⟨b, hb⟩ := (cycleClass_eq_zero h).1 h0
    exact hg.eq_zero hb
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq h v
    obtain ⟨n, b, hb⟩ := hg.exists_eq v hv
    refine ⟨n, ?_⟩
    rw [zmultiplesHom_apply, hn]
    exact cycleClass_eq h ⟨-b, by rw [map_neg, hb]; abel⟩

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ}

/-- A coordinate of the differential of the plus complex. -/
theorem levelDifferential_plus_apply (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (w : G × Flavour.plus.levels →₀ ℤ) (y : G) (k : Flavour.plus.levels) :
    levelDifferential c Flavour.plus.levels w (y, k) =
      w.sum fun p r => r * c p.1 y ((p.2 : ℤ) - k) := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw =>
    rw [map_add, Finsupp.add_apply, hv, hw, Finsupp.sum_add_index' (by simp) (by intros; ring)]
  | single p r =>
    rw [levelDifferential_single_apply
      (fun x y i _ => finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i),
      Finsupp.sum_single_index (by simp)]

/-- **Two towers.**  Let the complex have two generators `u`, `v` without arrows from one to
itself, and let the arrows from `u` to `v` have positive multiplicity, those of multiplicity one
with the count one or minus one.  Then the plus homology is infinite cyclic. -/
theorem nonempty_equiv_of_two_towers {u v : G} (huv : u ≠ v) (hG : ∀ x, x = u ∨ x = v)
    (huu : ∀ n, c u u n = 0) (hvv : ∀ n, c v v n = 0) (hlt : ∀ n < 1, c u v n = 0)
    (hone : IsUnit (c u v 1)) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0) :
    Nonempty (levelHomology c Flavour.plus.levels ≃+ ℤ) := by
  classical
  have hfP := fun x y i (_ : i ∈ Flavour.plus.levels) =>
    finite_of_bddBelow (c := c) hneg bddBelow_levels.2 x y i
  have mP : ∀ i : ℤ, i ∈ Flavour.plus.levels ↔ 0 ≤ i := fun i => Iff.rfl
  set δ := levelDifferential c Flavour.plus.levels with hδ
  -- there are no arrows back
  have hvu : ∀ n, c v u n = 0 := by
    by_contra! hex
    obtain ⟨n, hn⟩ := hex
    have hn0 : 0 ≤ n := by
      by_contra h
      exact hn (hneg v u n (by omega))
    lift n to ℕ using hn0
    have hex : ∃ n : ℕ, c v u n ≠ 0 := ⟨n, hn⟩
    obtain ⟨m, hm, hmin⟩ : ∃ m : ℕ, c v u m ≠ 0 ∧ ∀ k < m, c v u k = 0 :=
      ⟨Nat.find hex, Nat.find_spec hex, fun k hk => not_not.1 (Nat.find_min hex hk)⟩
    have h1 := DFunLike.congr_fun (LinearMap.congr_fun hsq
      (Finsupp.single (v, ⟨(m : ℤ) + 1, (mP _).2 (by omega)⟩) 1)) (v, ⟨0, (mP 0).2 le_rfl⟩)
    rw [LinearMap.comp_apply, levelDifferential_plus_apply hneg,
      Finsupp.sum_eq_single (u, ⟨1, (mP 1).2 zero_le_one⟩)] at h1
    · rw [levelDifferential_single_apply hfP] at h1
      simp only [one_mul, add_sub_cancel_right, sub_zero] at h1
      exact mul_ne_zero hm hone.ne_zero h1
    · rintro ⟨x, j, hj⟩ h2 h3
      rw [levelDifferential_single_apply hfP, one_mul] at h2 ⊢
      simp only [sub_zero] at h2 ⊢
      have hj0 : 0 ≤ j := hj
      rcases hG x with rfl | rfl
      · by_cases hj1 : j < 1
        · rw [hlt j hj1, mul_zero]
        · refine absurd ?_ h2
          have hj2 : j ≠ 1 := fun e => h3 (by subst e; rfl)
          by_cases h4 : (m : ℤ) + 1 - j < 0
          · exact hneg _ _ _ h4
          · have := hmin ((m : ℤ) + 1 - j).toNat (by omega)
            rwa [Int.toNat_of_nonneg (by omega)] at this
      · rw [hvv, zero_mul]
    · intro _
      exact zero_mul _
  refine IsFreeGenerator.nonempty_equiv (U := lowerLevel ℤ G Flavour.plus.levels)
    (g := Finsupp.single (u, ⟨0, (mP 0).2 le_rfl⟩) 1) ⟨?_, fun w hw => ?_, fun {n b} hb => ?_⟩
    (commute_plus (R := ℤ) hneg)
  · refine Finsupp.ext fun ⟨y, k⟩ => ?_
    rw [levelDifferential_single_apply hfP, Finsupp.coe_zero, Pi.zero_apply, one_mul]
    have hk : (0 : ℤ) ≤ k := k.2
    rcases hG y with rfl | rfl
    · exact huu _
    · exact hlt _ (by simp only; omega)
  · -- the upper part of the first tower has no cycles
    have hw0 : ∀ i : Flavour.plus.levels, 0 < (i : ℤ) → w (u, i) = 0 := by
      by_contra! hex
      obtain ⟨i, hi, hwi⟩ := hex
      obtain ⟨⟨x, j⟩, hp, hmax⟩ := (w.support.filter fun p => p.1 = u).exists_max_image
        (fun p => (p.2 : ℤ)) ⟨(u, i), by simpa using hwi⟩
      obtain ⟨hj, rfl⟩ := Finset.mem_filter.1 hp
      have hij : (i : ℤ) ≤ j := hmax (x, i) (by simpa using hwi)
      have h1 := DFunLike.congr_fun hw (v, ⟨(j : ℤ) - 1, (mP _).2 (by omega)⟩)
      rw [levelDifferential_plus_apply hneg, Finsupp.sum_eq_single (x, j)] at h1
      · simp only [sub_sub_cancel] at h1
        exact mul_ne_zero (Finsupp.mem_support_iff.1 hj) hone.ne_zero h1
      · rintro ⟨y, k⟩ h2 h3
        rcases hG y with rfl | rfl
        · have h4 := hmax (y, k) (by simpa using h2)
          have h5 : (k : ℤ) ≠ j := fun e => h3 (Prod.ext rfl (Subtype.ext e))
          simp only at h4 ⊢
          rw [hlt _ (by omega), mul_zero]
        · rw [hvv, mul_zero]
      · intro _
        exact zero_mul _
    -- the second tower bounds
    have hb : ∀ (N : ℕ) (w : G × Flavour.plus.levels →₀ ℤ), (∀ i, w (u, i) = 0) →
        (∀ i : Flavour.plus.levels, (N : ℤ) ≤ i → w (v, i) = 0) → ∃ b, δ b = w := by
      intro N
      induction N with
      | zero =>
        intro w hu hv
        refine ⟨0, Finsupp.ext fun ⟨y, i⟩ => ?_⟩
        rw [map_zero]
        rcases hG y with rfl | rfl
        · exact (hu i).symm
        · exact (hv i i.2).symm
      | succ N ih =>
        intro w hu hv
        obtain ⟨ε, hε⟩ := hone
        obtain ⟨b, hb⟩ := ih (w - δ (Finsupp.single (u, ⟨(N : ℤ) + 1, (mP _).2 (by omega)⟩)
          (w (v, ⟨N, (mP _).2 (by omega)⟩) * ε))) (fun i => by
            rw [Finsupp.sub_apply, hu, levelDifferential_single_apply hfP, huu, mul_zero, sub_zero])
          fun i hi => by
            rw [Finsupp.sub_apply, levelDifferential_single_apply hfP]
            simp only
            rcases hi.eq_or_lt with h1 | h1
            · obtain ⟨i, hi'⟩ := i
              obtain rfl : (N : ℤ) = i := h1
              rw [add_sub_cancel_left, ← hε, mul_assoc, ← Units.val_mul, Int.units_mul_self,
                Units.val_one, mul_one, sub_self]
            · rw [hv i (by push_cast; omega), hlt _ (by omega), mul_zero, sub_zero]
        exact ⟨b + Finsupp.single (u, ⟨(N : ℤ) + 1, (mP _).2 (by omega)⟩)
          (w (v, ⟨N, (mP _).2 (by omega)⟩) * ε), by rw [map_add, hb, sub_add_cancel]⟩
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ p ∈ w.support, (p.2 : ℤ) < N := by
      obtain ⟨N, hN⟩ := (w.support.image fun p => (p.2 : ℤ)).bddAbove
      refine ⟨(N + 1).toNat, fun p hp => ?_⟩
      have h1 := hN (Finset.mem_coe.2 (Finset.mem_image_of_mem (fun p => (p.2 : ℤ)) hp))
      have h2 : (0 : ℤ) ≤ p.2 := p.2.2
      omega
    refine ⟨w (u, ⟨0, (mP 0).2 le_rfl⟩), hb N _ (fun i => ?_) fun i hi => ?_⟩
    · rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul]
      rcases (show (0 : ℤ) ≤ i from i.2).eq_or_lt with h1 | h1
      · obtain ⟨i, hi⟩ := i
        obtain rfl : 0 = i := h1
        rw [Finsupp.single_eq_same, mul_one, sub_self]
      · rw [hw0 i h1, Finsupp.single_eq_of_ne fun e => h1.ne' (congrArg (fun p => (p.2 : ℤ)) e),
          mul_zero, sub_zero]
    · rw [Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul,
        Finsupp.single_eq_of_ne fun e => huv (congrArg Prod.fst e).symm, mul_zero, sub_zero]
      by_contra h1
      exact (hN _ (Finsupp.mem_support_iff.2 h1)).not_ge hi
  · have h1 := DFunLike.congr_fun hb (u, ⟨0, (mP 0).2 le_rfl⟩)
    rw [levelDifferential_plus_apply hneg, Finsupp.sum, Finset.sum_eq_zero fun p _ => by
      rcases hG p.1 with h2 | h2
      · rw [h2, huu, mul_zero]
      · rw [h2, hvu, mul_zero]] at h1
    simpa using h1.symm

end FurtherProofs.ContactClass
