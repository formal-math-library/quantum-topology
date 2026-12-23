/-
Over the integers a map with a cone of small hat rank modulo two keeps a class of infinite order.
-/
import Canon.Lemmas.FloerTheory.Poincare.ConeCount
import Mathlib.Algebra.Field.ZMod
import Mathlib.RingTheory.Localization.Module

/-!
# The count over the integers

For integral coefficients the rank of the hat differential of a cone modulo two is at most the
rank over the rationals, so its hat homology over the rationals is at most that modulo two.  So
among more than that many plus cycles that are independent modulo boundaries, each killed by `U`
up to a non-zero multiple, one has an image of infinite order.

## Main results

* `FloerTheory.Poincare.hasHatRankLE_rat`: the hat rank over the rationals.
* `FloerTheory.Poincare.exists_image_infinite_order`: the cycle whose image has infinite order.
-/

open Module HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.FlavourLevels
open scoped Polynomial

noncomputable section

namespace FloerTheory.Poincare

/-- The levels of hat and of `+` are bounded below. -/
private theorem bddBelow_levels :
    BddBelow Flavour.hat.levels ∧ BddBelow Flavour.plus.levels :=
  ⟨bddBelow_singleton, bddBelow_Ici⟩

/-- Coefficients in the integers, read in a ring. -/
abbrev castCoeff (R : Type*) [Ring R] {G G' : Type*} (c : G → G' → ℤ → ℤ) : G → G' → ℤ → R :=
  fun x y n => (c x y n : R)

/-- A chain with integer coefficients, read in a ring. -/
def castChain (R : Type*) [Ring R] (α : Type*) : (α →₀ ℤ) →+ (α →₀ R) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom R)

@[simp]
theorem castChain_apply (R : Type*) [Ring R] {α : Type*} (v : α →₀ ℤ) (p : α) :
    castChain R α v p = (v p : R) := by
  simp [castChain]

variable {G G' : Type*} [Finite G] [Finite G']

/-- On `+` the variable commutes with the differential. -/
private theorem commute_plus {c : G → G → ℤ → ℚ} (hc : ∀ x y n, n < 0 → c x y n = 0) :
    Commute (lowerLevel ℚ G Flavour.plus.levels) (levelDifferential c Flavour.plus.levels) := by
  refine LinearMap.ext fun v => ?_
  change lowerLevel ℚ G Flavour.plus.levels (levelMap c Flavour.plus.levels v) =
    levelMap c Flavour.plus.levels (lowerLevel ℚ G Flavour.plus.levels v)
  rw [lowerLevel_levelMap _ (isSummable_hat_plus hc).2 hc]

omit [Finite G] [Finite G'] in
/-- Coefficients with no negative multiplicities, read in a ring, have none. -/
theorem castCoeff_neg (R : Type*) [Ring R] {c : G → G' → ℤ → ℤ}
    (hc : ∀ x y n, n < 0 → c x y n = 0) : ∀ x y n, n < 0 → castCoeff R c x y n = 0 :=
  fun x y n hn => by simp [castCoeff, hc x y n hn]

omit [Finite G] in
/-- Reading in a ring commutes with maps given by coefficients. -/
theorem castChain_levelMap (R : Type*) [CommRing R] {L : Set ℤ} (hL : BddBelow L)
    {c : G → G' → ℤ → ℤ} (hc : ∀ x y n, n < 0 → c x y n = 0) (v : G × L →₀ ℤ) :
    castChain R _ (levelMap c L v) = levelMap (castCoeff R c) L (castChain R _ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hr : castChain R (G × L) (Finsupp.single (x, i) r) = Finsupp.single (x, i) (r : R) := by
      simp [castChain]
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [castChain_apply, hr, levelMap_single_apply (isSummable_of_bddBelow hc hL),
      levelMap_single_apply (isSummable_of_bddBelow (castCoeff_neg R hc) hL)]
    simp [castCoeff]

omit [Finite G] in
/-- Reading in a ring commutes with the shifts. -/
theorem castChain_lowerLevel (R : Type*) [CommRing R] {L : Set ℤ} (v : G × L →₀ ℤ) :
    castChain R _ (lowerLevel ℤ G L v) = lowerLevel R G L (castChain R _ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    have hs : ∀ (q : G × L) (s : ℤ),
        castChain R (G × L) (Finsupp.single q s) = Finsupp.single q (s : R) :=
      fun q s => by simp [castChain]
    rw [hs]
    simp only [lowerLevel, Finsupp.linearCombination_single]
    by_cases h : (p.2 : ℤ) - 1 ∈ L
    · rw [dif_pos h, dif_pos h, Finsupp.smul_single, Finsupp.smul_single, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, hs]
    · rw [dif_neg h, dif_neg h, smul_zero, smul_zero, map_zero]

omit [Finite G] in
/-- A chain that is zero over the rationals is zero. -/
theorem castChain_injective (α : Type*) : Function.Injective (castChain ℚ α) := fun v w h =>
  Finsupp.ext fun p => by simpa using DFunLike.congr_fun h p

/-- Every rational chain has a multiple with integer coefficients. -/
theorem exists_castChain_eq_smul {α : Type*} (w : α →₀ ℚ) :
    ∃ (m : ℤ) (v : α →₀ ℤ), m ≠ 0 ∧ castChain ℚ α v = (m : ℚ) • w := by
  classical
  refine ⟨∏ p ∈ w.support, ((w p).den : ℤ), ?_, Finset.prod_ne_zero_iff.2 fun p _ =>
    Int.natCast_ne_zero.2 (w p).den_nz, ?_⟩
  · exact Finsupp.onFinset w.support
      (fun p => if p ∈ w.support then (∏ q ∈ w.support.erase p, ((w q).den : ℤ)) * (w p).num
        else 0) fun p hp => by by_contra h; simp [h] at hp
  refine Finsupp.ext fun p => ?_
  rw [castChain_apply, Finsupp.onFinset_apply, Finsupp.smul_apply, smul_eq_mul]
  split_ifs with hp
  · rw [← Finset.mul_prod_erase _ _ hp]
    push_cast
    linear_combination
      (∏ q ∈ w.support.erase p, ((w q).den : ℚ)) * (Rat.mul_den_eq_num (w p)).symm
  · simp [Finsupp.notMem_support_iff.1 hp]

/-- Integral vectors independent modulo two are independent. -/
theorem linearIndependent_of_modTwo {α ι : Type*} [Fintype ι] {v : ι → α →₀ ℤ}
    (h : LinearIndependent (ZMod 2) fun i => castChain (ZMod 2) α (v i)) :
    LinearIndependent ℤ v := by
  rw [Fintype.linearIndependent_iff] at h ⊢
  suffices ∀ (N : ℕ) (a : ι → ℤ), ∑ i, (a i).natAbs = N → ∑ i, a i • v i = 0 → ∀ i, a i = 0 from
    fun a ha => this _ a rfl ha
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a hN ha i
    have heven : ∀ j, (2 : ℤ) ∣ a j := fun j => by
      have := h (fun j => (a j : ZMod 2)) (Finsupp.ext fun p => by
        have hp := congrArg (fun z : α →₀ ℤ => ((z p : ℤ) : ZMod 2)) ha
        simpa [Finsupp.finsetSum_apply] using hp) j
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd (a j) 2).1 this
    choose b hb using heven
    have hb0 : ∑ j, b j • v j = 0 := by
      have h2 : (2 : ℤ) • ∑ j, b j • v j = 0 := by
        rw [Finset.smul_sum, ← ha]
        simp only [smul_smul, hb]
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    by_contra hi
    refine hi ?_
    rw [hb i, ih (∑ j, (b j).natAbs) ?_ b rfl hb0 i, mul_zero]
    rw [← hN]
    refine Finset.sum_lt_sum (fun j _ => by simp [hb j, Int.natAbs_mul]; omega)
      ⟨i, Finset.mem_univ i, ?_⟩
    have : b i ≠ 0 := fun h0 => hi (by rw [hb i, h0, mul_zero])
    have := Int.natAbs_pos.2 this
    simp [hb i, Int.natAbs_mul]
    omega

/-- **The hat rank over the rationals is at most that modulo two.** -/
theorem hasHatRankLE_rat {c : G → G → ℤ → ℤ} (hc : ∀ x y n, n < 0 → c x y n = 0) {n : ℕ}
    (h : HasHatRankLE (castCoeff (ZMod 2) c) n) : HasHatRankLE (castCoeff ℚ c) n := by
  have : Finite Flavour.hat.levels := (Set.finite_singleton (0 : ℤ)).to_subtype
  have : Fintype (G × Flavour.hat.levels) := Fintype.ofFinite _
  set D₂ := levelMap (castCoeff (ZMod 2) c) Flavour.hat.levels
  set D₀ := levelMap (castCoeff ℚ c) Flavour.hat.levels
  obtain ⟨b⟩ : Nonempty (Basis (Fin (finrank (ZMod 2) (LinearMap.range D₂))) (ZMod 2)
      (LinearMap.range D₂)) := ⟨Module.finBasis _ _⟩
  choose e he using fun i => (b i).2
  choose w hw using fun i => show ∃ w, castChain (ZMod 2) _ w = e i from
    ⟨(e i).mapRange (fun r => (r.val : ℤ)) (by simp), Finsupp.ext fun p => by simp⟩
  have hind : LinearIndependent ℤ fun i => levelMap c Flavour.hat.levels (w i) := by
    refine linearIndependent_of_modTwo ?_
    have hb : LinearIndependent (ZMod 2) ((LinearMap.range D₂).subtype ∘ b) :=
      b.linearIndependent.map' _ (Submodule.ker_subtype _)
    convert hb using 1
    funext i
    rw [Function.comp_apply, Submodule.coe_subtype, ← he i, ← hw i]
    exact castChain_levelMap _ bddBelow_levels.1 hc (w i)
  have hindQ : LinearIndependent ℚ fun i => D₀ (castChain ℚ _ (w i)) := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 ?_
    refine Fintype.linearIndependent_iff.2 fun a ha => Fintype.linearIndependent_iff.1 hind a
      (castChain_injective _ ?_)
    simpa [map_sum, map_zsmul, castChain_levelMap ℚ bddBelow_levels.1 hc] using ha
  have hr : finrank (ZMod 2) (LinearMap.range D₂) ≤ finrank ℚ (LinearMap.range D₀) := by
    have h' := (LinearIndependent.of_comp (LinearMap.range D₀).subtype
      (v := fun i => (⟨_, LinearMap.mem_range_self D₀ (castChain ℚ _ (w i))⟩ : LinearMap.range D₀))
      hindQ).fintype_card_le_finrank
    simpa using h'
  have h1 := D₂.finrank_range_add_finrank_ker
  have h2 := D₀.finrank_range_add_finrank_ker
  rw [Module.finrank_finsupp_self] at h1 h2
  unfold HasHatRankLE at h ⊢
  change finrank ℚ (LinearMap.ker D₀) ≤ n + finrank ℚ (LinearMap.range D₀)
  change finrank (ZMod 2) (LinearMap.ker D₂) ≤ n + finrank (ZMod 2) (LinearMap.range D₂) at h
  omega

variable {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ} {φ : G → G' → ℤ → ℤ}

omit [Finite G] [Finite G'] in
/-- The cone of coefficients read in a ring is the cone read in it. -/
theorem castCoeff_coneCoeff (R : Type*) [CommRing R] :
    castCoeff R (coneCoeff c c' φ) =
      coneCoeff (castCoeff R c) (castCoeff R c') (castCoeff R φ) := by
  funext x y n
  rcases x with x | x <;> rcases y with y | y <;> simp [castCoeff, coneCoeff]

/-- A chain whose reading over the rationals is a boundary is one up to a non-zero multiple. -/
theorem exists_smul_mem_range {L : Set ℤ} (hL : BddBelow L) (hc : ∀ x y n, n < 0 → c x y n = 0)
    {v : G × L →₀ ℤ} (h : castChain ℚ _ v ∈ LinearMap.range (levelMap (castCoeff ℚ c) L)) :
    ∃ r : ℤ, r ≠ 0 ∧ r • v ∈ LinearMap.range (levelMap c L) := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨m, e, hm, he⟩ := exists_castChain_eq_smul w
  refine ⟨m, hm, e, castChain_injective _ ?_⟩
  rw [castChain_levelMap ℚ hL hc, he, map_smul, hw, map_zsmul, Int.cast_smul_eq_zsmul]

omit [Finite G] in
/-- An identity of plus chains over the integers holds over the rationals. -/
theorem castCoeff_comp_eq {H₁ H₂ K : Type*} [Finite H₁] [Finite H₂] [Finite K]
    {a : G → H₁ → ℤ → ℤ} {b : H₁ → K → ℤ → ℤ} {a' : G → H₂ → ℤ → ℤ} {b' : H₂ → K → ℤ → ℤ}
    (ha : ∀ x y n, n < 0 → a x y n = 0) (hb : ∀ x y n, n < 0 → b x y n = 0)
    (ha' : ∀ x y n, n < 0 → a' x y n = 0) (hb' : ∀ x y n, n < 0 → b' x y n = 0)
    (h : ∀ v, levelMap b Flavour.plus.levels (levelMap a Flavour.plus.levels v) =
      levelMap b' Flavour.plus.levels (levelMap a' Flavour.plus.levels v))
    (v : G × Flavour.plus.levels →₀ ℚ) :
    levelMap (castCoeff ℚ b) Flavour.plus.levels
        (levelMap (castCoeff ℚ a) Flavour.plus.levels v) =
      levelMap (castCoeff ℚ b') Flavour.plus.levels
        (levelMap (castCoeff ℚ a') Flavour.plus.levels v) := by
  obtain ⟨m, e, hm, he⟩ := exists_castChain_eq_smul v
  refine smul_right_injective _ (Int.cast_ne_zero.2 hm : (m : ℚ) ≠ 0) ?_
  simp only [← map_smul, ← he, ← castChain_levelMap ℚ bddBelow_levels.2 ha,
    ← castChain_levelMap ℚ bddBelow_levels.2 ha', ← castChain_levelMap ℚ bddBelow_levels.2 hb,
    ← castChain_levelMap ℚ bddBelow_levels.2 hb', h]

/-- **A map with a cone of small hat rank modulo two keeps a class of infinite order.** -/
theorem exists_image_infinite_order (hc : ∀ x y n, n < 0 → c x y n = 0)
    (hc' : ∀ x y n, n < 0 → c' x y n = 0) (hφ : ∀ x y n, n < 0 → φ x y n = 0)
    (hsq : ∀ v, levelMap c Flavour.plus.levels (levelMap c Flavour.plus.levels v) = 0)
    (hsq' : ∀ v, levelMap c' Flavour.plus.levels (levelMap c' Flavour.plus.levels v) = 0)
    (hchain : ∀ v, levelMap c' Flavour.plus.levels (levelMap φ Flavour.plus.levels v) =
      levelMap φ Flavour.plus.levels (levelMap c Flavour.plus.levels v))
    {n : ℕ} (hn : HasHatRankLE (castCoeff (ZMod 2) (coneCoeff c c' φ)) n)
    {ι : Type*} [Fintype ι] (hι : n < Fintype.card ι) {z : ι → G × Flavour.plus.levels →₀ ℤ}
    (hz : ∀ i, levelMap c Flavour.plus.levels (z i) = 0)
    (hind : ∀ a : ι → ℤ, ∑ i, a i • z i ∈ LinearMap.range (levelMap c Flavour.plus.levels) →
      ∀ i, a i = 0)
    (hU : ∀ i, ∃ r : ℤ, r ≠ 0 ∧
      r • lowerLevel ℤ G Flavour.plus.levels (z i) ∈
        LinearMap.range (levelMap c Flavour.plus.levels)) :
    ∃ i, ∀ r : ℤ, r ≠ 0 → r • levelMap φ Flavour.plus.levels (z i) ∉
      LinearMap.range (levelMap c' Flavour.plus.levels) := by
  have hP := bddBelow_levels.2
  have hQ := castCoeff_neg ℚ hc
  have hQ' := castCoeff_neg ℚ hc'
  have hφQ := castCoeff_neg ℚ hφ
  have hsqQ : ∀ v, levelMap (castCoeff ℚ c) Flavour.plus.levels
      (levelMap (castCoeff ℚ c) Flavour.plus.levels v) = 0 := fun v => by
    obtain ⟨m, e, hm, he⟩ := exists_castChain_eq_smul v
    refine (smul_eq_zero.1 ?_).resolve_left (Int.cast_ne_zero.2 hm : (m : ℚ) ≠ 0)
    rw [← map_smul, ← map_smul, ← he, ← castChain_levelMap ℚ hP hc,
      ← castChain_levelMap ℚ hP hc, hsq, map_zero]
  have hsqQ' : ∀ v, levelMap (castCoeff ℚ c') Flavour.plus.levels
      (levelMap (castCoeff ℚ c') Flavour.plus.levels v) = 0 := fun v => by
    obtain ⟨m, e, hm, he⟩ := exists_castChain_eq_smul v
    refine (smul_eq_zero.1 ?_).resolve_left (Int.cast_ne_zero.2 hm : (m : ℚ) ≠ 0)
    rw [← map_smul, ← map_smul, ← he, ← castChain_levelMap ℚ hP hc',
      ← castChain_levelMap ℚ hP hc', hsq', map_zero]
  have hC := commute_plus (c := castCoeff ℚ c) hQ
  have hC' := commute_plus (c := castCoeff ℚ c') hQ'
  let mA : Module ℚ (levelHomology (castCoeff ℚ c) Flavour.plus.levels) :=
    Module.compHom _ (Polynomial.C : ℚ →+* ℚ[X])
  have : IsScalarTower ℚ ℚ[X] (levelHomology (castCoeff ℚ c) Flavour.plus.levels) :=
    ⟨fun k p x => by rw [Polynomial.smul_eq_C_mul, mul_smul]; rfl⟩
  have hcomm := castCoeff_comp_eq hφ hc' hc hφ hchain
  obtain ⟨u, hu⟩ := PolynomialHomology.exists_map hC hC'
    (levelMap (castCoeff ℚ φ) Flavour.plus.levels)
    (fun v hv => (hcomm v).trans ((congrArg _ hv).trans (map_zero _)))
    (fun v => ⟨levelMap (castCoeff ℚ φ) _ v, hcomm v⟩)
    (fun v _ => by
      rw [lowerLevel_levelMap _ (isSummable_hat_plus hφQ).2 hφQ, sub_self]; exact zero_mem _)
  have hcz : ∀ i, levelMap (castCoeff ℚ c) Flavour.plus.levels (castChain ℚ _ (z i)) = 0 :=
    fun i => by rw [← castChain_levelMap ℚ hP hc, hz, map_zero]
  let v : ι → levelHomology (castCoeff ℚ c) Flavour.plus.levels :=
    fun i => cycleClass hC (castChain ℚ _ (z i)) (hcz i)
  have hXv : ∀ i, (Polynomial.X : ℚ[X]) • v i = 0 := fun i => by
    obtain ⟨r, hr, e, he⟩ := hU i
    refine (PolynomialHomology.X_smul_cycleClass hC _ (hcz i)).trans
      ((cycleClass_eq_zero hC).2 ⟨(r : ℚ)⁻¹ • castChain ℚ _ e, ?_⟩)
    change levelMap _ _ _ = _
    rw [map_smul, ← castChain_levelMap ℚ hP hc, he, map_zsmul, ← castChain_lowerLevel,
      ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (Int.cast_ne_zero.2 hr)]
  have hv : LinearIndependent ℚ v := by
    refine (LinearIndependent.iff_fractionRing ℤ ℚ).1 (Fintype.linearIndependent_iff.2 fun a ha => ?_)
    let cl : LinearMap.ker (levelMap (castCoeff ℚ c) Flavour.plus.levels) →+
        levelHomology (castCoeff ℚ c) Flavour.plus.levels :=
      AddMonoidHom.mk' (fun w => cycleClass hC w.1 w.2)
        fun w w' => PolynomialHomology.cycleClass_add hC w.1 w'.1 w.2 w'.2
    let W : LinearMap.ker (levelMap (castCoeff ℚ c) Flavour.plus.levels) :=
      ∑ i, a i • ⟨_, hcz i⟩
    have hsum : cl W = 0 := by
      rw [map_sum, ← ha]
      exact Finset.sum_congr rfl fun i _ => map_zsmul cl _ _
    have hb : (W : G × Flavour.plus.levels →₀ ℚ) ∈
        LinearMap.range (levelMap (castCoeff ℚ c) Flavour.plus.levels) :=
      (cycleClass_eq_zero hC (hv := W.2)).1 hsum
    have hb' : castChain ℚ _ (∑ i, a i • z i) ∈
        LinearMap.range (levelMap (castCoeff ℚ c) Flavour.plus.levels) := by
      simpa [W, map_sum, map_zsmul] using hb
    obtain ⟨r, hr, hmem⟩ := exists_smul_mem_range hP hc hb'
    intro i
    rw [Finset.smul_sum] at hmem
    simp only [smul_smul] at hmem
    exact (mul_eq_zero.1 (hind _ hmem i)).resolve_left hr
  have hcone : HasHatRankLE (coneCoeff (castCoeff ℚ c) (castCoeff ℚ c') (castCoeff ℚ φ)) n := by
    rw [← castCoeff_coneCoeff]
    exact hasHatRankLE_rat (coneCoeff_neg hc hc' hφ) hn
  obtain ⟨i, hi⟩ := exists_map_ne_zero hQ hQ' hφQ hsqQ hsqQ' hcomm hcone hι hv hXv
    (u := u) fun x hx _ => hu x hx
  refine ⟨i, fun r hr hmem => hi ?_⟩
  obtain ⟨e, he⟩ := hmem
  refine (hu _ (hcz i)).trans ((cycleClass_eq_zero hC').2 ⟨(r : ℚ)⁻¹ • castChain ℚ _ e, ?_⟩)
  change levelMap _ _ _ = _
  rw [map_smul, ← castChain_levelMap ℚ hP hc', he, map_zsmul, ← castChain_levelMap ℚ hP hφ,
    ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ (Int.cast_ne_zero.2 hr)]

end FloerTheory.Poincare

end
