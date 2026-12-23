/-
Reduction modulo two of the homogeneous classes that generate the plus group.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.ContactCurves.CobordismReduction
import Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

/-!
# Reduction modulo two of generators of the plus group

When the plus homology of a complex over the integers is infinite cyclic, every cycle modulo two
is the reduction of a cycle, as the homology has no element of order two.  So a homogeneous hat
class whose image generates the plus group over the integers reduces to one whose image generates
the plus group over the field with two elements.  In particular the reduction is not zero.

## Main results

* `FurtherProofs.ContactClass.isHomogeneousGenerator_of_isModTwoReduction`: the reduction.
* `FurtherProofs.ContactClass.ne_zero_of_isModTwoReduction`: it is not zero.
-/

open HeegaardFloer FloerAnalysis ContactCurves.CobordismReduction
open HeegaardFloer.PolynomialHomology HeegaardFloer.AnalyticDiagram
open scoped Polynomial

open private FlavourLevels.levelShift FlavourLevels.levelShift_apply FlavourLevels.lowerLevel_eq
  FlavourLevels.levelDifferential_single_apply FlavourLevels.finite_of_finite
  FlavourLevels.finite_of_bddBelow FlavourLevels.levelShift_levelDifferential
  FlavourLevels.commute_lowerLevel FlavourLevels.bddBelow_levels FlavourLevels.commute_hat_plus
  from Canon.Lemmas.FloerAnalysis.Flavours.LevelExact

noncomputable section

namespace FurtherProofs.ContactClass

/-- A chain of integers whose reduction vanishes is twice a chain. -/
theorem exists_eq_two_smul {α : Type*} {v : α →₀ ℤ} (hv : mapTwo α v = 0) :
    ∃ t : α →₀ ℤ, v = (2 : ℤ) • t := by
  refine ⟨v.mapRange (· / 2) (by norm_num), Finsupp.ext fun a => ?_⟩
  have h : ((v a : ℤ) : ZMod 2) = 0 := by simpa using DFunLike.congr_fun hv a
  have h2 := (ZMod.intCast_zmod_eq_zero_iff_dvd (v a) 2).1 h
  simp only [Finsupp.smul_apply, Finsupp.mapRange_apply, smul_eq_mul]
  omega

/-- A constant polynomial multiplies the cycle of a class. -/
theorem C_smul_cycleClass {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]
    {U δ : Module.End R M} (h : Commute U δ) (k : R) {v : M} (hv : δ v = 0) :
    Polynomial.C k • cycleClass h v hv = cycleClass h (k • v) (by rw [map_smul, hv, smul_zero]) :=
  congrArg Submodule.Quotient.mk (Subtype.ext (by simp))

variable {G : Type*} [Finite G] {c : G → G → ℤ → ℤ} {c₂ : G → G → ℤ → ZMod 2}

/-- On the plus complex reduction commutes with the differentials of coefficients that reduce. -/
theorem mapTwo_levelDifferential_plus (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    (hneg : ∀ x y n, n < 0 → c x y n = 0) (v : G × Flavour.plus.levels →₀ ℤ) :
    mapTwo _ (levelDifferential c Flavour.plus.levels v) =
      levelDifferential c₂ Flavour.plus.levels (mapTwo _ v) := by
  have hneg₂ : ∀ x y n, n < 0 → c₂ x y n = 0 := fun x y n hn => by
    rw [← hc, hneg x y n hn, Int.cast_zero]
  have hb := FlavourLevels.bddBelow_levels.2
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    refine Finsupp.ext fun ⟨y, k⟩ => ?_
    simp [FlavourLevels.levelDifferential_single_apply
        (fun x y i _ => FlavourLevels.finite_of_bddBelow hneg hb x y i),
      FlavourLevels.levelDifferential_single_apply
        (fun x y i _ => FlavourLevels.finite_of_bddBelow hneg₂ hb x y i), hc]

/-- The differential modulo two of the plus complex squares to zero when one over the integers
that reduces to it does. -/
theorem levelDifferential_comp_self_of_reduces (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0) :
    levelDifferential c₂ Flavour.plus.levels ∘ₗ levelDifferential c₂ Flavour.plus.levels = 0 := by
  refine LinearMap.ext fun u => ?_
  obtain ⟨u, rfl⟩ : ∃ u', mapTwo _ u' = u :=
    ⟨u.mapRange (fun z => (z.val : ℤ)) (by simp), Finsupp.ext fun p => by simp⟩
  rw [LinearMap.comp_apply, ← mapTwo_levelDifferential_plus hc hneg,
    ← mapTwo_levelDifferential_plus hc hneg, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply,
    map_zero, LinearMap.zero_apply]

/-- **The generator reduces to the generator.**  Let the differential of the plus complex over the
integers square to zero and its homology be infinite cyclic.  Then a homogeneous hat class whose
image generates it reduces to such a class over the field with two elements. -/
theorem isHomogeneousGenerator_of_isModTwoReduction
    (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n) (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (e : levelHomology c Flavour.plus.levels ≃+ ℤ) {r : G → G → Prop}
    {h : levelHomology c Flavour.hat.levels} {g : levelHomology c₂ Flavour.hat.levels}
    (hh : IsHomogeneousGenerator.model c r h) (hg : IsModTwoReduction h g) :
    IsHomogeneousGenerator.model c₂ r g := by
  have hneg₂ : ∀ x y n, n < 0 → c₂ x y n = 0 := fun x y n hn => by
    rw [← hc, hneg x y n hn, Int.cast_zero]
  have hcomm := (FlavourLevels.commute_hat_plus (R := ℤ) hneg).2
  have hcomm₂ := (FlavourLevels.commute_hat_plus (R := ZMod 2) hneg₂).2
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, hr, hgen⟩ := hh
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw hr
  have hv0 := (mem_stableCycles (commute_lowerLevel_hat c)).1 hv
  have hw0 := (mem_stableCycles hcomm).1 hw
  have hv2 : levelDifferential c₂ Flavour.hat.levels (mapTwo _ v) = 0 := by
    rw [← mapTwo_levelDifferential hc, hv0, map_zero]
  have hw2 : levelDifferential c₂ Flavour.plus.levels (mapTwo _ w) = 0 := by
    rw [← mapTwo_levelDifferential_plus hc hneg, hw0, map_zero]
  -- the reduction of the class is that of this cycle
  have hg' : g = cycleClass (commute_lowerLevel_hat c₂) (mapTwo _ v) hv2 :=
    (existsUnique_isModTwoReduction_hat hc _).unique hg
      ⟨⟨_, hv⟩, ⟨_, (mem_stableCycles (commute_lowerLevel_hat c₂)).2 hv2⟩, rfl, by simp, rfl⟩
  refine ⟨⟨_, (mem_stableCycles (commute_lowerLevel_hat c₂)).2 hv2⟩,
    ⟨_, (mem_stableCycles hcomm₂).2 hw2⟩, hg'.symm, ?_, ?_, fun u => ?_⟩
  · simp only [LinearEquiv.symm_apply_apply, hvw]
    exact (Finsupp.mapDomain_mapRange _ v (Int.castAddHom (ZMod 2)) (map_zero _)
      (map_add _)).symm
  · simp only [LinearEquiv.symm_apply_apply]
    intro p hp p' hp'
    exact hr p (Finsupp.support_mapRange (hf := map_zero _) hp) p'
      (Finsupp.support_mapRange (hf := map_zero _) hp')
  · obtain ⟨u, hu, rfl⟩ := exists_cycleClass_eq hcomm₂ u
    -- a chain of integers over the cycle, whose boundary is twice a boundary
    obtain ⟨u', rfl⟩ : ∃ u', mapTwo _ u' = u :=
      ⟨u.mapRange (fun z => (z.val : ℤ)) (by simp), Finsupp.ext fun p => by simp⟩
    rw [← mapTwo_levelDifferential_plus hc hneg] at hu
    obtain ⟨t, ht⟩ := exists_eq_two_smul hu
    have ht0 : levelDifferential c Flavour.plus.levels t = 0 := by
      have h2 := LinearMap.congr_fun hsq u'
      rw [LinearMap.comp_apply, ht, map_smul, LinearMap.zero_apply] at h2
      exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
    have htc : cycleClass hcomm t ht0 = 0 := by
      have h2 : Polynomial.C (2 : ℤ) • cycleClass hcomm t ht0 = 0 := by
        rw [C_smul_cycleClass]
        exact (cycleClass_eq_zero hcomm).2 ⟨u', ht⟩
      rw [show Polynomial.C (2 : ℤ) = 2 from map_ofNat _ 2, two_smul] at h2
      have h3 : e (cycleClass hcomm t ht0) + e (cycleClass hcomm t ht0) = 0 :=
        (map_add e _ _).symm.trans ((congrArg e h2).trans (map_zero e))
      exact (map_eq_zero_iff e e.injective).1 (by omega)
    obtain ⟨s, hs⟩ := (cycleClass_eq_zero hcomm).1 htc
    have hus : levelDifferential c Flavour.plus.levels (u' - (2 : ℤ) • s) = 0 := by
      rw [map_sub, map_smul, hs, ht, sub_self]
    obtain ⟨k, hk⟩ := hgen (cycleClass hcomm _ hus)
    replace hk : Polynomial.C k • cycleClass hcomm w hw0 = cycleClass hcomm _ hus := hk
    rw [C_smul_cycleClass] at hk
    obtain ⟨b, hb⟩ := FloerAnalysis.PolynomialHomology.sub_mem_range hcomm hk
    refine ⟨k, (C_smul_cycleClass hcomm₂ _ hw2).trans (cycleClass_eq hcomm₂ ⟨mapTwo _ b, ?_⟩)⟩
    rw [← mapTwo_levelDifferential_plus hc hneg, hb]
    refine Finsupp.ext fun p => ?_
    simp [show (2 : ZMod 2) = 0 from rfl]

omit [Finite G] in
/-- The inclusion of the chains of level zero is a shift of levels. -/
theorem inclusion_eq_levelShift {R : Type*} [CommRing R] (v : G × Flavour.hat.levels →₀ R) :
    IsHomogeneousGenerator.inclusion v =
      FlavourLevels.levelShift R G 0 Flavour.hat.levels Flavour.plus.levels v := by
  refine Finsupp.induction_linear v (by simp [IsHomogeneousGenerator.inclusion])
    (fun a b ha hb => ?_) fun q r => ?_
  · rw [map_add, ← ha, ← hb]
    exact Finsupp.mapDomain_add
  · obtain ⟨x, i, hi⟩ := q
    obtain rfl : i = 0 := hi
    refine Finsupp.mapDomain_single.trans ?_
    rw [FlavourLevels.levelShift, Finsupp.linearCombination_single,
      dif_pos (show (0 : ℤ) + 0 ∈ Flavour.plus.levels from le_refl (0 : ℤ)), Finsupp.smul_single,
      smul_eq_mul, mul_one]
    rfl

/-- **The generator does not reduce to zero.**  Let the differential of the plus complex over the
integers square to zero and its homology be infinite cyclic.  Then a homogeneous hat class whose
image generates it has a reduction modulo two that is not zero. -/
theorem ne_zero_of_isModTwoReduction (hc : ∀ x y n, (c x y n : ZMod 2) = c₂ x y n)
    (hneg : ∀ x y n, n < 0 → c x y n = 0)
    (hsq : levelDifferential c Flavour.plus.levels ∘ₗ levelDifferential c Flavour.plus.levels = 0)
    (e : levelHomology c Flavour.plus.levels ≃+ ℤ) {r : G → G → Prop}
    {h : levelHomology c Flavour.hat.levels} {g : levelHomology c₂ Flavour.hat.levels}
    (hh : IsHomogeneousGenerator.model c r h) (hg : IsModTwoReduction h g) : g ≠ 0 := by
  rintro rfl
  have hcomm := (FlavourLevels.commute_hat_plus (R := ℤ) hneg).2
  obtain ⟨⟨v, hv⟩, ⟨w, hw⟩, rfl, hvw, -, hgen⟩ := hh
  obtain ⟨v, rfl⟩ := (Module.AEval'.of _).surjective v
  obtain ⟨w, rfl⟩ := (Module.AEval'.of _).surjective w
  simp only [LinearEquiv.symm_apply_apply] at hvw
  have hv0 := (mem_stableCycles (commute_lowerLevel_hat c)).1 hv
  have hw0 := (mem_stableCycles hcomm).1 hw
  have hv2 : levelDifferential c₂ Flavour.hat.levels (mapTwo _ v) = 0 := by
    rw [← mapTwo_levelDifferential hc, hv0, map_zero]
  -- the cycle is the sum of a boundary and twice a chain
  have hg' : cycleClass (commute_lowerLevel_hat c₂) (mapTwo _ v) hv2 = 0 :=
    (existsUnique_isModTwoReduction_hat hc _).unique
      ⟨⟨_, hv⟩, ⟨_, (mem_stableCycles (commute_lowerLevel_hat c₂)).2 hv2⟩, rfl, by simp, rfl⟩ hg
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero (commute_lowerLevel_hat c₂)).1 hg'
  obtain ⟨b, rfl⟩ : ∃ u', mapTwo _ u' = u :=
    ⟨u.mapRange (fun z => (z.val : ℤ)) (by simp), Finsupp.ext fun p => by simp⟩
  rw [← mapTwo_levelDifferential hc] at hu
  obtain ⟨t, ht⟩ := exists_eq_two_smul (v := v - levelDifferential c Flavour.hat.levels b)
    (by rw [map_sub, hu, sub_self])
  -- so the generator is twice a class
  set ι := FlavourLevels.levelShift ℤ G 0 Flavour.hat.levels Flavour.plus.levels
  have hι : ∀ x, ι (levelDifferential c Flavour.hat.levels x) =
      levelDifferential c Flavour.plus.levels (ι x) :=
    FlavourLevels.levelShift_levelDifferential
      (fun x y i _ => FlavourLevels.finite_of_bddBelow hneg FlavourLevels.bddBelow_levels.1 x y i)
      (fun x y i _ => FlavourLevels.finite_of_bddBelow hneg FlavourLevels.bddBelow_levels.2 x y i)
      hneg 0 fun i hi k hk => by
        have h1 : i = 0 := hi
        have h2 : 0 ≤ k := hk
        refine (eq_or_lt_of_le h2).imp (fun h3 => ?_) fun h3 => by omega
        exact iff_of_true (show k - 0 = 0 by omega) (show 0 ≤ i + 0 by omega)
  have hwt : w = levelDifferential c Flavour.plus.levels (ι b) + (2 : ℤ) • ι t := by
    rw [hvw, inclusion_eq_levelShift, ← hι, ← map_smul, ← ht, ← map_add]
    congr 1
    abel
  have ht0 : levelDifferential c Flavour.plus.levels (ι t) = 0 := by
    rw [hwt, map_add, map_smul, ← LinearMap.comp_apply, hsq, LinearMap.zero_apply, zero_add] at hw0
    exact (smul_eq_zero.1 hw0).resolve_left two_ne_zero
  obtain ⟨T, hT⟩ : ∃ T : levelHomology c Flavour.plus.levels,
      cycleClass hcomm w hw0 = Polynomial.C (2 : ℤ) • T := ⟨cycleClass hcomm (ι t) ht0, by
    refine Eq.trans ?_ (C_smul_cycleClass hcomm 2 ht0).symm
    exact cycleClass_eq hcomm ⟨ι b, by rw [hwt, add_sub_cancel_right]⟩⟩
  -- which is impossible in an infinite cyclic group
  have hC : ∀ (k : ℤ) x, e (Polynomial.C k • x) = k * e x := fun k x => by
    rw [eq_intCast Polynomial.C k, Int.cast_smul_eq_zsmul, map_zsmul, smul_eq_mul]
  obtain ⟨l, hl⟩ := hgen (e.symm 1)
  have h3 : l * (2 * e T) = 1 := by
    rw [← hC, ← hC, ← e.apply_symm_apply 1, ← hl]
    exact congrArg (fun x => e (Polynomial.C l • x)) hT.symm
  have h4 : 2 * (l * e T) = 1 := (mul_left_comm _ _ _).trans h3
  omega

end FurtherProofs.ContactClass

end
