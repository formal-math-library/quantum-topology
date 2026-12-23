/-
Lemmas only: classes of a graded complex with levels and their reductions modulo two.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.HomogeneousComponents
import Mathlib.Data.ZMod.Basic

/-!
# Reduction modulo two

For integral coefficients whose differential on `∞` squares to zero, reduction of the chains
modulo two commutes with the differential.  A class of `+` is twice a class exactly when the
reduction of its cycle is a boundary, and a homogeneous cycle of `∞` modulo two is the reduction of
one over the integers as soon as no class of `∞` has order two.

## Main definitions

* `FloerTheory.CorrectionTerm.castTwo c`: the coefficients modulo two.
* `FloerTheory.CorrectionTerm.reduceTwo α`: the reduction of chains.

## Main results

* `FloerTheory.CorrectionTerm.exists_plusMap`: the natural map `π` as a linear map.
* `FloerTheory.CorrectionTerm.exists_two_smul_iff`: twice a class.
* `FloerTheory.CorrectionTerm.exists_lift_cycle`: lifts of cycles.
-/

open scoped Polynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology

noncomputable section

namespace FloerTheory.CorrectionTerm

section Levels

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R} {L L' : Set ℤ}

open Classical in
/-- The map that sends `[x, i]` to `[x, i + e]`, or to zero when that is no level of the target. -/
private def levelShift (R : Type*) [CommRing R] (G : Type*) (e : ℤ) (L L' : Set ℤ) :
    (G × L →₀ R) →ₗ[R] (G × L' →₀ R) :=
  Finsupp.linearCombination R fun p : G × L =>
    if h : (p.2 : ℤ) + e ∈ L' then Finsupp.single (p.1, ⟨(p.2 : ℤ) + e, h⟩) 1 else 0

open Classical in
/-- A coordinate of a shifted chain. -/
private theorem levelShift_apply (e : ℤ) (v : G × L →₀ R) (x : G) (k : L') :
    levelShift R G e L L' v (x, k) =
      if h : (k : ℤ) - e ∈ L then v (x, ⟨(k : ℤ) - e, h⟩) else 0 := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Finsupp.add_apply, ha, hb]; split_ifs <;> simp
  | single p r =>
    obtain ⟨u, i⟩ := p
    simp only [levelShift, Finsupp.linearCombination_single]
    by_cases he : (i : ℤ) + e = k
    · have hk : (k : ℤ) - e ∈ L := by rw [← he, add_sub_cancel_right]; exact i.2
      have hi : (i : ℤ) + e ∈ L' := he ▸ k.2
      have e₁ : (⟨(i : ℤ) + e, hi⟩ : L') = k := Subtype.ext he
      have e₂ : (⟨(k : ℤ) - e, hk⟩ : L) = i := Subtype.ext (show (k : ℤ) - e = i by omega)
      rw [dif_pos hi, dif_pos hk, e₁, e₂, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp [Finsupp.single_apply]
    · refine Eq.trans (b := 0) ?_ (Eq.symm ?_)
      · by_cases h : (i : ℤ) + e ∈ L'
        · rw [dif_pos h, Finsupp.smul_single]
          refine Finsupp.single_eq_of_ne fun E => he ?_
          have h' := congrArg (fun q : G × L' => (q.2 : ℤ)) E
          dsimp only at h'
          omega
        · rw [dif_neg h]
          simp
      · by_cases h : (k : ℤ) - e ∈ L
        · rw [dif_pos h]
          refine Finsupp.single_eq_of_ne fun E => he ?_
          have h' := congrArg (fun q : G × L => (q.2 : ℤ)) E
          dsimp only at h'
          omega
        · rw [dif_neg h]

/-- `U` is the shift by minus one. -/
private theorem lowerLevel_eq : lowerLevel R G L = levelShift R G (-1) L L := by
  refine Finsupp.lhom_ext fun p r => ?_
  simp only [lowerLevel, levelShift, Finsupp.linearCombination_single]
  by_cases h : (p.2 : ℤ) - 1 ∈ L
  · rw [dif_pos h, dif_pos (show (p.2 : ℤ) + -1 ∈ L by rwa [← sub_eq_add_neg])]
    rfl
  · rw [dif_neg h, dif_neg (show (p.2 : ℤ) + -1 ∉ L by rwa [← sub_eq_add_neg])]

/-- Finitely many multiplicities make the sums of the differential finite on any levels. -/
private theorem finite_of_finite (hf : ∀ x y, {n | c x y n ≠ 0}.Finite) (L : Set ℤ) (x y : G)
    (i : ℤ) : {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite :=
  ((hf x y).image fun n => i - n).subset fun k hk => ⟨i - k, hk.2, sub_sub_cancel _ _⟩

/-- A coordinate of the differential on a generator. -/
private theorem levelDifferential_single_apply [Finite G]
    (hfin : ∀ x y, ∀ i ∈ L, {k | k ∈ L ∧ c x y (i - k) ≠ 0}.Finite) (x : G) (i : L) (r : R)
    (y : G) (k : L) :
    levelDifferential c L (Finsupp.single (x, i) r) (y, k) = r * c x y ((i : ℤ) - k) := by
  have hs : (Function.support fun p : G × L =>
      Finsupp.single p (c x p.1 ((i : ℤ) - p.2))).Finite := by
    refine Set.Finite.subset ((((Set.finite_univ (α := G)).prod
      (Set.finite_iUnion fun y => hfin x y i i.2))).preimage
        (f := fun p : G × L => (p.1, (p.2 : ℤ))) ?_) fun p hp =>
      ⟨trivial, Set.mem_iUnion.2 ⟨p.1, p.2.2, fun e => hp (by simp [e])⟩⟩
    exact fun p _ q _ e => Prod.ext (congrArg Prod.fst e :) (Subtype.ext (congrArg Prod.snd e :))
  simp only [levelDifferential, Finsupp.linearCombination_single, Finsupp.smul_apply, smul_eq_mul]
  congr 1
  have := (Finsupp.applyAddHom (y, k)).map_finsum hs
  simp only [Finsupp.applyAddHom_apply] at this
  rw [this, finsum_eq_single _ (y, k) fun p hp => Finsupp.single_eq_of_ne hp.symm,
    Finsupp.single_eq_same]

end Levels

section Map

variable {R : Type*} [CommRing R] {G : Type*} [Finite G] {c : G → G → ℤ → R} {M : G → ℤ}

omit [Finite G] in
/-- The quotient map from the pairs of `∞` to those of `+` commutes with `U`. -/
theorem plusProjection_lowerLevel (v : G × Flavour.infinity.levels →₀ R) :
    plusProjection R G (lowerLevel R G _ v) = lowerLevel R G _ (plusProjection R G v) := by
  refine Finsupp.ext fun ⟨y, i⟩ => ?_
  have hi : (0 : ℤ) ≤ i := i.2
  rw [projection_apply, lowerLevel_eq, lowerLevel_eq, levelShift_apply, levelShift_apply,
    dif_pos (show (i : ℤ) - -1 ∈ Flavour.infinity.levels from trivial),
    dif_pos (show (i : ℤ) - -1 ∈ Flavour.plus.levels from show (0 : ℤ) ≤ _ by omega),
    projection_apply]

/-- **The natural map `π : HF^∞ → HF⁺` as a linear map.** -/
theorem exists_plusMap (H : IsGradedBy c M) :
    ∃ Φ : levelHomology c Flavour.infinity.levels →ₗ[R[X]] levelHomology c Flavour.plus.levels,
      (∀ h, LevelMapsToPlus c h (Φ h)) ∧
      (∀ k, ∀ h ∈ piece c M .infinity k, Φ h ∈ piece c M .plus k) ∧
      ∀ v hv, Φ (cycleClass (H.commute .infinity) v hv) =
        cycleClass (H.commute .plus) (plusProjection R G v)
          (by rw [← projection_differential H, hv, map_zero]) := by
  obtain ⟨Φ, hΦ⟩ := exists_map (H.commute .infinity) (H.commute .plus) (plusProjection R G)
    (fun v hv => by rw [← projection_differential H, hv, map_zero])
    (fun v => ⟨plusProjection R G v, (projection_differential H v).symm⟩)
    (fun v _ => by rw [plusProjection_lowerLevel, sub_self]; exact zero_mem _)
  refine ⟨Φ, fun h => ?_, fun k h hh => ?_, fun v hv => hΦ v hv⟩
  · obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute .infinity) h
    exact (mapsToPlus_iff H v hv _).2 (hΦ v hv)
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute .infinity) hh
    refine (congrArg (· ∈ piece c M .plus k) (hΦ v hv)).mpr ?_
    refine cycleClass_mem_piece (H.commute .plus)
      ((Finsupp.mem_supported' R _).2 fun ⟨x, i⟩ hp => ?_)
    rw [projection_apply]
    exact (Finsupp.mem_supported' R _).1 hs _ fun e => hp (by simpa [levelDegree] using e)

end Map

variable {G : Type*} {c : G → G → ℤ → ℤ} {M : G → ℤ}

/-- The coefficients modulo two. -/
abbrev castTwo (c : G → G → ℤ → ℤ) : G → G → ℤ → ZMod 2 :=
  fun x y n => (c x y n : ZMod 2)

/-- The reduction of chains modulo two. -/
def reduceTwo (α : Type*) : (α →₀ ℤ) →+ (α →₀ ZMod 2) :=
  Finsupp.mapRange.addMonoidHom (Int.castAddHom (ZMod 2))

/-- A coordinate of a reduction. -/
@[simp]
theorem reduceTwo_apply {α : Type*} (v : α →₀ ℤ) (p : α) : reduceTwo α v p = (v p : ZMod 2) := by
  simp [reduceTwo]

/-- A chain that reduces to zero is twice a chain. -/
theorem exists_eq_two_smul {α : Type*} {v : α →₀ ℤ} (h : reduceTwo α v = 0) :
    ∃ w, v = (2 : ℤ) • w := by
  refine ⟨v.mapRange (· / 2) (by simp), Finsupp.ext fun p => ?_⟩
  have hp := DFunLike.congr_fun h p
  rw [reduceTwo_apply, Finsupp.zero_apply, ZMod.intCast_zmod_eq_zero_iff_dvd] at hp
  simp [Int.mul_ediv_cancel' (show (2 : ℤ) ∣ v p by exact_mod_cast hp)]

/-- Every chain modulo two is the reduction of one with the same support. -/
theorem exists_reduceTwo_eq {α : Type*} (s : Set α) (u : α →₀ ZMod 2)
    (hu : u ∈ Finsupp.supported (ZMod 2) (ZMod 2) s) :
    ∃ v ∈ Finsupp.supported ℤ ℤ s, reduceTwo α v = u := by
  refine ⟨u.mapRange (fun r => (r.val : ℤ)) (by simp), ?_, Finsupp.ext fun p => by simp⟩
  refine (Finsupp.mem_supported' ℤ _).2 fun p hp => ?_
  simp [(Finsupp.mem_supported' (ZMod 2) _).1 hu p hp]

/-- The coefficients modulo two are graded as the integral ones are. -/
theorem isGradedBy_castTwo (H : IsGradedBy c M) : IsGradedBy (castTwo c) M where
  eq_zero_of_neg x y n hn := by simp [castTwo, H.eq_zero_of_neg x y n hn]
  degree_eq x y n hne := H.degree_eq x y n fun h => hne (by simp [castTwo, h])

variable [Finite G] (H : IsGradedBy c M)
include H

/-- Reduction commutes with the differential. -/
theorem reduceTwo_levelDifferential (f : Flavour) (v : G × f.levels →₀ ℤ) :
    reduceTwo _ (levelDifferential c f.levels v) =
      levelDifferential (castTwo c) f.levels (reduceTwo _ v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hr : reduceTwo (G × f.levels) (Finsupp.single (x, i) r) =
        Finsupp.single (x, i) (r : ZMod 2) := by
      simp [reduceTwo]
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [reduceTwo_apply, hr,
      levelDifferential_single_apply (fun x y i _ => finite_of_finite H.finite _ x y i),
      levelDifferential_single_apply
        (fun x y i _ => finite_of_finite (isGradedBy_castTwo H).finite _ x y i)]
    simp [castTwo]

omit H [Finite G] in
/-- Reduction commutes with the quotient map from `∞` to `+`. -/
theorem reduceTwo_plusProjection (v : G × Flavour.infinity.levels →₀ ℤ) :
    reduceTwo _ (plusProjection ℤ G v) = plusProjection (ZMod 2) G (reduceTwo _ v) :=
  Finsupp.ext fun ⟨x, i⟩ => by rw [reduceTwo_apply, projection_apply, projection_apply,
    reduceTwo_apply]

/-- When the differential of `∞` squares to zero so does that of `+`. -/
theorem plus_comp_self
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (w : G × Flavour.plus.levels →₀ ℤ) :
    levelDifferential c Flavour.plus.levels (levelDifferential c Flavour.plus.levels w) = 0 := by
  set w' := levelShift ℤ G 0 Flavour.plus.levels Flavour.infinity.levels w
  have hw : plusProjection ℤ G w' = w := Finsupp.ext fun ⟨x, i⟩ => by
    simp only [w', projection_apply, levelShift_apply]
    refine (dif_pos (?_ : (i : ℤ) - 0 ∈ Flavour.plus.levels)).trans ?_
    · rw [sub_zero]; exact i.2
    · simp only [sub_zero]
  rw [← hw, ← projection_differential H, ← projection_differential H, hsq, map_zero]

/-- **Twice a class of `+`**: exactly the classes whose cycles reduce to boundaries. -/
theorem exists_two_smul_iff
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (v : G × Flavour.plus.levels →₀ ℤ) (hv : levelDifferential c Flavour.plus.levels v = 0) :
    (∃ y : levelHomology c Flavour.plus.levels,
        (C (2 : ℤ) : ℤ[X]) • y = cycleClass (H.commute .plus) v hv) ↔
      reduceTwo _ v ∈ LinearMap.range (levelDifferential (castTwo c) Flavour.plus.levels) := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨w, hw, rfl⟩ := exists_cycleClass_eq (H.commute .plus) y
    obtain ⟨u, hu⟩ := sub_mem_range (H.commute .plus)
      ((C_smul_cycleClass (H.commute .plus) (2 : ℤ) w hw).symm.trans hy)
    refine ⟨- reduceTwo _ u, Finsupp.ext fun p => ?_⟩
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [map_neg, ← reduceTwo_levelDifferential H, hu]
    simp [h2]
  · rintro ⟨u₂, hu₂⟩
    obtain ⟨u, -, rfl⟩ := exists_reduceTwo_eq Set.univ u₂
      ((Finsupp.mem_supported' _ _).2 fun p hp => absurd trivial hp)
    rw [← reduceTwo_levelDifferential H] at hu₂
    obtain ⟨w, hw⟩ := exists_eq_two_smul (v := v - levelDifferential c _ u)
      (by rw [map_sub, hu₂, sub_self])
    have hcyc : (2 : ℤ) • levelDifferential c Flavour.plus.levels w = 0 := by
      rw [← map_smul, ← hw, map_sub, hv, plus_comp_self H hsq, sub_zero]
    have hw0 : levelDifferential c Flavour.plus.levels w = 0 :=
      (smul_eq_zero.1 hcyc).resolve_left two_ne_zero
    refine ⟨cycleClass (H.commute .plus) w hw0,
      (C_smul_cycleClass (H.commute .plus) (2 : ℤ) w hw0).trans (cycleClass_eq _ ⟨-u, ?_⟩)⟩
    rw [map_neg, ← hw]
    abel

/-- **Cycles modulo two lift**, when no class of `∞` has order two. -/
theorem exists_lift_cycle
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (htwo : ∀ h : levelHomology c Flavour.infinity.levels, (C (2 : ℤ) : ℤ[X]) • h = 0 → h = 0)
    {k : ℤ} {v₂ : G × Flavour.infinity.levels →₀ ZMod 2}
    (hv₂ : levelDifferential (castTwo c) Flavour.infinity.levels v₂ = 0)
    (hs : v₂ ∈ Finsupp.supported (ZMod 2) (ZMod 2) {p | levelDegree M p = k}) :
    ∃ v ∈ Finsupp.supported ℤ ℤ {p | levelDegree M p = k},
      levelDifferential c Flavour.infinity.levels v = 0 ∧ reduceTwo _ v = v₂ := by
  classical
  obtain ⟨v, hv, rfl⟩ := exists_reduceTwo_eq _ v₂ hs
  rw [← reduceTwo_levelDifferential H] at hv₂
  obtain ⟨w, hw⟩ := exists_eq_two_smul hv₂
  have hcyc : (2 : ℤ) • levelDifferential c Flavour.infinity.levels w = 0 := by
    rw [← map_smul, ← hw, hsq]
  have hw0 : levelDifferential c Flavour.infinity.levels w = 0 :=
    (smul_eq_zero.1 hcyc).resolve_left two_ne_zero
  obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H.commute .infinity)).1
    (htwo (cycleClass (H.commute .infinity) w hw0)
      ((C_smul_cycleClass (H.commute .infinity) (2 : ℤ) w hw0).trans
        ((cycleClass_eq_zero _).2 ⟨v, hw⟩)))
  have hwk : w.filter (fun p => levelDegree M p = k - 1) = w := by
    refine Finsupp.filter_eq_self_iff _ _ |>.2 fun p hp => ?_
    have he : v.filter (fun p => levelDegree M p = k) = v :=
      Finsupp.filter_eq_self_iff _ _ |>.2 fun q hq => by
        by_contra hne
        exact hq ((Finsupp.mem_supported' ℤ _).1 hv q hne)
    by_contra hne
    have h0 := DFunLike.congr_fun hw p
    rw [← he, (H.lowersByOne Flavour.infinity.levels).map_filter,
      Finsupp.filter_apply_neg (fun q => levelDegree M q = k - 1) _ hne, Finsupp.smul_apply,
      smul_eq_mul] at h0
    exact hp (by omega)
  refine ⟨v - (2 : ℤ) • u.filter (fun p => levelDegree M p = k),
    sub_mem hv (Submodule.smul_mem _ _ (filter_mem_supported u k)), ?_, Finsupp.ext fun p => ?_⟩
  · rw [map_sub, map_smul, (H.lowersByOne Flavour.infinity.levels).map_filter, hu, hwk, hw,
      sub_self]
  · have h2 : (2 : ZMod 2) = 0 := by decide
    simp [h2]

end FloerTheory.CorrectionTerm

end
