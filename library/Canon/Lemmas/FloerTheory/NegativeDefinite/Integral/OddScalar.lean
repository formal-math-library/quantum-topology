/-
Lemmas only: maps of towers over the integers that are good modulo two.
-/
import Canon.Lemmas.FloerTheory.CorrectionTerm.TowerOffset
import Canon.Lemmas.NegativeDefiniteFilling.HatBijective
import Mathlib.RingTheory.Finiteness.Nakayama

/-!
# Maps over the integers that are good modulo two

A map of towers over the integers whose reduction is onto on `HF^∞` modulo two is onto up to a
non-zero scalar when both infinity homologies are one rational tower, so it raises
the bottom of the tower over the integers by its degree.  When its reduction is bijective at
multiplicity zero it is injective on the plus chains and reaches a non-zero multiple of every
homogeneous one, so it carries the bottom of the first tower into the second.

## Main results

* `FloerTheory.NegativeDefinite.exists_smul_sub_mem_range`: onto up to a non-zero scalar.
* `FloerTheory.NegativeDefinite.bottom_add_le_of_reduction_onto`: `d + r ≤ d'`.
* `FloerTheory.NegativeDefinite.bottom_le_of_reduction_bijective`: `d' ≤ d + r`.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
open FloerAnalysis.GradedTower FloerAnalysis.FlavourLevels FloerAnalysis.PolynomialHomology
open FloerTheory.CorrectionTerm

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The coefficients of a map modulo two. -/
abbrev mapTwo {G G' : Type*} (f : G → G' → ℤ → ℤ) : G → G' → ℤ → ZMod 2 :=
  fun x y n => (f x y n : ZMod 2)

variable {G G' : Type*} [Finite G] [Finite G'] {c : G → G → ℤ → ℤ} {c' : G' → G' → ℤ → ℤ}
  {M : G → ℤ} {M' : G' → ℤ} {t : ℤ} {f : G → G' → ℤ → ℤ}

omit [Finite G] in
/-- Reduction commutes with a map of towers. -/
theorem reduceTwo_levelMap (hf : IsTowerMap c c' M M' t f) (L : Set ℤ) (v : G × L →₀ ℤ) :
    reduceTwo _ (levelMap f L v) = levelMap (mapTwo f) L (reduceTwo _ v) := by
  have hs : IsSummable (mapTwo f) L :=
    isSummable_of_finite (fun x y => Set.Subsingleton.finite fun n hn m hm => by
      have := hf.degree_eq x y n fun h => hn (by simp [mapTwo, h])
      have := hf.degree_eq x y m fun h => hm (by simp [mapTwo, h])
      omega) _
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single p r =>
    obtain ⟨x, i⟩ := p
    have hr : reduceTwo (G × L) (Finsupp.single (x, i) r) =
        Finsupp.single (x, i) (r : ZMod 2) := by
      simp [reduceTwo]
    refine Finsupp.ext fun ⟨y, j⟩ => ?_
    rw [reduceTwo_apply, hr, levelMap_single_apply (hf.isSummable L), levelMap_single_apply hs]
    simp [mapTwo]

/-- The reduction of a map of towers is a map of towers. -/
theorem isTowerMap_mapTwo (hf : IsTowerMap c c' M M' t f) (H : IsGradedBy c M)
    (H' : IsGradedBy c' M') : IsTowerMap (castTwo c) (castTwo c') M M' t (mapTwo f) where
  eq_zero_of_neg x y n hn := by simp [mapTwo, hf.eq_zero_of_neg x y n hn]
  degree_eq x y n hne := hf.degree_eq x y n fun h => hne (by simp [mapTwo, h])
  comm v₂ := by
    obtain ⟨v, -, rfl⟩ := exists_reduceTwo_eq Set.univ v₂
      ((Finsupp.mem_supported' _ _).2 fun p hp => absurd trivial hp)
    rw [← reduceTwo_levelMap hf, ← reduceTwo_levelDifferential H', hf.comm,
      ← reduceTwo_levelDifferential H, reduceTwo_levelMap hf]

/-- One rational tower has a cycle modulo two that is not a boundary. -/
theorem exists_cycle_notMem_range (H : IsGradedBy c M)
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hQ : RationalTower.IsRationalTower c M) :
    ∃ v₂ : G × Flavour.infinity.levels →₀ ZMod 2,
      levelDifferential (castTwo c) Flavour.infinity.levels v₂ = 0 ∧
        v₂ ∉ LinearMap.range (levelDifferential (castTwo c) Flavour.infinity.levels) := by
  obtain ⟨h, hh⟩ := hQ.exists_undoubled
  obtain ⟨v, hv, rfl⟩ := exists_cycleClass_eq (H.commute .infinity) h
  refine ⟨reduceTwo _ v, by rw [← reduceTwo_levelDifferential H, hv, map_zero], ?_⟩
  rintro ⟨u₂, hu₂⟩
  obtain ⟨u, -, rfl⟩ := exists_reduceTwo_eq Set.univ u₂
    ((Finsupp.mem_supported' _ _).2 fun p hp => absurd trivial hp)
  rw [← reduceTwo_levelDifferential H] at hu₂
  obtain ⟨w, hw⟩ := exists_eq_two_smul (v := v - levelDifferential c _ u)
    (by rw [map_sub, hu₂, sub_self])
  have hw0 : levelDifferential c Flavour.infinity.levels w = 0 :=
    (smul_eq_zero.1 (show (2 : ℤ) • levelDifferential c Flavour.infinity.levels w = 0 by
      rw [← map_smul, ← hw, map_sub, hv, hsq, sub_zero])).resolve_left two_ne_zero
  exact hh (cycleClass (H.commute .infinity) w hw0)
    ((C_smul_cycleClass (H.commute .infinity) (2 : ℤ) w hw0).trans
      (cycleClass_eq _ ⟨-u, by rw [map_neg, ← hw]; abel⟩))

/-- A map of towers induces a linear map of the infinity homologies. -/
theorem exists_infinityMap (hf : IsTowerMap c c' M M' t f) (H : IsGradedBy c M)
    (H' : IsGradedBy c' M') :
    ∃ Ψ : levelHomology c Flavour.infinity.levels →ₗ[ℤ[X]]
        levelHomology c' Flavour.infinity.levels,
      ∀ v hv, Ψ (cycleClass (H.commute .infinity) v hv) =
        cycleClass (H'.commute .infinity) (levelMap f Flavour.infinity.levels v)
          (by rw [hf.comm, hv, map_zero]) :=
  exists_map (H.commute .infinity) (H'.commute .infinity) (levelMap f Flavour.infinity.levels)
    (fun v hv => by rw [hf.comm, hv, map_zero])
    (fun v => ⟨levelMap f Flavour.infinity.levels v, hf.comm v⟩)
    (fun v _ => by
      rw [← lowerLevel_levelMap Flavour.infinity (hf.isSummable _) hf.eq_zero_of_neg, sub_self]
      exact zero_mem _)

omit [Finite G] in
open Classical in
/-- A chain is the sum of its homogeneous parts. -/
theorem sum_filter_degree {R : Type*} [CommRing R] {L : Set ℤ} (v : G × L →₀ R) :
    ∑ m ∈ v.support.image (levelDegree M), v.filter (fun p => levelDegree M p = m) = v := by
  refine Finsupp.ext fun p => ?_
  rw [Finsupp.finsetSum_apply]
  by_cases hp : p ∈ v.support
  · rw [Finset.sum_eq_single_of_mem _ (Finset.mem_image_of_mem _ hp) fun m _ hm =>
      Finsupp.filter_apply_neg (fun p => levelDegree M p = m) _ (Ne.symm hm)]
    exact Finsupp.filter_apply_pos (fun q => levelDegree M q = levelDegree M p) _ rfl
  · rw [Finsupp.notMem_support_iff.1 hp]
    exact Finset.sum_eq_zero fun m _ => by
      simp [Finsupp.filter_apply, Finsupp.notMem_support_iff.1 hp]

/-- **Onto up to a non-zero scalar.**  If the reduction modulo two is onto on `HF^∞`, some non-zero
multiple of each homogeneous cycle is the image of a homogeneous one up to a boundary. -/
theorem exists_smul_sub_mem_range (hf : IsTowerMap c c' M M' t f) (H : IsGradedBy c M)
    (H' : IsGradedBy c' M')
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hsq' : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelDifferential c' Flavour.infinity.levels v) = 0)
    (hQ : RationalTower.IsRationalTower c M) (hQ' : RationalTower.IsRationalTower c' M')
    (honto : ∀ v', levelDifferential (castTwo c') Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (castTwo c) Flavour.infinity.levels v = 0 ∧
        levelMap (mapTwo f) Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential (castTwo c') Flavour.infinity.levels))
    {k : ℤ} {v' : G' × Flavour.infinity.levels →₀ ℤ}
    (hv' : levelDifferential c' Flavour.infinity.levels v' = 0)
    (hs' : v' ∈ Finsupp.supported ℤ ℤ {p | levelDegree M' p = k}) :
    ∃ (p : ℤ) (v : G × Flavour.infinity.levels →₀ ℤ), p ≠ 0 ∧
      levelDifferential c Flavour.infinity.levels v = 0 ∧
      v ∈ Finsupp.supported ℤ ℤ {q | levelDegree M q = k - t} ∧
      levelMap f Flavour.infinity.levels v - p • v' ∈
        LinearMap.range (levelDifferential c' Flavour.infinity.levels) := by
  classical
  have hf₂ := isTowerMap_mapTwo hf H H'
  have H₂ := isGradedBy_castTwo H
  obtain ⟨u₂, hu₂, hu₂ne⟩ := exists_cycle_notMem_range H' hsq' hQ'
  obtain ⟨w₂, hw₂, hw₂u⟩ := honto u₂ hu₂
  have hne : levelMap (mapTwo f) Flavour.infinity.levels w₂ ∉
      LinearMap.range (levelDifferential (castTwo c') Flavour.infinity.levels) := fun h =>
    hu₂ne (by simpa using sub_mem h hw₂u)
  obtain ⟨m, hm⟩ : ∃ m, (levelMap (mapTwo f) Flavour.infinity.levels w₂).filter
      (fun p => levelDegree M' p = m) ∉
        LinearMap.range (levelDifferential (castTwo c') Flavour.infinity.levels) := by
    by_contra hc
    refine hne ?_
    rw [← sum_filter_degree (M := M') (levelMap (mapTwo f) Flavour.infinity.levels w₂)]
    exact Submodule.sum_mem _ fun m _ => not_exists_not.1 hc m
  obtain ⟨v₀, hs₀, hv₀, hv₀r⟩ := exists_lift_cycle H hsq
    hQ.two_torsionFree
    ((H₂.lowersByOne _).filter_cycle hw₂ (m - t)) (filter_mem_supported _ _)
  obtain ⟨Ψ, hΨ⟩ := exists_infinityMap hf H H'
  set g₀ : levelHomology c Flavour.infinity.levels :=
    cycleClass (H.commute .infinity) v₀ hv₀
  have hg₀ : g₀ ∈ piece c M .infinity (m - t) := cycleClass_mem_piece _ hs₀
  have hfs : levelMap f Flavour.infinity.levels v₀ ∈
      Finsupp.supported ℤ ℤ {p | levelDegree M' p = m} := by
    rw [← (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = m - t) v₀).2 fun p hp =>
      by_contra fun h => hp ((Finsupp.mem_supported' ℤ _).1 hs₀ p h), hf.map_filter, sub_add_cancel]
    exact filter_mem_supported _ _
  have hh₀ : Ψ g₀ ∈ piece c' M' .infinity m :=
    (congrArg (· ∈ piece c' M' .infinity m) (hΨ v₀ hv₀)).mpr (cycleClass_mem_piece _ hfs)
  have hh₀free : ∀ r : ℤ, r ≠ 0 → (C r : ℤ[X]) • Ψ g₀ ≠ 0 := fun r hr h => hm <| by
    obtain ⟨z, hz⟩ := hQ'.exists_two_smul_eq hr h
    obtain ⟨z', hz', rfl⟩ := exists_cycleClass_eq (H'.commute .infinity) z
    obtain ⟨u, hu⟩ := sub_mem_range (H'.commute .infinity)
      ((hΨ v₀ hv₀).symm.trans (hz.symm.trans (C_smul_cycleClass _ (2 : ℤ) z' hz')))
    refine ⟨reduceTwo _ u, ?_⟩
    rw [← reduceTwo_levelDifferential H', hu, map_sub, reduceTwo_levelMap hf, hv₀r, hf₂.map_filter,
      sub_add_cancel, sub_eq_self]
    ext p
    simp [show (2 : ZMod 2) = 0 from rfl]
  set h' : levelHomology c' Flavour.infinity.levels :=
    cycleClass (H'.commute .infinity) v' hv'
  have hh' : h' ∈ piece c' M' .infinity k := cycleClass_mem_piece _ hs'
  by_cases h'0 : ∃ r : ℤ, r ≠ 0 ∧ (C r : ℤ[X]) • h' = 0
  · obtain ⟨r, hr, hr0⟩ := h'0
    refine ⟨r, 0, hr, map_zero _, zero_mem _, ?_⟩
    rw [map_zero, zero_sub]
    exact neg_mem ((cycleClass_eq_zero _).1
      ((C_smul_cycleClass (H'.commute .infinity) r v' hv').symm.trans hr0))
  push Not at h'0
  obtain ⟨p, q, i, l, hp, -, hil, hrel⟩ := hQ'.dependent hh' hh₀ h'0 hh₀free
  obtain ⟨g, hg, hgi⟩ := exists_mem_piece_pow_smul_eq H
    (monomial_smul_mem_piece H .infinity hg₀ q l) i
  rw [show m - t - 2 * (l : ℤ) + 2 * i = k - t by omega] at hg
  have hkey : (X ^ i : ℤ[X]) • Ψ g = (X ^ i : ℤ[X]) • (C p : ℤ[X]) • h' := by
    rw [← map_smul, hgi, map_smul, ← hrel, smul_smul (X ^ i) (C p), mul_comm (X ^ i) (C p)]
  have hinj : Ψ g = (C p : ℤ[X]) • h' := sub_eq_zero.1
    (RationalTower.eq_zero_of_pow_smul H' i (by rw [smul_sub, hkey, sub_self]))
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute .infinity) hg
  exact ⟨p, v, hp, hv, hs, sub_mem_range (H'.commute .infinity)
    ((hΨ v hv).symm.trans (hinj.trans (C_smul_cycleClass (H'.commute .infinity) p v' hv')))⟩

/-- **The inequality of the bottoms over the integers**: a map of rational degree `r` whose
reduction modulo two is onto on `HF^∞` gives `d + r ≤ d'`. -/
theorem bottom_add_le_of_reduction_onto (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hsq' : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelDifferential c' Flavour.infinity.levels v) = 0)
    (hQ : RationalTower.IsRationalTower c M) (hQ' : RationalTower.IsRationalTower c' M')
    (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hcomm : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelMap f Flavour.infinity.levels v) =
        levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v))
    (honto : ∀ v', levelDifferential (castTwo c') Flavour.infinity.levels v' = 0 →
      ∃ v, levelDifferential (castTwo c) Flavour.infinity.levels v = 0 ∧
        levelMap (mapTwo f) Flavour.infinity.levels v - v' ∈
          LinearMap.range (levelDifferential (castTwo c') Flavour.infinity.levels))
    {a a' r d d' : ℚ}
    (hdeg : ∀ x y n, f x y n ≠ 0 → (M' y + a') - (M x + a) = r + 2 * n)
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') : d + r ≤ d' := by
  classical
  obtain ⟨x₀, y₀, n₀, h₀⟩ : ∃ x y n, f x y n ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    obtain ⟨u₂, hu₂, hu₂ne⟩ := exists_cycle_notMem_range H' hsq' hQ'
    obtain ⟨w₂, -, hw₂⟩ := honto u₂ hu₂
    have h0 : levelMap (mapTwo f) Flavour.infinity.levels w₂ = 0 := by
      simp [levelMap, mapTwo, hne, Finsupp.linearCombination_apply]
    rw [h0, zero_sub] at hw₂
    exact hu₂ne (by simpa using neg_mem hw₂)
  have e₀ := hdeg x₀ y₀ n₀ h₀
  set t := M' y₀ - M x₀ - 2 * n₀ with htdef
  have hf : IsTowerMap c c' M M' t f := by
    refine ⟨hneg, fun x y n hn => ?_, hcomm⟩
    have e := hdeg x y n hn
    have : ((M' y : ℤ) : ℚ) = ((M x + t + 2 * n : ℤ) : ℚ) := by
      rw [htdef]
      push_cast
      linarith
    exact_mod_cast this
  obtain ⟨k', g', hg', hi', hne', rfl⟩ := hd'.1
  obtain ⟨h', hh', hh'g⟩ := exists_mem_infinityPiece H' hg' hi'
  obtain ⟨v', hv', hs', rfl⟩ := exists_of_mem_piece (H'.commute .infinity) hh'
  obtain ⟨p, v, hp, hv, hs, w, hw⟩ :=
    exists_smul_sub_mem_range hf H H' hsq hsq' hQ hQ' honto hv' hs'
  have hv₀ : levelDifferential c Flavour.plus.levels (plusProjection ℤ G v) = 0 := by
    rw [← projection_differential H, hv, map_zero]
  have hgp : cycleClass (H.commute .plus) (plusProjection ℤ G v) hv₀ ∈
      levelPlusPiece c M (k' - t) := by
    refine cycleClass_mem_piece (H.commute .plus) ((Finsupp.mem_supported' ℤ _).2
      fun ⟨x, i⟩ hxi => ?_)
    rw [projection_apply]
    exact (Finsupp.mem_supported' ℤ _).1 hs _ fun e => hxi (by simpa [levelDegree] using e)
  have hgne : ∀ n : ℤ, n ≠ 0 →
      (C n : ℤ[X]) • cycleClass (H.commute .plus) (plusProjection ℤ G v) hv₀ ≠ 0 := by
    intro n hn h0
    rw [C_smul_cycleClass (H.commute .plus) n _ hv₀] at h0
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H.commute .plus)).1 h0
    apply hne' (n * p) (mul_ne_zero hn hp)
    obtain rfl := (mapsToPlus_iff H' v' hv' g').1 hh'g
    refine (C_smul_cycleClass (H'.commute .plus) (n * p) _ _).trans
      ((cycleClass_eq_zero (H'.commute .plus)).2 ?_)
    refine ⟨levelMap f Flavour.plus.levels u - n • plusProjection ℤ G' w, ?_⟩
    rw [map_sub, hf.comm_plus H H', hu, map_smul, map_smul, ← hf.projection_levelMap,
      ← projection_differential H', hw, map_sub, map_smul, smul_sub, sub_sub_cancel, smul_smul]
  have := hd.2 ⟨k' - t, _, hgp, Submodule.subset_span ⟨_, (mapsToPlus_iff H v hv _).2 rfl⟩,
    hgne, rfl⟩
  rw [htdef] at this
  push_cast at this
  linarith

omit [Finite G] in
/-- A map whose reduction is injective on the plus chains is injective there. -/
theorem eq_zero_of_levelMap_eq_zero (hf : IsTowerMap c c' M M' t f)
    (hinj : Function.Injective (levelMap (mapTwo f) Flavour.plus.levels))
    {v : G × Flavour.plus.levels →₀ ℤ} (hv : levelMap f Flavour.plus.levels v = 0) : v = 0 := by
  have hdiv : ∀ n : ℕ, ∃ w, v = (2 : ℤ) ^ n • w ∧ levelMap f Flavour.plus.levels w = 0 := by
    intro n
    induction n with
    | zero => exact ⟨v, by simp, hv⟩
    | succ n ih =>
      obtain ⟨w, rfl, hw⟩ := ih
      obtain ⟨u, rfl⟩ := exists_eq_two_smul (v := w)
        (hinj (by rw [← reduceTwo_levelMap hf, hw, map_zero, map_zero]))
      rw [map_smul, smul_eq_zero] at hw
      exact ⟨u, by rw [smul_smul, pow_succ], hw.resolve_left two_ne_zero⟩
  refine Finsupp.ext fun q => ?_
  obtain ⟨w, hw, -⟩ := hdiv (v q).natAbs
  refine Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    ⟨w q, by rw [hw, Finsupp.smul_apply, smul_eq_mul]⟩ ?_
  rw [Int.natAbs_pow]
  exact Nat.lt_two_pow_self

omit [Finite G] in
open Classical in
/-- **A non-zero multiple of each homogeneous plus chain is reached**, when the reduction reaches all
plus chains. -/
theorem exists_levelMap_eq_smul (hf : IsTowerMap c c' M M' t f)
    (hsurj : Function.Surjective (levelMap (mapTwo f) Flavour.plus.levels)) (k : ℤ) :
    ∃ r : ℤ, r ≠ 0 ∧ ∀ w ∈ Finsupp.supported ℤ ℤ
      {p : G' × Flavour.plus.levels | levelDegree M' p = k},
        r • w ∈ LinearMap.range (levelMap f Flavour.plus.levels) := by
  let S : Set (G' × Flavour.plus.levels) := {p | levelDegree M' p = k}
  have hS : S.Finite := by
    refine Set.Finite.of_finite_image (f := Prod.fst) (Set.toFinite _) ?_
    rintro ⟨x, i⟩ hi ⟨y, j⟩ hj (rfl : x = y)
    have hi' : M' x + 2 * (i : ℤ) = k := hi
    have hj' : M' x + 2 * (j : ℤ) = k := hj
    exact Prod.ext rfl (Subtype.ext (show (i : ℤ) = j by omega))
  let q := (LinearMap.range (levelMap f Flavour.plus.levels)).mkQ
  let N : Submodule ℤ _ := (Finsupp.supported ℤ ℤ S).map q
  have hfg : N.FG := by
    refine Submodule.FG.map _ ?_
    rw [Finsupp.supported_eq_span_single]
    exact Submodule.fg_span (hS.image _)
  have hle : N ≤ Ideal.span {(2 : ℤ)} • N := by
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u₂, hu₂⟩ := hsurj (reduceTwo _ w)
    obtain ⟨u, -, rfl⟩ := exists_reduceTwo_eq Set.univ u₂
      ((Finsupp.mem_supported' _ _).2 fun p hp => absurd trivial hp)
    obtain ⟨w', hw'⟩ := exists_eq_two_smul
      (v := w - levelMap f Flavour.plus.levels (u.filter fun p => levelDegree M p = k - t))
      (by
        rw [map_sub, hf.map_filter, sub_add_cancel]
        refine Finsupp.ext fun p => ?_
        rw [Finsupp.sub_apply, reduceTwo_apply, reduceTwo_apply, Finsupp.filter_apply]
        split_ifs with hp
        · rw [← reduceTwo_apply, ← reduceTwo_apply, reduceTwo_levelMap hf, hu₂, sub_self]
          rfl
        · rw [(Finsupp.mem_supported' ℤ _).1 hw p hp]
          simp)
    have hw's : w' ∈ Finsupp.supported ℤ ℤ S := by
      refine (Finsupp.mem_supported' ℤ _).2 fun p hp => ?_
      have h := DFunLike.congr_fun hw' p
      rw [hf.map_filter, sub_add_cancel, Finsupp.sub_apply,
        (Finsupp.mem_supported' ℤ _).1 hw p hp,
        Finsupp.filter_apply_neg (fun p => levelDegree M' p = k) _ hp, Finsupp.smul_apply,
        smul_eq_mul] at h
      omega
    have e : q w = (2 : ℤ) • q w' := by
      rw [← map_smul, ← hw', map_sub]
      refine (sub_eq_self.2 ((Submodule.Quotient.mk_eq_zero _).2 ?_)).symm
      exact LinearMap.mem_range_self _ _
    rw [e]
    exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ⟨w', hw's, rfl⟩
  obtain ⟨r, hr, hrN⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul _ N hfg hle
  refine ⟨r, fun h0 => ?_, fun w hw => ?_⟩
  · rw [h0, Ideal.mem_span_singleton] at hr
    omega
  · have := hrN _ ⟨w, hw, rfl⟩
    rw [← map_smul] at this
    exact (Submodule.Quotient.mk_eq_zero _).1 this

/-- **The attained inequality over the integers**: a map of rational degree `r` whose reduction
modulo two is bijective at multiplicity zero gives `d' ≤ d + r`. -/
theorem bottom_le_of_reduction_bijective (H : IsGradedBy c M) (H' : IsGradedBy c' M')
    (hneg : ∀ x y n, n < 0 → f x y n = 0)
    (hcomm : ∀ v, levelDifferential c' Flavour.infinity.levels
      (levelMap f Flavour.infinity.levels v) =
        levelMap f Flavour.infinity.levels (levelDifferential c Flavour.infinity.levels v))
    (hhat : Function.Bijective (levelMap (mapTwo f) Flavour.hat.levels))
    {a a' r d d' : ℚ}
    (hdeg : ∀ x y n, f x y n ≠ 0 → (M' y + a') - (M x + a) = r + 2 * n)
    (hd : IsLevelTowerBottom c M a d) (hd' : IsLevelTowerBottom c' M' a' d') : d' ≤ d + r := by
  classical
  have hplus := bijective_levelMap_plus (fun x y n hn => by simp [mapTwo, hneg x y n hn]) hhat
  obtain ⟨k, g, hg, hi, hne, rfl⟩ := hd.1
  obtain ⟨h, hh, hhg⟩ := exists_mem_infinityPiece H hg hi
  obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute .infinity) hh
  obtain rfl := (mapsToPlus_iff H v hv g).1 hhg
  obtain ⟨x₀, y₀, n₀, h₀⟩ : ∃ x y n, f x y n ≠ 0 := by
    by_contra hne'
    simp only [not_exists, not_not] at hne'
    have hz : ∀ u, levelMap (mapTwo f) Flavour.plus.levels u = 0 := fun u => by
      simp [levelMap, mapTwo, hne', Finsupp.linearCombination_apply]
    have hall : ∀ u : G × Flavour.plus.levels →₀ ZMod 2, u = 0 := fun u =>
      hplus.1 (by rw [hz, hz])
    refine hne 1 one_ne_zero ?_
    rw [C_1]
    refine (one_smul ℤ[X] _).trans ((cycleClass_eq_zero _).2 ?_)
    suffices plusProjection ℤ G v = 0 by rw [this]; exact zero_mem _
    refine Finsupp.ext fun q => ?_
    have h1 := DFunLike.congr_fun (hall (Finsupp.single q 1)) q
    simp at h1
  have e₀ := hdeg x₀ y₀ n₀ h₀
  set t := M' y₀ - M x₀ - 2 * n₀ with htdef
  have hf : IsTowerMap c c' M M' t f := by
    refine ⟨hneg, fun x y n hn => ?_, hcomm⟩
    have e := hdeg x y n hn
    have : ((M' y : ℤ) : ℚ) = ((M x + t + 2 * n : ℤ) : ℚ) := by
      rw [htdef]
      push_cast
      linarith
    exact_mod_cast this
  have hv' : levelDifferential c' Flavour.infinity.levels
      (levelMap f Flavour.infinity.levels v) = 0 := by rw [hf.comm, hv, map_zero]
  have hw' : levelDifferential c' Flavour.plus.levels
      (plusProjection ℤ G' (levelMap f Flavour.infinity.levels v)) = 0 := by
    rw [← projection_differential H', hv', map_zero]
  have hpiece : cycleClass (H'.commute .plus) _ hw' ∈ levelPlusPiece c' M' (k + t) := by
    refine cycleClass_mem_piece (H'.commute .plus) ?_
    rw [← (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = k) v).2 fun p hp =>
      by_contra fun h => hp ((Finsupp.mem_supported' ℤ _).1 hs p h), hf.map_filter,
      projection_filter H']
    exact filter_mem_supported _ _
  have hnz : ∀ n : ℤ, n ≠ 0 → (C n : ℤ[X]) • cycleClass (H'.commute .plus) _ hw' ≠ 0 := by
    intro n hn h0
    rw [C_smul_cycleClass (H'.commute .plus) n _ hw'] at h0
    obtain ⟨u, hu⟩ := (cycleClass_eq_zero (H'.commute .plus)).1 h0
    obtain ⟨s, hs0, hsr⟩ := exists_levelMap_eq_smul hf hplus.2 (k + t + 1)
    obtain ⟨u', hu'⟩ := hsr _ (filter_mem_supported u (k + t + 1))
    apply hne (s * n) (mul_ne_zero hs0 hn)
    refine (C_smul_cycleClass (H.commute .plus) (s * n) _ _).trans
      ((cycleClass_eq_zero (H.commute .plus)).2 ⟨u', ?_⟩)
    refine sub_eq_zero.1 (eq_zero_of_levelMap_eq_zero hf hplus.1 ?_)
    rw [map_sub, ← hf.comm_plus H H', hu', map_smul, (H'.lowersByOne _).map_filter, hu,
      add_sub_cancel_right, map_smul, ← hf.projection_levelMap, mul_smul]
    suffices hfil : (n • plusProjection ℤ G' (levelMap f Flavour.infinity.levels v)).filter
        (fun p => levelDegree M' p = k + t) =
          n • plusProjection ℤ G' (levelMap f Flavour.infinity.levels v) by
      rw [hfil, sub_self]
    rw [Finsupp.filter_smul, ← projection_filter H', ← hf.map_filter,
      (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = k) v).2 fun p hp =>
        by_contra fun h => hp ((Finsupp.mem_supported' ℤ _).1 hs p h)]
  have := hd'.2 ⟨k + t, _, hpiece, Submodule.subset_span ⟨_, (mapsToPlus_iff H' _ hv' _).2 rfl⟩,
    hnz, rfl⟩
  rw [htdef] at this
  push_cast at this
  linarith

end FloerTheory.NegativeDefinite

end
