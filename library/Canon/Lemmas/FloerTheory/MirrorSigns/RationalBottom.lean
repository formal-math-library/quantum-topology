/-
Lemmas only: the bottom of the tower of signed transposed counts over the integers.
-/
import Canon.Lemmas.FloerTheory.RationalTower.Basic
import Canon.Lemmas.HeegaardFloer.TowerDuality

/-!
# The bottom over the integers is the bottom over the rationals

For integral counts that lower the degree by one the bottom of the tower, the least degree of a
class that no non-zero scalar kills, is the bottom of the same counts over the rationals.  There
duality applies, so the bottom of the transposed counts, with signs at the sources whose quotient
along the counts is constant, is the negative one.

## Main results

* `FloerTheory.MirrorSigns.isLevelTowerBottom_rational_iff`: the bottom over the rationals;
* `FloerTheory.MirrorSigns.isLevelTowerBottom_signedTranspose`: the bottom changes its sign.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial HeegaardFloer HeegaardFloer.PolynomialHomology FloerAnalysis
  FloerAnalysis.PolynomialHomology FloerAnalysis.FlavourLevels FloerAnalysis.GradedTower

noncomputable section

namespace FloerTheory.MirrorSigns

variable {G : Type*} {c : G → G → ℤ → ℤ} {M : G → ℤ}

/-- The counts as rational numbers. -/
abbrev rationalCount (c : G → G → ℤ → ℤ) : G → G → ℤ → ℚ := fun x y n => c x y n

/-- The chains as rational chains. -/
abbrev rationalChain (G : Type*) : (G →₀ ℤ) →ₗ[ℤ] (G →₀ ℚ) :=
  Finsupp.mapRange.linearMap (Algebra.linearMap ℤ ℚ)

/-- The rational chain of a chain has the same coordinates. -/
theorem rationalChain_apply (v : G →₀ ℤ) (x : G) : rationalChain G v x = (v x : ℚ) := rfl

/-- The rational chain of a multiple. -/
theorem rationalChain_smul (r : ℤ) (v : G →₀ ℤ) :
    rationalChain G (r • v) = (r : ℚ) • rationalChain G v := by
  rw [map_smul, Int.cast_smul_eq_zsmul]

/-- The rational counts lower the degree by one when the counts do. -/
theorem isGradedBy_rationalCount (H : IsGradedBy c M) : IsGradedBy (rationalCount c) M where
  eq_zero_of_neg x y n hn := Int.cast_eq_zero.2 (H.eq_zero_of_neg x y n hn)
  degree_eq x y n hn := H.degree_eq x y n fun h => hn (Int.cast_eq_zero.2 h)

/-- A rational chain has a multiple with integral coordinates. -/
theorem exists_rationalChain_eq_smul (w : G →₀ ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ v, rationalChain G v = (m : ℚ) • w := by
  induction w using Finsupp.induction_linear with
  | zero => exact ⟨1, one_ne_zero, 0, by simp⟩
  | add a b ha hb =>
    obtain ⟨m, hm, u, hu⟩ := ha
    obtain ⟨n, hn, v, hv⟩ := hb
    refine ⟨m * n, mul_ne_zero hm hn, n • u + m • v, ?_⟩
    rw [map_add, rationalChain_smul, rationalChain_smul, hu, hv, smul_smul, smul_smul, smul_add,
      Int.cast_mul, mul_comm]
  | single x q =>
    refine ⟨q.den, Int.natCast_ne_zero.2 q.den_nz, Finsupp.single x q.num, ?_⟩
    simp [mul_comm (q.den : ℚ) q, q.mul_den_eq_num]

variable [Finite G]

/-- The rational folded differential extends the folded differential. -/
theorem rationalChain_foldedDifferential (v : G →₀ ℤ) :
    rationalChain G (foldedDifferential c v) =
      foldedDifferential (rationalCount c) (rationalChain G v) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single x r =>
    refine Finsupp.ext fun y => ?_
    rw [rationalChain_apply, foldedDifferential_single_apply]
    simp only [Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single]
    rw [foldedDifferential_single_apply, Algebra.linearMap_apply, eq_intCast, Int.cast_mul]
    exact congrArg _ ((Int.castAddHom ℚ).map_finsum_of_injective Int.cast_injective _)

/-- A rational chain of a chain is a part on `S` plus a boundary exactly when a non-zero multiple
of the chain is. -/
theorem rationalChain_mem_sup_iff (S : Set G) (w : G →₀ ℤ) :
    rationalChain G w ∈
        Finsupp.supported ℚ ℚ S ⊔ LinearMap.range (foldedDifferential (rationalCount c)) ↔
      ∃ r : ℤ, r ≠ 0 ∧
        r • w ∈ Finsupp.supported ℤ ℤ S ⊔ LinearMap.range (foldedDifferential c) := by
  constructor
  · intro h
    obtain ⟨s, hs, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 h
    obtain ⟨m, hm, u', hu⟩ := exists_rationalChain_eq_smul u
    refine ⟨m, hm, Submodule.mem_sup.2 ⟨m • w - foldedDifferential c u',
      (Finsupp.mem_supported' ℤ _).2 fun x hx => ?_, _, ⟨u', rfl⟩, sub_add_cancel _ _⟩⟩
    have e' : rationalChain G (m • w - foldedDifferential c u') = (m : ℚ) • s := by
      rw [map_sub, rationalChain_smul, rationalChain_foldedDifferential, hu, map_smul,
        ← smul_sub, ← e, add_sub_cancel_right]
    refine Int.cast_eq_zero.1 ((DFunLike.congr_fun e' x).trans ?_)
    rw [Finsupp.smul_apply, (Finsupp.mem_supported' ℚ _).1 hs x hx, smul_zero]
  · rintro ⟨r, hr, h⟩
    obtain ⟨s, hs, _, ⟨u, rfl⟩, e⟩ := Submodule.mem_sup.1 h
    refine (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 hr : (r : ℚ) ≠ 0)).1 ?_
    rw [← rationalChain_smul, ← e, map_add, rationalChain_foldedDifferential]
    refine Submodule.add_mem_sup ((Finsupp.mem_supported' ℚ _).2 fun x hx => ?_) ⟨_, rfl⟩
    rw [rationalChain_apply, (Finsupp.mem_supported' ℤ _).1 hs x hx, Int.cast_zero]

variable (H : IsGradedBy c M)
include H

/-- **The bottom over the integers is the bottom over the rationals.** -/
theorem isLevelTowerBottom_rational_iff (a d : ℚ) :
    IsLevelTowerBottom (rationalCount c) M a d ↔ IsLevelTowerBottom c M a d := by
  classical
  rw [isLevelTowerBottom_iff (isGradedBy_rationalCount H)]
  refine iff_of_eq (congrArg (IsLeast · d) (Set.ext fun q => ?_))
  constructor
  · rintro ⟨k, ⟨w, hw, hn⟩, rfl⟩
    obtain ⟨m, hm, v, hv⟩ := exists_rationalChain_eq_smul w
    have hcyc : foldedDifferential c v = 0 := by
      refine Finsupp.mapRange_injective (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_injective ?_
      exact (rationalChain_foldedDifferential v).trans (by rw [hv, map_smul, hw, smul_zero]; rfl)
    set vk := v.filter fun x => (2 : ℤ) ∣ k - M x
    have hvk : vk ∈ Finsupp.supported ℤ ℤ {x | 2 ∣ k - M x} :=
      (Finsupp.mem_supported' ℤ _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx
    have hz := differential_lift H hvk (folded_filter_cycle H k hcyc)
    refine ⟨k, cycleClass (H.commute Flavour.plus) (plusProjection ℤ G (liftDegree M k vk))
      (by rw [← projection_differential H, hz, map_zero]), ?_,
      Submodule.subset_span ⟨_, (mapsToPlus_iff H _ hz _).2 rfl⟩, fun r hr h0 => hn ?_, rfl⟩
    · refine cycleClass_mem_piece (H.commute Flavour.plus) ?_
      rw [← (Finsupp.filter_eq_self_iff (fun p => levelDegree M p = k) (liftDegree M k vk)).2
        fun p hp => lift_mem hvk (Finsupp.mem_support_iff.2 hp), projection_filter H]
      exact filter_mem_supported _ _
    · have h0' := (cycleClass_eq_zero (H.commute Flavour.plus)).1
        ((C_smul_cycleClass (H.commute Flavour.plus) r _ _).symm.trans h0)
      rw [← map_smul] at h0'
      have h1 := (projection_mem_range_iff H (Submodule.smul_mem _ r (lift_mem hvk))).1 h0'
      rw [map_smul, fold_lift] at h1
      refine (Submodule.smul_mem_iff _ (Int.cast_ne_zero.2 hm : (m : ℚ) ≠ 0)).1 ?_
      rw [← hv]
      refine (rationalChain_mem_sup_iff _ v).2 ⟨r, hr, ?_⟩
      rw [← Finsupp.filter_add_filter_not v fun x => (2 : ℤ) ∣ k - M x, smul_add]
      exact add_mem h1 (Submodule.smul_mem _ r (Submodule.mem_sup_left
        ((Finsupp.mem_supported' ℤ _).2 fun x hx =>
          Finsupp.filter_apply_neg _ _ (not_not_intro (not_not.1 hx).1))))
  · rintro ⟨k, g, hg, hgi, hne, rfl⟩
    obtain ⟨h, hh, hπ⟩ := exists_mem_infinityPiece H hg hgi
    obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece (H.commute Flavour.infinity) hh
    obtain rfl := (mapsToPlus_iff H v hv g).1 hπ
    refine ⟨k, ⟨rationalChain G ((Finsupp.lmapDomain ℤ ℤ
      (Prod.fst : G × Flavour.infinity.levels → G)) v), ?_, fun hmem => ?_⟩, rfl⟩
    · rw [← rationalChain_foldedDifferential, ← mapDomain_fst_levelDifferential H, hv, map_zero,
        map_zero]
    · obtain ⟨r, hr, h1⟩ := (rationalChain_mem_sup_iff _ _).1 hmem
      refine hne r hr ?_
      refine (C_smul_cycleClass (H.commute Flavour.plus) r _ _).trans
        ((cycleClass_eq_zero (H.commute Flavour.plus)).2 ?_)
      rw [← map_smul]
      refine (projection_mem_range_iff H (Submodule.smul_mem _ r hs)).2 ?_
      rwa [map_smul]

/-- **The bottom of the transposed counts with signs is the negative one**: for integral counts
whose infinity complex is a complex with one rational tower as homology, and
signs of the generators whose quotient along the counts is a constant. -/
theorem isLevelTowerBottom_signedTranspose
    (hsq : ∀ v, levelDifferential c Flavour.infinity.levels
      (levelDifferential c Flavour.infinity.levels v) = 0)
    (hQ : RationalTower.IsRationalTower c M) (s : G → ℤˣ)
    {c' : G → G → ℤ → ℤ} (hc : ∀ x y n, c' x y n = (s x : ℤ) * c y x n)
    {κ : ℤˣ} (hs : ∀ x y n, c x y n ≠ 0 → s y = κ * s x) {a d : ℚ}
    (hd : IsLevelTowerBottom c M a d) :
    IsLevelTowerBottom c' (fun x => -M x) (-a) (-d) := by
  classical
  have H' : IsGradedBy c' fun x => -M x :=
    { eq_zero_of_neg := fun x y n hn => by rw [hc, H.eq_zero_of_neg y x n hn, mul_zero]
      degree_eq := fun x y n hn => H.transpose.degree_eq x y n fun h => hn <| by
        rw [hc]; exact mul_eq_zero_of_right _ h }
  rw [← isLevelTowerBottom_rational_iff H', isLevelTowerBottom_iff (isGradedBy_rationalCount H')]
  rw [← isLevelTowerBottom_rational_iff H, isLevelTowerBottom_iff (isGradedBy_rationalCount H)]
    at hd
  set dT := foldedDifferential fun x y => rationalCount c y x
  -- the signs, as a change of the basis
  let S : Module.End ℚ (G →₀ ℚ) :=
    Finsupp.linearCombination ℚ fun x => Finsupp.single x ((s x : ℤ) : ℚ)
  have hS : ∀ v x, S v x = ((s x : ℤ) : ℚ) * v x := fun v x => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, Finsupp.add_apply, hu, hu', mul_add]
    | single y r =>
      simp only [S, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        Finsupp.single_apply]
      split_ifs with hy
      · rw [hy, mul_comm]
      · rw [mul_zero]
  have hSS : ∀ v, S (S v) = v := fun v => Finsupp.ext fun x => by
    rw [hS, hS, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hd' : ∀ v, foldedDifferential (rationalCount c') v = dT (S v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu']
    | single x r =>
      refine Finsupp.ext fun y => ?_
      simp only [S, dT, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        foldedDifferential_single_apply, rationalCount, hc, Int.cast_mul, mul_assoc,
        ← mul_finsum]
  have hκ : ((κ : ℤ) : ℚ) * ((κ : ℤ) : ℚ) = 1 := by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
    simp
  have hanti : ∀ v, dT (S v) = ((κ : ℤ) : ℚ) • S (dT v) := fun v => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add u u' hu hu' => simp only [map_add, hu, hu', smul_add]
    | single x r =>
      refine Finsupp.ext fun y => ?_
      rw [Finsupp.smul_apply, hS, smul_eq_mul]
      simp only [S, dT, Finsupp.linearCombination_single, Finsupp.smul_single, smul_eq_mul,
        foldedDifferential_single_apply]
      by_cases h : ∃ n, c y x n ≠ 0
      · obtain ⟨n, hn⟩ := h
        rw [hs y x n hn, Units.val_mul, Int.cast_mul]
        ring
      · simp only [not_exists, not_not] at h
        simp [rationalCount, h]
  have hker : ∀ v, foldedDifferential (rationalCount c') v = 0 ↔ dT v = 0 := fun v => by
    rw [hd', hanti, smul_eq_zero, or_iff_right (left_ne_zero_of_mul_eq_one hκ)]
    exact ⟨fun h => by rw [← hSS (dT v), h, map_zero], fun h => by rw [h, map_zero]⟩
  have hrange : LinearMap.range (foldedDifferential (rationalCount c')) = LinearMap.range dT := by
    refine le_antisymm ?_ ?_
    · rintro _ ⟨v, rfl⟩
      exact ⟨S v, (hd' v).symm⟩
    · rintro _ ⟨v, rfl⟩
      exact ⟨S v, by rw [hd', hSS]⟩
  simp only [hker, hrange]
  -- duality over the rationals
  have hsqQ : ∀ v, foldedDifferential (rationalCount c)
      (foldedDifferential (rationalCount c) v) = 0 := fun v => by
    obtain ⟨m, hm, u, hu⟩ := exists_rationalChain_eq_smul v
    have h := rationalChain_foldedDifferential (c := c) (foldedDifferential c u)
    rw [folded_folded H hsq, map_zero, rationalChain_foldedDifferential, hu, map_smul,
      map_smul] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (Int.cast_ne_zero.2 hm)
  have hone : ∃ w₀, ∀ w, foldedDifferential (rationalCount c) w = 0 →
      ∃ r : ℚ, w - r • w₀ ∈ LinearMap.range (foldedDifferential (rationalCount c)) := by
    obtain ⟨w₀, hw₀⟩ := hQ.exists_folded_generator H
    refine ⟨rationalChain G w₀, fun w hw => ?_⟩
    obtain ⟨m, hm, v, hv⟩ := exists_rationalChain_eq_smul w
    obtain ⟨a', r, ha', u, hu⟩ := hw₀ v
      (Finsupp.mapRange_injective (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_injective
      ((rationalChain_foldedDifferential v).trans (by rw [hv, map_smul, hw, smul_zero]; rfl)))
    have hm' : (a' : ℚ) * m ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 ha') (Int.cast_ne_zero.2 hm)
    refine ⟨(r : ℚ) / ((a' : ℚ) * m),
      (Submodule.smul_mem_iff _ hm').1 ⟨rationalChain G u, ?_⟩⟩
    rw [← rationalChain_foldedDifferential, hu, map_sub, rationalChain_smul, rationalChain_smul,
      hv, smul_sub, smul_smul, smul_smul, mul_div_cancel₀ _ hm']
  obtain ⟨⟨b, hb, rfl⟩, hmin⟩ := hd
  obtain ⟨h₁, h₂⟩ := isLeast_supported_class (isGradedBy_rationalCount H) hsqQ hone
    ⟨hb, fun k hk => Int.cast_le.1 (by linarith [hmin ⟨k, hk, rfl⟩] : (b : ℚ) ≤ k)⟩
  refine ⟨⟨-b, (exists_transpose_iff hsqQ _).2 h₁, by push_cast; ring⟩, ?_⟩
  rintro q ⟨k, hk, rfl⟩
  have h : ((-b : ℤ) : ℚ) ≤ k := Int.cast_le.2 (h₂ ((exists_transpose_iff hsqQ _).1 hk))
  push_cast at h
  linarith

end FloerTheory.MirrorSigns

end
