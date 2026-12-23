/-
A hyperbolic manifold with a compact cusp compactification has finite volume.
-/
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.CuspCompactificationSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# A compact cusp compactification gives finite volume

Let `Γ` be the group of an oriented complete hyperbolic manifold whose cusp compactification is
compact. Then finitely many balls and deep horoballs meet every orbit. In a coordinate at a cusp a
horosphere of suitable height misses the translates of these horoballs, so its points have
translates in finitely many small balls, and two far apart with translates in one ball give a second
translation. So every cusp has rank two and the volume is finite.

## Main results

* `Hyperbolic.exists_eq_translation_of_le_smul_t`
* `Hyperbolic.exists_linearIndependent_translation`
* `Hyperbolic.CompleteStructure.volume_lt_top_of_compactSpace_cuspCompactification`
-/

open Complex Metric Set Topology Matrix
open scoped MatrixGroups OnePoint

noncomputable section

namespace Hyperbolic

open UpperHalfSpace

section Group

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}
  (hfree : ∀ g ∈ Γ, ∀ p : UpperHalfSpace, g p = p → g = 1)
  (hpd : ∀ (c : UpperHalfSpace) (r : ℝ), {g : UpperHalfSpace ≃ᵢ UpperHalfSpace |
    g ∈ Γ ∧ (g '' closedBall c r ∩ closedBall c r).Nonempty}.Finite)
  {w₀ : ℂ} (hw₀ : w₀ ≠ 0) (hw₀Γ : translation w₀ ∈ Γ)
  (hmin : ∀ u : ℂ, u ≠ 0 → translation u ∈ Γ → ‖w₀‖ ≤ ‖u‖)

include hfree hpd hw₀ hw₀Γ hmin

/-- An element of the group that keeps a point above the length of the shortest translation is a
translation. -/
theorem exists_eq_translation_of_le_smul_t {M : SL(2, ℂ)} (hM : moebius M ∈ Γ)
    {p : UpperHalfSpace} (hp : ‖w₀‖ < p.t) (hMp : ‖w₀‖ ≤ (M • p).t) :
    ∃ u, moebius M = translation u := by
  rcases lower_left_eq_zero_or_one_le_norm_mul hpd hw₀ hw₀Γ hM with h10 | h
  · have hα : M 0 0 ^ 2 ≠ 0 := by
      have h1 := diag_mul_eq_one_of_lower_left_eq_zero M h10
      exact pow_ne_zero 2 fun h0 => by simp [h0] at h1
    have hz : ∀ q : UpperHalfSpace, (moebius M q).z = M 0 0 ^ 2 * q.z + M 0 0 * M 0 1 := fun q =>
      smul_z_of_lower_left_eq_zero M h10 q
    have ht : ∀ q : UpperHalfSpace, (moebius M q).t = ‖M 0 0 ^ 2‖ * q.t := fun q => by
      rw [norm_pow, ← Complex.normSq_eq_norm_sq]
      exact smul_t_of_lower_left_eq_zero M h10 q
    have h1 := norm_eq_one_of_affine hw₀ hw₀Γ hmin hM (L := LinearIsometryEquiv.refl ℝ ℂ) hα hz ht
    by_cases ha : M 0 0 ^ 2 = 1
    · refine ⟨M 0 0 * M 0 1, IsometryEquiv.ext fun q => UpperHalfSpace.ext ?_ ?_⟩
      · rw [hz, ha, one_mul, translation_apply_z]
      · rw [ht, h1, one_mul, translation_apply_t]
    · refine ⟨0, (hfree _ hM (UpperHalfSpace.mk (M 0 0 * M 0 1 / (1 - M 0 0 ^ 2)) 1 one_pos)
        (UpperHalfSpace.ext ?_ ?_)).trans translation_zero.symm⟩
      · rw [hz, UpperHalfSpace.mk_z]
        have : 1 - M 0 0 ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm ha)
        field_simp
        ring
      · rw [ht, h1, one_mul]
  · exact absurd (smul_t_lt_of_one_le_norm_mul h hp) (not_lt.2 hMp)

/-- On the horosphere of height `2 ‖w₀‖` every nontrivial element of the group moves the points by a
definite distance. -/
theorem le_cosh_dist_smul {M : SL(2, ℂ)} (hM : moebius M ∈ Γ) (hM1 : moebius M ≠ 1)
    {p : UpperHalfSpace} (hp : p.t = 2 * ‖w₀‖) : 9 / 8 ≤ Real.cosh (dist p (M • p)) := by
  have hw : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  have hs := (M • p).t_pos
  have hn := Complex.normSq_nonneg (p.z - (M • p).z)
  rw [UpperHalfSpace.cosh_dist, hp]
  have key : 1 / 8 * (2 * (2 * ‖w₀‖) * (M • p).t) ≤
      Complex.normSq (p.z - (M • p).z) + (2 * ‖w₀‖ - (M • p).t) ^ 2 := by
    rcases le_or_gt ‖w₀‖ (M • p).t with h | h
    · obtain ⟨u, hu⟩ := exists_eq_translation_of_le_smul_t hfree hpd hw₀ hw₀Γ hmin hM
        (by rw [hp]; linarith) h
      have hu0 : u ≠ 0 := by
        rintro rfl
        exact hM1 (hu.trans translation_zero)
      have hle := hmin u hu0 (hu ▸ hM)
      have e : M • p = translation u p :=
        congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g p) hu
      rw [e, translation_apply_z, translation_apply_t, hp, sub_add_cancel_left, Complex.normSq_neg,
        Complex.normSq_eq_norm_sq]
      nlinarith
    · nlinarith
  have h8 : 1 / 8 ≤ (Complex.normSq (p.z - (M • p).z) + (2 * ‖w₀‖ - (M • p).t) ^ 2) /
      (2 * (2 * ‖w₀‖) * (M • p).t) := (le_div_iff₀ (by positivity)).2 key
  linarith

/-- If the points of the horosphere of height `2 ‖w₀‖` have translates in finitely many small balls,
the group has two independent translations. -/
theorem exists_linearIndependent_translation (hΓ : Γ ≤ moebius.range) {ι : Type*} [Finite ι]
    (x : ι → UpperHalfSpace)
    (hcov : ∀ p : UpperHalfSpace, p.t = 2 * ‖w₀‖ → ∃ γ ∈ Γ, ∃ i, dist (γ p) (x i) ≤ 1 / 4) :
    ∃ u, translation u ∈ Γ ∧ LinearIndependent ℝ ![w₀, u] := by
  have hw : 0 < ‖w₀‖ := norm_pos_iff.2 hw₀
  let y : ℕ → UpperHalfSpace := fun n =>
    UpperHalfSpace.mk (Complex.I * w₀ * (4 * n)) (2 * ‖w₀‖) (by positivity)
  choose γ hγ i hi using fun n => hcov (y n) rfl
  obtain ⟨n, m, hnm, e⟩ := Finite.exists_ne_map_eq_of_infinite i
  have hd : dist ((γ m)⁻¹ (γ n (y n))) (y m) ≤ 1 / 2 := by
    rw [← (γ m).dist_eq, IsometryEquiv.apply_inv_self]
    refine (dist_triangle_right _ _ (x (i n))).trans ?_
    have h1 := hi n
    have h2 := hi m
    rw [← e] at h2
    linarith
  have hmem : (γ m)⁻¹ * γ n ∈ Γ := Γ.mul_mem (Γ.inv_mem (hγ m)) (hγ n)
  obtain ⟨M, hM⟩ := hΓ hmem
  have hMy : M • y n = (γ m)⁻¹ (γ n (y n)) :=
    congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g (y n)) hM
  have hc : Real.cosh (dist (M • y n) (y m)) < 5 / 4 := by
    have h1 : Real.cosh (dist (M • y n) (y m)) ≤ Real.cosh (1 / 2) := by
      rw [Real.cosh_le_cosh, abs_of_nonneg dist_nonneg, hMy]
      exact hd.trans (le_abs_self _)
    have h2 := Real.cosh_le_exp_half_sq (1 / 2)
    have h3 := Real.add_one_le_exp (-(1 / 8 : ℝ))
    have h4 : Real.exp (1 / 8) * Real.exp (-(1 / 8)) = 1 := by rw [← Real.exp_add]; simp
    have h5 := Real.exp_pos (1 / 8)
    norm_num at h2
    nlinarith
  rw [UpperHalfSpace.cosh_dist] at hc
  have hs := (M • y n).t_pos
  have hn := Complex.normSq_nonneg ((M • y n).z - (y m).z)
  have hc' : Complex.normSq ((M • y n).z - (y m).z) + ((M • y n).t - 2 * ‖w₀‖) ^ 2 <
      1 / 4 * (2 * (M • y n).t * (2 * ‖w₀‖)) := by
    rw [← div_lt_iff₀ (by positivity)]
    exact lt_of_add_lt_add_left (hc.trans_eq (by norm_num : (5 / 4 : ℝ) = 1 + 1 / 4))
  have ht : ‖w₀‖ ≤ (M • y n).t := by
    by_contra h
    rw [not_le] at h
    nlinarith
  obtain ⟨u, hu⟩ := exists_eq_translation_of_le_smul_t hfree hpd hw₀ hw₀Γ hmin (hM ▸ hmem)
    (show ‖w₀‖ < (y n).t by show ‖w₀‖ < 2 * ‖w₀‖; linarith) ht
  refine ⟨u, by rw [← hu, hM]; exact hmem, (LinearIndependent.pair_iff' hw₀).2 fun r hr => ?_⟩
  have e2 : M • y n = translation u (y n) :=
    congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g (y n)) hu
  rw [e2, translation_apply_z, translation_apply_t, ← hr,
    show (y n).z + r • w₀ - (y m).z = w₀ * (r + (4 * ((n : ℝ) - m) : ℝ) * Complex.I) by
      show Complex.I * w₀ * (4 * n) + r • w₀ - Complex.I * w₀ * (4 * m) = _
      rw [Complex.real_smul]
      push_cast
      ring, Complex.normSq_mul, Complex.normSq_add_mul_I, Complex.normSq_eq_norm_sq,
    show (y n).t = 2 * ‖w₀‖ from rfl] at hc'
  have hnm' : (1 : ℝ) ≤ ((n : ℝ) - m) ^ 2 := by
    have h1 : (1 : ℤ) ≤ ((n : ℤ) - m) ^ 2 :=
      Int.add_one_le_iff.2 (sq_pos_of_ne_zero (sub_ne_zero.2 (Nat.cast_injective.ne hnm)))
    exact_mod_cast h1
  nlinarith [mul_pos hw hw, sq_nonneg r, mul_nonneg (mul_pos hw hw).le (sq_nonneg r)]

end Group

namespace CompleteStructure

variable {X : Type*} [TopologicalSpace X]

open CuspidalHalfSpace in
/-- **A hyperbolic manifold with a compact cusp compactification has finite volume.** -/
theorem volume_lt_top_of_compactSpace_cuspCompactification (S : CompleteStructure X)
    (hS : S.IsOriented) [CompactSpace (CuspCompactification S.Γ)] : S.volume < ⊤ := by
  choose B hB hBp hfix using fun p : {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p} => p.2
  choose H w hH hw hshift using fun p => SiteCells.exists_eq_shift_of_isParabolic (hBp p) (hfix p)
  have hpos : ∀ p, 0 < 2 * ‖w p‖ := fun p => mul_pos two_pos (norm_pos_iff.2 (hw p))
  set N : {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p} → SL(2, ℂ) :=
    fun p => H p * dilationMatrix (2 * ‖w p‖) (hpos p) with hN
  have hNp : ∀ p, moebiusAtInfinity (N p) ∞ = p.1 := fun p =>
    (moebiusAtInfinity_mul_dilationMatrix _ _ _).trans (hH p)
  have hcov : ∃ s : Finset (UpperHalfSpace ⊕ {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p}),
      ∀ q : UpperHalfSpace, (∃ x, Sum.inl x ∈ s ∧ ∃ γ ∈ S.Γ, dist (γ q) x ≤ 1 / 4) ∨
        ∃ p, Sum.inr p ∈ s ∧ ∃ γ ∈ S.Γ, γ q ∈ horoball (N p) := by
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
      (Sum.elim (fun x => CuspCompactification.mk '' (ofPoint (Γ := S.Γ) '' ball x (1 / 4)))
        fun p => CuspCompactification.mk '' insert (ofCusp p) (ofPoint '' horoball (N p)))
      (by
        rintro (x | p)
        exacts [CuspCompactification.isOpenMap_mk hS _
          (isOpenEmbedding_ofPoint.isOpenMap _ isOpen_ball),
          CuspCompactification.isOpenMap_mk hS _ (isOpen_insert_horoball _ _ (hNp p))])
      (fun y _ => by
        obtain ⟨x | p, rfl⟩ := CuspCompactification.surjective_mk y
        · exact mem_iUnion.2 ⟨Sum.inl x, _, ⟨x, mem_ball_self (by norm_num), rfl⟩, rfl⟩
        · exact mem_iUnion.2 ⟨Sum.inr p, _, mem_insert _ _, rfl⟩)
    refine ⟨s, fun q => ?_⟩
    obtain ⟨x | p, hi, hq⟩ := mem_iUnion₂.1 (hs (mem_univ (CuspCompactification.mk (ofPoint q))))
    · obtain ⟨_, ⟨y, hy, rfl⟩, e⟩ := hq
      obtain ⟨γ, hγ, rfl⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).1 e.symm
      exact Or.inl ⟨x, hi, γ, hγ, (mem_ball.1 hy).le⟩
    · obtain ⟨_, rfl | ⟨y, hy, rfl⟩, e⟩ := hq
      · exact absurd e (CuspCompactification.mk_ofCusp_ne_mk_ofPoint _ _)
      · obtain ⟨γ, hγ, rfl⟩ := (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).1 e.symm
        exact Or.inr ⟨p, hi, γ, hγ, hy⟩
  obtain ⟨s, hs⟩ := hcov
  have hrank : ∀ p, ∃ (a b : ℂ) (m l : S.Γ), LinearIndependent ℝ ![a, b] ∧
      (∀ q, (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (N p • q) = N p • UpperHalfSpace.shift a q) ∧
        ∀ q, (l : UpperHalfSpace ≃ᵢ UpperHalfSpace) (N p • q) = N p • UpperHalfSpace.shift b q := by
    intro p
    set T := S.conjugate (moebius (H p)⁻¹)
    have hconj : ∀ γ ∈ S.Γ, moebius (H p)⁻¹ * γ * moebius (H p) ∈ T.Γ := fun γ hγ =>
      ⟨γ, hγ, by simp [map_inv]⟩
    have hback : ∀ u, translation u ∈ T.Γ → ∃ m : S.Γ, ∀ q,
        (m : UpperHalfSpace ≃ᵢ UpperHalfSpace) (N p • q) =
          N p • UpperHalfSpace.shift (u / (2 * ‖w p‖ : ℝ)) q := by
      rintro u ⟨γ, hγ, hu⟩
      refine ⟨⟨γ, hγ⟩, apply_mul_dilationMatrix_smul (fun q => ?_) _ (hpos p)⟩
      have h1 : (H p)⁻¹ • γ (H p • q) = translation u q := by
        rw [← hu]
        simp [map_inv]
        rfl
      rw [← smul_inv_smul (H p) (γ (H p • q)), h1]
      rfl
    have hwT : translation (w p) ∈ T.Γ := by
      have e : translation (w p) = moebius (H p)⁻¹ * moebius (B p) * moebius (H p) :=
        IsometryEquiv.ext fun q => by
          show UpperHalfSpace.shift (w p) q = (H p)⁻¹ • moebius (B p) (H p • q)
          rw [hshift, inv_smul_smul]
      exact e ▸ hconj _ (hB p)
    have hTo : T.Γ ≤ moebius.range := by
      rintro _ ⟨γ, hγ, rfl⟩
      obtain ⟨k, rfl⟩ := hS hγ
      exact ⟨(H p)⁻¹ * k * H p, by simp [map_inv]⟩
    obtain ⟨w₀, hw₀, hw₀Γ, hmin⟩ := exists_shortest_translation T.properlyDiscontinuous (hw p) hwT
    obtain ⟨u, hu, hlin⟩ := exists_linearIndependent_translation T.free T.properlyDiscontinuous hw₀
      hw₀Γ hmin hTo (fun x : s.toLeft => (H p)⁻¹ • x.1) fun q hq => by
        obtain ⟨x, hx, γ, hγ, h⟩ | ⟨p', -, γ, hγ, h⟩ := hs (H p • q)
        · refine ⟨_, hconj γ hγ, ⟨x, Finset.mem_toLeft.2 hx⟩, ?_⟩
          show dist ((H p)⁻¹ • γ (H p • q)) ((H p)⁻¹ • x) ≤ 1 / 4
          rwa [dist_smul]
        · exfalso
          rw [hN, horoball_mul_dilationMatrix] at h
          obtain ⟨q', hq', e⟩ := h
          obtain ⟨G, rfl⟩ := hS hγ
          set M : SL(2, ℂ) := (H p)⁻¹ * (G⁻¹ * B p' * G) * H p with hM
          have hd : dist q (M • q) = dist q' (UpperHalfSpace.shift (w p') q') := by
            have e' : G • H p • M • q = H p' • UpperHalfSpace.shift (w p') q' := by
              rw [← hshift, show H p' • q' = moebius G (H p • q) from e, hM, mul_smul, mul_smul,
                mul_smul, mul_smul, smul_inv_smul, smul_inv_smul]
              rfl
            rw [← dist_smul (H p) q, ← dist_smul G, e', show G • H p • q = H p' • q' from e.symm,
              dist_smul]
          have hwp := norm_pos_iff.2 (hw p')
          have hq'0 := q'.t_pos
          have hc : Real.cosh (dist q (M • q)) = 1 + ‖w p'‖ ^ 2 / (2 * q'.t * q'.t) := by
            rw [hd, UpperHalfSpace.cosh_dist]
            simp [UpperHalfSpace.shift, Complex.normSq_eq_norm_sq]
          have hM1 : moebius M ≠ 1 := fun h1 => by
            have h2 : M • q = q := congrArg (fun g : UpperHalfSpace ≃ᵢ UpperHalfSpace => g q) h1
            rw [h2, dist_self, Real.cosh_zero] at hc
            have : 0 < ‖w p'‖ ^ 2 / (2 * q'.t * q'.t) := by positivity
            linarith
          have h9 := le_cosh_dist_smul T.free T.properlyDiscontinuous hw₀ hw₀Γ hmin
            (M := M) (by
              have := hconj (moebius (G⁻¹ * B p' * G)) (by
                rw [map_mul, map_mul, map_inv]
                exact S.Γ.mul_mem (S.Γ.mul_mem (S.Γ.inv_mem hγ) (hB p')) hγ)
              rwa [← map_mul, ← map_mul] at this) hM1 hq
          rw [hc] at h9
          have h8 : ‖w p'‖ ^ 2 / (2 * q'.t * q'.t) < 1 / 8 := by
            rw [div_lt_iff₀ (by positivity)]
            have : 2 * ‖w p'‖ < q'.t := hq'
            nlinarith
          linarith
    obtain ⟨m, hm⟩ := hback _ hw₀Γ
    obtain ⟨l, hl⟩ := hback _ hu
    refine ⟨_, _, m, l, LinearIndependent.pair_iff.2 fun x y h => ?_, hm, hl⟩
    refine LinearIndependent.pair_iff.1 hlin x y ?_
    rwa [← smul_div_assoc, ← smul_div_assoc, ← add_div, div_eq_zero_iff,
      or_iff_left (Complex.ofReal_ne_zero.2 (hpos p).ne')] at h
  choose a b m l hab hm hl using hrank
  let c : Finset {p : OnePoint ℂ // IsParabolicFixedPoint S.Γ p} := s.toRight
  let e := c.equivFin.symm
  refine S.volume_lt_top_of_cusps (K := ⋃ x ∈ s.toLeft, closedBall x (1 / 4)) (fun i => N (e i))
    (fun i => a (e i)) (fun i => b (e i)) (fun i => m (e i)) (fun i => l (e i))
    (fun i => hab _) (fun i => hm _) (fun i => hl _)
    (s.toLeft.isCompact_biUnion fun x _ => isCompact_closedBall x _) fun q => ?_
  obtain ⟨x, hx, γ, hγ, h⟩ | ⟨p, hp, γ, hγ, h⟩ := hs q
  · exact ⟨γ, hγ, Or.inl (mem_iUnion₂.2 ⟨x, Finset.mem_toLeft.2 hx, h⟩)⟩
  · exact ⟨γ, hγ, Or.inr (mem_iUnion.2 ⟨e.symm ⟨p, Finset.mem_toRight.2 hp⟩, by simpa using h⟩)⟩

end CompleteStructure

end Hyperbolic

end
