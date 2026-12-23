/-
Small facts used in the proof of the invariance of the final Kontsevich integral.
-/
import Canon.Lemmas.Kontsevich.Invariance.Defs
import Canon.Lemmas.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.MorseExtension
import Canon.Lemmas.Kontsevich.RoundPairing
import Canon.Lemmas.ChordDiagram.Completion
import Canon.Lemmas.ChordDiagram.Degree
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.Knot.Isotopy
import Canon.Lemmas.Knot.LinearIsotopy
import Canon.Knot.Standard

/-!
# Small facts on the Kontsevich integral of knots

* The hump is a Morse knot with four critical points, isotopic to the round unknot.
* A Morse knot has an even number of critical points.
* The Kontsevich integral of the round unknot is the unit.
* For a knot the final integral is the quotient `Z(K) / Z(H) ^ (c / 2)` in the completed algebra
  of chord diagrams.
* In the completed algebra of chord diagrams a root of one that begins with one is one.
-/

open scoped Manifold ContDiff

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Invariance

/-! ### The hump and the round unknot -/

/-- The hump is a Morse knot. -/
theorem isMorse_hump : hump.IsMorse := by
  intro i s h
  exact deriv_deriv_humpHeight_ne_zero h

/-- The height has four critical points on the hump. -/
theorem numCritical_hump : numCritical hump 0 = 4 := by
  unfold numCritical
  exact ncard_critical_humpHeight_Ico

/-- A quarter turn about the first coordinate axis takes the circle of the horizontal plane to the
round unknot. -/
theorem unknot_isotopic_roundUnknot : Knot.unknot.IsotopicB roundUnknot := by
  have h := Knot.unknot.isotopic_mapEquiv_rotX (Real.pi / 2)
  have he : Knot.unknot.mapEquiv (Knot.rotX (Real.pi / 2)) = roundUnknot := by
    apply Knot.Link.ext
    intro i s
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact Knot.mapEquiv_rotX_unknot_apply s
  rwa [he] at h

/-- The hump is isotopic to the circle of the horizontal plane. -/
theorem unknot_isotopic_hump : Knot.unknot.IsotopicB hump := by
  refine ⟨fun u => Knot.Link.ofContDiff (fun _ => humpFamily u)
    (fun _ => contDiff_humpFamily_right u) (fun _ => periodic_humpFamily u)
    (fun _ => deriv_humpFamily_ne_zero u)
    (fun i j _ _ h => ⟨Subsingleton.elim i j, humpFamily_injective h⟩), ?_, ?_, ?_⟩
  · intro i
    have h := contDiff_humpFamily.contMDiff
    rwa [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at h
  · apply Knot.Link.ext
    intro i s
    change humpFamily 0 s = Knot.unknotCurve s
    rw [humpFamily_zero]
  · apply Knot.Link.ext
    intro i s
    change humpFamily 1 s = humpCurve s
    rw [humpFamily_one]

/-- The round unknot is isotopic to the hump. -/
theorem isotopic_roundUnknot_hump : roundUnknot.IsotopicB hump :=
  unknot_isotopic_roundUnknot.symm.trans unknot_isotopic_hump

/-- A Morse knot has an even number of critical points of the height. -/
theorem even_numCritical {K : Knot3} (hK : K.IsMorse) : Even (numCritical K 0) := by
  have h := K.encard_critical_coord_eq_two_mul 0 2 (hK 0)
  have h' : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv (K.height 0) s = 0}.encard =
      2 * {p | ∃ t, K 0 t = p ∧ IsLocalMax (K.height 0) t}.encard := h
  unfold numCritical
  rw [Set.ncard, h', ENat.toNat_mul]
  exact even_two_mul _

/-! ### The integral of the round unknot -/

/-- If every pairing of a knot at `m` regular levels has an isolated chord, the Kontsevich
integral of the knot has no term of degree `m`. -/
theorem integral_apply_eq_zero_of_hasIsolatedChord (K : Knot3) (m : ℕ)
    (h : ∀ (τ : Fin m → ℝ) (P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ)), StrictAnti τ →
      (∀ j, integral.IsRegularLevel K (τ j)) → (∀ j, integral.IsChord K (τ j) (P j)) →
      (ofEndpoints (fun j b => bif b then (P j).2 else (P j).1)).HasIsolatedChord) :
    (integral K m : ReducedSpace ℂ 1) = 0 := by
  change integral.term K m = 0
  unfold integral.term
  apply finsum_eq_zero_of_forall_eq_zero
  intro D
  by_cases hD : D.HasIsolatedChord
  · rw [ReducedSpace.of_eq_zero_of_hasIsolatedChord ℂ hD, smul_zero, finsum_zero]
  · have hc : integral.coefficient K m D = 0 := by
      unfold integral.coefficient
      rw [setIntegral_eq_zero_of_forall_eq_zero, mul_zero]
      rintro τ ⟨hτ, hreg⟩
      have hempty : {P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) |
          (∀ j, integral.IsChord K (τ j) (P j)) ∧
            ofEndpoints (fun j b => bif b then (P j).2 else (P j).1) = D} = ∅ := by
        ext P
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
        intro hP hPD
        exact hD (hPD ▸ h τ P hτ hreg hP)
      rw [hempty, finsum_mem_empty]
    rw [hc, zero_smul, finsum_zero]

/-- A regular level of the round unknot lies strictly between `-1` and `1`. -/
theorem lt_of_isRegularLevel_roundUnknot {t : ℝ} (h : integral.IsRegularLevel roundUnknot t) :
    -1 < t ∧ t < 1 := by
  obtain ⟨⟨p, q, hp, hq⟩, -⟩ := h
  have hp' : Real.sin p.2 < t := hp
  have hq' : t < Real.sin q.2 := hq
  exact ⟨lt_of_le_of_lt (Real.neg_one_le_sin _) hp', lt_of_lt_of_le hq' (Real.sin_le_one _)⟩

/-- At a height strictly between its lowest and its highest point the only horizontal chord of
the round unknot joins the rising and the falling point of that height. -/
theorem eq_of_isChord_roundUnknot {t : ℝ} (h1 : -1 < t) (h2 : t < 1)
    {q : (Fin 1 × ℝ) × (Fin 1 × ℝ)} (h : integral.IsChord roundUnknot t q) :
    q = if 0 ≤ t then ((0, upFoot t), (0, downFoot t))
      else ((0, downFoot t), (0, upFoot t)) := by
  obtain ⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩, ha, hb, hlt⟩ := h
  obtain ⟨⟨i, a⟩, ⟨j, b⟩⟩ := q
  have hi : i = 0 := Subsingleton.elim _ _
  have hj : j = 0 := Subsingleton.elim _ _
  subst hi hj
  rw [Prod.Lex.toLex_lt_toLex] at hlt
  have hab : a < b := by
    rcases hlt with h | h
    · exact absurd h (lt_irrefl _)
    · exact h.2
  have ha' := eq_upFoot_or_eq_downFoot ha0 ha1 ha
  have hb' := eq_upFoot_or_eq_downFoot hb0 hb1 hb
  simp only at ha' hb' hab
  split_ifs with h0
  · have hud := upFoot_lt_downFoot h0 h2
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · rfl
    · exact absurd hab (not_lt.2 hud.le)
    · exact absurd hab (lt_irrefl _)
  · have hud := downFoot_lt_upFoot h1 (not_le.1 h0)
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact absurd hab (lt_irrefl _)
    · exact absurd hab (not_lt.2 hud.le)
    · rfl
    · exact absurd hab (lt_irrefl _)

/-- The Kontsevich integral of the round unknot, a circle in a vertical plane with one maximum
and one minimum of the height, is the unit: its horizontal chords do not cross one another, so
that every pairing has an isolated chord. -/
theorem integral_roundUnknot : integral roundUnknot = 1 := by
  funext m
  apply Subtype.ext
  rw [Completed.one_apply]
  rcases m with _ | m
  · rw [if_pos rfl]
    exact integral_knot_apply_zero roundUnknot
  · rw [if_neg (Nat.succ_ne_zero m)]
    refine integral_apply_eq_zero_of_hasIsolatedChord roundUnknot (m + 1)
      fun τ P hτ hreg hP => ?_
    refine roundUnknot_pairing_hasIsolatedChord (Nat.succ_pos m) τ hτ
      (fun j => lt_of_isRegularLevel_roundUnknot (hreg j)) P fun j => ?_
    have hj := lt_of_isRegularLevel_roundUnknot (hreg j)
    exact eq_of_isChord_roundUnknot hj.1 hj.2 (hP j)

/-! ### The completed algebra of chord diagrams on a circle -/

/-- For a Morse knot the final integral is the quotient in the algebra. -/
theorem finalIntegral_knot {K : Knot3} (hK : K.IsMorse) :
    finalIntegral K = integral K * Ring.inverse (integral hump) ^ (numCritical K 0 / 2) := by
  rw [finalIntegral_of_isMorse hK, mul_comm]
  rfl

/-- The term of degree zero of a product of two series. -/
theorem mul_apply_zero (x y : Completed ℂ 1) :
    ((x * y) 0 : ReducedSpace ℂ 1) = (x 0 : ReducedSpace ℂ 1) * (y 0 : ReducedSpace ℂ 1) := by
  rw [Completed.mul_apply]
  have e0 : Finset.antidiagonal 0 = {((0 : ℕ), (0 : ℕ))} := rfl
  rw [e0, Finset.sum_singleton]

/-- The inverse of an invertible series that begins with one begins with one. -/
theorem inv_apply_zero {x : (Completed ℂ 1)ˣ}
    (hx : ((x : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1) :
    (((x⁻¹ : (Completed ℂ 1)ˣ) : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1 := by
  have h : (((x : Completed ℂ 1) * ((x⁻¹ : (Completed ℂ 1)ˣ) : Completed ℂ 1)) 0 :
      ReducedSpace ℂ 1) = ((1 : Completed ℂ 1) 0 : ReducedSpace ℂ 1) := by
    rw [Units.mul_inv]
  rw [mul_apply_zero, hx, one_mul, Completed.one_apply, if_pos rfl] at h
  exact h

/-- The first terms of a product of two series that begin with one and have no terms in the
positive degrees below `n`: up to the degree `n` the terms add. -/
theorem mul_apply_of_low {x y : Completed ℂ 1} {n : ℕ}
    (hx0 : (x 0 : ReducedSpace ℂ 1) = 1) (hy0 : (y 0 : ReducedSpace ℂ 1) = 1)
    (hx : ∀ j, 0 < j → j < n → (x j : ReducedSpace ℂ 1) = 0) {m : ℕ} (hm : 0 < m)
    (hmn : m ≤ n) :
    ((x * y) m : ReducedSpace ℂ 1) = x m + y m := by
  rw [Completed.mul_apply]
  have hne : ((0 : ℕ), m) ≠ (m, 0) := by
    intro h
    have h' := congrArg Prod.fst h
    simp only at h'
    omega
  rw [Finset.sum_eq_add_of_mem ((0 : ℕ), m) (m, 0) (by simp) (by simp) hne]
  · dsimp only
    rw [hx0, hy0, one_mul, mul_one, add_comm]
  · rintro ⟨i, j⟩ hij ⟨h1, h2⟩
    rw [Finset.mem_antidiagonal] at hij
    dsimp only at hij ⊢
    have hi0 : 0 < i := by
      rcases Nat.eq_zero_or_pos i with h | h
      · exfalso
        apply h1
        subst h
        rw [zero_add] at hij
        rw [hij]
      · exact h
    have him : i < m := by
      by_contra hcon
      apply h2
      have hi : i = m := by omega
      have hj : j = 0 := by omega
      rw [hi, hj]
    rw [hx i hi0 (by omega), zero_mul]

/-- The first terms of a power of a series that begins with one and has no terms in the positive
degrees below `n`: the power begins in the same way, and its term of degree `n` is the multiple
of the term of degree `n` of the series. -/
theorem pow_apply_of_low {x : Completed ℂ 1} {n : ℕ} (hx0 : (x 0 : ReducedSpace ℂ 1) = 1)
    (hx : ∀ j, 0 < j → j < n → (x j : ReducedSpace ℂ 1) = 0) (k : ℕ) :
    ((x ^ k) 0 : ReducedSpace ℂ 1) = 1 ∧
      (∀ j, 0 < j → j < n → ((x ^ k) j : ReducedSpace ℂ 1) = 0) ∧
      (0 < n → ((x ^ k) n : ReducedSpace ℂ 1) = k • (x n : ReducedSpace ℂ 1)) := by
  induction k with
  | zero =>
    rw [pow_zero]
    refine ⟨by rw [Completed.one_apply, if_pos rfl],
      fun j hj _ => by rw [Completed.one_apply, if_neg hj.ne'],
      fun hn => by rw [Completed.one_apply, if_neg hn.ne', zero_smul]⟩
  | succ k ih =>
    obtain ⟨ih0, ihj, ihn⟩ := ih
    rw [pow_succ]
    refine ⟨by rw [mul_apply_zero, ih0, hx0, one_mul], fun j hj hjn => ?_, fun hn => ?_⟩
    · rw [mul_apply_of_low ih0 hx0 ihj hj hjn.le, ihj j hj hjn, hx j hj hjn, add_zero]
    · rw [mul_apply_of_low ih0 hx0 ihj hn le_rfl, ihn hn, succ_nsmul]

/-- In the completed algebra of chord diagrams on a circle, over the complex numbers, a series
that begins with one and has a positive power equal to one is one. -/
theorem eq_one_of_pow_eq_one {x : Completed ℂ 1} (hx0 : (x 0 : ReducedSpace ℂ 1) = 1) {k : ℕ}
    (hk : k ≠ 0) (h : x ^ k = 1) : x = 1 := by
  by_contra hne
  have hex : ∃ n, 0 < n ∧ (x n : ReducedSpace ℂ 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    apply hne
    funext m
    apply Subtype.ext
    rw [Completed.one_apply]
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · rw [if_pos rfl]
      exact hx0
    · rw [if_neg hm.ne']
      exact hcon m hm
  classical
  obtain ⟨hn0, hn⟩ := Nat.find_spec hex
  have hlow : ∀ j, 0 < j → j < Nat.find hex → (x j : ReducedSpace ℂ 1) = 0 := by
    intro j hj hjn
    by_contra hj0
    exact Nat.find_min hex hjn ⟨hj, hj0⟩
  have h1 := (pow_apply_of_low hx0 hlow k).2.2 hn0
  rw [h, Completed.one_apply, if_neg hn0.ne'] at h1
  have h2 : (k : ℂ) • (x (Nat.find hex) : ReducedSpace ℂ 1) = 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    exact h1.symm
  rcases smul_eq_zero.mp h2 with h0 | h0
  · exact hk (by exact_mod_cast h0)
  · exact hn h0

/-- Roots of one among the series that begin with one are trivial. -/
theorem eq_one_of_zpow_eq_one {x : (Completed ℂ 1)ˣ}
    (hx : ((x : Completed ℂ 1) 0 : ReducedSpace ℂ 1) = 1) {k : ℤ} (hk : k ≠ 0)
    (h : x ^ k = 1) : x = 1 := by
  have key : ∀ m : ℕ, m ≠ 0 → x ^ m = 1 → x = 1 := by
    intro m hm hxm
    apply Units.ext
    apply eq_one_of_pow_eq_one hx hm
    rw [← Units.val_pow_eq_pow_val, hxm, Units.val_one]
  rcases Int.natAbs_eq k with hk' | hk'
  · apply key k.natAbs (Int.natAbs_ne_zero.mpr hk)
    rw [← zpow_natCast, ← hk']
    exact h
  · apply key k.natAbs (Int.natAbs_ne_zero.mpr hk)
    have h' : x ^ (-(k.natAbs : ℤ)) = 1 := by
      rw [← hk']
      exact h
    rw [zpow_neg, inv_eq_one, zpow_natCast] at h'
    exact h'

end Invariance

end Kontsevich

end
