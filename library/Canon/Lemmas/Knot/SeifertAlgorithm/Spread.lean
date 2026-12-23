/-
The smoothing of a Seifert picture spread away from the strands by an ambient isotopy.
-/
import Canon.Knot.SmoothAmbient
import Canon.Lemmas.Knot.FlattenFamily
import Canon.Lemmas.Knot.SeifertAlgorithm.BandFunctions
import Canon.Lemmas.Knot.SeifertAlgorithm.Window

/-!
# Spreading the smoothing away from the strands

In the band model the two arcs of the smoothing run directly below the strands where these leave
the plane, over `1/2 ≤ |y| ≤ 3/4`.  An ambient isotopy which fixes the strands and keeps all heights
moves the arcs outwards there, so that they meet the strands in their ends only.  In the
coordinates of a window it multiplies the first coordinate by `1 + δ s`, where the factor `s` is
positive below the strands and vanishes on them and off the square `[-3/4, 3/4]²`.

## Main statements

* `Knot.SeifertAlgorithm.SeifertPicture.exists_isSpread`: the isotopy.
* `Knot.SeifertAlgorithm.spreadRho`: the profile of the arcs after the isotopy.
-/

open Set
open scoped ContDiff Manifold NNReal

noncomputable section

namespace Knot.SeifertAlgorithm

/-! ### The model -/

/-- The strength of the spreading map at a point of the window: positive below the under strand
down to the height `-1`, over the open square `(-3/4, 3/4)²`, and zero elsewhere. -/
def spread (q : E3) : ℝ :=
  expNegInvGlue (9 / 16 - q 0 ^ 2) * expNegInvGlue (9 / 16 - q 1 ^ 2) *
    (expNegInvGlue (bandUnder (q 1) - q 2) * expNegInvGlue (q 2 + 1))

/-- The spreading map in the coordinates of a window. -/
def spreadMap (δ : ℝ) (q : E3) : E3 := !₂[q 0 * (1 + δ * spread q), q 1, q 2]

/-- The strength of the spreading map is smooth. -/
theorem contDiff_spread : ContDiff ℝ ∞ spread := by
  have hc : ∀ i : Fin 3, ContDiff ℝ ∞ fun q : E3 => q i := contDiff_euclidean.1 contDiff_id
  have hu : ContDiff ℝ ∞ fun q : E3 => bandUnder (q 1) :=
    (contDiff_bandHeight.sub contDiff_bandBump).comp (hc 1)
  exact ((expNegInvGlue.contDiff.comp (contDiff_const.sub ((hc 0).pow 2))).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub ((hc 1).pow 2)))).mul
      ((expNegInvGlue.contDiff.comp (hu.sub (hc 2))).mul
        (expNegInvGlue.contDiff.comp ((hc 2).add contDiff_const)))

/-- The strength of the spreading map is nonnegative. -/
theorem spread_nonneg (q : E3) : 0 ≤ spread q :=
  mul_nonneg (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))
    (mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _))

/-- On and above the under strand nothing is moved. -/
theorem spread_eq_zero_of_le {q : E3} (h : bandUnder (q 1) ≤ q 2) : spread q = 0 := by
  rw [spread, expNegInvGlue.zero_of_nonpos (sub_nonpos.2 h), zero_mul, mul_zero]

/-- Off the open square nothing is moved. -/
theorem spread_eq_zero {q : E3} (h : 3 / 4 ≤ |q 0| ∨ 3 / 4 ≤ |q 1|) : spread q = 0 := by
  have key : ∀ x : ℝ, 3 / 4 ≤ |x| → expNegInvGlue (9 / 16 - x ^ 2) = 0 := fun x hx =>
    expNegInvGlue.zero_of_nonpos (by nlinarith [sq_abs x, abs_nonneg x])
  rcases h with h | h <;> simp [spread, key _ h]

/-- The points which are moved lie in a ball. -/
theorem norm_le_of_spread_ne_zero {q : E3} (h : spread q ≠ 0) : ‖q‖ ≤ 2 := by
  have h0 : |q 0| < 3 / 4 := not_le.1 fun hle => h (spread_eq_zero (Or.inl hle))
  have h1 : |q 1| < 3 / 4 := not_le.1 fun hle => h (spread_eq_zero (Or.inr hle))
  have h2 : q 2 < bandUnder (q 1) := not_le.1 fun hle => h (spread_eq_zero_of_le hle)
  have h3 : -1 < q 2 := by
    by_contra hle
    exact h (by rw [spread, expNegInvGlue.zero_of_nonpos (x := q 2 + 1) (by linarith)]; simp)
  have h4 : bandUnder (q 1) ≤ 1 / 2 :=
    (sub_le_self _ (bandBump_nonneg _)).trans (bandHeight_le _)
  rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by norm_num), Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have := abs_lt.1 h0
  have := abs_lt.1 h1
  nlinarith

/-- Over the open square the points of the plane below the strands are moved. -/
theorem spread_pos {q : E3} (h0 : |q 0| < 3 / 4) (h1 : |q 1| < 3 / 4) (h2 : q 2 = 0) :
    0 < spread q := by
  have key : ∀ x : ℝ, |x| < 3 / 4 → 0 < expNegInvGlue (9 / 16 - x ^ 2) := fun x hx =>
    expNegInvGlue.pos_of_pos (by nlinarith [sq_abs x, abs_nonneg x])
  have hu : 0 < bandUnder (q 1) - q 2 := by
    have := bandBump_le_bandHeight (q 1)
    have := bandHeight_pos h1
    rw [h2, bandUnder]
    linarith
  exact mul_pos (mul_pos (key _ h0) (key _ h1))
    (mul_pos (expNegInvGlue.pos_of_pos hu) (expNegInvGlue.pos_of_pos (by rw [h2]; norm_num)))

/-- The spreading map keeps the square `[-3/4, 3/4]²`. -/
theorem abs_mul_spread_le {q : E3} (h : |q 0| ≤ 3 / 4) {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) :
    |q 0 * (1 + δ * spread q)| ≤ 3 / 4 := by
  have key : ∀ x : ℝ, 0 ≤ x → expNegInvGlue x ≤ x := fun x hx => by
    rcases hx.eq_or_lt with rfl | hpos
    · simp
    · simp only [expNegInvGlue, hpos.not_ge, if_false]
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) hpos]
      linarith [Real.add_one_le_exp x⁻¹]
  have hs : spread q ≤ 9 / 16 - q 0 ^ 2 := by
    have h2 := key (9 / 16 - q 0 ^ 2) (by nlinarith [sq_abs (q 0), abs_nonneg (q 0)])
    have h3 : expNegInvGlue (9 / 16 - q 1 ^ 2) *
        (expNegInvGlue (bandUnder (q 1) - q 2) * expNegInvGlue (q 2 + 1)) ≤ 1 :=
      mul_le_one₀ (expNegInvGlue_le_one' _) (mul_nonneg (expNegInvGlue.nonneg _)
        (expNegInvGlue.nonneg _)) (mul_le_one₀ (expNegInvGlue_le_one' _) (expNegInvGlue.nonneg _)
          (expNegInvGlue_le_one' _))
    rw [spread, mul_assoc]
    exact (mul_le_of_le_one_right (expNegInvGlue.nonneg _) h3).trans h2
  have hn := spread_nonneg q
  have ha := abs_nonneg (q 0)
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + δ * spread q)]
  have h4 : δ * spread q ≤ 1 / 2 * ((3 / 4 - |q 0|) * (3 / 4 + |q 0|)) := by
    refine mul_le_mul h1 (hs.trans_eq ?_) hn (by norm_num)
    rw [← sq_abs (q 0)]
    ring
  nlinarith [mul_nonneg ha (sub_nonneg.2 h4), mul_nonneg (sub_nonneg.2 h) ha,
    mul_nonneg (mul_nonneg (sub_nonneg.2 h) ha) (sub_nonneg.2 h)]

/-! ### The arcs of the smoothing after the spreading -/

/-- The profile of the two arcs of the smoothing after the spreading: they are the curves
`|x| = spreadRho δ y`. -/
def spreadRho (δ y : ℝ) : ℝ := bandRho y * (1 + δ * spread !₂[bandRho y, y, 0])

/-- The spreading map carries the right arc of the smoothing to its new place. -/
theorem spreadMap_right (δ y : ℝ) :
    spreadMap δ !₂[bandRho y, y, 0] = !₂[spreadRho δ y, y, 0] := rfl

/-- The spreading map carries the left arc of the smoothing to its new place. -/
theorem spreadMap_left (δ y : ℝ) :
    spreadMap δ !₂[-bandRho y, y, 0] = !₂[-spreadRho δ y, y, 0] := by
  have h : spread !₂[-bandRho y, y, 0] = spread !₂[bandRho y, y, 0] := by simp [spread]
  refine eq_of_apply ?_ rfl rfl
  show -bandRho y * (1 + δ * spread !₂[-bandRho y, y, 0]) = -spreadRho δ y
  rw [h, neg_mul, spreadRho]

/-- The profile of the arcs after the spreading is continuous. -/
theorem continuous_spreadRho (δ : ℝ) : Continuous (spreadRho δ) := by
  have hρ := contDiff_bandRho.continuous
  have h : Continuous fun y : ℝ => spread !₂[bandRho y, y, 0] :=
    contDiff_spread.continuous.comp (by fun_prop)
  exact hρ.mul (continuous_const.add (continuous_const.mul h))

/-- The ends of the arcs stay where they are. -/
theorem spreadRho_eq {y : ℝ} (hy : |y| = 3 / 4) (δ : ℝ) : spreadRho δ y = 3 / 4 := by
  have h : spread !₂[bandRho y, y, 0] = 0 := spread_eq_zero (Or.inr hy.ge)
  rw [spreadRho, h, mul_zero, add_zero, mul_one, bandRho_eq (by rw [hy]; norm_num), hy]

/-- The arcs stay inside the square `[-3/4, 3/4]²`. -/
theorem spreadRho_le {δ y : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1 / 2) (hy : |y| ≤ 3 / 4) :
    spreadRho δ y ≤ 3 / 4 := by
  have h : |(!₂[bandRho y, y, 0] : E3) 0| ≤ 3 / 4 := by
    show |bandRho y| ≤ 3 / 4
    rw [abs_of_pos (bandRho_pos y)]
    exact bandRho_le hy
  exact (le_abs_self _).trans (abs_mul_spread_le h h0 h1)

/-- Between their ends the arcs do not meet the strands any more. -/
theorem abs_lt_spreadRho {δ y : ℝ} (hδ : 0 < δ) (hy : |y| < 3 / 4) : |y| < spreadRho δ y := by
  have hpos := bandRho_pos y
  have hle : bandRho y ≤ spreadRho δ y :=
    le_mul_of_one_le_right hpos.le (by have := spread_nonneg !₂[bandRho y, y, 0]; nlinarith)
  rcases (abs_le_bandRho y).lt_or_eq with h | h
  · exact h.trans_le hle
  · have hs : 0 < spread !₂[bandRho y, y, 0] := by
      refine spread_pos ?_ hy rfl
      show |bandRho y| < 3 / 4
      rwa [abs_of_pos hpos, ← h]
    rw [h, spreadRho]
    exact lt_mul_of_one_lt_right hpos (by nlinarith)

/-! ### The isotopy -/

namespace SeifertPicture

variable {ι κ : Type*} (S : SeifertPicture ι κ)

/-- The field along which the spreading isotopy moves the points over the window of a crossing. -/
def spreadField (c : κ) (x : E3) : E3 :=
  lift (S.frame c !₂[S.winSymm c (Diagram.vertProj x) 0 *
    spread (lift (S.winSymm c (Diagram.vertProj x)) (x 2)), 0]) 0

/-- The field of the spreading isotopy is smooth. -/
theorem contDiff_spreadField (c : κ) : ContDiff ℝ ∞ (S.spreadField c) := by
  have hp : ContDiff ℝ ∞ fun x : E3 => S.winSymm c (Diagram.vertProj x) :=
    (S.contDiff_winSymm c).comp Diagram.contDiff_vertProj
  refine contDiff_lift ((S.frame c).contDiff.comp (contDiff_euclidean.2 fun i => ?_)) contDiff_const
  fin_cases i
  · exact (contDiff_euclidean.1 hp 0).mul
      (contDiff_spread.comp (contDiff_lift hp (contDiff_euclidean.1 contDiff_id 2)))
  · exact contDiff_const

/-- The field of the spreading isotopy vanishes with the strength of the spreading map. -/
theorem spreadField_eq_zero_of_spread {c : κ} {x : E3}
    (h : spread (lift (S.winSymm c (Diagram.vertProj x)) (x 2)) = 0) : S.spreadField c x = 0 := by
  have h1 : (!₂[(0 : ℝ), 0] : E2) = 0 := by
    ext i
    fin_cases i <;> rfl
  rw [spreadField, h, mul_zero, h1, map_zero]
  ext i
  fin_cases i <;> rfl

/-- The field of the spreading isotopy vanishes off the window square of its crossing. -/
theorem spreadField_eq_zero {c : κ} {x : E3} (h : Diagram.vertProj x ∉ S.win c '' square) :
    S.spreadField c x = 0 := by
  refine S.spreadField_eq_zero_of_spread ?_
  by_contra hne
  refine h ((S.mem_image_win_iff c _ _).2 ⟨?_, ?_⟩)
  · exact (not_le.1 fun hle => hne (spread_eq_zero (Or.inl hle))).le.trans (by norm_num)
  · exact (not_le.1 fun hle => hne (spread_eq_zero (Or.inr hle))).le.trans (by norm_num)

/-- In the coordinates of the window of its crossing the field of the spreading isotopy is
`(x s, 0, 0)`, with `s` the strength of the spreading map. -/
theorem spreadField_win3 (c : κ) (q : E3) :
    S.spreadField c (S.win3 c q) = lift (S.frame c !₂[q 0 * spread q, 0]) 0 := by
  have h : lift (S.winSymm c (Diagram.vertProj (S.win3 c q))) (S.win3 c q 2) = q := by
    rw [S.vertProj_win3, S.winSymm_win, S.win3_apply_two, lift_vertProj]
  unfold spreadField
  rw [h, S.vertProj_win3, S.winSymm_win]
  rfl

/-- The spreading map in a window, as a displacement. -/
theorem win3_add_spreadField (c : κ) (q : E3) (δ : ℝ) :
    S.win3 c q + δ • S.spreadField c (S.win3 c q) = S.win3 c (spreadMap δ q) := by
  have h1 : Diagram.vertProj (spreadMap δ q) =
      Diagram.vertProj q + δ • (!₂[q 0 * spread q, 0] : E2) := by
    ext i
    fin_cases i
    · simp [spreadMap, Diagram.vertProj]
      ring
    · simp [spreadMap, Diagram.vertProj]
  rw [S.spreadField_win3, win3, win3, win, win, h1, map_add, map_smul]
  ext i
  fin_cases i
  · simp [lift, add_assoc]
  · simp [lift, add_assoc]
  · simp [lift, spreadMap]

/-- The map `Φ` acts by the spreading map, with the factor `δ`, in every window of the picture and
fixes all points over the complement of the window squares. -/
structure IsSpread (Φ : E3 → E3) (δ : ℝ) : Prop where
  pos : 0 < δ
  le : δ ≤ 1 / 2
  apply_win3 : ∀ c q, Diagram.vertProj q ∈ square → Φ (S.win3 c q) = S.win3 c (spreadMap δ q)
  apply_eq : ∀ x, Diagram.vertProj x ∉ ⋃ c, S.win c '' square → Φ x = x

/-- **The smoothing is spread by an ambient isotopy**, if the window squares are disjoint. -/
theorem exists_isSpread [Finite κ]
    (hS : Pairwise fun c c' => Disjoint (S.win c '' square) (S.win c' '' square)) :
    ∃ (Φ : E3 → E3) (δ : ℝ), Knot.SmoothAmbientIsotopic (𝓡 3) id Φ ∧ S.IsSpread Φ δ := by
  classical
  cases nonempty_fintype κ
  -- the field has compact support, so a small multiple of it has Lipschitz constant less than one
  have hsupp : HasCompactSupport fun x : E3 => ∑ c, S.spreadField c x := by
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_iUnion fun c => (isCompact_closedBall (0 : E3) 2).image
        (S.exists_diffeomorph_win3 c).choose.continuous) fun x hx => ?_
    obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx
    refine mem_iUnion.2 ⟨c, lift (S.winSymm c (Diagram.vertProj x)) (x 2), ?_, ?_⟩
    · exact mem_closedBall_zero_iff.2
        (norm_le_of_spread_ne_zero fun h => hc (S.spreadField_eq_zero_of_spread h))
    · rw [(S.exists_diffeomorph_win3 c).choose_spec, S.win3_lift, S.win_winSymm, lift_vertProj]
  have hsm : ContDiff ℝ ∞ fun x : E3 => ∑ c, S.spreadField c x :=
    ContDiff.sum fun c _ => S.contDiff_spreadField c
  obtain ⟨C, hC⟩ := hsm.lipschitzWith_of_hasCompactSupport hsupp (by simp)
  have hC1 : (0 : ℝ) < 2 * (C + 1) := by positivity
  set δ : ℝ := min (1 / 2) (2 * (C + 1))⁻¹ with hδ
  have hδ0 : 0 < δ := lt_min (by norm_num) (inv_pos.2 hC1)
  have hlt : ‖δ‖₊ * C < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_mul, coe_nnnorm, Real.norm_of_nonneg hδ0.le,
      NNReal.coe_one]
    calc δ * C ≤ (2 * (C + 1) : ℝ)⁻¹ * C :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) C.2
      _ < 1 := by
        rw [inv_mul_lt_iff₀ hC1]
        linarith [C.2]
  obtain ⟨ψ, ⟨hψ, hψ0⟩, hψ1⟩ := Knot.exists_diffeoFamily_of_lipschitzWith
    ((lipschitzWith_smul δ).comp hC) hlt (hsm.const_smul δ)
  refine ⟨ψ 1, δ, ⟨inferInstance, inferInstance, ψ, ?_, hψ0, rfl⟩, hδ0, min_le_left _ _,
    fun c q hq => ?_, fun x hx => ?_⟩
  · exact Knot.Link.contMDiff_prod_self_iff_contDiff.2 hψ
  · rw [hψ1, ← S.win3_add_spreadField, Function.comp_apply, Finset.sum_eq_single c]
    · intro c' _ hc'
      refine S.spreadField_eq_zero fun hmem => ?_
      rw [S.vertProj_win3] at hmem
      exact disjoint_left.1 (hS hc') hmem (mem_image_of_mem _ hq)
    · exact fun h => absurd (Finset.mem_univ c) h
  · rw [hψ1, Function.comp_apply, Finset.sum_eq_zero, smul_zero, add_zero]
    exact fun c _ => S.spreadField_eq_zero fun hmem => hx (mem_iUnion.2 ⟨c, hmem⟩)

namespace IsSpread

variable {S} {Φ : E3 → E3} {δ : ℝ}

/-- The spreading isotopy keeps all heights. -/
theorem apply_two (h : S.IsSpread Φ δ) (x : E3) : Φ x 2 = x 2 := by
  by_cases hx : Diagram.vertProj x ∈ ⋃ c, S.win c '' square
  · obtain ⟨c, p, hp, hpx⟩ := mem_iUnion.1 hx
    have e : S.win3 c (lift p (x 2)) = x := by rw [S.win3_lift, hpx, lift_vertProj]
    rw [← e, h.apply_win3 c _ (by rwa [vertProj_lift])]
    rfl
  · rw [h.apply_eq x hx]

/-- The spreading isotopy fixes the points of a window where the strength of the spreading map
vanishes. -/
theorem apply_win3_of_spread (h : S.IsSpread Φ δ) (c : κ) {q : E3}
    (hq : Diagram.vertProj q ∈ square) (h0 : spread q = 0) : Φ (S.win3 c q) = S.win3 c q := by
  rw [h.apply_win3 c q hq]
  congr 1
  refine eq_of_apply ?_ rfl rfl
  show q 0 * (1 + δ * spread q) = q 0
  rw [h0, mul_zero, add_zero, mul_one]

/-- The spreading isotopy fixes all points which do not lie over the middle squares of the
windows. -/
theorem apply_of_notMem (h : S.IsSpread Φ δ) {x : E3}
    (hx : ∀ c, Diagram.vertProj x ∉ S.win c '' {p | |p 0| < 3 / 4 ∧ |p 1| < 3 / 4}) : Φ x = x := by
  by_cases hx' : Diagram.vertProj x ∈ ⋃ c, S.win c '' square
  · obtain ⟨c, p, hp, hpx⟩ := mem_iUnion.1 hx'
    have e : S.win3 c (lift p (x 2)) = x := by rw [S.win3_lift, hpx, lift_vertProj]
    have hout : 3 / 4 ≤ |p 0| ∨ 3 / 4 ≤ |p 1| := by
      by_contra hne
      rw [not_or, not_le, not_le] at hne
      exact hx c ⟨p, hne, hpx⟩
    rw [← e]
    exact h.apply_win3_of_spread c (by rwa [vertProj_lift]) (spread_eq_zero hout)
  · exact h.apply_eq x hx'

/-- The spreading isotopy fixes the strands of the model in the windows. -/
theorem apply_of_mem_strands (h : S.IsSpread Φ δ) (c : κ) {q : E3}
    (hq : q ∈ strands bandOver bandUnder) : Φ (S.win3 c q) = S.win3 c q := by
  obtain ⟨y, hy, rfl | rfl⟩ := hq
  · refine h.apply_win3_of_spread c ⟨?_, ?_⟩ (spread_eq_zero_of_le ?_)
    · exact hy.trans (by norm_num)
    · exact hy.trans (by norm_num)
    · have := bandBump_nonneg y
      show bandHeight y - bandBump y ≤ bandHeight y + bandBump y
      linarith
  · refine h.apply_win3_of_spread c ⟨?_, ?_⟩ (spread_eq_zero_of_le le_rfl)
    · show |-y| ≤ 1
      rw [abs_neg]
      exact hy.trans (by norm_num)
    · exact hy.trans (by norm_num)

/-- The spreading isotopy carries the right arc of the smoothing in a window to its new place. -/
theorem apply_right (h : S.IsSpread Φ δ) (c : κ) {y : ℝ} (hy : |y| ≤ 3 / 4) :
    Φ (lift (S.win c !₂[bandRho y, y]) 0) = lift (S.win c !₂[spreadRho δ y, y]) 0 := by
  have hmem : Diagram.vertProj (lift (!₂[bandRho y, y] : E2) 0) ∈ square := by
    rw [vertProj_lift]
    refine ⟨?_, hy.trans (by norm_num)⟩
    show |bandRho y| ≤ 1
    rw [abs_of_pos (bandRho_pos y)]
    exact (bandRho_le hy).trans (by norm_num)
  rw [← S.win3_lift, h.apply_win3 c _ hmem, ← S.win3_lift]
  exact congrArg _ (spreadMap_right δ y)

/-- The spreading isotopy carries the left arc of the smoothing in a window to its new place. -/
theorem apply_left (h : S.IsSpread Φ δ) (c : κ) {y : ℝ} (hy : |y| ≤ 3 / 4) :
    Φ (lift (S.win c !₂[-bandRho y, y]) 0) = lift (S.win c !₂[-spreadRho δ y, y]) 0 := by
  have hmem : Diagram.vertProj (lift (!₂[-bandRho y, y] : E2) 0) ∈ square := by
    rw [vertProj_lift]
    refine ⟨?_, hy.trans (by norm_num)⟩
    show |-bandRho y| ≤ 1
    rw [abs_neg, abs_of_pos (bandRho_pos y)]
    exact (bandRho_le hy).trans (by norm_num)
  rw [← S.win3_lift, h.apply_win3 c _ hmem, ← S.win3_lift]
  exact congrArg _ (spreadMap_left δ y)

end IsSpread

end SeifertPicture

end Knot.SeifertAlgorithm
