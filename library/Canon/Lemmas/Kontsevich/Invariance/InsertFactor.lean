/-
The factor of a birth: the Kontsevich integral of a knot with a small zigzag inserted in a
straight piece is the integral of the knot multiplied by the series of the zigzag.
-/
import Canon.Lemmas.Kontsevich.Invariance.ZigzagFactor
import Canon.Lemmas.Kontsevich.Invariance.ZigzagPresents
import Canon.Lemmas.Kontsevich.Invariance.ZigzagSeries
import Canon.Lemmas.Kontsevich.Invariance.PresentsMorseLike
import Canon.Lemmas.Kontsevich.Invariance.BridgeMorse

/-!
# The factor of an inserted zigzag

Let a Morse knot `K` be straight near a parameter `s₁`, and insert there a zigzag of a fixed
profile and of size `ε` (`Kontsevich.Invariance.IsInsert`).  A picture of `K` with a zigzag of
the same size on the edge through `s₁` presents the new knot, so the model factorisation
(`Kontsevich.Invariance.Picture.IsMorseLike.term_zigzag_eq`) applies: if the Kontsevich
integrals of the knots with a zigzag do not depend on the small size, they are the integral of
`K` multiplied by the series of the zigzag.

## Main statements

* `Kontsevich.Invariance.integral_eq_series_mul_of_isInsert`: the factor of an inserted zigzag.
-/

open scoped ContDiff Topology
open MeasureTheory Set Filter ChordDiagram

noncomputable section

namespace Kontsevich

namespace Invariance

/-- A knot with a zigzag inserted at a parameter is the knot with the zigzag inserted at the
parameter moved by periods. -/
theorem IsInsert.add_int_mul_two_pi {p : ℝ → ℝ} {K K' : Knot3} {s₁ ε : ℝ}
    (h : IsInsert p K s₁ ε K') (k : ℤ) : IsInsert p K (s₁ + k * (2 * Real.pi)) ε K' := by
  intro x hx
  have hsub : x - k * (2 * Real.pi) - s₁ = x - (s₁ + k * (2 * Real.pi)) := by ring
  have hx' : |x - k * (2 * Real.pi) - s₁| ≤ Real.pi := by rwa [hsub]
  obtain ⟨h0, h1, h2⟩ := h (x - k * (2 * Real.pi)) hx'
  have hK : K 0 (x - k * (2 * Real.pi)) = K 0 x := (K.periodic 0).sub_int_mul_eq k
  have hK' : K' 0 (x - k * (2 * Real.pi)) = K' 0 x := (K'.periodic 0).sub_int_mul_eq k
  have hd : deriv (K.height 0) (s₁ + k * (2 * Real.pi)) = deriv (K.height 0) s₁ :=
    (periodic_deriv_height K).int_mul k s₁
  rw [hK, hK'] at h0 h1 h2
  refine ⟨h0, h1, ?_⟩
  rw [h2, hd, hsub]

/-- The factor of an inserted zigzag, for a parameter in the arc of an edge of a picture of the
knot. -/
theorem Picture.PresentsBy.integral_eq_series_mul_of_isInsert {K : Knot3} {M : Picture}
    {s : Fin (M.c + 1) → ℝ} (hP : M.PresentsBy K s) (hM : M.IsMorseLike) (Z : ZigzagProfile)
    {e₀ : Fin M.c} {s₁ ρ : ℝ} (he₀ : s₁ ∈ Ioo (s e₀.castSucc) (s e₀.succ))
    {V : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < ρ)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hpl : V 0 ≠ 0 ∨ V 1 ≠ 0)
    (hreg : ∀ x, deriv (K.height 0) x = 0 → K.height 0 x ≠ K.height 0 s₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (X : Completed ℂ 1)
    (hX : ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ K' : Knot3, IsInsert Z.toFun K s₁ ε K' ∧ K'.IsMorse ∧ integral K' = X) :
    X = (if 0 < V 2 then Z.series true else Z.series false) * integral K := by
  have hV' : 0 < |V 2| := abs_pos.2 hV
  have hPK : M.Presents K := Picture.presents_iff.2 ⟨s, hP⟩
  -- the straight piece lies in the arc of the edge
  have harc : ∀ x, |x - s₁| < ρ → x ∈ Ioo (s e₀.castSucc) (s e₀.succ) := by
    intro x hx
    rw [abs_lt] at hx
    have h1 := hP.le_sub_of_straight hstr hV he₀
    have h2 := hP.add_le_of_straight hstr hV he₀
    exact ⟨by linarith, by linarith⟩
  -- the direction of the edge
  have hup := hP.up_iff_of_straight hstr hρ he₀
  -- the critical levels are off the level of the parameter
  have hlevel : ∀ e : Fin M.c,
      0 < min |M.lo e - K.height 0 s₁| |M.hi e - K.height 0 s₁| := by
    intro e
    have h1 : K.height 0 (s e.castSucc) ≠ K.height 0 s₁ := hreg _ (hP.deriv_height_castSucc e)
    have h2 : K.height 0 (s e.succ) ≠ K.height 0 s₁ := hreg _ (hP.deriv_height_succ e)
    rw [hP.lo e, hP.hi e]
    refine lt_min (abs_pos.2 (sub_ne_zero.2 ?_)) (abs_pos.2 (sub_ne_zero.2 ?_))
    · rcases min_choice (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) with h | h <;>
        rw [h] <;> assumption
    · rcases max_choice (K.height 0 (s e.castSucc)) (K.height 0 (s e.succ)) with h | h <;>
        rw [h] <;> assumption
  obtain ⟨δ, hδ, hδle⟩ := Finite.exists_pos_forall_le hlevel
  -- the window of heights
  obtain ⟨d, hd, hdδ, hdρ, hdε⟩ : ∃ d : ℝ, 0 < d ∧ d < δ ∧ d < ρ * |V 2| ∧ d ≤ ε₀ * |V 2| :=
    ⟨min (δ / 2) (min (ρ * |V 2| / 2) (ε₀ * |V 2|)),
      lt_min (half_pos hδ) (lt_min (half_pos (mul_pos hρ hV')) (mul_pos hε₀ hV')),
      lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ),
      lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _))
        (half_lt_self (mul_pos hρ hV')),
      (min_le_right _ _).trans (min_le_right _ _)⟩
  have hwin : ∀ e, M.lo e ∉ Icc (K.height 0 s₁ - d) (K.height 0 s₁ + d) ∧
      M.hi e ∉ Icc (K.height 0 s₁ - d) (K.height 0 s₁ + d) := by
    intro e
    have h1 := le_min_iff.1 (hδle e)
    constructor
    · intro hmem
      have h2 : |M.lo e - K.height 0 s₁| ≤ d :=
        abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      linarith [h1.1]
    · intro hmem
      have h2 : |M.hi e - K.height 0 s₁| ≤ d :=
        abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
      linarith [h1.2]
  have hwv : (⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ) ≠ 0 := by
    refine div_ne_zero (fun h => ?_) (Complex.ofReal_ne_zero.2 hV)
    have h0 : V 0 = 0 := congrArg Complex.re h
    have h1 : V 1 = 0 := congrArg Complex.im h
    rcases hpl with h' | h'
    · exact h' h0
    · exact h' h1
  -- the edge is straight in the window
  have hstrM : ∀ t ∈ Icc (K.height 0 s₁ - d) (K.height 0 s₁ + d),
      M.pos e₀ t = integral.planar K 0 s₁ +
        (⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ) * ((t - K.height 0 s₁ : ℝ) : ℂ) := by
    intro t ht
    have hxs : |s₁ + (t - K.height 0 s₁) / V 2 - s₁| < ρ := by
      have h1 : s₁ + (t - K.height 0 s₁) / V 2 - s₁ = (t - K.height 0 s₁) / V 2 := by ring
      have h2 : |t - K.height 0 s₁| ≤ d := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [h1, abs_div, div_lt_iff₀ hV']
      linarith
    have hxt : K.height 0 (s₁ + (t - K.height 0 s₁) / V 2) = t := by
      rw [height_of_straight hstr hxs.le]
      field_simp
      ring
    have h3 := hP.pos e₀ _ (harc _ hxs)
    rw [hxt, planar_of_straight hstr hxs.le] at h3
    rw [h3]
    congr 1
    have h4 : s₁ + (t - K.height 0 s₁) / V 2 - s₁ = (t - K.height 0 s₁) / V 2 := by ring
    rw [h4, Complex.ofReal_div]
    ring
  -- the pictures with a zigzag present the knots with a zigzag
  have hzig : ∀ ε' ∈ Ioo 0 d, ∃ K' : Knot3,
      (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
        ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) ε').Presents K' ∧ K'.IsMorse ∧ integral K' = X := by
    intro ε' hε'
    have h1 : 0 < ε' / |V 2| := div_pos hε'.1 hV'
    have h2 : ε' / |V 2| ≤ ε₀ := by
      rw [div_le_iff₀ hV']
      linarith [hε'.2]
    have h3 : ε' / |V 2| < ρ := by
      rw [div_lt_iff₀ hV']
      linarith [hε'.2]
    obtain ⟨K', hins, hK'M, hK'X⟩ := hX _ h1 h2
    have h4 := hP.presents_zigzag Z hstr hV h1 h3 he₀ hins
    rw [div_mul_cancel₀ _ hV'.ne'] at h4
    exact ⟨K', h4, hK'M, hK'X⟩
  -- the terms
  refine funext fun m => Subtype.ext ?_
  have hN : ∀ ε' ∈ Ioo 0 d, (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) ε').IsMorseLike := fun ε' hε' => by
    obtain ⟨K', h1, h2, -⟩ := hzig ε' hε'
    exact h1.isMorseLike h2
  have hT : ∀ ε' ∈ Ioo 0 d, (M.zigzag Z e₀ (K.height 0 s₁) (integral.planar K 0 s₁)
      ((⟨V 0, V 1⟩ : ℂ) / ((V 2 : ℝ) : ℂ)) ε').term m = (X m : ReducedSpace ℂ 1) :=
    fun ε' hε' => by
      obtain ⟨K', h1, h2, h3⟩ := hzig ε' hε'
      rw [← integral_term_eq_of_presents h1 (h1.isMorseLike h2) m, ← h3]
      rfl
  have hfac := hM.term_zigzag_eq Z e₀ (integral.planar K 0 s₁) hwv hd hwin (hP.alive_height he₀)
    hstrM hN m (X m) hT
  rw [hfac, Completed.mul_apply]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← integral_term_eq_of_presents hPK hM p.2]
  by_cases hpos : 0 < V 2
  · rw [if_pos hpos, hup.2 hpos]
    rfl
  · rw [if_neg hpos, Bool.eq_false_iff.2 fun h => hpos (hup.1 h)]
    rfl

/-- **The factor of an inserted zigzag.**  Let the Morse knot `K` be the straight line
`x ↦ K s₁ + (x - s₁) V` at
the parameters within `ρ` of `s₁`, with `V` neither horizontal nor vertical, and let the height
of `s₁` be no critical value of `K`.  If for every small size `ε` some Morse knot that is `K`
with a zigzag of the profile `Z` and the size `ε` inserted at `s₁` has the Kontsevich integral
`X`, then `X` is the integral of `K` multiplied by the series of the zigzag, ascending if `K`
ascends at `s₁` and descending otherwise. -/
theorem integral_eq_series_mul_of_isInsert (Z : ZigzagProfile) {K : Knot3} (hK : K.IsMorse)
    {s₁ ρ : ℝ} {V : EuclideanSpace ℝ (Fin 3)} (hρ : 0 < ρ)
    (hstr : ∀ x, |x - s₁| ≤ ρ → K 0 x = K 0 s₁ + (x - s₁) • V) (hV : V 2 ≠ 0)
    (hpl : V 0 ≠ 0 ∨ V 1 ≠ 0)
    (hreg : ∀ x, deriv (K.height 0) x = 0 → K.height 0 x ≠ K.height 0 s₁)
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (X : Completed ℂ 1)
    (hX : ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ K' : Knot3, IsInsert Z.toFun K s₁ ε K' ∧ K'.IsMorse ∧ integral K' = X) :
    X = (if 0 < V 2 then Z.series true else Z.series false) * integral K := by
  obtain ⟨M, hPK, hM, -⟩ := exists_picture_presents hK
  obtain ⟨s, hP⟩ := Picture.presents_iff.1 hPK
  have hds : deriv (K.height 0) s₁ ≠ 0 := by
    rw [deriv_height_of_straight hstr (by simpa using hρ)]
    exact hV
  obtain ⟨e₀, k, hk⟩ := hP.exists_mem_Ioo_of_deriv_ne_zero hds
  have hs₁ : K 0 (s₁ + k * (2 * Real.pi)) = K 0 s₁ := (K.periodic 0).int_mul k s₁
  refine hP.integral_eq_series_mul_of_isInsert hM Z hk hρ (fun x hx => ?_) hV hpl
    (fun x hx => ?_) hε₀ X fun ε hε hε' => ?_
  · have hsub : x - k * (2 * Real.pi) - s₁ = x - (s₁ + k * (2 * Real.pi)) := by ring
    have h1 := hstr (x - k * (2 * Real.pi)) (by rwa [hsub])
    rw [(K.periodic 0).sub_int_mul_eq k, hsub] at h1
    rw [h1, hs₁]
  · have h1 : K.height 0 (s₁ + k * (2 * Real.pi)) = K.height 0 s₁ := by
      unfold Knot.Link.height
      rw [hs₁]
    rw [h1]
    exact hreg x hx
  · obtain ⟨K', h1, h2, h3⟩ := hX ε hε hε'
    exact ⟨K', h1.add_int_mul_two_pi k, h2, h3⟩

end Invariance

end Kontsevich

end
