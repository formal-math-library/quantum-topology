/-
The holonomy of a string picture along the loops of the top and of the bottom face.
-/
import Canon.Lemmas.Kontsevich.Milnor.Holonomy
import Canon.Lemmas.Kontsevich.Milnor.SeriesCoeff
import Canon.Lemmas.Tangle.SegmentLog
import Canon.Lemmas.Tangle.Tube.MeridianLasso

/-!
# The holonomy along the loops of the faces

Along a polygonal loop in the top or in the bottom face of the box of a string link, the
holonomy of a holonomy system of a string picture (`StringPicture.IsHolonomy`) is a product of
transports of the planar connection of the face along the sides of the loop.  This file reads
off its coefficients, for the meridian loops of the strings and for the loops around the walls
of the box, in the two faces.

The comparison of two such products is organised by a predicate: `AgreeTo n u u' δ` says that
the series `u` and `u'` have the same coefficients on the words of length at most `n` and
differ by `δ` on the words of length `n + 1`.  It is stable under products, the differences
adding up.  Along one segment the difference of the transports with the residues `r` and `r'`
is `∑ l, (r l - r' l)` times `-(2πi)⁻¹` times the change of the logarithm of the horizontal
position relative to the `l`-th end point, and these changes add up, along a loop, to the
number of turns of the loop around the end point.

## Main results

* `StringPicture.IsHolonomy.seriesCoeff_hol_meridianLoop`,
  `StringPicture.IsHolonomy.seriesCoeff_hol_meridianLoopBottom`: the linear coefficients of the
  holonomy of the meridian loop of the `j`-th string, in the top and in the bottom face, are
  those of the `j`-th variable.
* `StringPicture.IsHolonomy.seriesCoeff_hol_wallLoop_top`,
  `StringPicture.IsHolonomy.seriesCoeff_hol_wallLoop_bottom`: the linear coefficients of the
  holonomy of the loops around the walls are all `1`.
* `StringPicture.IsHolonomy.seriesCoeff_hol_meridianLoopBottom_eq`,
  `StringPicture.IsHolonomy.seriesCoeff_hol_wallLoop_bottom_eq`: if the bottom values of the
  family agree with the variables on the words of length at most `n`, then on a word of length
  `n + 1` the holonomy of a loop of the bottom face is that of its copy in the top face plus
  the difference of the bottom value and the variable, for a meridian loop, and plus the sum of
  these differences over the strings, for the loop around the walls.
-/

open Set unitInterval GradedCompletion

noncomputable section

namespace Kontsevich

namespace Milnor

open TangleB

variable {m : ℕ}

/-- The families `u` and `u'` of coefficients agree on the words of length at most `n`, and
their difference on the words of length `n + 1` is `δ`. -/
structure AgreeTo (n : ℕ) (u u' δ : List (Fin m) → ℂ) : Prop where
  /-- The coefficients of the words of length at most `n` agree. -/
  low : ∀ w, w.length ≤ n → u w = u' w
  /-- The difference of the coefficients of the words of length `n + 1`. -/
  top : ∀ w, w.length = n + 1 → u w - u' w = δ w

/-- Agreement to the order `n` is stable under products of series with constant term `1`; the
differences in the degree `n + 1` add up. -/
theorem AgreeTo.mul {n : ℕ} {u u' δ v v' ε : List (Fin m) → ℂ} (hu : AgreeTo n u u' δ)
    (hv : AgreeTo n v v' ε) (hu1 : u [] = 1) (hv1 : v [] = 1) :
    AgreeTo n (wordMul u v) (wordMul u' v') (fun w => δ w + ε w) := by
  have hu1' : u' [] = 1 := by rw [← hu.low [] (Nat.zero_le n), hu1]
  have hv1' : v' [] = 1 := by rw [← hv.low [] (Nat.zero_le n), hv1]
  constructor
  · intro w hw
    unfold wordMul
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hu.low _ (by rw [List.length_take]; omega),
      hv.low _ (by rw [List.length_drop]; omega)]
  · intro w hw
    unfold wordMul
    have hmid : ∑ i ∈ Finset.range n, (u (w.take (i + 1)) * v (w.drop (i + 1)) -
        u' (w.take (i + 1)) * v' (w.drop (i + 1))) = 0 := by
      refine Finset.sum_eq_zero fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      rw [hu.low _ (by rw [List.length_take]; omega),
        hv.low _ (by rw [List.length_drop]; omega), sub_self]
    rw [← Finset.sum_sub_distrib, hw, Finset.sum_range_succ, Finset.sum_range_succ', hmid,
      List.take_zero, List.drop_zero, List.take_of_length_le (by omega),
      List.drop_of_length_le (by omega), hu1, hv1, hu1', hv1', zero_add, one_mul, one_mul,
      mul_one, mul_one, ← hu.top w hw, ← hv.top w hw]
    ring

/-- The planar connection of a face along a segment depends only on the horizontal positions
of the end points of the segment. -/
theorem faceRate_congr (p : Fin m → ℝ) (r : Fin m → List (Fin m) → ℂ) {x y x' y' : ℝ × ℝ × ℝ}
    (hx₁ : x.1 = x'.1) (hx₂ : x.2.1 = x'.2.1) (hy₁ : y.1 = y'.1) (hy₂ : y.2.1 = y'.2.1) :
    faceRate p r x y = faceRate p r x' y' := by
  funext s w
  simp only [faceRate, planePhase, segPoint, hx₁, hx₂, hy₁, hy₂]

/-- The planar connection without residues vanishes. -/
theorem faceRate_zero (p : Fin m → ℝ) (x y : ℝ × ℝ × ℝ) :
    faceRate p (0 : Fin m → List (Fin m) → ℂ) x y = fun _ _ => 0 := by
  funext s w
  simp [faceRate]

/-- **Comparison of the transports of two planar connections along a segment.**  If the
residues `r l` and `r' l` have the same coefficients on the words of length at most `n`, the
transports of the two planar connections along a segment off the end points agree to the order
`n`, and their difference in the degree `n + 1` is the sum of the differences `r l - r' l`
times `-(2πi)⁻¹` times the change of the logarithm of the horizontal position relative to the
`l`-th end point along the segment. -/
theorem IsWordTransport.agreeTo_faceRate {p : Fin m → ℝ} {r r' : Fin m → List (Fin m) → ℂ}
    {x y : ℝ × ℝ × ℝ} {G G' : ℝ → List (Fin m) → ℂ} {n : ℕ}
    (hne : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, planePhase (p l) (segPoint x y s) ≠ 0)
    (hG : IsWordTransport (faceRate p r x y) G 0 1 ∅)
    (hG' : IsWordTransport (faceRate p r' x y) G' 0 1 ∅)
    (hr0 : ∀ l, r l [] = 0) (hr : ∀ l w, w.length ≤ n → r l w = r' l w) :
    AgreeTo n (G 1) (G' 1) (fun w => ∑ l, (r l w - r' l w) *
      (-(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.logChange (fun s : I => planePhase (p l) (segPoint x y s)))) := by
  choose ℓ hℓc hℓd hℓ using fun l => exists_segmentLog (hne l)
  have h := IsWordTransport.sub_eq_sum (L := Fin m) (r := r) (r' := r')
    (Λ := fun l s => -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ * ℓ l s)
    (φ := fun l s => -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((planePhase 0 y - planePhase 0 x) / planePhase (p l) (segPoint x y s)))
    (n := n) countable_empty hG hG' (fun l => continuousOn_const.mul (hℓc l))
    (fun l s hs => (hℓd l s hs.1).const_mul _) hr0 hr (right_mem_Icc.mpr zero_le_one)
  refine ⟨h.1, fun w hw => ?_⟩
  rw [h.2 w hw]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← hℓ l]
  ring

variable {T : TangleB m 0} {p : Fin m → ℝ} {ι : Type*}
  {c : Topology.LocalPrimitives ι ↥T.complement
    (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ}

/-- The number of turns of a path of the complement around the vertical line over the `l`-th
end point, counted clockwise seen from above: `-(2πi)⁻¹` times the change of the logarithm of
the horizontal position relative to the end point. -/
def faceTurns (p : Fin m → ℝ) {x y : ↥T.complement} (γ : Path x y) (l : Fin m) : ℂ :=
  -(2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
    Complex.pathLogChange (fun q : ↥T.complement => planePhase (p l) q) γ

/-- The numbers of turns add up under concatenation of paths that do not meet the vertical
line. -/
theorem faceTurns_trans {x y z : ↥T.complement} (γ : Path x y) (γ' : Path y z) (l : Fin m)
    (h : ∀ t, planePhase (p l) (γ t) ≠ 0) (h' : ∀ t, planePhase (p l) (γ' t) ≠ 0) :
    faceTurns p (γ.trans γ') l = faceTurns p γ l + faceTurns p γ' l := by
  have hf : Continuous fun q : ↥T.complement => planePhase (p l) q :=
    (continuous_planePhase (p l)).comp continuous_subtype_val
  rw [faceTurns, Complex.pathLogChange_trans_of_ne hf γ γ' h h', mul_add]
  rfl

/-- The holonomy of the system `c` along the path `γ`, which does not meet the vertical lines
over the end points, agrees to the order `n` with the series `u'` with constant term `1`, and
their difference in the degree `n + 1` is the sum of the differences `r l - r' l` of the
residues times the number of turns of `γ` around the `l`-th end point. -/
structure HolAgree (c : Topology.LocalPrimitives ι ↥T.complement
    (GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))ˣ) (p : Fin m → ℝ)
    (r r' : Fin m → List (Fin m) → ℂ) (n : ℕ) {x y : ↥T.complement} (γ : Path x y)
    (u' : List (Fin m) → ℂ) : Prop where
  /-- The path does not meet the vertical lines over the end points. -/
  ne : ∀ l t, planePhase (p l) (γ t) ≠ 0
  /-- The series has constant term `1`. -/
  nil : u' [] = 1
  /-- The agreement of the holonomy with the series. -/
  agree : AgreeTo n (seriesCoeff
    (c.hol γ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))) u'
    (fun w => ∑ l, (r l w - r' l w) * faceTurns p γ l)

/-- The agreement along two paths gives the agreement along their concatenation, with the
product of the two series. -/
theorem HolAgree.trans {r r' : Fin m → List (Fin m) → ℂ} {n : ℕ} {x y z : ↥T.complement}
    {γ : Path x y} {γ' : Path y z} {u' v' : List (Fin m) → ℂ}
    (hc0 : ∀ {a b : ↥T.complement} (δ : Path a b), seriesCoeff
      (c.hol δ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) [] = 1)
    (h : HolAgree c p r r' n γ u') (h' : HolAgree c p r r' n γ' v') :
    HolAgree c p r r' n (γ.trans γ') (wordMul u' v') := by
  refine ⟨fun l => Complex.forall_trans_apply
    (P := fun q : ↥T.complement => planePhase (p l) q ≠ 0) γ γ' (h.ne l) (h'.ne l), ?_, ?_⟩
  · simp [wordMul, h.nil, h'.nil]
  · rw [Topology.LocalPrimitives.hol_trans, Units.val_mul, seriesCoeff_mul]
    have e : (fun w => ∑ l, (r l w - r' l w) * faceTurns p (γ.trans γ') l) =
        fun w => ∑ l, (r l w - r' l w) * faceTurns p γ l +
          ∑ l, (r l w - r' l w) * faceTurns p γ' l := by
      funext w
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [faceTurns_trans γ γ' l (h.ne l) (h'.ne l), mul_add]
    rw [e]
    exact h.agree.mul h'.agree (hc0 γ) (hc0 γ')

/-- **The agreement along a segment.**  If the coefficients of the holonomy along a segment are
the end value of a transport of the planar connection with the residues `r`, they agree to the
order `n` with the end value of the transport of the planar connection with the residues `r'`,
whenever `r` and `r'` have the same coefficients on the words of length at most `n`. -/
theorem holAgree_segPath {r r' : Fin m → List (Fin m) → ℂ} {n : ℕ} {x y : ℝ × ℝ × ℝ}
    (h : ∀ t : I, segPoint x y t ∈ T.complement)
    (hne : ∀ l, ∀ s ∈ Icc (0 : ℝ) 1, planePhase (p l) (segPoint x y s) ≠ 0)
    {G G' : ℝ → List (Fin m) → ℂ} (hG : IsWordTransport (faceRate p r x y) G 0 1 ∅)
    (hG1 : ∀ w, G 1 w = FreeAlgebra.wordCoeff ℂ w
      (c.hol (segPath x y h) : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))))
    (hG' : IsWordTransport (faceRate p r' x y) G' 0 1 ∅)
    (hr0 : ∀ l, r l [] = 0) (hr : ∀ l w, w.length ≤ n → r l w = r' l w) :
    HolAgree c p r r' n (segPath x y h) (G' 1) := by
  have hr0' : ∀ l, r' l [] = 0 := fun l => by rw [← hr l [] (Nat.zero_le n), hr0]
  refine ⟨fun l t => hne l t t.2, ?_, ?_⟩
  · exact hG'.nil countable_empty (fun s _ => by simp [faceRate, hr0'])
      (right_mem_Icc.mpr zero_le_one)
  · have e : seriesCoeff
        (c.hol (segPath x y h) : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) = G 1 :=
      funext fun w => (hG1 w).symm
    rw [e]
    exact IsWordTransport.agreeTo_faceRate hne hG hG' hr0 hr

/-- The coefficients of the holonomy of a concatenation of five paths. -/
theorem seriesCoeff_hol_trans₅ {x₀ x₁ x₂ x₃ x₄ x₅ : ↥T.complement} (γ₁ : Path x₀ x₁)
    (γ₂ : Path x₁ x₂) (γ₃ : Path x₂ x₃) (γ₄ : Path x₃ x₄) (γ₅ : Path x₄ x₅) :
    seriesCoeff (c.hol (γ₁.trans (γ₂.trans (γ₃.trans (γ₄.trans γ₅)))) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) =
      wordMul (seriesCoeff (c.hol γ₁ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))))
        (wordMul (seriesCoeff (c.hol γ₂ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))))
          (wordMul
            (seriesCoeff (c.hol γ₃ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))))
            (wordMul
              (seriesCoeff (c.hol γ₄ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))))
              (seriesCoeff
                (c.hol γ₅ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))))))) := by
  rw [Topology.LocalPrimitives.hol_trans, Topology.LocalPrimitives.hol_trans,
    Topology.LocalPrimitives.hol_trans, Topology.LocalPrimitives.hol_trans, Units.val_mul,
    Units.val_mul, Units.val_mul, Units.val_mul, seriesCoeff_mul, seriesCoeff_mul,
    seriesCoeff_mul, seriesCoeff_mul]

/-- The product of the series `1` with itself. -/
theorem wordMul_wordOne_wordOne : wordMul (wordOne (m := m)) wordOne = wordOne := by
  rw [← seriesCoeff_one, ← seriesCoeff_mul, mul_one]

/-- The linear coefficients of the `l`-th variable. -/
theorem wordGen_singleton (l x : Fin m) : wordGen l [x] = if x = l then 1 else 0 := by
  simp [wordGen]

/-- **The linear coefficients of the holonomy.**  If the holonomy along a path agrees to the
order `0` with the series `1`, for residues whose linear terms are the variables, the
coefficient of a one-letter word `[x]` in the holonomy is the number of turns of the path around
the `x`-th end point. -/
theorem HolAgree.seriesCoeff_singleton {r : Fin m → List (Fin m) → ℂ} {a b : ↥T.complement}
    {γ : Path a b} (h : HolAgree c p r 0 0 γ wordOne)
    (hr1 : ∀ l x, r l [x] = if x = l then 1 else 0) (x : Fin m) :
    seriesCoeff (c.hol γ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) [x] =
      faceTurns p γ x := by
  have key := h.agree.top [x] rfl
  have e : wordOne (m := m) [x] = 0 := by simp [wordOne]
  rw [e, sub_zero] at key
  rw [key, Finset.sum_eq_single x (fun l _ hl => by
    rw [hr1, if_neg fun hx => hl hx.symm, Pi.zero_apply, Pi.zero_apply, sub_zero, zero_mul])
    (fun hx => absurd (Finset.mem_univ x) hx), hr1, if_pos rfl, Pi.zero_apply, Pi.zero_apply,
    sub_zero, one_mul]

/-- The meridian loop of the `j`-th string turns once around the `j`-th end point and not
around the others. -/
theorem faceTurns_meridianLoop (hT : T.IsStringLink p) (j l : Fin m) :
    faceTurns p (hT.meridianLoop j) l = if j = l then 1 else 0 := by
  rw [faceTurns, hT.pathLogChange_planePhase_meridianLoop l j]
  split_ifs
  · rw [neg_mul_neg, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  · rw [mul_zero]

/-- The copy in the bottom face of the meridian loop of the `j`-th string turns once around the
`j`-th end point and not around the others. -/
theorem faceTurns_meridianLoopBottom (hT : T.IsStringLink p) (j l : Fin m) :
    faceTurns p (hT.meridianLoopBottom j) l = if j = l then 1 else 0 := by
  rw [faceTurns, hT.pathLogChange_planePhase_meridianLoopBottom l j]
  split_ifs
  · rw [neg_mul_neg, inv_mul_cancel₀ Complex.two_pi_I_ne_zero]
  · rw [mul_zero]

/-- The loop around the walls of the box turns once around every end point. -/
theorem faceTurns_wallLoop (hT : T.IsStringLink p) (l : Fin m) {z : ℝ}
    (hz : z ∈ Icc (0 : ℝ) T.height) : faceTurns p (T.wallLoop z hz) l = 1 := by
  rw [faceTurns, hT.pathLogChange_planePhase_wallLoop l hz, neg_mul_neg,
    inv_mul_cancel₀ Complex.two_pi_I_ne_zero]

namespace StringPicture

variable {M : StringPicture m} {Θ : Fin M.c → ℝ → List (Fin m) → ℂ}

namespace IsHolonomy

/-- The coefficient of the empty word in a holonomy is `1`. -/
theorem seriesCoeff_hol_nil (hc : M.IsHolonomy T p Θ c) {a b : ↥T.complement} (δ : Path a b) :
    seriesCoeff (c.hol δ : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) [] = 1 :=
  component_zero_eq_one_iff.mp (hc.component_zero_hol δ)

/-- Along a segment of the top face the holonomy agrees to the order `0` with the series `1`,
for the variables as residues. -/
theorem holAgree_top (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p) {a b a' b' : ℝ}
    (h : ∀ t : I, segPoint (a, b, T.height) (a', b', T.height) t ∈ T.complement) :
    HolAgree c p wordGen 0 0 (segPath _ _ h) wordOne := by
  obtain ⟨G, hG, hG1⟩ := hc.top _ _ h rfl rfl
  have h0 : IsWordTransport (faceRate p (0 : Fin m → List (Fin m) → ℂ) (a, b, T.height)
      (a', b', T.height)) (fun _ => wordOne) 0 1 ∅ := by
    rw [faceRate_zero]
    exact IsWordTransport.wordOne_zero 0 1 ∅
  exact holAgree_segPath h (fun l s hs => hT.planePhase_ne_zero_of_mem_complement_face l
    (h ⟨s, hs⟩) (Or.inr (segPoint_height rfl rfl s))) hG hG1 h0 (fun l => by simp [wordGen])
    fun l w hw => by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)]
      simp [wordGen]

/-- Along a segment of the bottom face the holonomy agrees to the order `0` with the series
`1`, for the bottom values as residues. -/
theorem holAgree_bottom (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {a b a' b' : ℝ}
    (h : ∀ t : I, segPoint (a, b, 0) (a', b', 0) t ∈ T.complement) :
    HolAgree c p (M.bottomValue Θ) 0 0 (segPath _ _ h) wordOne := by
  obtain ⟨G, hG, hG1⟩ := hc.bottom _ _ h rfl rfl
  have h0 : IsWordTransport (faceRate p (0 : Fin m → List (Fin m) → ℂ) (a, b, 0)
      (a', b', 0)) (fun _ => wordOne) 0 1 ∅ := by
    rw [faceRate_zero]
    exact IsWordTransport.wordOne_zero 0 1 ∅
  exact holAgree_segPath h (fun l s hs => hT.planePhase_ne_zero_of_mem_complement_face l
    (h ⟨s, hs⟩) (Or.inl (segPoint_height rfl rfl s))) hG hG1 h0 hb0
    fun l w hw => by
      rw [List.length_eq_zero_iff.mp (Nat.le_zero.mp hw), hb0]
      rfl

/-- Along a segment of the bottom face the holonomy agrees to the order `n` with the holonomy
along its copy in the top face, if the bottom values agree with the variables on the words of
length at most `n`. -/
theorem holAgree_bottom_top (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = wordGen l w) {a b a' b' : ℝ}
    (h : ∀ t : I, segPoint (a, b, 0) (a', b', 0) t ∈ T.complement)
    (h' : ∀ t : I, segPoint (a, b, T.height) (a', b', T.height) t ∈ T.complement) :
    HolAgree c p (M.bottomValue Θ) wordGen n (segPath _ _ h) (seriesCoeff
      (c.hol (segPath _ _ h') : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))) := by
  obtain ⟨G, hG, hG1⟩ := hc.bottom _ _ h rfl rfl
  obtain ⟨G', hG', hG1'⟩ := hc.top _ _ h' rfl rfl
  rw [faceRate_congr p wordGen (x := (a, b, T.height)) (y := (a', b', T.height))
    (x' := (a, b, 0)) (y' := (a', b', 0)) rfl rfl rfl rfl] at hG'
  have e : seriesCoeff
      (c.hol (segPath _ _ h') : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) = G' 1 :=
    funext fun w => (hG1' w).symm
  rw [e]
  exact holAgree_segPath h (fun l s hs => hT.planePhase_ne_zero_of_mem_complement_face l
    (h ⟨s, hs⟩) (Or.inl (segPoint_height rfl rfl s))) hG hG1 hG' hb0 hr

/-- The holonomy of the meridian loop of a string agrees to the order `0` with the series `1`,
for the variables as residues. -/
theorem holAgree_meridianLoop (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p) (j : Fin m) :
    HolAgree c p wordGen 0 0 (hT.meridianLoop j) wordOne := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := hT.exists_meridianLoop_eq j
  have key := (hc.holAgree_top hT h₁).trans hc.seriesCoeff_hol_nil
    ((hc.holAgree_top hT h₂).trans hc.seriesCoeff_hol_nil
      ((hc.holAgree_top hT h₃).trans hc.seriesCoeff_hol_nil
        ((hc.holAgree_top hT h₄).trans hc.seriesCoeff_hol_nil (hc.holAgree_top hT h₅))))
  rw [wordMul_wordOne_wordOne, wordMul_wordOne_wordOne, wordMul_wordOne_wordOne,
    wordMul_wordOne_wordOne] at key
  rw [e]
  exact key

/-- The holonomy of the loop around the walls in the top face agrees to the order `0` with the
series `1`, for the variables as residues. -/
theorem holAgree_wallLoop_top (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hz : T.height ∈ Icc (0 : ℝ) T.height) :
    HolAgree c p wordGen 0 0 (T.wallLoop T.height hz) wordOne := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := T.exists_wallLoop_eq T.height hz
  have key := (hc.holAgree_top hT h₁).trans hc.seriesCoeff_hol_nil
    ((hc.holAgree_top hT h₂).trans hc.seriesCoeff_hol_nil
      ((hc.holAgree_top hT h₃).trans hc.seriesCoeff_hol_nil
        ((hc.holAgree_top hT h₄).trans hc.seriesCoeff_hol_nil (hc.holAgree_top hT h₅))))
  rw [wordMul_wordOne_wordOne, wordMul_wordOne_wordOne, wordMul_wordOne_wordOne,
    wordMul_wordOne_wordOne] at key
  rw [e]
  exact key

/-- The holonomy of the copy in the bottom face of the meridian loop of a string agrees to the
order `0` with the series `1`, for the bottom values as residues. -/
theorem holAgree_meridianLoopBottom (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) (j : Fin m) :
    HolAgree c p (M.bottomValue Θ) 0 0 (hT.meridianLoopBottom j) wordOne := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := hT.exists_meridianLoopBottom_eq j
  have key := (hc.holAgree_bottom hT hb0 h₁).trans hc.seriesCoeff_hol_nil
    ((hc.holAgree_bottom hT hb0 h₂).trans hc.seriesCoeff_hol_nil
      ((hc.holAgree_bottom hT hb0 h₃).trans hc.seriesCoeff_hol_nil
        ((hc.holAgree_bottom hT hb0 h₄).trans hc.seriesCoeff_hol_nil
          (hc.holAgree_bottom hT hb0 h₅))))
  rw [wordMul_wordOne_wordOne, wordMul_wordOne_wordOne, wordMul_wordOne_wordOne,
    wordMul_wordOne_wordOne] at key
  rw [e]
  exact key

/-- The holonomy of the loop around the walls in the bottom face agrees to the order `0` with
the series `1`, for the bottom values as residues. -/
theorem holAgree_wallLoop_bottom (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) (hz : (0 : ℝ) ∈ Icc (0 : ℝ) T.height) :
    HolAgree c p (M.bottomValue Θ) 0 0 (T.wallLoop 0 hz) wordOne := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := T.exists_wallLoop_eq 0 hz
  have key := (hc.holAgree_bottom hT hb0 h₁).trans hc.seriesCoeff_hol_nil
    ((hc.holAgree_bottom hT hb0 h₂).trans hc.seriesCoeff_hol_nil
      ((hc.holAgree_bottom hT hb0 h₃).trans hc.seriesCoeff_hol_nil
        ((hc.holAgree_bottom hT hb0 h₄).trans hc.seriesCoeff_hol_nil
          (hc.holAgree_bottom hT hb0 h₅))))
  rw [wordMul_wordOne_wordOne, wordMul_wordOne_wordOne, wordMul_wordOne_wordOne,
    wordMul_wordOne_wordOne] at key
  rw [e]
  exact key

/-- The holonomy of the copy in the bottom face of the meridian loop of a string agrees to the
order `n` with the holonomy of the meridian loop, if the bottom values agree with the variables
on the words of length at most `n`. -/
theorem holAgree_meridianLoopBottom_meridianLoop (hc : M.IsHolonomy T p Θ c)
    (hT : T.IsStringLink p) (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = wordGen l w) (j : Fin m) :
    HolAgree c p (M.bottomValue Θ) wordGen n (hT.meridianLoopBottom j) (seriesCoeff
      (c.hol (hT.meridianLoop j) : GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := hT.exists_meridianLoopBottom_eq j
  obtain ⟨h₁', h₂', h₃', h₄', h₅', e'⟩ := hT.exists_meridianLoop_eq j
  have key := (hc.holAgree_bottom_top hT hb0 hr h₁ h₁').trans hc.seriesCoeff_hol_nil
    ((hc.holAgree_bottom_top hT hb0 hr h₂ h₂').trans hc.seriesCoeff_hol_nil
      ((hc.holAgree_bottom_top hT hb0 hr h₃ h₃').trans hc.seriesCoeff_hol_nil
        ((hc.holAgree_bottom_top hT hb0 hr h₄ h₄').trans hc.seriesCoeff_hol_nil
          (hc.holAgree_bottom_top hT hb0 hr h₅ h₅'))))
  rw [← seriesCoeff_hol_trans₅] at key
  rw [e, e']
  exact key

/-- The holonomy of the loop around the walls in the bottom face agrees to the order `n` with
the holonomy of the loop around the walls in the top face, if the bottom values agree with the
variables on the words of length at most `n`. -/
theorem holAgree_wallLoop_bottom_top (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = wordGen l w)
    (hz₀ : (0 : ℝ) ∈ Icc (0 : ℝ) T.height) (hz₁ : T.height ∈ Icc (0 : ℝ) T.height) :
    HolAgree c p (M.bottomValue Θ) wordGen n (T.wallLoop 0 hz₀) (seriesCoeff
      (c.hol (T.wallLoop T.height hz₁) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m)))) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, e⟩ := T.exists_wallLoop_eq 0 hz₀
  obtain ⟨h₁', h₂', h₃', h₄', h₅', e'⟩ := T.exists_wallLoop_eq T.height hz₁
  have key := (hc.holAgree_bottom_top hT hb0 hr h₁ h₁').trans hc.seriesCoeff_hol_nil
    ((hc.holAgree_bottom_top hT hb0 hr h₂ h₂').trans hc.seriesCoeff_hol_nil
      ((hc.holAgree_bottom_top hT hb0 hr h₃ h₃').trans hc.seriesCoeff_hol_nil
        ((hc.holAgree_bottom_top hT hb0 hr h₄ h₄').trans hc.seriesCoeff_hol_nil
          (hc.holAgree_bottom_top hT hb0 hr h₅ h₅'))))
  rw [← seriesCoeff_hol_trans₅] at key
  rw [e, e']
  exact key

/-- **The linear terms of the holonomy of a meridian loop.**  The coefficient of a one-letter
word `[x]` in the holonomy of the meridian loop of the `j`-th string is `1` if `x = j` and `0`
otherwise. -/
theorem seriesCoeff_hol_meridianLoop (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (j x : Fin m) :
    seriesCoeff (c.hol (hT.meridianLoop j) :
      GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) [x] = if x = j then 1 else 0 := by
  rw [(hc.holAgree_meridianLoop hT j).seriesCoeff_singleton wordGen_singleton,
    faceTurns_meridianLoop]
  exact if_congr eq_comm rfl rfl

/-- **The linear terms of the holonomy of a meridian loop of the bottom face.**  If the bottom
values of the family `Θ` have no constant term and the variables as linear terms, the
coefficient of a one-letter word `[x]` in the holonomy of the copy in the bottom face of the
meridian loop of the `j`-th string is `1` if `x = j` and `0` otherwise. -/
theorem seriesCoeff_hol_meridianLoopBottom (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0)
    (hb1 : ∀ l x, M.bottomValue Θ l [x] = if x = l then 1 else 0) (j x : Fin m) :
    seriesCoeff (c.hol (hT.meridianLoopBottom j) :
      GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) [x] = if x = j then 1 else 0 := by
  rw [(hc.holAgree_meridianLoopBottom hT hb0 j).seriesCoeff_singleton hb1,
    faceTurns_meridianLoopBottom]
  exact if_congr eq_comm rfl rfl

/-- **The linear terms of the holonomy around the walls in the top face.**  The coefficient of
every one-letter word in the holonomy of the loop around the walls of the box in the top face
is `1`. -/
theorem seriesCoeff_hol_wallLoop_top (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hz : T.height ∈ Icc (0 : ℝ) T.height) (x : Fin m) :
    seriesCoeff (c.hol (T.wallLoop T.height hz) :
      GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) [x] = 1 := by
  rw [(hc.holAgree_wallLoop_top hT hz).seriesCoeff_singleton wordGen_singleton,
    faceTurns_wallLoop hT]

/-- **The linear terms of the holonomy around the walls in the bottom face.**  If the bottom
values of the family `Θ` have no constant term and the variables as linear terms, the
coefficient of every one-letter word in the holonomy of the loop around the walls of the box in
the bottom face is `1`. -/
theorem seriesCoeff_hol_wallLoop_bottom (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0)
    (hb1 : ∀ l x, M.bottomValue Θ l [x] = if x = l then 1 else 0)
    (hz : (0 : ℝ) ∈ Icc (0 : ℝ) T.height) (x : Fin m) :
    seriesCoeff (c.hol (T.wallLoop 0 hz) :
      GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) [x] = 1 := by
  rw [(hc.holAgree_wallLoop_bottom hT hb0 hz).seriesCoeff_singleton hb1, faceTurns_wallLoop hT]

/-- **Comparison of the meridian loops of the two faces.**  If the bottom values of the family
`Θ` agree with the variables on the words of length at most `n`, then on a word `w` of length
`n + 1` the coefficient of the holonomy of the copy in the bottom face of the meridian loop of
the `j`-th string is that of the holonomy of the meridian loop plus the difference of the
coefficients of the `j`-th bottom value and of the `j`-th variable. -/
theorem seriesCoeff_hol_meridianLoopBottom_eq (hc : M.IsHolonomy T p Θ c)
    (hT : T.IsStringLink p) (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = wordGen l w) (j : Fin m)
    {w : List (Fin m)} (hw : w.length = n + 1) :
    seriesCoeff (c.hol (hT.meridianLoopBottom j) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) w =
      seriesCoeff (c.hol (hT.meridianLoop j) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) w +
        (M.bottomValue Θ j w - wordGen j w) := by
  have key := (hc.holAgree_meridianLoopBottom_meridianLoop hT hb0 hr j).agree.top w hw
  rw [Finset.sum_eq_single j (fun l _ hl => by
    rw [faceTurns_meridianLoopBottom, if_neg fun h => hl h.symm, mul_zero])
    (fun h => absurd (Finset.mem_univ j) h), faceTurns_meridianLoopBottom, if_pos rfl,
    mul_one] at key
  rw [← key]
  ring

/-- **Comparison of the loops around the walls in the two faces.**  If the bottom values of the
family `Θ` agree with the variables on the words of length at most `n`, then on a word `w` of
length `n + 1` the coefficient of the holonomy of the loop around the walls in the bottom face
is that of the loop around the walls in the top face plus the sum over the strings of the
differences of the coefficients of the bottom values and of the variables. -/
theorem seriesCoeff_hol_wallLoop_bottom_eq (hc : M.IsHolonomy T p Θ c) (hT : T.IsStringLink p)
    (hb0 : ∀ l, M.bottomValue Θ l [] = 0) {n : ℕ}
    (hr : ∀ l w, w.length ≤ n → M.bottomValue Θ l w = wordGen l w)
    (hz₀ : (0 : ℝ) ∈ Icc (0 : ℝ) T.height) (hz₁ : T.height ∈ Icc (0 : ℝ) T.height)
    {w : List (Fin m)} (hw : w.length = n + 1) :
    seriesCoeff (c.hol (T.wallLoop 0 hz₀) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) w =
      seriesCoeff (c.hol (T.wallLoop T.height hz₁) :
        GradedCompletion (FreeAlgebra.gradedPart ℂ (Fin m))) w +
        ∑ l, (M.bottomValue Θ l w - wordGen l w) := by
  have key := (hc.holAgree_wallLoop_bottom_top hT hb0 hr hz₀ hz₁).agree.top w hw
  simp only [faceTurns_wallLoop hT, mul_one] at key
  rw [← key]
  ring

end IsHolonomy

end StringPicture

end Milnor

end Kontsevich

end
