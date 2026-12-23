import Canon.Lemmas.Schoenflies.BallSeparates

/-!
# Two parallel circles on a torus

The circles `{1} × S¹` and `{-1} × S¹` of the torus `S¹ × S¹` with fibres of product neighbourhoods.
They cut the torus into two halves; the fibres over the first circle run on into one half, those
over the second one run on into the other half or back into the same one.

## Main definitions

* `FurtherNotions.ParallelCircles.fibres`

## Main results

* `FurtherNotions.ParallelCircles.connectedComponentIn_trace`: the circles are the components.
* `FurtherNotions.ParallelCircles.mem_half`, `im_pos_of_mem_half`: the halves.
-/

open Set

namespace FurtherNotions.ParallelCircles

noncomputable section

/-- Two parallel circles on a torus, with the fibres of their neighbourhoods: those of the second
circle run on in the same direction for `σ = 1` and back for `σ = -1`. -/
def fibres (σ : ℝ) (p : (Bool × Circle) × ℝ) : Circle × Circle :=
  (if p.1.1 then Circle.exp p.2 else -Circle.exp (σ * p.2), p.1.2)

/-- The height of a point of a fibre. -/
theorem im_fibres (σ : ℝ) (x : Bool × Circle) (t : ℝ) :
    ((fibres σ (x, t)).1 : ℂ).im = if x.1 then Real.sin t else -Real.sin (σ * t) := by
  have h : ∀ s : ℝ, (Circle.exp s : ℂ).im = Real.sin s := fun s => by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  rcases x with ⟨_ | _, w⟩
  · exact congrArg Neg.neg (h _)
  · exact h _

/-- The two circles. -/
theorem image_fibres (σ : ℝ) :
    fibres σ '' {p | p.2 = 0} ∩ univ = {q | q.1 = 1 ∨ q.1 = -1} := by
  rw [inter_univ]
  ext ⟨w, z⟩
  constructor
  · rintro ⟨⟨⟨_ | _, z'⟩, t⟩, (rfl : t = 0), h⟩ <;> simp [fibres] at h <;> simp [← h.1]
  · rintro (h | h) <;> simp at h <;> subst h
    · exact ⟨((true, z), 0), rfl, by simp [fibres]⟩
    · exact ⟨((false, z), 0), rfl, by simp [fibres]⟩

/-- The torus is connected. -/
theorem connectedComponentIn_torus (y : Circle × Circle) : connectedComponentIn univ y = univ := by
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  rw [connectedComponentIn_univ, PreconnectedSpace.connectedComponent_eq_univ]

/-- The two circles are the components of their union. -/
theorem connectedComponentIn_trace {y : Circle × Circle} (hy : y.1 = 1 ∨ y.1 = -1) :
    connectedComponentIn {q : Circle × Circle | q.1 = 1 ∨ q.1 = -1} y = {q | q.1 = y.1} := by
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  refine subset_antisymm (fun q hq => ?_) ?_
  · exact isPreconnected_connectedComponentIn.constant_of_mapsTo (T := ({1, -1} : Set Circle))
      (Set.toFinite _).isDiscrete continuous_fst.continuousOn
      (fun q hq => connectedComponentIn_subset {q : Circle × Circle | q.1 = 1 ∨ q.1 = -1} _ hq) hq
      (mem_connectedComponentIn hy)
  · have h : {q : Circle × Circle | q.1 = y.1} = {y.1} ×ˢ univ := by ext; simp
    rw [h]
    refine (isPreconnected_singleton.prod isPreconnected_univ).subset_connectedComponentIn
      ⟨rfl, trivial⟩ ?_
    rintro q ⟨hq, -⟩
    exact mem_ofPred.2 ((show q.1 = y.1 from hq) ▸ hy)

/-- Each of them is a circle. -/
theorem nonempty_homeomorph (w : Circle) :
    Nonempty ({q : Circle × Circle | q.1 = w} ≃ₜ Circle) :=
  ⟨⟨⟨fun q => q.1.2, fun z => ⟨(w, z), rfl⟩, fun q => Subtype.ext (Prod.ext q.2.symm rfl),
    fun _ => rfl⟩, by fun_prop, by fun_prop⟩⟩

/-- Neither of them separates the torus. -/
theorem isPreconnected_diff (w : Circle) :
    IsPreconnected (univ \ {q : Circle × Circle | q.1 = w}) := by
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  have h : univ \ {q : Circle × Circle | q.1 = w} = ((w * ·) '' {1}ᶜ) ×ˢ univ := by
    ext q
    simp
  rw [h]
  exact (Schoenflies.isPreconnected_circle_compl_one.image _ (by fun_prop)).prod isPreconnected_univ

/-- Points on the same side of the two circles lie in one piece of the torus. -/
theorem mem_half {z q : Circle × Circle} {σ : ℤˣ} (hz : 0 < ((σ : ℤ) : ℝ) * (z.1 : ℂ).im)
    (hq : 0 < ((σ : ℤ) : ℝ) * (q.1 : ℂ).im) :
    q ∈ connectedComponentIn (univ \ {q : Circle × Circle | q.1 = 1 ∨ q.1 = -1}) z := by
  have : PreconnectedSpace Circle :=
    Circle.exp_surjective.denseRange.preconnectedSpace Circle.exp.continuous
  have h : ∀ w : Circle, 0 < ((σ : ℤ) : ℝ) * (w : ℂ).im →
      w ∈ (fun t : ℝ => Circle.exp (((σ : ℤ) : ℝ) * t)) '' Ioo 0 Real.pi := fun w hw => by
    have h1 : Real.sin (((σ : ℤ) : ℝ) * (w : ℂ).arg) = ((σ : ℤ) : ℝ) * (w : ℂ).im := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [Complex.sin_arg, Circle.norm_coe]
    have h2 : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * (w : ℂ).arg) = (w : ℂ).arg := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    have h3 : |((σ : ℤ) : ℝ) * (w : ℂ).arg| ≤ Real.pi := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simpa using Complex.abs_arg_le_pi _
    refine ⟨((σ : ℤ) : ℝ) * (w : ℂ).arg, ⟨?_, ?_⟩, by simp only [h2, Circle.exp_arg]⟩
    · by_contra hle
      exact (h1 ▸ hw).not_ge (Real.sin_nonpos_of_nonpos_of_neg_pi_le (not_lt.1 hle)
        (abs_le.1 h3).1)
    · refine lt_of_le_of_ne (abs_le.1 h3).2 fun he => ?_
      rw [← h1, he, Real.sin_pi] at hw
      exact lt_irrefl _ hw
  refine ((isPreconnected_Ioo.image _ (by fun_prop)).prod
    isPreconnected_univ).subset_connectedComponentIn ⟨h _ hz, trivial⟩ ?_ ⟨h _ hq, trivial⟩
  rintro p ⟨⟨t, ht, hp⟩, -⟩
  have h4 : (p.1 : ℂ).im ≠ 0 := by
    rw [← hp]
    have := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    rcases Int.units_eq_one_or σ with rfl | rfl <;>
      simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_im, this.ne']
  refine ⟨trivial, ?_⟩
  rintro (h | h) <;> simp [h] at h4

/-- The points of the unit circle with imaginary part zero are `1` and `-1`. -/
theorem eq_one_or_of_im_eq_zero {w : Circle} (hw : (w : ℂ).im = 0) : w = 1 ∨ w = -1 := by
  have h1 : (w : ℂ).re * (w : ℂ).re + (w : ℂ).im * (w : ℂ).im = 1 :=
    (Complex.normSq_apply _).symm.trans (Circle.normSq_coe w)
  rw [hw, mul_zero, add_zero, mul_self_eq_one_iff] at h1
  exact h1.imp (fun h => Circle.ext (Complex.ext h hw))
    fun h => Circle.ext (Complex.ext h (by simpa using hw))

/-- A piece of the torus stays on one side of the two circles. -/
theorem im_pos_of_mem_half {z q : Circle × Circle} (hz : 0 < (z.1 : ℂ).im)
    (hq : q ∈ connectedComponentIn (univ \ {q : Circle × Circle | q.1 = 1 ∨ q.1 = -1}) z) :
    0 < (q.1 : ℂ).im := by
  have hz' : z ∈ univ \ {q : Circle × Circle | q.1 = 1 ∨ q.1 = -1} :=
    ⟨trivial, by rintro (h | h) <;> simp [h] at hz⟩
  by_contra hle
  obtain ⟨p, hp, hp0⟩ := isPreconnected_connectedComponentIn.intermediate_value hq
    (mem_connectedComponentIn hz') (f := fun q : Circle × Circle => (q.1 : ℂ).im) (by fun_prop)
    ⟨not_lt.1 hle, hz.le⟩
  exact (connectedComponentIn_subset _ _ hp).2 (eq_one_or_of_im_eq_zero hp0)

/-- Every point off the two circles lies on one side of them. -/
theorem exists_unit_pos {w : Circle} (h : ¬ (w = 1 ∨ w = -1)) :
    ∃ τ : ℤˣ, 0 < ((τ : ℤ) : ℝ) * (w : ℂ).im := by
  rcases lt_trichotomy (w : ℂ).im 0 with h0 | h0 | h0
  · exact ⟨-1, by simpa using h0⟩
  · exact absurd (eq_one_or_of_im_eq_zero h0) h
  · exact ⟨1, by simpa using h0⟩

end

end FurtherNotions.ParallelCircles
