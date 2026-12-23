/-
The cyclic turn of the vertices of a triangle factor.
-/
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.FactorTriangle

/-!
# Turning a triangle factor

The automorphism of order three of the disc that takes `-i` to `-1`, `-1` to `i` and `i` to `-i`
carries each side of the standard triangle to the next.  Composed with it, a factor with the sides
`A`, `B`, `C` is one with the sides `B`, `C`, `A`, and sides that turn as straight ones still do.

## Main definitions

* `FloerTheory.NegativeDefinite.cornerTurn`: the automorphism.

## Main results

* `FloerTheory.NegativeDefinite.isTriangleFactor_comp_cornerTurn`: the turned factor.
* `FloerTheory.NegativeDefinite.hasFactorTurns_comp_cornerTurn`: its directions.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric FloerAnalysis Manifold3

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The automorphism of the disc with `-i ↦ -1`, `-1 ↦ i` and `i ↦ -i`. -/
def cornerTurn (z : ℂ) : ℂ :=
  -((2 + Complex.I) * z + 1) / (z + 2 - Complex.I)

/-- The denominator of the automorphism has no zero in the disc. -/
theorem cornerTurn_den_ne_zero {z : ℂ} (hz : ‖z‖ ≤ 1) : z + 2 - Complex.I ≠ 0 := fun h => by
  have hz' : z = -2 + Complex.I := by linear_combination h
  have h1 := (Complex.abs_re_le_norm z).trans hz
  rw [hz'] at h1
  norm_num at h1

/-- The norms of the numerator and the denominator. -/
theorem normSq_cornerTurn_den_sub (z : ℂ) :
    Complex.normSq (z + 2 - Complex.I) - Complex.normSq (-((2 + Complex.I) * z + 1)) =
      4 * (1 - Complex.normSq z) := by
  simp [Complex.normSq_apply]
  ring

/-- The automorphism keeps the circle and the disc. -/
theorem norm_cornerTurn {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖cornerTurn z‖ ≤ 1 ∧ (‖cornerTurn z‖ = 1 ↔ ‖z‖ = 1) := by
  have hd : 0 < ‖z + 2 - Complex.I‖ := norm_pos_iff.2 (cornerTurn_den_ne_zero hz)
  have h := normSq_cornerTurn_den_sub z
  simp only [Complex.normSq_eq_norm_sq] at h
  have hz2 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg z]
  rw [cornerTurn, norm_div, div_le_one hd, div_eq_one_iff_eq hd.ne']
  have hn := norm_nonneg (-((2 + Complex.I) * z + 1))
  refine ⟨by nlinarith, fun e => ?_, fun e => ?_⟩
  · rw [e, sub_self] at h
    nlinarith [norm_nonneg z]
  · rw [e, one_pow, sub_self, mul_zero, sub_eq_zero] at h
    exact ((sq_eq_sq₀ hd.le hn).1 h).symm

/-- The automorphism maps the closed disc to itself. -/
theorem mapsTo_cornerTurn : MapsTo cornerTurn (closedBall 0 1) (closedBall 0 1) := fun _ hz =>
  mem_closedBall_zero_iff.2 (norm_cornerTurn (mem_closedBall_zero_iff.1 hz)).1

/-- The automorphism maps the open disc to itself. -/
theorem mapsTo_cornerTurn_ball : MapsTo cornerTurn (ball 0 1) (ball 0 1) := fun z hz => by
  rw [mem_ball_zero_iff] at hz ⊢
  obtain ⟨h1, h2⟩ := norm_cornerTurn hz.le
  exact h1.lt_of_ne fun e => hz.ne (h2.1 e)

/-- The automorphism is differentiable in the disc. -/
theorem differentiableAt_cornerTurn {z : ℂ} (hz : ‖z‖ ≤ 1) :
    DifferentiableAt ℂ cornerTurn z := by
  unfold cornerTurn
  exact DifferentiableAt.div (by fun_prop) (by fun_prop) (cornerTurn_den_ne_zero hz)

/-- The automorphism is continuous on the disc. -/
theorem continuousOn_cornerTurn : ContinuousOn cornerTurn (closedBall 0 1) := fun _ hz =>
  (differentiableAt_cornerTurn
    (mem_closedBall_zero_iff.1 hz)).continuousAt.continuousWithinAt

/-- The automorphism has order three. -/
theorem cornerTurn_cornerTurn_cornerTurn {z : ℂ} (hz : ‖z‖ ≤ 1) :
    cornerTurn (cornerTurn (cornerTurn z)) = z := by
  have hI := Complex.I_mul_I
  have h0 := cornerTurn_den_ne_zero hz
  have h2 : z + 2 + Complex.I ≠ 0 := fun h => by
    have hz' : z = -2 - Complex.I := by linear_combination h
    have h1 := (Complex.abs_re_le_norm z).trans hz
    rw [hz'] at h1
    norm_num at h1
  have e : cornerTurn (cornerTurn z) = -((2 - Complex.I) * z + 1) / (z + 2 + Complex.I) := by
    have key := cornerTurn_den_ne_zero (norm_cornerTurn hz).1
    conv_lhs => rw [cornerTurn]
    rw [div_eq_div_iff key h2, cornerTurn]
    field_simp
    grind
  rw [cornerTurn, div_eq_iff (cornerTurn_den_ne_zero (norm_cornerTurn (norm_cornerTurn hz).1).1), e]
  field_simp
  grind

/-- The images of the three vertices. -/
theorem cornerTurn_vertices :
    cornerTurn (-Complex.I) = -1 ∧ cornerTurn (-1) = Complex.I ∧
      cornerTurn Complex.I = -Complex.I := by
  refine ⟨?_, ?_, ?_⟩ <;>
    rw [cornerTurn, div_eq_iff (cornerTurn_den_ne_zero (by simp))] <;>
    ring_nf <;> simp [Complex.I_sq] <;> ring

/-- Each side goes to the next. -/
theorem cornerTurn_sides {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re → (cornerTurn z).re ≤ 0 ∧ (cornerTurn z).im ≤ 0) ∧
      (z.re ≤ 0 → z.im ≤ 0 → (cornerTurn z).re ≤ 0 ∧ 0 ≤ (cornerTurn z).im) ∧
      (z.re ≤ 0 → 0 ≤ z.im → 0 ≤ (cornerTurn z).re) := by
  have hp : 0 < Complex.normSq (z + 2 - Complex.I) :=
    Complex.normSq_pos.2 (cornerTurn_den_ne_zero hz.le)
  have hn : z.re * z.re + z.im * z.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
  have hre : (cornerTurn z).re * Complex.normSq (z + 2 - Complex.I) =
      -4 * (1 + z.re - z.im) := by
    rw [cornerTurn, Complex.div_re, add_mul, div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hp.ne']
    simp
    linear_combination (-2) * hn
  have him : (cornerTurn z).im * Complex.normSq (z + 2 - Complex.I) =
      -2 * (1 + 2 * z.re + z.im) := by
    rw [cornerTurn, Complex.div_im, sub_mul, div_mul_cancel₀ _ hp.ne',
      div_mul_cancel₀ _ hp.ne']
    simp
    linear_combination (-1) * hn
  refine ⟨fun h => ⟨?_, ?_⟩, fun h h' => ⟨?_, ?_⟩, fun h h' => ?_⟩
  all_goals first
    | exact nonpos_of_mul_nonpos_left (by rw [hre]; nlinarith) hp
    | exact nonpos_of_mul_nonpos_left (by rw [him]; nlinarith) hp
    | exact nonneg_of_mul_nonneg_left (by rw [hre]; nlinarith) hp
    | exact nonneg_of_mul_nonneg_left (by rw [him]; nlinarith) hp

/-- An angle of a point of the left half of the circle. -/
theorem exp_pi_add_arg {z : ℂ} (hz : ‖z‖ = 1) :
    Complex.exp (((π + (-z).arg : ℝ) : ℂ) * Complex.I) = z := by
  have h := Complex.norm_mul_exp_arg_mul_I (-z)
  rw [norm_neg, hz, Complex.ofReal_one, one_mul] at h
  rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, h]
  ring

/-- The angle of a point of the left half circle is in its quarter. -/
theorem pi_add_arg_mem {z : ℂ} (hz : ‖z‖ = 1) (hre : z.re ≤ 0) :
    (z.im ≤ 0 → π + (-z).arg ∈ Icc π (3 * π / 2)) ∧
      (0 ≤ z.im → π + (-z).arg ∈ Icc (π / 2) π) := by
  have h : |(-z).arg| ≤ π / 2 := Complex.abs_arg_le_pi_div_two_iff.2 (by simpa using hre)
  rw [abs_le] at h
  refine ⟨fun him => ⟨?_, by linarith [h.2]⟩, fun him => ⟨by linarith [h.1], ?_⟩⟩
  · linarith [Complex.arg_nonneg_iff.2 (show 0 ≤ (-z).im by simpa using him)]
  · rcases eq_or_lt_of_le him with e | e
    · have : -z = ((1 : ℝ) : ℂ) := Complex.ext (by
        have hn : z.re * z.re + z.im * z.im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hz, one_pow]
        rw [← e] at hn
        simp
        nlinarith) (by simp [← e])
      rw [this, Complex.arg_ofReal_of_nonneg zero_le_one, add_zero]
    · linarith [Complex.arg_neg_iff.2 (show (-z).im < 0 by simpa using e)]

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {A B C : Set S} {Ψ : ℂ → S}

/-- A disc read backwards. -/
theorem hasNoDisc_swap {K : Set S} {p : S} (h : HasNoDisc A B K p) : HasNoDisc B A K p := by
  intro f z₀ hz₀ hf hfK hfd hfp hfB hfA z hz
  have hneg : MapsTo (fun z : ℂ => -z) (closedBall 0 1) (closedBall 0 1) := fun z hz =>
    mem_closedBall_zero_iff.2 (by simpa using mem_closedBall_zero_iff.1 hz)
  have := h (fun z => f (-z)) (-z₀)
    (by rcases hz₀ with rfl | rfl <;> simp) (hf.comp continuous_neg.continuousOn hneg)
    (hfK.comp hneg)
    (fun x hx => (hfd (-x) (mem_ball_zero_iff.2 (by simpa using mem_ball_zero_iff.1 hx))).comp x
      (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop)))
    (by simpa using hfp)
    (fun x hx hre => hfA (-x) (by simpa using hx) (by simpa using hre))
    (fun x hx hre => hfB (-x) (by simpa using hx) (by simpa using hre))
    (-z) (hneg hz)
  simpa using this

/-- The image of the turned map. -/
theorem image_comp_cornerTurn {X : Type*} (f : ℂ → X) :
    f ∘ cornerTurn '' closedBall 0 1 = f '' closedBall 0 1 := by
  refine Subset.antisymm ?_ ?_
  · rw [image_comp]
    exact image_mono mapsTo_cornerTurn.image_subset
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨_, mapsTo_cornerTurn (mapsTo_cornerTurn hz),
      congrArg f (cornerTurn_cornerTurn_cornerTurn (mem_closedBall_zero_iff.1 hz))⟩

/-- **The turned factor.** -/
theorem isTriangleFactor_comp_cornerTurn (h : IsTriangleFactor A B C Ψ) :
    IsTriangleFactor B C A (Ψ ∘ cornerTurn) := by
  obtain ⟨e1, e2, e3⟩ := cornerTurn_vertices
  have hd : ∀ {f : ℂ → S}, (∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f z) →
      ∀ z ∈ ball (0 : ℂ) 1, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (f ∘ cornerTurn) z := fun hf z hz =>
    (hf _ (mapsTo_cornerTurn_ball hz)).comp z
      (mdifferentiableAt_iff_differentiableAt.2
        (differentiableAt_cornerTurn (mem_ball_zero_iff.1 hz).le))
  refine ⟨h.continuousOn.comp continuousOn_cornerTurn mapsTo_cornerTurn, hd h.mdifferentiableAt,
    fun f hf hfK hfd hB hC hA hv => ?_, ?_, ?_, ?_⟩
  · have hcc : MapsTo (cornerTurn ∘ cornerTurn) (closedBall 0 1) (closedBall 0 1) :=
      mapsTo_cornerTurn.comp mapsTo_cornerTurn
    have hn : ∀ {z : ℂ}, ‖z‖ = 1 → ‖cornerTurn z‖ = 1 := fun hz => (norm_cornerTurn hz.le).2.2 hz
    have hs := fun {z : ℂ} (hz : ‖z‖ = 1) => cornerTurn_sides hz
    rw [image_comp_cornerTurn] at hfK
    have key := h.eqOn (f ∘ cornerTurn ∘ cornerTurn)
      (hf.comp (continuousOn_cornerTurn.comp continuousOn_cornerTurn mapsTo_cornerTurn) hcc)
      (hfK.comp hcc) (hd (hd hfd))
      (fun z hz hre => by
        obtain ⟨a, b⟩ := (hs hz).1 hre
        obtain ⟨a', b'⟩ := (hs (hn hz)).2.1 a b
        exact hA _ (hn (hn hz)) a' b')
      (fun z hz hre him => by
        obtain ⟨a, b⟩ := (hs hz).2.1 hre him
        exact hB _ (hn (hn hz)) ((hs (hn hz)).2.2 a b))
      (fun z hz hre him => by
        obtain ⟨a, b⟩ := (hs (hn hz)).1 ((hs hz).2.2 hre him)
        exact hC _ (hn (hn hz)) a b)
      (fun z hz => by
        simp only [comp_apply]
        rcases hz with rfl | rfl | rfl
        · rw [e1, e2, hv _ (Or.inr (Or.inr rfl)), comp_apply, e3]
        · rw [e2, e3, hv _ (Or.inl rfl), comp_apply, e1]
        · rw [e3, e1, hv _ (Or.inr (Or.inl rfl)), comp_apply, e2])
    intro z hz
    have := key (mapsTo_cornerTurn hz)
    simpa [cornerTurn_cornerTurn_cornerTurn (mem_closedBall_zero_iff.1 hz)] using this
  · rw [image_comp_cornerTurn, comp_apply, e1]
    exact h.noDisc_y
  · rw [image_comp_cornerTurn, comp_apply, e2]
    exact hasNoDisc_swap h.noDisc_v
  · rw [image_comp_cornerTurn, comp_apply, e3]
    exact hasNoDisc_swap h.noDisc_x

/-- **The directions along a turned factor.** -/
theorem hasFactorTurns_comp_cornerTurn {α β γ : Circle → S} (h : HasFactorTurns α β γ Ψ) :
    HasFactorTurns β γ α (Ψ ∘ cornerTurn) := by
  obtain ⟨g, O, χ, w, σa, σb, σc, La, Lb, Lc, mx, my, hχ, hwc, hwO, hgw, hLa, hLc, hLb, ha, hc,
    hb, hmx, hmy, hmv⟩ := h
  obtain ⟨e1, e2, e3⟩ := cornerTurn_vertices
  have hπ := Real.pi_pos
  set E : ℝ → ℂ := fun t => Complex.exp (t * Complex.I) with hE
  have hEc : Continuous E := by fun_prop
  have hEn : ∀ t, ‖E t‖ = 1 := Complex.norm_exp_ofReal_mul_I
  have hEm : ∀ t, E t ∈ closedBall (0 : ℂ) 1 := fun t => mem_closedBall_zero_iff.2 (hEn t).le
  have hTn : ∀ t, ‖cornerTurn (E t)‖ = 1 := fun t => (norm_cornerTurn (hEn t).le).2.2 (hEn t)
  have hTc : Continuous fun t => cornerTurn (E t) := continuousOn_cornerTurn.comp_continuous hEc hEm
  set φ : ℝ → ℝ := fun t => π + (-cornerTurn (E t)).arg
  set φ' : ℝ → ℝ := fun t => (cornerTurn (E t)).arg
  have hφ : ∀ t, E (φ t) = cornerTurn (E t) := fun t => exp_pi_add_arg (hTn t)
  have hφ' : ∀ t, E (φ' t) = cornerTurn (E t) := fun t => by
    have := Complex.norm_mul_exp_arg_mul_I (cornerTurn (E t))
    rwa [hTn t, Complex.ofReal_one, one_mul] at this
  have hφc : ∀ s : Set ℝ, (∀ t ∈ s, (cornerTurn (E t)).re ≤ 0) → ContinuousOn φ s :=
    fun s hs t ht =>
    (continuousAt_const.add ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (by
      rcases eq_or_ne (cornerTurn (E t)).im 0 with e | e
      · left
        have hn : (cornerTurn (E t)).re * (cornerTurn (E t)).re = 1 := by
          have := hTn t
          rw [← Complex.re_add_im (cornerTurn (E t)), e] at this
          simp at this
          nlinarith [sq_abs (cornerTurn (E t)).re, this]
        simp only [Complex.neg_re]
        nlinarith [hs t ht]
      · right
        simpa using e))).comp (f := fun t => -cornerTurn (E t))
          hTc.continuousAt.neg)).continuousWithinAt
  have hφc' : ∀ s : Set ℝ, (∀ t ∈ s, 0 ≤ (cornerTurn (E t)).re) → ContinuousOn φ' s :=
    fun s hs t ht =>
    ((Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (by
      rcases eq_or_ne (cornerTurn (E t)).im 0 with e | e
      · left
        have := hTn t
        rw [← Complex.re_add_im (cornerTurn (E t)), e] at this
        simp at this
        rw [abs_of_nonneg (hs t ht)] at this
        linarith
      · exact Or.inr e))).comp (f := fun t => cornerTurn (E t))
          hTc.continuousAt).continuousWithinAt
  have s0 : ∀ t ∈ Icc (-(π / 2)) (π / 2),
      (cornerTurn (E t)).re ≤ 0 ∧ φ t ∈ Icc π (3 * π / 2) := fun t ht => by
    have := (cornerTurn_sides (hEn t)).1
      (by simp only [hE, Complex.exp_ofReal_mul_I_re]; exact Real.cos_nonneg_of_mem_Icc ht)
    exact ⟨this.1, (pi_add_arg_mem (hTn t) this.1).1 this.2⟩
  have s1 : ∀ t ∈ Icc (π / 2) π,
      0 ≤ (cornerTurn (E t)).re ∧ φ' t ∈ Icc (-(π / 2)) (π / 2) := fun t ht => by
    have h1 := (cornerTurn_sides (hEn t)).2.2
      (by simp only [hE, Complex.exp_ofReal_mul_I_re]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le ht.1 (by linarith [ht.2]))
      (by simp only [hE, Complex.exp_ofReal_mul_I_im]
          exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1]) ht.2)
    exact ⟨h1, abs_le.1 (Complex.abs_arg_le_pi_div_two_iff.2 h1)⟩
  have s2 : ∀ t ∈ Icc π (3 * π / 2),
      (cornerTurn (E t)).re ≤ 0 ∧ φ t ∈ Icc (π / 2) π := fun t ht => by
    have := (cornerTurn_sides (hEn t)).2.1
      (by simp only [hE, Complex.exp_ofReal_mul_I_re]
          exact Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith [ht.1]) (by linarith [ht.2]))
      (by simp only [hE, Complex.exp_ofReal_mul_I_im, ← Real.sin_sub_two_pi t]
          exact Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith [ht.2]) (by linarith [ht.1]))
    exact ⟨this.1, (pi_add_arg_mem (hTn t) this.1).2 this.2⟩
  have Ea : E (-(π / 2)) = -Complex.I := by
    simp only [hE, Complex.ofReal_neg, neg_mul, Complex.exp_neg]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  have Eb : E (π / 2) = Complex.I := by
    simp only [hE]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  have Ec : E π = -1 := Complex.exp_pi_mul_I
  have Ed : E (3 * π / 2) = -Complex.I := by
    simp only [hE]
    rw [show ((3 * π / 2 : ℝ) : ℂ) * Complex.I = π * Complex.I + (π / 2) * Complex.I by
      push_cast; ring, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_pi_div_two_mul_I,
      neg_one_mul]
  have v1 : φ (-(π / 2)) = π ∧ φ (3 * π / 2) = π := by
    simp [φ, Ea, Ed, e1]
  have v2 : φ π = π / 2 ∧ φ' π = π / 2 := by
    simp [φ, φ', Ec, e2, Complex.arg_neg_I, Complex.arg_I]
    ring
  have v3 : φ (π / 2) = 3 * π / 2 ∧ φ' (π / 2) = -(π / 2) := by
    simp [φ, φ', Eb, e3, Complex.arg_neg_I, Complex.arg_I]
    ring
  refine ⟨g, O, χ, fun z => w (cornerTurn z), fun t => σb (φ t), fun t => σc (φ t),
    fun t => σa (φ' t), fun t => Lb (φ t), fun t => Lc (φ t), fun t => La (φ' t), my,
    1 - mx - my, hχ, hwc.comp continuousOn_cornerTurn mapsTo_cornerTurn,
    hwO.comp mapsTo_cornerTurn, fun z hz => hgw _ (mapsTo_cornerTurn hz),
    hLb.comp (hφc _ fun t ht => (s0 t ht).1) fun t ht => (s0 t ht).2,
    hLa.comp (hφc' _ fun t ht => (s1 t ht).1) fun t ht => (s1 t ht).2,
    hLc.comp (hφc _ fun t ht => (s2 t ht).1) fun t ht => (s2 t ht).2,
    fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, ?_, ?_, ?_⟩
  · have := hb _ (s0 t ht).2
    rwa [show Complex.exp ((φ t : ℂ) * Complex.I) = cornerTurn (E t) from hφ t] at this
  · have := ha _ (s1 t ht).2
    rwa [show Complex.exp ((φ' t : ℂ) * Complex.I) = cornerTurn (E t) from hφ' t] at this
  · have := hc _ (s2 t ht).2
    rwa [show Complex.exp ((φ t : ℂ) * Complex.I) = cornerTurn (E t) from hφ t] at this
  · simpa only [v1.1, v1.2] using hmy
  · simp only [v2.1, v2.2, Int.cast_sub, Int.cast_one]
    simp only [mem_Ioo, Int.cast_add] at hmv ⊢
    constructor <;> linarith [hmv.1, hmv.2]
  · simp only [v3.1, v3.2, Int.cast_add, Int.cast_sub, Int.cast_one]
    simp only [mem_Ioo] at hmx ⊢
    constructor <;> linarith [hmx.1, hmx.2]

end FloerTheory.NegativeDefinite

end
