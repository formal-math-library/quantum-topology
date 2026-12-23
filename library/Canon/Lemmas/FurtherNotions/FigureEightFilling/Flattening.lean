/-
Flattenings at a filled cusp.
-/
import Canon.Lemmas.Hyperbolic.CuspidalNeighbourhoods
import Canon.Lemmas.FurtherNotions.Agreement.LabelledCycle
import Canon.Lemmas.FurtherNotions.FigureEightFilling.Triangulation
import Canon.Lemmas.FurtherNotions.IdealDegree.LiftedLoop

/-!
# Flattenings at a filled cusp

The four tetrahedra of the Whitehead link, as a triangulation of the complement of the figure-eight
knot, have the shapes `z⁻¹, z, -z⁻¹, -z` with `z² = ω z + 1`, `ω` the cube root of unity. The
complements `1 - z` and `1 + z` are powers of `z` up to roots of unity. So the log-parameters of the
flattenings `(z⁻¹; 0, 2n), (z; 0, 2n - 1), (-z⁻¹; -1, 0), (-z; 1, 0)` are combinations of `log z`,
`π i / 3` and `2 π i n` with integers. For `n = 0` they vanish along the paths in the links of the
vertices that are null-homotopic in the complement, but not along all paths at the filled cusp.

## Main results

* `FurtherNotions.FigureEightFilling.exists_lift_meridian`
* `FurtherNotions.FigureEightFilling.exists_flattenings`
-/

noncomputable section

open Complex FlattenedBloch StrongFlattening RogersSheets FiniteTypeFoundations.Whitehead
open Hyperbolic FurtherTheorems.FigureEight
open scoped Real MatrixGroups

namespace FurtherNotions.FigureEightFilling

/-! ### The shapes -/

/-- One of the two parameters gives the second tetrahedron a shape with positive real part. -/
theorem exists_parameter :
    ∃ b : ℂ, b ^ 2 = 3 * omega * (1 - b) ∧ 0 < ((omega + 2 - b) / b).re := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (9 * omega ^ 2 + 12 * omega) two_pos
  obtain ⟨b, hb⟩ : ∃ b : ℂ, b ^ 2 = 3 * omega * (1 - b) :=
    ⟨(s - 3 * omega) / 2, by linear_combination hs / 4⟩
  obtain ⟨him, -, hre⟩ := shape_spec hb
  rcases hre.lt_or_gt with h | h
  · have hb' : (-3 * omega - b) ^ 2 = 3 * omega * (1 - (-3 * omega - b)) := by
      linear_combination hb
    obtain ⟨h0, h1⟩ := parameter_ne hb
    obtain ⟨h0', h1'⟩ := parameter_ne hb'
    have e : (omega + 2 - (-3 * omega - b)) / (-3 * omega - b) = -((omega + 2 - b) / b)⁻¹ := by
      have ho := omega_sq
      rw [inv_div]
      field_simp
      grind
    refine ⟨_, hb', ?_⟩
    rw [e, neg_re, inv_re]
    have := normSq_pos.2 (div_ne_zero h1 h0)
    exact neg_pos.2 (div_neg_of_neg_of_pos h this)
  · exact ⟨b, hb, h⟩

/-- The sixth root of unity. -/
theorem exp_pi_div_three : exp (π / 3 * I) = 1 + omega := by
  rw [exp_mul_I, ← ofReal_ofNat, ← ofReal_div, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_three,
    Real.sin_pi_div_three]
  apply Complex.ext <;> simp [omega]
  norm_num

/-- **The logarithms of the shapes and their complements** are combinations of `log z` and
`π i / 3`. -/
theorem log_shapes {z : ℂ} (hz : z ^ 2 = omega * z + 1) (him : 0 < z.im) (hre : 0 < z.re) :
    log z⁻¹ = -log z ∧ log (1 - z⁻¹) = 2 * log z + π / 3 * I ∧
      log (1 - z) = 3 * log z - 2 * (π / 3 * I) ∧ log (-z⁻¹) = -log z + π * I ∧
      log (1 + z⁻¹) = -(3 * log z) + π / 3 * I ∧ log (-z) = log z - π * I ∧
      log (1 + z) = -(2 * log z) + π / 3 * I := by
  have ho := omega_sq
  have hπ := Real.pi_pos
  have hz0 : z ≠ 0 := by rintro rfl; simp at him
  have hi : z⁻¹ = z - omega := by
    field_simp
    linear_combination -hz
  have key : ∀ w x : ℂ, exp w = x → -π < w.im → w.im ≤ π → log x = w := fun w x h h1 h2 =>
    h ▸ log_exp h1 h2
  have h0 : 0 < (log z).im := by
    rw [log_im]
    exact lt_of_le_of_ne (arg_nonneg_iff.2 him.le) fun e => him.ne' (arg_eq_zero_iff.1 e.symm).2
  have h1 : (log z).im < π / 2 := by
    rw [log_im]
    exact (abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (.inl hre))).2
  have hexp : exp (log z) = z := exp_log hz0
  generalize log z = a at h0 h1 hexp
  have e6 := exp_pi_div_three
  have i6 : (π / 3 * I).im = π / 3 := by
    rw [← ofReal_ofNat, ← ofReal_div, im_ofReal_mul, I_im, mul_one]
  have ip : (π * I).im = π := by simp
  have e3 : exp (-(2 * (π / 3 * I))) = -(1 + omega) := by
    rw [exp_neg, two_mul, exp_add, e6]
    exact inv_eq_of_mul_eq_one_right (by grind)
  have i2 : (2 * a).im = 2 * a.im := by simp
  have i3 : (3 * a).im = 3 * a.im := by simp
  have x2 : exp (2 * a + π / 3 * I) = 1 - z⁻¹ := by
    rw [exp_add, two_mul, exp_add, hexp, e6, hi]
    grind
  have h2 : (2 * a + π / 3 * I).im < π := by
    by_contra! hle
    have h3 : 0 < (1 - z⁻¹).im := by
      rw [sub_im, one_im, zero_sub, inv_im, neg_div, neg_neg]
      exact div_pos him (normSq_pos.2 hz0)
    rw [← x2, exp_im] at h3
    have h4 := Real.sin_nonneg_of_nonneg_of_le_pi (x := (2 * a + π / 3 * I).im - π) (by linarith)
      (by simp only [add_im, i2, i6]; linarith)
    rw [Real.sin_sub_pi] at h4
    exact (pos_of_mul_pos_right h3 (Real.exp_pos _).le).not_ge (by linarith)
  have i7 : (2 * (π / 3 * I)).im = 2 * (π / 3) := by
    rw [two_mul, add_im, i6]
    ring
  have x2' : exp (2 * a) = z * z := by rw [two_mul, exp_add, hexp]
  have x3 : exp (3 * a) = z * z * z := by
    rw [show 3 * a = a + a + a by ring, exp_add, exp_add, hexp]
  refine ⟨key _ _ (by rw [exp_neg, hexp]) ?_ ?_, key _ _ x2 ?_ ?_, key _ _ ?_ ?_ ?_,
    key _ _ (by rw [exp_add, exp_neg, hexp, exp_pi_mul_I, mul_neg_one]) ?_ ?_, key _ _ ?_ ?_ ?_,
    key _ _ (by rw [exp_sub, hexp, exp_pi_mul_I, div_neg, div_one]) ?_ ?_, key _ _ ?_ ?_ ?_⟩
  all_goals try
    simp only [add_im, sub_im, neg_im, i2, i3, i6, i7, ip] at h2 ⊢
    linarith
  · rw [sub_eq_add_neg, exp_add, e3, x3]
    grind
  · rw [exp_add, exp_neg, x3, e6, mul_inv, mul_inv, hi]
    grind
  · rw [exp_add, exp_neg, x2', e6, mul_inv, hi]
    grind

/-! ### The flattenings -/

/-- The log-parameters as combinations of `log z`, `π i / 3` and `2 π i n`. -/
def logCoeff : Fin 4 → Fin 3 → ℤ × ℤ × ℤ :=
  ![![(-1, 0, 0), (-2, -1, 1), (3, 1, -1)], ![(1, 0, 0), (-3, -1, 1), (2, 1, -1)],
    ![(-1, 0, 0), (3, -1, 0), (-2, 1, 0)], ![(1, 0, 0), (2, -1, 0), (-3, 1, 0)]]

/-- The value of a combination. -/
def evalCoeff (a : ℂ) (n : ℤ) : ℤ × ℤ × ℤ →+ ℂ :=
  ((zmultiplesHom ℂ) a).coprod
    (((zmultiplesHom ℂ) (π / 3 * I)).coprod ((zmultiplesHom ℂ) (n * (2 * π * I))))

/-- The four flattenings, for each integer `n`. -/
structure IsFilledFlattening (z : ℂ) (n : ℤ) (F : Fin 4 → Flattening) : Prop where
  shape : ∀ t, (F t).z.1 = (![z⁻¹, z, -z⁻¹, -z] : Fin 4 → ℂ) t
  p : ∀ t, (F t).p = (![0, 0, -1, 1] : Fin 4 → ℤ) t
  q : ∀ t, (F t).q = (![2 * n, 2 * n - 1, 0, 0] : Fin 4 → ℤ) t

variable {z : ℂ} {n : ℤ} {F : Fin 4 → Flattening}

theorem IsFilledFlattening.logParam (h : IsFilledFlattening z n F) (hz : z ^ 2 = omega * z + 1)
    (him : 0 < z.im) (hre : 0 < z.re) (t : Fin 4) (k : Fin 3) :
    (F t).logParam k = evalCoeff (log z) n (logCoeff t k) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := log_shapes hz him hre
  have h0 : (F 0).z.1 = z⁻¹ ∧ (F 1).z.1 = z ∧ (F 2).z.1 = -z⁻¹ ∧ (F 3).z.1 = -z :=
    ⟨h.shape 0, h.shape 1, h.shape 2, h.shape 3⟩
  have hp : (F 0).p = 0 ∧ (F 1).p = 0 ∧ (F 2).p = -1 ∧ (F 3).p = 1 := ⟨h.p 0, h.p 1, h.p 2, h.p 3⟩
  have hq : (F 0).q = 2 * n ∧ (F 1).q = 2 * n - 1 ∧ (F 2).q = 0 ∧ (F 3).q = 0 :=
    ⟨h.q 0, h.q 1, h.q 2, h.q 3⟩
  fin_cases t <;> fin_cases k <;>
    simp [Flattening.logParam, logCoeff, evalCoeff, h0, hp, hq, h1, h2, h3, h4, h5, h6, h7] <;> ring

/-! ### The edges -/

/-- The triangle of a tetrahedron across which the edge with these ends is followed to the chosen
edge of its class. -/
def crossing : Fin 4 → Fin 4 → Fin 4 → Fin 4 :=
  ![![![0, 3, 1, 2], ![3, 0, 0, 2], ![1, 0, 0, 0], ![2, 2, 0, 0]],
    ![![0, 3, 3, 2], ![3, 0, 3, 2], ![3, 3, 0, 0], ![2, 2, 0, 0]],
    ![![0, 3, 1, 1], ![3, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]],
    ![![0, 3, 1, 1], ![3, 0, 0, 0], ![1, 0, 0, 0], ![1, 0, 0, 0]]]

/-- The number of the edge of the gluing. -/
def edgeNumber : Fin 4 → Fin 4 → Fin 4 → Fin 5 :=
  ![![![4, 0, 1, 1], ![0, 4, 2, 1], ![1, 2, 4, 3], ![1, 1, 3, 4]],
    ![![4, 0, 1, 2], ![0, 4, 2, 2], ![1, 2, 4, 3], ![2, 2, 3, 4]],
    ![![4, 0, 2, 2], ![0, 4, 2, 1], ![2, 2, 4, 3], ![2, 1, 3, 4]],
    ![![4, 0, 1, 2], ![0, 4, 1, 1], ![1, 1, 4, 3], ![2, 1, 3, 4]]]

/-- The number of a corner in the triangle opposite another one. -/
def cornerNumber : Fin 4 → Fin 4 → Fin 3 :=
  ![![0, 0, 1, 2], ![0, 0, 1, 2], ![0, 1, 0, 2], ![0, 1, 2, 0]]

/-- The next edge on the way to the chosen edge of the class, in `edgeGlued_iff`. This is no walk
round the edge: from the chosen edge it leads one step away and back. -/
def nextEdge (e : Fin 4 × Fin 4 × Fin 4) : Fin 4 × Fin 4 × Fin 4 :=
  let i := crossing e.1 e.2.1 e.2.2
  let f := octPartner (e.1, i)
  (f.1, f.2.succAbove (cornerNumber i e.2.1), f.2.succAbove (cornerNumber i e.2.2))

theorem edgeGlued_nextEdge (e : Fin 4 × Fin 4 × Fin 4) (he : e.2.1 < e.2.2) :
    octGluing.EdgeGlued e (nextEdge e) := by
  have h : ∀ t a b : Fin 4, a < b →
      (crossing t a b).succAbove (cornerNumber (crossing t a b) a) = a ∧
        (crossing t a b).succAbove (cornerNumber (crossing t a b) b) = b := by decide
  obtain ⟨h1, h2⟩ := h e.1 e.2.1 e.2.2 he
  exact .rel _ _ ⟨_, _, _, h1.symm, h2.symm, rfl⟩

/-- **The gluing has four edges.** -/
theorem edgeGlued_iff (e e' : Fin 4 × Fin 4 × Fin 4) (he : e.2.1 < e.2.2) :
    octGluing.EdgeGlued e e' ↔
      e'.2.1 < e'.2.2 ∧ edgeNumber e.1 e.2.1 e.2.2 = edgeNumber e'.1 e'.2.1 e'.2.2 := by
  have inv : ∀ x y, octGluing.EdgeGlued x y → (x.2.1 < x.2.2 ↔ y.2.1 < y.2.2) ∧
      edgeNumber x.1 x.2.1 x.2.2 = edgeNumber y.1 y.2.1 y.2.2 := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨i, k, l, hk, hl, rfl⟩ := h
      rw [hk, hl]
      exact (by decide : ∀ (t i : Fin 4) (k l : Fin 3),
        (i.succAbove k < i.succAbove l ↔ (octPartner (t, i)).2.succAbove k <
          (octPartner (t, i)).2.succAbove l) ∧
        edgeNumber t (i.succAbove k) (i.succAbove l) = edgeNumber (octPartner (t, i)).1
          ((octPartner (t, i)).2.succAbove k) ((octPartner (t, i)).2.succAbove l)) x.1 i k l
    | refl => exact ⟨Iff.rfl, rfl⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, ih.2.symm⟩
    | trans _ _ _ _ _ ih ih' => exact ⟨ih.1.trans ih'.1, ih.2.trans ih'.2⟩
  have lt : ∀ e : Fin 4 × Fin 4 × Fin 4, e.2.1 < e.2.2 → (nextEdge e).2.1 < (nextEdge e).2.2 := by
    decide
  have iter : ∀ (n : ℕ) (e : Fin 4 × Fin 4 × Fin 4), e.2.1 < e.2.2 →
      octGluing.EdgeGlued e (nextEdge^[n] e) := fun n => by
    induction n with
    | zero => exact fun e _ => .refl _
    | succ n ih => exact fun e he => (edgeGlued_nextEdge e he).trans _ _ _ (ih _ (lt e he))
  refine ⟨fun h => ⟨(inv _ _ h).1.1 he, (inv _ _ h).2⟩, fun ⟨he', h⟩ => ?_⟩
  have key : ∀ e : Fin 4 × Fin 4 × Fin 4, e.2.1 < e.2.2 → ∃ n : Fin 5, nextEdge^[n] e =
      (![(0, 0, 1), (0, 0, 2), (0, 1, 2), (0, 2, 3), (0, 0, 0)] : Fin 5 → Fin 4 × Fin 4 × Fin 4)
        (edgeNumber e.1 e.2.1 e.2.2) := by
    decide +kernel
  obtain ⟨n, hn⟩ := key e he
  obtain ⟨n', hn'⟩ := key e' he'
  rw [← h, ← hn] at hn'
  exact (iter n e he).trans _ _ _ (hn' ▸ (iter n' e' he').symm)

/-- The signs of the tetrahedra. -/
theorem isOrientation_neg_octSign : octGluing.IsOrientation fun t => -octSign t :=
  ⟨by decide, by decide⟩

/-- The log-parameters round an edge of the gluing add up to zero. -/
theorem sum_edge_eq_zero (e : Fin 4 × Fin 4 × Fin 4) (he : e.2.1 < e.2.2) :
    ∑ e' : Fin 4 × Fin 4 × Fin 4 with e'.2.1 < e'.2.2 ∧
      edgeNumber e.1 e.2.1 e.2.2 = edgeNumber e'.1 e'.2.1 e'.2.2,
        -octSign e'.1 • logCoeff e'.1 (edgePair e'.2.1 e'.2.2) = 0 := by
  revert e
  decide +kernel

/-- Parities with potentials on the tetrahedra add up to zero along closed normal paths. -/
theorem sum_edgeParity_eq_zero {K : OrderedGluing} {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    {F : Fin K.numTet → Flattening} (b : Fin K.numTet → ZMod 2)
    (hb : ∀ f : Fin K.numTet × Fin 4, b f.1 + sideExponent (F f.1) f.2 =
      b (K.partner f).1 + sideExponent (F (K.partner f).1) (K.partner f).2) {m : ℕ}
    {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} (hγ : K.IsNormalPath γ)
    (hij : ∀ k, (γ k).2.1 ≠ (γ k).2.2) : ∑ k, (F (γ k).1).edgeParity (γ k).2.1 (γ k).2.2 = 0 := by
  rcases m with _ | m
  · rfl
  let u : Fin (m + 1) → ZMod 2 := fun k => b (γ k).1 + sideExponent (F (γ k).1) (γ k).2.1
  have hu : ∀ k, b (γ k).1 + sideExponent (F (γ k).1) (γ k).2.2 = u (k + 1) := fun k => by
    have := hb ((γ k).1, (γ k).2.2)
    rwa [hγ k, finRotate_apply] at this
  simp only [edgeParity_eq _ (hij _)]
  rw [Finset.sum_add_distrib, sum_sides_eq_zero hε hγ, add_zero]
  calc ∑ k, (sideExponent (F (γ k).1) (γ k).2.1 + sideExponent (F (γ k).1) (γ k).2.2)
      = ∑ k, (u k + u (k + 1)) := Finset.sum_congr rfl fun k _ => by
        rw [← hu k, add_add_add_comm, CharTwo.add_self_eq_zero, zero_add]
    _ = 0 := by
        rw [Finset.sum_add_distrib, show ∑ k, u (k + 1) = ∑ k, u k from
          Equiv.sum_comp (Equiv.addRight 1) u, CharTwo.add_self_eq_zero]

open Classical in
/-- The four flattenings are a flattening of the gluing. -/
theorem IsFilledFlattening.isFlattening (h : IsFilledFlattening z n F)
    (hz : z ^ 2 = omega * z + 1) (him : 0 < z.im) (hre : 0 < z.re) :
    IsFlattening octGluing (fun t => -octSign t) (fun t => (F t).z) F := by
  refine ⟨isOrientation_neg_octSign, fun _ => rfl, fun e he => ?_, fun m γ hγ hij =>
    sum_edgeParity_eq_zero isOrientation_neg_octSign (![0, 1, 1, 1] : Fin 4 → ZMod 2) ?_ hγ hij⟩
  · have h1 := congrArg (evalCoeff (log z) n) (sum_edge_eq_zero e he)
    rw [map_sum, map_zero] at h1
    refine Eq.trans (Finset.sum_congr (Finset.ext fun e' => ?_) fun e' _ => ?_) h1
    · rw [Finset.mem_filter, Finset.mem_filter, edgeGlued_iff e e' he]
    · rw [map_zsmul, ← h.logParam hz him hre]
      rfl
  · have hp : (F 0).p = 0 ∧ (F 1).p = 0 ∧ (F 2).p = -1 ∧ (F 3).p = 1 :=
      ⟨h.p 0, h.p 1, h.p 2, h.p 3⟩
    have hq : ((F 0).q : ZMod 2) = 0 ∧ ((F 1).q : ZMod 2) = 1 ∧ (F 2).q = 0 ∧ (F 3).q = 0 := by
      have h2 : (2 : ZMod 2) = 0 := rfl
      refine ⟨?_, ?_, h.q 2, h.q 3⟩
      · rw [h.q 0]
        simp [h2]
      · rw [h.q 1]
        simp [h2]
    have hs : ∀ t i, sideExponent (F t) i = (![![0, 0, 0, 0], ![0, 0, 1, 1], ![1, 0, 0, 1],
        ![1, 0, 0, 1]] : Fin 4 → Fin 4 → ZMod 2) t i := by
      intro t i
      fin_cases t <;> fin_cases i <;> simp [sideExponent, hp, hq]
    show ∀ f : Fin 4 × Fin 4, _
    simp only [hs]
    decide

/-! ### The links of the vertices -/

/-- The logarithms of the sides as combinations of `log z`, `π i / 3` and `2 π i n`. -/
def sideCoeff (t a i : Fin 4) : ℤ × ℤ × ℤ :=
  (![0, logCoeff t 1, logCoeff t 0 + logCoeff t 1] : Fin 3 → ℤ × ℤ × ℤ) (pair a i)

/-- The log-parameter along a path in the link of a vertex as such a combination. -/
def pathCoeff {m : ℕ} (γ : Fin m → Fin 4 × Fin 4 × Fin 4) (a : Fin m → Fin 4) : ℤ × ℤ × ℤ :=
  ∑ k, (sideCoeff (γ k).1 (a k) (γ k).2.2 - sideCoeff (γ k).1 (a k) (γ k).2.1)

theorem IsFilledFlattening.linkLogParam_eq (h : IsFilledFlattening z n F)
    (hz : z ^ 2 = omega * z + 1) (him : 0 < z.im) (hre : 0 < z.re) {m : ℕ}
    {γ : Fin m → Fin 4 × Fin 4 × Fin 4} {a : Fin m → Fin 4} (hγ : octGluing.IsLinkCurve γ a) :
    linkLogParam octGluing (fun t => -octSign t) F γ a =
      evalCoeff (log z) n (pathCoeff γ a) := by
  have hs : ∀ t a i, sideLog (F t) a i = evalCoeff (log z) n (sideCoeff t a i) := fun t a i => by
    have h0 : flatFst (F t).z (F t).p = evalCoeff (log z) n (logCoeff t 0) :=
      h.logParam hz him hre t 0
    have h1 : flatSnd (F t).z (F t).q = evalCoeff (log z) n (logCoeff t 1) :=
      h.logParam hz him hre t 1
    rw [sideLog, sideCoeff, h0, h1]
    generalize pair a i = k
    fin_cases k <;> simp [pairLog]
  rw [LabelledCycle.linkLogParam_eq_sum isOrientation_neg_octSign F hγ, pathCoeff, map_sum]
  simp only [hs, map_sub]

/-- Differences with potentials of the corners add up to zero along closed paths. -/
theorem sum_sub_eq_zero {m : ℕ} {γ : Fin (m + 1) → Fin 4 × Fin 4 × Fin 4} {a : Fin (m + 1) → Fin 4}
    (f : Fin 4 → Fin 4 → Fin 4 → ℤ) (c : Fin 4 → Fin 4 → ℤ)
    (h : ∀ k, f (γ k).1 (a k) (γ k).2.2 + c (γ k).1 (a k) =
      f (γ (k + 1)).1 (a (k + 1)) (γ (k + 1)).2.1 + c (γ (k + 1)).1 (a (k + 1))) :
    ∑ k, (f (γ k).1 (a k) (γ k).2.2 - f (γ k).1 (a k) (γ k).2.1) = 0 := by
  let u : Fin (m + 1) → ℤ := fun k => f (γ k).1 (a k) (γ k).2.1 + c (γ k).1 (a k)
  have hu : ∀ k, f (γ k).1 (a k) (γ k).2.2 - f (γ k).1 (a k) (γ k).2.1 = u (k + 1) - u k :=
    fun k => by linarith [h k]
  rw [Finset.sum_congr rfl fun k _ => hu k, Finset.sum_sub_distrib, show ∑ k, u (k + 1) = ∑ k, u k
    from Equiv.sum_comp (Equiv.addRight 1) u, sub_self]

/-- **The combinations along paths.** Nothing is left along a path in the link of the vertex at the
cusp, and only multiples of `log z` and `2 π i n` at the filled cusp. -/
theorem pathCoeff_spec {m : ℕ} {γ : Fin (m + 1) → Fin 4 × Fin 4 × Fin 4} {a : Fin (m + 1) → Fin 4}
    (hγ : octGluing.IsLinkCurve γ a) :
    (pathCoeff γ a).2.1 = 0 ∧ (2 ≤ a 0 → pathCoeff γ a = 0) := by
  have key : ∀ (t i : Fin 4) (l : Fin 3), let f := octPartner (t, i)
      (sideCoeff t (i.succAbove l) i).2.1 = (sideCoeff f.1 (f.2.succAbove l) f.2).2.1 ∧
      (2 ≤ i.succAbove l → 2 ≤ f.2.succAbove l ∧ (sideCoeff t (i.succAbove l) i).1 +
        (![![0, 0, 0, -5], ![0, 0, 0, -5], ![0, 0, -5, -10], ![0, 0, -5, -10]] :
          Fin 4 → Fin 4 → ℤ) t (i.succAbove l) = (sideCoeff f.1 (f.2.succAbove l) f.2).1 +
        (![![0, 0, 0, -5], ![0, 0, 0, -5], ![0, 0, -5, -10], ![0, 0, -5, -10]] :
          Fin 4 → Fin 4 → ℤ) f.1 (f.2.succAbove l) ∧ (sideCoeff t (i.succAbove l) i).2.2 +
        (![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 2], ![0, 0, 1, 2]] :
          Fin 4 → Fin 4 → ℤ) t (i.succAbove l) = (sideCoeff f.1 (f.2.succAbove l) f.2).2.2 +
        (![![0, 0, 0, 1], ![0, 0, 0, 1], ![0, 0, 1, 2], ![0, 0, 1, 2]] :
          Fin 4 → Fin 4 → ℤ) f.1 (f.2.succAbove l)) := by decide
  choose hai l hl hl' using hγ.2
  have hf : ∀ k, octPartner ((γ k).1, (γ k).2.2) = ((γ (k + 1)).1, (γ (k + 1)).2.1) := fun k => by
    rw [← finRotate_apply]
    exact hγ.1 k
  have key' := fun k => key (γ k).1 (γ k).2.2 (l k)
  simp only [hf, ← hl, ← hl'] at key'
  have h2 := sum_sub_eq_zero (fun t a i => (sideCoeff t a i).2.1) 0 fun k => by
    simpa using (key' k).1
  refine ⟨by simpa [pathCoeff, Prod.snd_sum, Prod.fst_sum] using h2, fun h0 => ?_⟩
  have ha : ∀ k, 2 ≤ a k := fun k => Fin.induction (motive := fun k => 2 ≤ a k) h0 (fun i ih => by
    rw [← Fin.coeSucc_eq_succ]
    exact ((key' _).2 ih).1) k
  have h1 := sum_sub_eq_zero (fun t a i => (sideCoeff t a i).1) _ fun k => ((key' k).2 (ha k)).2.1
  have h3 := sum_sub_eq_zero (fun t a i => (sideCoeff t a i).2.2) _ fun k => ((key' k).2 (ha k)).2.2
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [pathCoeff, Prod.fst_sum] using h1
  · simpa [pathCoeff, Prod.snd_sum, Prod.fst_sum] using h2
  · simpa [pathCoeff, Prod.snd_sum] using h3

/-- The real part of a log-parameter depends on the shapes only. -/
theorem re_linkLogParam_congr {K : OrderedGluing} {ε : Fin K.numTet → ℤ} (hε : K.IsOrientation ε)
    {F F' : Fin K.numTet → Flattening} (h : ∀ t, (F t).z = (F' t).z) {m : ℕ}
    {γ : Fin m → Fin K.numTet × Fin 4 × Fin 4} {a : Fin m → Fin 4} (hγ : K.IsLinkCurve γ a) :
    (linkLogParam K ε F γ a).re = (linkLogParam K ε F' γ a).re := by
  have hs : ∀ t a i, (sideLog (F t) a i).re = (sideLog (F' t) a i).re := fun t a i => by
    rw [sideLog, sideLog, h]
    generalize pair a i = k
    fin_cases k <;> simp [pairLog, flatFst, flatSnd]
  rw [LabelledCycle.linkLogParam_eq_sum hε F hγ, LabelledCycle.linkLogParam_eq_sum hε F' hγ, re_sum,
    re_sum]
  simp only [sub_re, hs]

/-- A path round the filled cusp along which the log-parameter is `4 log z - 2 π i n`. -/
theorem isLinkCurve_longitude :
    octGluing.IsLinkCurve (m := 3) ![(0, 2, 3), (1, 3, 1), (3, 1, 3)] ![0, 0, 0] ∧
      pathCoeff ![(0, 2, 3), (1, 3, 1), (3, 1, 3)] ![0, 0, 0] = (4, 0, -1) :=
  ⟨⟨fun k => by fin_cases k <;> rfl, by decide⟩, by decide⟩

/-- **The meridian of the filled cusp**: the log-parameter along it is `-2 π i n`. -/
def meridian : Fin 11 → Fin 4 × Fin 4 × Fin 4 :=
  ![(0, 1, 3), (1, 3, 1), (3, 1, 2), (2, 2, 1), (1, 0, 3), (0, 3, 0), (2, 0, 2), (3, 2, 3),
    (0, 2, 0), (2, 0, 2), (3, 2, 0)]

theorem isLinkCurve_meridian :
    octGluing.IsLinkCurve meridian ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] ∧
      pathCoeff meridian ![0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1] = (0, 0, -1) :=
  ⟨⟨fun k => by fin_cases k <;> rfl, by decide⟩, by decide⟩

/-! ### The triangulation -/

variable {b : ℂ}

/-- The corners at the filled cusp are not at the cusp of the complement. -/
theorem not_isParabolicFixedPoint_points (hb : b ^ 2 = 3 * omega * (1 - b)) (t : Fin 4) {i : Fin 4}
    (hi : i < 2) : ¬ IsParabolicFixedPoint model.Γ (points b t i) := by
  obtain ⟨H1, H2, -⟩ := moebiusAtInfinity_matH hb
  obtain ⟨P1, P2, -⟩ := moebiusAtInfinity_matP hb
  have hH : moebius matH ∈ model.Γ := ⟨[3, 2], by decide, fun p => (coord_smul p).2.2⟩
  have hP : moebius matP ∈ model.Γ := ⟨[2, 2], by decide, fun p => (coord_smul p).2.1⟩
  have step {g : SL(2, ℂ)} (hg : moebius g ∈ model.Γ) {x y : OnePoint ℂ}
      (h : moebiusAtInfinity g x = y) (hx : ¬ IsParabolicFixedPoint model.Γ x) :
      ¬ IsParabolicFixedPoint model.Γ y := fun hy => hx (by
    have := CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (g := g⁻¹)
      (by rw [map_inv]; exact model.Γ.inv_mem hg) hy
    rwa [← h, moebiusAtInfinity_inv_apply] at this)
  have h0 : ¬ IsParabolicFixedPoint model.Γ (1 - b : ℂ) := fun hp => by
    have := IdealDegree.trace_im_eq_zero isOriented_model hp (A := matH) hH H2
    have h3 : (0 : ℝ) < √3 := by positivity
    simp [Matrix.trace_fin_two, matH, omega] at this
    linarith
  have h1 := step hP P2 h0
  have h2 := step hH H1 h1
  have h3 := step hP P1 h2
  fin_cases t <;> fin_cases i <;> first | exact absurd hi (by decide) | assumption

/-- **The meridian is null-homotopic in the complement of the figure-eight knot.** -/
theorem exists_lift_meridian (hb : b ^ 2 = 3 * omega * (1 - b)) :
    ∃ g : Fin 11 → SL(2, ℂ), (∀ k, moebius (g k) ∈ model.Γ) ∧ ∀ k j,
      moebiusAtInfinity (g k) (points b (meridian k).1 ((meridian k).2.2.succAbove j)) =
        moebiusAtInfinity (g (k + 1))
          (points b (meridian (k + 1)).1 ((meridian (k + 1)).2.1.succAbove j)) := by
  obtain ⟨H1, H2, H3, H4⟩ := moebiusAtInfinity_matH hb
  obtain ⟨P1, P2, P3, P4⟩ := moebiusAtInfinity_matP hb
  have hT (z z' : ℂ) (h : z - omega - 2 = z') : moebiusAtInfinity matT z = z' :=
    h ▸ (moebiusAtInfinity_matT z).1
  have cT : matT ∈ model.Γ.comap moebius := ⟨[1, 1], by decide, fun p => (coord_smul p).1⟩
  have cP : matP ∈ model.Γ.comap moebius := ⟨[2, 2], by decide, fun p => (coord_smul p).2.1⟩
  have cH : matH ∈ model.Γ.comap moebius := ⟨[3, 2], by decide, fun p => (coord_smul p).2.2⟩
  have e1 (j : Fin 3) : moebiusAtInfinity matT (points b 1 ((1 : Fin 4).succAbove j)) =
      points b 3 ((1 : Fin 4).succAbove j) := by
    fin_cases j
    exacts [hT _ _ (by ring), (moebiusAtInfinity_matT 0).2, hT _ _ (by ring)]
  have e2 (j : Fin 3) : moebiusAtInfinity matT (points b 1 ((0 : Fin 4).succAbove j)) =
      points b 2 ((1 : Fin 4).succAbove j) := by
    fin_cases j
    exacts [hT _ _ (by ring), (moebiusAtInfinity_matT 0).2, hT _ _ (by ring)]
  have e3 (j : Fin 3) : moebiusAtInfinity matP (points b 2 ((2 : Fin 4).succAbove j)) =
      points b 3 ((2 : Fin 4).succAbove j) := by
    fin_cases j
    exacts [P1, P2, P3]
  have e4 (j : Fin 3) : moebiusAtInfinity (matP * matH) (points b 0 ((2 : Fin 4).succAbove j)) =
      points b 3 ((3 : Fin 4).succAbove j) := by
    rw [moebiusAtInfinity_mul]
    fin_cases j
    exacts [(congrArg _ H1).trans P1, (congrArg _ H2).trans P2, (congrArg _ H4).trans P4]
  have e5 : matT⁻¹ * matP * matT * matH = -1 * matP := by
    have ho := omega_sq
    rw [mul_assoc, mul_assoc, inv_mul_eq_iff_eq_mul, neg_one_mul, mul_neg]
    refine Subtype.ext ?_
    show matP.1 * (matT.1 * matH.1) = -(matT.1 * matP.1)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [matT, matP, matH] <;> grind
  refine ⟨![1, 1, matT⁻¹, matT⁻¹ * matP, matT⁻¹ * matP * matT, matT⁻¹ * matP * matT,
    matT⁻¹ * matP * matT, matT⁻¹ * matP * matT * matP⁻¹, matT⁻¹ * matP * matT * matH,
    matT⁻¹ * matP * matT * matH, 1], fun k => ?_, fun k j => ?_⟩
  · have h1 := (model.Γ.comap moebius).one_mem
    have h2 := inv_mem cT
    have h3 := mul_mem h2 cP
    have h4 := mul_mem h3 cT
    have h5 := mul_mem h4 (inv_mem cP)
    have h6 := mul_mem h4 cH
    fin_cases k
    exacts [h1, h1, h2, h3, h4, h4, h4, h5, h6, h6, h1]
  · have hl {g g' h : SL(2, ℂ)} {x y : OnePoint ℂ} (hx : moebiusAtInfinity h x = y)
        (hg : g = g' * h) : moebiusAtInfinity g x = moebiusAtInfinity g' y := by
      rw [hg, moebiusAtInfinity_mul, hx]
    have hr {g g' h : SL(2, ℂ)} {x y : OnePoint ℂ} (hx : moebiusAtInfinity h y = x)
        (hg : g' = g * h) : moebiusAtInfinity g x = moebiusAtInfinity g' y := (hl hx hg).symm
    fin_cases k
    · exact congrArg _ (by fin_cases j <;> rfl)
    · exact hl (e1 j) (inv_mul_cancel _).symm
    · exact hr (e3 j) rfl
    · exact hr (e2 j) rfl
    · exact congrArg _ (by fin_cases j <;> rfl)
    · exact congrArg _ (by fin_cases j <;> rfl)
    · exact hl (e3 j) (inv_mul_cancel_right _ _).symm
    · exact hr (g := matT⁻¹ * matP * matT * matP⁻¹) (g' := matT⁻¹ * matP * matT * matH) (e4 j)
        (by rw [mul_assoc _ matP⁻¹, inv_mul_cancel_left])
    · exact congrArg _ (by fin_cases j <;> rfl)
    · refine (congrArg (moebiusAtInfinity · _) e5).trans ?_
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_neg_one]
      exact (e3 j).trans (moebiusAtInfinity_one _).symm
    · exact congrArg _ (by fin_cases j <;> rfl)

/-- **Flattenings at a filled cusp.** The complement of the figure-eight knot has a degree-one ideal
triangulation with a vertex at a filled cusp and flattenings `F n`, all of them zero along the paths
in the link of the other vertex. They are admissible only for `n = 0`, where the log-parameter along
the meridian of the added solid torus vanishes, and no flattening of these shapes is strong. -/
theorem exists_flattenings : ∃ (R : DegreeOneTriangulation model.Γ)
    (F : ℤ → Fin R.gluing.numTet → Flattening),
      (∀ n, IsFlattening R.gluing R.sign R.idealization.shape (F n)) ∧
      (∀ n m (γ : Fin (m + 1) → Fin R.gluing.numTet × Fin 4 × Fin 4) a, R.gluing.IsLinkCurve γ a →
        IsParabolicFixedPoint model.Γ (R.idealization.point (γ 0).1 (a 0)) →
          linkLogParam R.gluing R.sign (F n) γ a = 0) ∧
      (∀ n, R.IsAdmissible (F n) ↔ n = 0) ∧
      ∀ F', (∀ t, (F' t).z = R.idealization.shape t) →
        ¬ IsStrongFlattening R.gluing R.sign F' := by
  obtain ⟨b, hb, hre⟩ := exists_parameter
  obtain ⟨him, -, -⟩ := shape_spec hb
  obtain ⟨h0, h1⟩ := parameter_ne hb
  obtain ⟨f, I, hI, hmem, hlim⟩ := IdealDegree.exists_idealizationData isOriented_model
    (K := octGluing) (injective_points hb) (y := edgePoint) (isGlued hb)
  have hz : ((omega + 2 - b) / b) ^ 2 = omega * ((omega + 2 - b) / b) + 1 := by
    have ho := omega_sq
    field_simp
    grind
  have hs (t : Fin 4) : (I.shape t).1 = ![((omega + 2 - b) / b)⁻¹, (omega + 2 - b) / b,
      -((omega + 2 - b) / b)⁻¹, -((omega + 2 - b) / b)] t := by
    rw [← crossRatio_points (parameter_ne hb), ← hI]
    rfl
  generalize (omega + 2 - b) / b = z at hre him hz hs
  let R : DegreeOneTriangulation model.Γ := ⟨octGluing, fun t => -octSign t,
    isOrientation_neg_octSign, f, I, by rwa [hI], by rwa [hI], ae_coveringDegree_eq_one hb I hI⟩
  let F (n : ℤ) (t : Fin 4) : Flattening :=
    ⟨I.shape t, (![0, 0, -1, 1] : Fin 4 → ℤ) t, (![2 * n, 2 * n - 1, 0, 0] : Fin 4 → ℤ) t⟩
  have hF (n : ℤ) : IsFilledFlattening z n (F n) := ⟨hs, fun _ => rfl, fun _ => rfl⟩
  have hlog : (log z).re ≠ 0 := fun h => by
    have h1 : normSq z = 1 := by
      rw [log_re] at h
      rw [normSq_eq_norm_sq, Real.eq_one_of_pos_of_log_eq_zero (norm_pos_iff.2 fun e =>
        him.ne' (by rw [e, zero_im])) h, one_pow]
    have h2 := congrArg re hz
    have h3 := congrArg im hz
    simp only [normSq_apply, sq, omega, mul_re, mul_im, add_re, add_im, one_re, one_im] at h1 h2 h3
    nlinarith
  have hpar (n : ℤ) {m : ℕ} {γ : Fin (m + 1) → Fin 4 × Fin 4 × Fin 4} {a : Fin (m + 1) → Fin 4}
      (hγ : octGluing.IsLinkCurve γ a)
      (hp : IsParabolicFixedPoint model.Γ (I.point (γ 0).1 (a 0))) :
      linkLogParam octGluing (fun t => -octSign t) (F n) γ a = 0 := by
    rw [hI] at hp
    rw [(hF n).linkLogParam_eq hz him hre hγ, (pathCoeff_spec hγ).2 (not_lt.1 fun h =>
      not_isParabolicFixedPoint_points hb (γ 0).1 h hp), map_zero]
  refine ⟨R, F, fun n => (hF n).isFlattening hz him hre, fun n m γ a => hpar n,
    fun n => ⟨fun h => ?_, ?_⟩, fun F' hF' h => ?_⟩
  · obtain ⟨g, hg, hg'⟩ := exists_lift_meridian hb
    have h1 := h.2 10 meridian _ isLinkCurve_meridian.1 (.inr ⟨g, hg, by rwa [← hI] at hg'⟩)
    have h2 := (((hF n).linkLogParam_eq hz him hre isLinkCurve_meridian.1).symm.trans h1)
    rw [isLinkCurve_meridian.2] at h2
    simpa [evalCoeff, Real.pi_ne_zero] using h2
  · rintro rfl
    refine ⟨(hF 0).isFlattening hz him hre, fun m γ a hγ h => h.elim (hpar 0 hγ) fun h => ?_⟩
    have h1 := h.re_linkLogParam hγ (F := F 0) fun _ => rfl
    have h2 := (hF 0).linkLogParam_eq hz him hre hγ
    have h3 := (pathCoeff_spec hγ).1
    generalize pathCoeff γ a = x at h2 h3
    obtain ⟨x, y, w⟩ := x
    obtain rfl : y = 0 := h3
    obtain rfl : x = 0 := by simpa [evalCoeff, hlog] using (congrArg re h2).symm.trans h1
    exact h2.trans (by simp [evalCoeff])
  · have h1 := h.2.2.1 2 _ _ isLinkCurve_longitude.1
    have h2 := (re_linkLogParam_congr isOrientation_neg_octSign (F := F') (F' := F 0) hF'
      isLinkCurve_longitude.1).symm.trans (congrArg re h1)
    rw [(hF 0).linkLogParam_eq hz him hre isLinkCurve_longitude.1, isLinkCurve_longitude.2] at h2
    simp [evalCoeff, hlog] at h2

end FurtherNotions.FigureEightFilling

end
