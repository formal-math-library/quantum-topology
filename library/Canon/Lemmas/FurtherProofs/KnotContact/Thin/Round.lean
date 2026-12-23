/-
The symmetries of the round thin knot.
-/
import Canon.Lemmas.KnotContact.PlanarSeifert
import Canon.Lemmas.FurtherProofs.KnotContact.Symmetry.TurnCounts

/-!
# The round thin knot

One strand with small waves in the plane closes up to a plane curve, whose short axes are its
chords of degree one.  The reflections in the plane of the curve and in the vertical plane of a
short axis are symmetries of the knot that fix this axis.

## Main results

* `KnotContact.exists_reflection`: reflections as symmetries of a knot.
* `KnotContact.Thin.IsKnot.exists_symmetries`: the symmetries of the round thin knot.
-/

open Set Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KnotContact

/-- A reflection in a plane that carries a knot to itself is a symmetry of it. -/
theorem exists_reflection {K : SpaceKnot} {v : Space} (hv : ‖v‖ = 1) {p : ℝˣ} (hp : p * p = 1)
    {q : ℝ} (h : ∀ s, K 0 s - (2 * ⟪v, K 0 s⟫) • v = K 0 (p * s + q)) :
    ∃ σ : KnotSymmetry K, σ.slope = p ∧ σ.shift = q ∧ σ.sign = -1 ∧
      ∀ w, σ.map w = w - (2 * ⟪v, w⟫) • v := by
  have hr (w : Space) : (ℝ ∙ v)ᗮ.reflection w = w - (2 * ⟪v, w⟫) • v := by
    rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    simp [hv]
    module
  refine ⟨⟨(ℝ ∙ v)ᗮ.reflection, -1, by simp, fun a b => ?_, p, hp, q, fun s => ?_⟩, rfl, rfl, rfl,
    hr⟩
  · have h2 : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      have := real_inner_self_eq_norm_sq v
      rw [hv, PiLp.inner_apply, Fin.sum_univ_three] at this
      simpa using this
    rw [hr, hr, hr]
    ext i
    fin_cases i
    · simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-2 * (a 1 * b 2 - a 2 * b 1)) * h2
    · simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-2 * (a 2 * b 0 - a 0 * b 2)) * h2
    · simp [cross, crossProduct, PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-2 * (a 0 * b 1 - a 1 * b 0)) * h2
  · rw [hr, h]

/-- A symmetry of a knot on the torus of its unit conormal lift. -/
theorem KnotIsometry.map_cross_unitTangent {K : SpaceKnot} (σ : KnotSymmetry K) (s : ℝ)
    (w : Space) : σ.map (cross (unitTangent K s) w) =
      (σ.sign * σ.slope : ℝ) •
        cross (unitTangent K (σ.slope * s + σ.shift)) (σ.map w) := by
  have hs (u : ℝˣ) (hu : u * u = 1) : (u : ℝ) * u = 1 := by
    rw [← Units.val_mul, hu, Units.val_one]
  have h1 : ‖deriv (K 0) (σ.slope * s + σ.shift)‖ = ‖deriv (K 0) s‖ := by
    have h2 : |(σ.slope : ℝ)| = 1 := by
      obtain h | h := mul_self_eq_one_iff.1 (hs _ σ.slope_mul_self) <;> simp [h]
    rw [← σ.map.norm_map (deriv (K 0) s), σ.map_deriv, norm_smul, Real.norm_eq_abs, h2, one_mul]
  have h2 : σ.map (unitTangent K s) = (σ.slope : ℝ) • unitTangent K (σ.slope * s + σ.shift) := by
    rw [unitTangent, unitTangent, map_smul, σ.map_deriv, h1, smul_comm]
  have h3 (v w : Space) (a : ℝ) : cross (a • v) w = a • cross v w := by
    simp [cross]
  have h4 := σ.map_cross (unitTangent K s) w
  rw [h2, h3] at h4
  rw [mul_smul, h4, Units.smul_def, smul_smul, hs _ σ.sign_mul_self, one_smul]

namespace Thin

variable {m : ℕ} {b : ℝ}

theorem ripple_one (m : ℕ) (b : ℝ) :
    ripple (n := 1) m 0 b (fun _ _ => 1) = fun _ θ => b / m * Real.cos (2 * m * θ) + 1 := by
  funext i θ
  simp [ripple]

/-- One strand with small waves is sliced. -/
theorem isSliced_ripple_one (hm : 0 < m) (hb : 0 < b) (hbm : b < m) :
    IsSliced m 1 (ripple (n := 1) m 0 b fun _ _ => 1) fun _ _ => 0 := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have hd (i : Fin 1) (θ : ℝ) : HasDerivAt (ripple (n := 1) m 0 b (fun _ _ => 1) i)
      (Real.sin (2 * m * θ) * (-2 * b)) θ := by
    simpa using hasDerivAt_ripple (i := i) hm 0 b (f := fun _ _ => 1) (differentiable_const _) θ
  have h1 : b / m < 1 := (div_lt_one hm').2 hbm
  refine { contDiff_r := fun i => ?_, contDiff_z := fun _ => contDiff_const, pos := fun i θ => ?_,
           inj := fun _ _ _ _ _ => Subsingleton.elim _ _, shift_r := fun i θ => ?_,
           shift_z := fun _ _ => rfl, deriv_r := fun i θ hθ => by simp [(hd i θ).deriv, hθ],
           deriv_z := fun _ _ _ => deriv_const _ _,
           general := fun θ _ => ⟨Function.injective_of_subsingleton _,
             fun i j _ hij => (hij (Subsingleton.elim _ _)).elim⟩,
           distance := fun i j hij => (hij (Subsingleton.elim _ _)).elim, width := fun i j => ?_ }
  · rw [ripple_one]
    fun_prop
  · rw [ripple_one]
    nlinarith [Real.neg_one_le_cos (2 * m * θ), div_pos hb hm']
  · simp only [ripple_one, add_two_pi, cos_two_mul_add_pi]
  · refine isWave_of_hasDerivAt hm (g := fun _ => -4 * b) (fun θ => ?_) (differentiable_const _)
      fun _ => by linarith
    refine ((hd i θ).fun_add ((hd j _).comp_add_const θ Real.pi)).congr_deriv ?_
    rw [sin_two_mul_add_pi]
    ring

/-- **The round thin knot.** One strand with small waves in the plane has a reflection for each of
the two angles on its conormal torus that fixes a given short axis.  The ends of the axis are half a
turn apart in both angles. -/
theorem IsKnot.exists_symmetries {m : ℕ} (hm : 0 < m) {b : ℝ} (hb : 0 < b) (hbm : b < m) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ K : SpaceKnot,
      IsKnot (n := 1) (ripple m 0 b fun _ _ => 1) (fun _ _ => 0) ε K →
        ∃ N : ℝ → Space, IsSeifertNormal K N ∧ ∀ c : ReebChord K, c.degree = 1 →
          (∃ a : ℝ, c.start.1 = a • c.start.2) ∧
          (∃ a > 0, deriv (K 0) (parameter K c.finish.1) =
            -((a : ℝ) • deriv (K 0) (parameter K c.start.1))) ∧
          ∀ l : Fin 2, (∀ path : FramedPath K N c, ∃ q : ℤ,
            path.jump l.castSucc = (2 * q + 1) * Real.pi) ∧
              ∃ σ : KnotSymmetry K, σ.chord c = c ∧ σ.Reverses N l := by
  have hm' : (0 : ℝ) < m := Nat.cast_pos.2 hm
  have h1 : b / m < 1 := (div_lt_one hm').2 hbm
  have h0 : 0 < b / m := div_pos hb hm'
  have hsl := isSliced_ripple_one hm hb hbm
  filter_upwards [self_mem_nhdsWithin, hsl.exists_chords hm
    fun i j => Subsingleton.elim i j ▸ .rfl] with ε (hε : 0 < ε) hC K hK
  obtain ⟨-, -, e, he⟩ := hC K hK
  let N : ℝ → Space := fun _ => !₂[0, 0, 1]
  set R : ℝ → ℝ := fun t => 1 + ε * (b / m * Real.cos (2 * m * t) + 1)
  have hp (i : Fin 1) (t : ℝ) : point (ripple m 0 b fun _ _ => 1) (fun _ _ => 0) ε i t =
      R t • !₂[Real.cos t, Real.sin t, 0] := by
    ext j
    fin_cases j <;> simp [point, Braid.ClosedBraid.cyl, ripple_one, R]
  have hKp : ∃ i : Fin 1, K 0 = point (ripple m 0 b fun _ _ => 1) (fun _ _ => 0) ε i := by
    obtain ⟨i, hi⟩ := hK
    exact ⟨i, funext fun t => by simpa using hi t⟩
  have hK0 (t : ℝ) : K 0 t = R t • !₂[Real.cos t, Real.sin t, 0] := by
    obtain ⟨i, hi⟩ := hKp
    rw [hi, hp]
  have hR (t : ℝ) : R (t + Real.pi) = R t := by simp only [R, cos_two_mul_add_pi]
  have hRp (t : ℝ) : 0 < R t := by
    have : 0 < b / m * Real.cos (2 * m * t) + 1 := by
      nlinarith [Real.neg_one_le_cos (2 * m * t)]
    positivity
  have hKpi (t : ℝ) : K 0 (t + Real.pi) = -K 0 t := by
    rw [hK0, hK0, hR, ← smul_neg]
    congr 1
    ext j
    fin_cases j <;> simp
  have hN : IsSeifertNormal K N := isSeifertNormal_of_horizontal fun t => by simp [hK0]
  have hlong (c : ReebChord K) (hc : c.degree = 1) : ∃ t, c.length = 2 * R t ∧ c.start = (K 0 t,
      -!₂[Real.cos t, Real.sin t, 0]) ∧ Real.cos (2 * m * t) = -1 := by
    obtain ⟨x, rfl⟩ := e.surjective c
    obtain ⟨h2, h3, h4⟩ := he x
    cases x with
    | short k p => exact (p.2 (Subsingleton.elim _ _)).elim
    | long k i j =>
      set t := k * (Real.pi / (2 * m))
      generalize e (.long k i j) = c at h2 h3 h4 hc
      have h5 : c.start.1 = K 0 t := by rw [h2, ChordName.start, hp, hK0]
      have h6 : c.finish.1 = -K 0 t := by rw [h3, ChordName.finish, hp, ← hKpi, hK0]
      have h7 : c.length • c.start.2 = (2 * R t) • -!₂[Real.cos t, Real.sin t, 0] := by
        have : c.start.1 + c.length • c.start.2 = -K 0 t := h6
        rw [h5, ← eq_sub_iff_add_eq', hK0] at this
        rw [this]
        module
      have h8 : c.length = 2 * R t := by
        obtain ⟨-, -, hn, -⟩ := c.start_mem
        have := congrArg norm h7
        rw [norm_smul, norm_smul, hn, norm_neg, norm_vec_eq_one (by
          linear_combination Real.sin_sq_add_cos_sq t), Real.norm_of_nonneg c.length_pos.le,
          Real.norm_of_nonneg (by linarith [hRp t])] at this
        linarith
      refine ⟨t, h8, Prod.ext h5 ?_, ?_⟩
      · rw [← h8] at h7
        exact smul_right_injective Space c.length_pos.ne' h7
      · rw [h4, ChordName.degree] at hc
        rw [angle_mul hm, Real.cos_nat_mul_pi]
        refine (Nat.not_even_iff_odd.1 fun hk => ?_).neg_one_pow
        simp [hk] at hc
  refine ⟨N, hN, fun c hc => ?_⟩
  obtain ⟨t, hl, hs, ht⟩ := hlong c hc
  have ht' : Real.sin (2 * m * t) = 0 := by
    have := Real.sin_sq_add_cos_sq (2 * m * t)
    rw [ht] at this
    nlinarith
  have hf : c.finish.1 = K 0 (t + Real.pi) := by
    rw [hKpi, ReebChord.finish, reebFlow, hs, hl, hK0]
    module
  have hTpi (s : ℝ) : unitTangent K (s + Real.pi) = -unitTangent K s := by
    rw [unitTangent, unitTangent, ← deriv_comp_add_const, funext hKpi, deriv.fun_neg, norm_neg,
      smul_neg]
  have hT : unitTangent K t = !₂[-Real.sin t, Real.cos t, 0] := by
    obtain ⟨i, hi⟩ := hKp
    have h2 : deriv (K 0) t = R t • !₂[-Real.sin t, Real.cos t, 0] := by
      rw [hi, (hasDerivAt_point hsl.toIsConfLoop ε i t).deriv, hsl.deriv_r i t ht', ripple_one]
      ext j
      fin_cases j <;> simp [R]
    rw [unitTangent, h2, norm_smul, norm_vec_eq_one (by
      linear_combination Real.sin_sq_add_cos_sq t), mul_one, Real.norm_of_nonneg (hRp t).le,
      inv_smul_smul₀ (hRp t).ne']
  have hstart : c.start = torusPoint K N t (-(Real.pi / 2)) := by
    rw [hs, torusPoint, hT]
    refine Prod.ext rfl ?_
    ext j
    fin_cases j <;> simp [N, cross, crossProduct]
  have hfinish : c.finish = torusPoint K N (t + Real.pi) (Real.pi / 2) := by
    rw [torusPoint, hTpi, hT]
    refine Prod.ext hf ((congrArg Prod.snd hs).trans ?_)
    ext j
    fin_cases j <;> simp [N, cross, crossProduct]
  refine ⟨⟨-R t, by rw [hs, hK0, smul_neg, neg_smul, neg_neg]⟩, ⟨1, one_pos, ?_⟩,
    fun l => ⟨fun path => ?_, ?_⟩⟩
  · rw [hf, hs, (deriv_parameter K _).1, (deriv_parameter K _).1, one_smul,
      ← deriv_comp_add_const, funext hKpi, deriv.fun_neg]
  · obtain ⟨a, ha⟩ := (exists_int_torusPoint hN (a := path.startAngles) (b := ![t, -(Real.pi / 2)])
      (path.torusPoint_start.trans hstart)).2 l
    obtain ⟨b, hb⟩ := (exists_int_torusPoint hN (a := path.finishAngles)
      (b := ![t + Real.pi, Real.pi / 2]) (path.torusPoint_finish.trans hfinish)).2 l
    refine ⟨a - b - 1, ?_⟩
    have h2 : path.jump l.castSucc = path.startAngles l - path.finishAngles l := by
      fin_cases l <;> rfl
    rw [h2]
    push_cast
    fin_cases l <;> simp at ha hb ⊢ <;> linarith
  have hs1 (s : ℝ) : K 0 s - (2 * ⟪N 0, K 0 s⟫) • N 0 = K 0 ((1 : ℝˣ) * s + 0) := by
    simp [N, hK0, PiLp.inner_apply, Fin.sum_univ_three]
  have hs2 (s : ℝ) : K 0 s - (2 * ⟪!₂[-Real.sin t, Real.cos t, 0], K 0 s⟫) •
      !₂[-Real.sin t, Real.cos t, 0] = K 0 ((-1 : ℝˣ) * s + 2 * t) := by
    have h2 : R (-s + 2 * t) = R s := by
      have : 2 * m * (-s + 2 * t) = 2 * (2 * m * t) - 2 * m * s := by ring
      simp only [R]
      rw [this, Real.cos_sub, Real.cos_two_mul, Real.sin_two_mul, ht, ht']
      ring_nf
    have h3 := Real.sin_sq_add_cos_sq t
    have h4 : -s + 2 * t = 2 * t - s := by ring
    rw [hK0, Units.val_neg, Units.val_one, neg_one_mul, hK0, h2, h4, Real.cos_sub, Real.sin_sub,
      Real.cos_two_mul, Real.sin_two_mul]
    ext j
    fin_cases j
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
      linear_combination (-2 * R s * Real.cos s) * h3
    · simp [PiLp.inner_apply, Fin.sum_univ_three]
      ring
    · simp
  obtain ⟨σ, hσ1, hσ2, hσ3, hσ⟩ := exists_reflection (hN.norm_eq_one 0) (one_mul 1) hs1
  obtain ⟨τ, hτ1, hτ2, hτ3, hτ⟩ := exists_reflection (norm_vec_eq_one (by
    linear_combination Real.sin_sq_add_cos_sq t)) (by simp) hs2
  fin_cases l
  · refine ⟨τ, ReebChord.ext ?_ rfl, ![2 * t, 0], fun v => Prod.ext ?_ ?_⟩
    · have h2 : ⟪(!₂[-Real.sin t, Real.cos t, 0] : Space), !₂[Real.cos t, Real.sin t, 0]⟫ = 0 := by
        simp [PiLp.inner_apply, Fin.sum_univ_three, mul_comm]
      change τ.lift c.start = c.start
      rw [hs, hK0]
      refine Prod.ext ((hτ _).trans ?_) ((hτ _).trans ?_) <;>
        simp [inner_smul_right, h2]
    · refine (τ.map_knot (v 0)).trans ?_
      simp [torusPoint, hτ1, hτ2]
    · have h2 : τ.map (N (v 0)) = N (v 0) := by
        rw [hτ]
        simp [N, PiLp.inner_apply, Fin.sum_univ_three]
      change τ.map (Real.cos (v 1) • N (v 0) + Real.sin (v 1) •
        cross (unitTangent K (v 0)) (N (v 0))) = _
      rw [map_add, map_smul, map_smul, τ.map_cross_unitTangent, h2, hτ1, hτ2, hτ3]
      simp [torusPoint, N]
  · refine ⟨σ, ReebChord.ext ?_ rfl, ![0, Real.pi], fun v => Prod.ext ?_ ?_⟩
    · change σ.lift c.start = c.start
      rw [hs, hK0]
      refine Prod.ext ((hσ _).trans ?_) ((hσ _).trans ?_) <;>
        simp [N, PiLp.inner_apply, Fin.sum_univ_three]
    · refine (σ.map_knot (v 0)).trans ?_
      simp [torusPoint, hσ1, hσ2]
    · have h2 : σ.map (N (v 0)) = -N (v 0) := by
        change σ.map (N 0) = -N 0
        rw [hσ, real_inner_self_eq_norm_sq, hN.norm_eq_one 0]
        module
      have h3 (v w : Space) : cross v (-w) = -cross v w :=
        congrArg (WithLp.toLp 2) (map_neg (crossProduct v.ofLp) w.ofLp)
      change σ.map (Real.cos (v 1) • N (v 0) + Real.sin (v 1) •
        cross (unitTangent K (v 0)) (N (v 0))) = _
      rw [map_add, map_smul, map_smul, σ.map_cross_unitTangent, h2, h3, hσ1, hσ2, hσ3]
      simp [torusPoint, Real.cos_add, Real.sin_add, N]

end Thin

end KnotContact

end
