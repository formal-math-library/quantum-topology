/-
The value of Milnor's invariant of length two on two strings, one of them straight.
-/
import Canon.Lemmas.Knot.DiscStringLink.Smooth
import Canon.Lemmas.Knot.DiscStringLink.FromTop
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.LinkHomotopy.Milnor.Classify
import Canon.Lemmas.LinkHomotopy.Plane.Straight
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The invariant of length two as a winding number

For two strings over `0` and `1 / 2`, the first straight, and the segments from the point `i` of
the circle, the invariant of the first string in the longitude of the second is the number of
turns of the second string around the first.

## Main results

* `DiscStringLink.eq_turns_of_isMilnorInvariant`: the value is the number of turns.
-/

open Set unitInterval LinkHomotopy LinkHomotopy.Plane

noncomputable section

namespace DiscStringLink

/-- The direction of a nonzero number, as a point of the circle. -/
def direction : C({z : ℂ // z ≠ 0}, Circle) where
  toFun z := ⟨(z.1 : ℂ) / (‖z.1‖ : ℝ), mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 z.2)])⟩
  continuous_toFun := Continuous.subtype_mk (continuous_subtype_val.div
    (Complex.continuous_ofReal.comp continuous_subtype_val.norm)
    fun z => Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 z.2)) _

/-- The direction of a positive multiple of `exp (i θ)` is `exp (i θ)`. -/
theorem direction_eq {z : {z : ℂ // z ≠ 0}} {ρ θ : ℝ} (hρ : 0 < ρ)
    (h : z.1 = (ρ : ℂ) * Circle.exp θ) : direction z = Circle.exp θ := by
  refine Subtype.ext ?_
  change (z.1 : ℂ) / ((‖z.1‖ : ℝ) : ℂ) = (Circle.exp θ : ℂ)
  rw [h, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ,
    mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.2 hρ.ne')]

/-- The direction of any nonzero number is given by its argument. -/
theorem direction_eq_exp_arg (z : {z : ℂ // z ≠ 0}) :
    direction z = Circle.exp (Complex.arg z.1) :=
  direction_eq (norm_pos_iff.2 z.2) (by rw [Circle.coe_exp, Complex.norm_mul_exp_arg_mul_I])

/-- The number of turns that a map to the circle sees in a class of loops. -/
def turnsHom {S : Type*} [TopologicalSpace S] (g : C(S, Circle)) (x : S) :
    (FundamentalGroup S x)ᵐᵒᵖ →* Multiplicative ℤ where
  toFun c := Circle.fundamentalGroupEquiv (g x) (FundamentalGroup.map g x c.unop)
  map_one' := by rw [MulOpposite.unop_one, map_one, map_one]
  map_mul' c d := by rw [MulOpposite.unop_mul, map_mul, map_mul, mul_comm]

/-- The turns of a loop are read off from a lift. -/
theorem turnsHom_eq {S : Type*} [TopologicalSpace S] (g : C(S, Circle)) {x : S} (l : Path x x)
    (Γ : C(I, ℝ)) (hΓ : ∀ t, Circle.exp (Γ t) = g (l t)) {k : ℤ}
    (hk : Γ 1 = Γ 0 + k * (2 * Real.pi)) :
    turnsHom g x (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) =
      Multiplicative.ofAdd k :=
  (Circle.fundamentalGroupEquiv_apply_eq_iff (l.map g.continuous) Γ hΓ k).2 hk

/-- A homomorphism to a commutative group is constant on cosets of the higher terms of the lower
central series. -/
theorem eq_of_mem_lowerCentralSeries {G A : Type*} [Group G] [CommGroup A] (f : G →* A) {a b : G}
    {N : ℕ} (h : a⁻¹ * b ∈ (⊤ : Subgroup G).lowerCentralSeries (N + 1)) : f a = f b := by
  have h1 := Subgroup.lowerCentralSeries_antitone (⊤ : Subgroup G) (Nat.le_add_left 1 N) h
  rw [Subgroup.top_lowerCentralSeries_one] at h1
  have h2 : f (a⁻¹ * b) = 1 := Abelianization.commutator_subset_ker f h1
  rwa [map_mul, map_inv, inv_mul_eq_one] at h2

/-- The coefficient of one letter in the Magnus expansion is the exponent sum of this letter. -/
theorem magnusSubwordCoeff_singleton {X : Type*} [DecidableEq X] (i : X) (w : FreeGroup X) :
    Multiplicative.ofAdd (FreeGroup.magnusSubwordCoeff [i] w) =
      FreeGroup.lift (fun x => Multiplicative.ofAdd (if x = i then (1 : ℤ) else 0)) w := by
  let f : FreeGroup X →* Multiplicative ℤ :=
    { toFun := fun w => Multiplicative.ofAdd (FreeGroup.magnusSubwordCoeff [i] w)
      map_one' := by rw [FreeGroup.magnusCoeff_one (by simp)]; rfl
      map_mul' := fun a b => by
        rw [FreeGroup.magnusCoeff_mul, ← ofAdd_add]
        simp [Finset.sum_range_succ, FreeGroup.magnusCoeff_nil, add_comm] }
  have : f = FreeGroup.lift fun x => Multiplicative.ofAdd (if x = i then (1 : ℤ) else 0) := by
    refine FreeGroup.ext_hom _ _ fun x => ?_
    rw [FreeGroup.lift_apply_of]
    show Multiplicative.ofAdd (FreeGroup.magnusSubwordCoeff [i] (FreeGroup.of x)) = _
    simp [FreeGroup.magnusCoeff_of, eq_comm]
  exact DFunLike.congr_fun this w

/-- For two strings, the first straight, and the segments from `i`, the invariant of the first
string in the longitude of the second is the number of turns of the second around the first. -/
theorem eq_turns_of_isMilnorInvariant {γ : DiscStringLink twistPts} (h0 : γ.IsStraight 0)
    {θ : ℝ → ℝ} (hθ : Continuous θ) (hθ0 : θ 0 = 0) {k : ℤ} (hθ1 : θ 1 = k * (2 * Real.pi))
    (hγ : ∀ s ∈ Icc (0 : ℝ) 1, ∃ ρ : ℝ, 0 < ρ ∧ (γ.curve 1 s).1 = (ρ : ℂ) * Circle.exp (θ s))
    {b : puncturedDisc (centres twistPts)} (hb : (b : ℂ) = Complex.I) {μ : ℤ}
    (h : IsMilnorInvariant (centres twistPts) b
      (fun j => straightArc Complex.I (centres twistPts j)) γ.curve [0] 1 μ) :
    μ = k := by
  obtain ⟨b, hbm⟩ := b
  obtain rfl : b = Complex.I := hb
  have ha := isArcSystem_fromTop
  have hp : ∀ i, ‖centres twistPts i‖ < 1 := fun i => mem_ball_zero_iff.1 (twistPts i).2
  have hL := isSmoothStringLink_curve γ
  obtain ⟨e, he⟩ := exists_isMeridianHom (bs := ⟨Complex.I, hbm⟩) ha
  obtain ⟨w, δ, hδ, hw, ⟨T, x, l, ω, hT, hl, hω, hmem⟩, hcoeff⟩ :=
    exists_word_of_isMilnorInvariant (by simp) ha he hL hp h
  rw [← hcoeff]
  have hp0 : centres twistPts 0 = 0 := twistPts_zero
  have hp1 : centres twistPts 1 = 1 / 2 := twistPts_one
  -- turns around the first string, in the punctured disc and in the cylinder
  have hne : ∀ z : puncturedDisc (centres twistPts), (z : ℂ) ≠ 0 := fun z h =>
    z.2.2 ⟨0, hp0.trans h.symm⟩
  let g : C(puncturedDisc (centres twistPts), Circle) :=
    direction.comp ⟨fun z => ⟨z, hne z⟩, continuous_subtype_val.subtype_mk _⟩
  have hTne : ∀ z : T, (z : ℂ × ℝ).1 ≠ 0 := fun z hz => by
    refine (hT z.2).2 (mem_iUnion₂.2 ⟨0, by simp, ?_⟩)
    rw [Config.range_eq_segment_of_fst _ (i := 0) fun t => h0 t, hp0]
    have hz2 := (hT z.2).1.2
    exact ⟨1 - (z : ℂ × ℝ).2, (z : ℂ × ℝ).2, by linarith [hz2.2], hz2.1, by ring,
      Prod.ext (by simp [hz]) (by simp)⟩
  let G : C(T, Circle) :=
    direction.comp ⟨fun z => ⟨(z : ℂ × ℝ).1, hTne z⟩,
      (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  have htop : Complex.I = ((1 : ℝ) : ℂ) * (Circle.exp (Real.pi / 2) : ℂ) := by
    rw [Complex.ofReal_one, one_mul, Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat,
      Complex.exp_pi_div_two_mul_I]
  -- the meridians
  obtain ⟨τ, hτ⟩ : ∃ τ : Fin 2 → I, ∀ j, IsMeridianAt (centres twistPts)
      (straightArc Complex.I (centres twistPts j)) j (τ j) :=
    Classical.skolem.1 fun j => exists_isMeridianAt ha j
  have hme := (isMeridianHom_iff ha hτ).1 he
  have harcI : ∀ (j : Fin 2) (s : I), s ≤ τ j →
      0 < (straightArc Complex.I (centres twistPts j) s).im := fun j s hs => by
    have h1 : (τ j : ℝ) < 1 :=
      lt_of_le_of_ne (τ j).2.2 fun e => (hτ j).ne_one ha (Subtype.ext e)
    have h2 : (s : ℝ) < 1 := (show (s : ℝ) ≤ τ j from hs).trans_lt h1
    fin_cases j <;> simp [straightArc_apply, centres, twistPts_zero, twistPts_one] <;> exact h2
  have h1 : turnsHom g _ (e (FreeGroup.of 1)) = Multiplicative.ofAdd 0 := by
    have hslit : ∀ t : I, meridianPath (straightArc Complex.I (centres twistPts 1))
        (centres twistPts 1) (τ 1) (ha.2.1 1).1 t ∈ Complex.slitPlane := fun t => by
      refine meridianCurve_mem (fun s hs => Complex.mem_slitPlane_iff.2
        (Or.inr (harcI 1 s hs).ne')) (fun z hz => Complex.mem_slitPlane_iff.2 (Or.inl ?_)) t.2
      have hr := (hτ 1).2.2.1 0 (by decide)
      rw [Metric.mem_closedBall, not_le, hp0, hp1, dist_comm, dist_zero_right] at hr
      rw [mem_sphere_iff_norm, hp1] at hz
      have h3 := neg_le_of_abs_le (Complex.abs_re_le_norm (z - 1 / 2))
      norm_num at hr h3 hz ⊢
      linarith
    rw [hme 1]
    refine turnsHom_eq g _ ⟨fun t => Complex.arg (meridianPath _ _ (τ 1) (ha.2.1 1).1 t),
      continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (hslit t)).comp
        (Path.continuous _).continuousAt⟩ (fun t => ?_) ?_
    · show Circle.exp _ = direction ⟨_, _⟩
      rw [direction_eq_exp_arg]
      rfl
    · simp
  have h0' : turnsHom g _ (e (FreeGroup.of 0)) = Multiplicative.ofAdd 1 := by
    let φ : I → ℝ := fun t =>
      Real.pi / 2 + 2 * Real.pi * max 0 (min 1 (3 * (t : ℝ) - 1))
    have hφ : Continuous φ := by fun_prop
    rw [hme 0]
    refine turnsHom_eq g _ ⟨φ, hφ⟩ (fun t => Eq.symm ?_) ?_
    · have hτ1 : (τ 0 : ℝ) < 1 :=
        lt_of_le_of_ne (τ 0).2.2 fun e => (hτ 0).ne_one ha (Subtype.ext e)
      have harc : ∀ s : I, straightArc Complex.I (centres twistPts 0) s =
          ((1 - (s : ℝ) : ℝ) : ℂ) * (Circle.exp (Real.pi / 2) : ℂ) := fun s => by
        rw [straightArc_apply, hp0, htop, Complex.real_smul]
        push_cast
        ring
      have hproj : ∀ x : ℝ, 0 ≤ x → x ≤ 1 →
          ((projIcc 0 1 zero_le_one (x * τ 0) : I) : ℝ) < 1 := fun x hx hx1 => by
        rw [projIcc_of_mem _ ⟨mul_nonneg hx (τ 0).2.1, mul_le_one₀ hx1 (τ 0).2.1 (τ 0).2.2⟩]
        exact (mul_le_of_le_one_left (τ 0).2.1 hx1).trans_lt hτ1
      have key : ∃ ρ : ℝ, 0 < ρ ∧ meridianCurve (straightArc Complex.I (centres twistPts 0))
          (centres twistPts 0) (τ 0) t = (ρ : ℂ) * Circle.exp (φ t) := by
        unfold meridianCurve
        split_ifs with u v
        · refine ⟨_, sub_pos.2 (hproj (3 * t) (by linarith [t.2.1]) (by linarith)), ?_⟩
          rw [harc]
          simp [φ, max_eq_left ((min_le_right _ _).trans (by linarith : 3 * (t : ℝ) - 1 ≤ 0))]
        · refine ⟨1 - (τ 0 : ℝ), sub_pos.2 hτ1, ?_⟩
          rw [harc, hp0]
          simp only [φ, min_eq_right (by linarith : 3 * (t : ℝ) - 1 ≤ 1),
            max_eq_right (by linarith : 0 ≤ 3 * (t : ℝ) - 1), Circle.exp_add, Circle.coe_mul]
          ring
        · refine ⟨_, sub_pos.2 (hproj (3 * (1 - t)) (by linarith [t.2.2]) (by linarith)), ?_⟩
          rw [harc]
          simp [φ, min_eq_left (by linarith : (1 : ℝ) ≤ 3 * (t : ℝ) - 1), Circle.exp_add,
            Circle.exp_two_pi]
      obtain ⟨ρ, hρ, hz⟩ := key
      exact direction_eq hρ hz
    · simp [φ]
      norm_num
  -- the exponent sum
  have hexp : ∀ v, turnsHom g _ (e v) =
      FreeGroup.lift (fun x => Multiplicative.ofAdd (if x = 0 then (1 : ℤ) else 0)) v :=
    DFunLike.congr_fun (show (turnsHom g _).comp e = _ from FreeGroup.ext_hom _ _ fun j => by
      fin_cases j
      · simpa using h0'
      · simpa using h1)
  have hωl : turnsHom G x (MulOpposite.op (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ω))) =
      turnsHom G x (MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) :=
    eq_of_mem_lowerCentralSeries (turnsHom G x) (N := 0) hmem
  -- the bottom loop turns as the word
  have hbottom : turnsHom G x (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ω))) = turnsHom g _ (e w) := by
    let c := (δ.subtypeMk hδ).map g.continuous
    obtain ⟨Δ, hΔ', -⟩ := Circle.isCoveringMap_exp.exists_path_lifts c.toContinuousMap
      (Complex.arg (c 0 : ℂ)) (by simp [Circle.exp_arg])
    have hΔ : ∀ t, Circle.exp (Δ t) = c t := fun t => congrFun hΔ' t
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 ((hΔ 1).trans (c.target.trans
      (c.source.symm.trans (hΔ 0).symm)))
    rw [hw]
    refine (turnsHom_eq G ω Δ (fun t => (hΔ t).trans ?_) hm).trans
      (turnsHom_eq g (δ.subtypeMk hδ) Δ hΔ hm).symm
    show g _ = G _
    exact congrArg direction (Subtype.ext (congrArg Prod.fst (hω t)).symm)
  -- the longitude turns as the string
  have hlong : turnsHom G x (MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk l))) = Multiplicative.ofAdd k := by
    have harg : ∀ t : I, straightArc Complex.I (centres twistPts 1) t ∈ Complex.slitPlane := fun t =>
      Complex.mem_slitPlane_iff.2 (by
        rcases eq_or_lt_of_le t.2.2 with h1 | h1
        · refine Or.inl ?_
          norm_num [straightArc_apply, hp1, h1]
        · refine Or.inr (ne_of_gt ?_)
          simp [straightArc_apply, hp1]
          exact h1)
    let A : C(I, ℝ) := ⟨fun t => Complex.arg (straightArc Complex.I (centres twistPts 1) t),
      continuous_iff_continuousAt.2 fun t => (Complex.continuousAt_arg (harg t)).comp
        (straightArc _ _).continuous.continuousAt⟩
    have hA0 : A 0 = Real.pi / 2 := by
      show Complex.arg (straightArc Complex.I (centres twistPts 1) 0) = _
      simp [straightArc_apply, Complex.arg_I]
    have hA1 : A 1 = 0 := by
      show Complex.arg (straightArc Complex.I (centres twistPts 1) 1) = _
      rw [straightArc_apply, hp1]
      simp [Complex.arg_eq_zero_iff_zero_le]
      norm_num [Complex.le_def]
    let P1 : Path (Real.pi / 2) 0 := ⟨A, hA0, hA1⟩
    let P2 : Path 0 ((k : ℝ) * (2 * Real.pi)) :=
      ⟨⟨fun t => θ t, hθ.comp continuous_subtype_val⟩, hθ0, hθ1⟩
    let P3 : Path ((k : ℝ) * (2 * Real.pi)) (Real.pi / 2 + k * (2 * Real.pi)) :=
      (P1.symm.map (continuous_id.add continuous_const :
        Continuous fun y : ℝ => y + (k : ℝ) * (2 * Real.pi))).cast (zero_add _).symm rfl
    let Γ := (P1.trans P2).trans (P3.trans (Path.refl _))
    refine turnsHom_eq G l Γ.toContinuousMap (fun t => Eq.symm ?_) ?_
    · have hG : ∀ (z : T) (y : ℝ), (∃ ρ : ℝ, 0 < ρ ∧ (z : ℂ × ℝ).1 = (ρ : ℂ) * Circle.exp y) →
          G z = Circle.exp y := fun z y ⟨ρ, hρ, hz⟩ => direction_eq hρ hz
      have hval : ∀ s : I, ∃ ρ : ℝ, 0 < ρ ∧
          straightArc Complex.I (centres twistPts 1) s = (ρ : ℂ) * Circle.exp (A s) := fun s =>
        ⟨_, norm_pos_iff.2 (Complex.slitPlane_ne_zero (harg s)),
          (Complex.norm_mul_exp_arg_mul_I _).symm⟩
      refine hG _ _ ?_
      rw [hl]
      show ∃ ρ : ℝ, 0 < ρ ∧ (((levelPath 0 (arcPath ha 1)).trans _).trans _ t).1 =
        (ρ : ℂ) * Circle.exp (Γ t)
      simp only [Γ, Path.trans_apply]
      split_ifs
      · exact hval _
      · exact hγ _ (Subtype.prop _)
      · obtain ⟨ρ, hρ, hz⟩ := hval (σ _)
        refine ⟨ρ, hρ, hz.trans ?_⟩
        show _ = (ρ : ℂ) * Circle.exp (A (σ _) + (k : ℝ) * (2 * Real.pi))
        rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]
      · refine ⟨1, one_pos, ?_⟩
        rw [Path.refl_apply, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, ← htop]
        simp [Path.segment, AffineMap.lineMap_apply_module]
        ring
    · show Γ 1 = Γ 0 + _
      rw [Γ.source, Γ.target]
  have := (magnusSubwordCoeff_singleton (0 : Fin 2) w).trans
    ((hexp w).symm.trans (hbottom.symm.trans (hωl.trans hlong)))
  exact congrArg Multiplicative.toAdd this

end DiscStringLink

end
