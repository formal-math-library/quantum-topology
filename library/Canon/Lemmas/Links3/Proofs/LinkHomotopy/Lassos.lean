/-
Lassos of one point of a configuration around another, carried along by half turns.
-/
import Canon.Lemmas.Links3.Proofs.LinkHomotopy.CirclePositions
import Canon.Lemmas.BraidGroup.GeneratorClass
import Canon.Lemmas.LinkHomotopy.Decide.CircleGenerators

/-!
# Lassos and half turns

The lasso of one point of a configuration around another goes straight towards it, once around it
in the positive sense and back.  When two neighbouring points make a half turn the lassos are
carried along, so their classes are conjugate; the lasso of a point around its neighbour is the
square of the half turn.

## Main definitions and results

* `Published3.Links.HalfTurns.lassoLoop`.
* `Published3.Links.HalfTurns.cls_lassoLoop_conj`: the conjugation.
* `Published3.Links.HalfTurns.cls_lassoLoop_neighbours`: the square.
-/

open Set Function UnorderedConfigurationSpace
open scoped unitInterval
open DiscStringLink (meridianCurve)
open LinkHomotopy (norm_straightArc_sub)
open LinkHomotopy.Plane (straightArc straightArc_apply meridianCurve_mem continuous_meridianCurve
  meridianCurve_ends)

noncomputable section

namespace Published3.Links.HalfTurns

variable {n : ℕ} {w x : Fin n → ℂ} {j k l : Fin n} {τ τ' : I}

/-- No other point lies on the segment from the `j`-th to the `k`-th point. -/
def Sees (w : Fin n → ℂ) (j k : Fin n) : Prop :=
  j ≠ k ∧ ∀ l, l ≠ j → l ≠ k → ∀ s : I, straightArc (w j) (w k) s ≠ w l

/-- The circle about the `k`-th point through the point with parameter `τ` of the segment from the
`j`-th point is smaller than the distances to the other points. -/
def IsNear (w : Fin n → ℂ) (j k : Fin n) (τ : I) : Prop :=
  τ ≠ 1 ∧ ∀ l, l ≠ j → l ≠ k → (1 - (τ : ℝ)) * ‖w k - w j‖ < ‖w l - w k‖

/-- The place of the `j`-th point at the time `v` of its lasso around the `k`-th. -/
def lasso (w : Fin n → ℂ) (j k : Fin n) (τ : I) (v : ℝ) : ℂ :=
  meridianCurve (straightArc (w j) (w k)) (w k) τ v

/-- Before its end the segment avoids the other points. -/
theorem straightArc_ne (hw : Injective w) (h : Sees w j k) (hl : l ≠ j) {s : I} (hs : s ≠ 1) :
    straightArc (w j) (w k) s ≠ w l := by
  rcases eq_or_ne l k with rfl | hlk
  · intro e
    have h1 := norm_straightArc_sub (w j) (w l) s
    rw [e, sub_self, norm_zero, zero_eq_mul, norm_eq_zero, sub_eq_zero, sub_eq_zero] at h1
    exact h1.elim (fun e => hs (Subtype.ext e.symm)) fun e => hl (hw e)
  · exact h.2 l hl hlk s

/-- The lasso avoids the other points. -/
theorem lasso_ne (hw : Injective w) (h : Sees w j k) (hτ : IsNear w j k τ) (hl : l ≠ j) (v : I) :
    lasso w j k τ v ≠ w l := by
  have hτ1 : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun e => hτ.1 (Subtype.ext e)
  have hkj : 0 < ‖w k - w j‖ := norm_pos_iff.2 (sub_ne_zero.2 (hw.ne h.1.symm))
  refine meridianCurve_mem (S := {w l}ᶜ) (fun s hs => straightArc_ne hw h hl ?_)
    (fun z hz => ?_) v.2
  · rintro rfl
    exact hτ.1 (le_antisymm le_top hs)
  · rw [mem_sphere_iff_norm, norm_straightArc_sub] at hz
    rintro rfl
    rcases eq_or_ne l k with rfl | hlk
    · rw [sub_self, norm_zero] at hz
      have : 0 < (1 - (τ : ℝ)) * ‖w l - w j‖ := mul_pos (by linarith) hkj
      linarith
    · exact (hτ.2 l hl hlk).ne hz.symm

/-- Moving one point off the others keeps the points distinct. -/
theorem update_injective (hw : Injective w) {z : ℂ} (hz : ∀ l, l ≠ j → z ≠ w l) :
    Injective (update w j z) := by
  intro a b e
  rcases eq_or_ne a j with rfl | ha <;> rcases eq_or_ne b a with rfl | hb
  · rfl
  · rw [update_self, update_of_ne hb] at e
    exact absurd e (hz b hb)
  · rfl
  · rcases eq_or_ne b j with rfl | hb'
    · rw [update_self, update_of_ne ha] at e
      exact absurd e.symm (hz a ha)
    · rw [update_of_ne ha, update_of_ne hb'] at e
      exact hw e

/-- Lassos depend continuously on the configuration and on the time. -/
theorem continuous_lasso {Y : Type*} [TopologicalSpace Y] {W : Y → Fin n → ℂ}
    (hW : ∀ l, Continuous fun y => W y l) {T : Y → I} (hT : Continuous T) (j k : Fin n) :
    Continuous fun q : Y × ℝ => lasso (W q.1) j k (T q.1) q.2 := by
  refine continuous_meridianCurve (A := fun y => straightArc (W y j) (W y k)) ?_ (hW k) hT
  have hj := (hW j).comp (continuous_fst (X := Y) (Y := I))
  have hk := (hW k).comp (continuous_fst (X := Y) (Y := I))
  simp only [straightArc_apply, comp_def] at hj hk ⊢
  fun_prop

/-- The lasso of the `j`-th point around the `k`-th, as a loop of tuples. -/
def lassoTuple (hw : Injective w) (h : Sees w j k) (hτ : IsNear w j k τ) :
    Path (⟨w, hw⟩ : TopCat.configurationSpace (Fin n) ℂ) ⟨w, hw⟩ where
  toFun v := ⟨update w j (lasso w j k τ v),
    update_injective hw fun _ hl => lasso_ne hw h hτ hl v⟩
  continuous_toFun := continuous_tuple fun l => by
    rcases eq_or_ne l j with rfl | hl
    · simp only [update_self]
      exact (continuous_lasso (W := fun _ : Unit => w) (fun _ => continuous_const)
        (T := fun _ => τ) continuous_const l k).comp
          (continuous_const.prodMk continuous_subtype_val : Continuous fun v : I => ((), (v : ℝ)))
    · simp only [update_of_ne hl]
      exact continuous_const
  source' := Subtype.ext (by
    have : lasso w j k τ 0 = w j := by
      rw [lasso, (meridianCurve_ends _ _ _).1]; simp [straightArc_apply]
    simp [this])
  target' := Subtype.ext (by
    have : lasso w j k τ 1 = w j := by
      rw [lasso, (meridianCurve_ends _ _ _).2]; simp [straightArc_apply]
    simp [this])

/-- The lasso as a loop of unordered configurations. -/
def lassoLoop (hw : Injective w) (h : Sees w j k) (hτ : IsNear w j k τ) :
    Path (conf w hw) (conf w hw) :=
  (lassoTuple hw h hτ).map continuous_mk

/-- Lassos depend continuously on the configuration, as configurations. -/
theorem continuous_update_lasso {Y : Type*} [TopologicalSpace Y] {W : Y → Fin n → ℂ}
    (hW : ∀ l, Continuous fun y => W y l) {T : Y → I} (hT : Continuous T) (j k l : Fin n) :
    Continuous fun q : I × Y => update (W q.2) j (lasso (W q.2) j k (T q.2) q.1) l := by
  rcases eq_or_ne l j with rfl | hl
  · simp only [update_self]
    exact (continuous_lasso hW hT l k).comp (by fun_prop : Continuous fun q : I × Y =>
      (q.2, (q.1 : ℝ)))
  · simp only [update_of_ne hl]
    exact (hW l).comp continuous_snd

/-- At the start of a lasso nothing has moved. -/
theorem lasso_zero (w : Fin n → ℂ) (j k : Fin n) (τ : I) : lasso w j k τ 0 = w j := by
  rw [lasso, (meridianCurve_ends _ _ _).1]; simp [straightArc_apply]

/-- At the end of a lasso the point is back. -/
theorem lasso_one (w : Fin n → ℂ) (j k : Fin n) (τ : I) : lasso w j k τ 1 = w j := by
  rw [lasso, (meridianCurve_ends _ _ _).2]; simp [straightArc_apply]

/-- A later parameter is as good. -/
theorem IsNear.mono (h : IsNear w j k τ) (hle : τ ≤ τ') (h1 : τ' ≠ 1) : IsNear w j k τ' :=
  ⟨h1, fun l hj hk => lt_of_le_of_lt (mul_le_mul_of_nonneg_right
    (sub_le_sub_left (Subtype.coe_le_coe.2 hle) 1) (norm_nonneg _)) (h.2 l hj hk)⟩

/-- The class of a lasso does not depend on the parameter. -/
theorem cls_lassoLoop_eq (hw : Injective w) (h : Sees w j k) (hτ : IsNear w j k τ)
    (hτ' : IsNear w j k τ') : cls (lassoLoop hw h hτ) = cls (lassoLoop hw h hτ') := by
  wlog hle : τ ≤ τ' generalizing τ τ'
  · exact (this hτ' hτ (le_of_not_ge hle)).symm
  let ρ : I → I := fun u => Icc.convexComb τ τ' u
  have hρ : ∀ u, IsNear w j k (ρ u) := fun u => by
    have hle' : (τ : ℝ) ≤ τ' := hle
    have hlt : (τ' : ℝ) < 1 := lt_of_le_of_ne τ'.2.2 fun e => hτ'.1 (Subtype.ext e)
    have hval : (ρ u : ℝ) = (1 - u) * τ + u * τ' := Icc.coe_convexComb ..
    refine hτ.mono (Subtype.coe_le_coe.1 ?_) fun e => ?_
    · rw [hval]; nlinarith [u.2.1, u.2.2]
    · have := congrArg Subtype.val e
      rw [hval, Icc.coe_one] at this
      nlinarith [u.2.1, u.2.2]
  refine cls_congr ⟨{
    toFun := fun q => conf (update w j (lasso w j k (ρ q.1) q.2))
      (update_injective hw fun l hl => lasso_ne hw h (hρ q.1) hl q.2)
    continuous_toFun := continuous_mk.comp (continuous_tuple fun l =>
      (continuous_update_lasso (W := fun _ : I => w) (fun _ => continuous_const) (T := ρ)
        (by fun_prop) j k l).comp continuous_swap)
    map_zero_left := fun v => ?_
    map_one_left := fun v => ?_
    prop' := fun u v hv => ?_ }⟩
  · show conf _ _ = conf _ _
    congr 3
    simp [ρ]
  · show conf _ _ = conf _ _
    congr 3
    simp [ρ]
  · rcases hv with rfl | rfl
    · show conf _ _ = lassoLoop hw h hτ 0
      rw [Path.source]
      congr 1
      simp [lasso_zero]
    · show conf _ _ = lassoLoop hw h hτ 1
      rw [Path.target]
      congr 1
      simp [lasso_one]

/-- **A half turn carries lassos along.**  If the `j`-th point sees the `k`-th at every time of the
half turn of two neighbouring points, its lasso is conjugate to the lasso between the places of the
two points at the end. -/
theorem lassoLoop_trans_turnLoop (hx : IsClear x) {i : Fin (n - 1)}
    (hs : ∀ u : I, Sees (turn x i u) j k) (hτ : ∀ u : I, IsNear (turn x i u) j k τ)
    {j' k' : Fin n} (hj : Equiv.swap (left i) (right i) j = j')
    (hk : Equiv.swap (left i) (right i) k = k') (h0 : Sees x j k) (hτ0 : IsNear x j k τ)
    (h1 : Sees x j' k') (hτ1 : IsNear x j' k' τ) :
    ((lassoLoop hx.1 h0 hτ0).trans (turnLoop hx i)).Homotopic
      ((turnLoop hx i).trans (lassoLoop hx.1 h1 hτ1)) := by
  refine Path.Homotopic.of_square ⟨fun q => conf (update (turn x i q.2) j
      (lasso (turn x i q.2) j k τ q.1)) (update_injective (hx.turn_injective i _) fun l hl =>
        lasso_ne (hx.turn_injective i _) (hs q.2) (hτ q.2) hl q.1),
    continuous_mk.comp (continuous_tuple fun l => continuous_update_lasso
      (W := fun u : I => turn x i u) (fun l => continuous_turn (X := fun _ => x)
        (fun _ => continuous_const) continuous_subtype_val i l) (T := fun _ => τ)
      continuous_const j k l)⟩
    _ _ _ _ (fun v => ?_) (fun u => ?_) (fun u => ?_) (fun v => ?_)
  · show conf _ _ = conf _ _
    congr 1
    simp [turn_zero]
  · show conf _ _ = conf _ _
    congr 1
    simp [lasso_one]
  · show conf _ _ = conf _ _
    congr 1
    simp [lasso_zero]
  · subst hj hk
    refine mk_eq_mk_iff.2 ⟨Equiv.swap (left i) (right i), ?_⟩
    show update (turn x i (1 : I)) j (lasso (turn x i (1 : I)) j k τ v) = _
    rw [Icc.coe_one, turn_one]
    exact (update_comp_eq_of_injective x (Equiv.injective _) j _).symm

/-- Small circles exist at every time of a half turn. -/
theorem exists_isNear (hx : IsClear x) (i : Fin (n - 1)) (j k : Fin n) :
    ∃ τ : I, ∀ u : I, IsNear (turn x i u) j k τ := by
  have hc : ∀ l, Continuous fun u : I => turn x i u l := fun l =>
    continuous_turn (X := fun _ => x) (fun _ => continuous_const) continuous_subtype_val i l
  obtain ⟨ε, hε, -, -, hsep, -⟩ := ConfigurationSpace.exists_steps (Y := Unit)
    ⟨fun q => ⟨turn x i q.1, hx.turn_injective i _⟩, continuous_induced_rng.2
      (continuous_pi fun l => (hc l).comp continuous_fst)⟩
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn
    (f := fun u : I => turn x i u k - turn x i u j) ((hc k).sub (hc j)).continuousOn
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 (mem_univ _))
  have hd : 0 < ε + M + 1 := by linarith
  have h1 : ε / (ε + M + 1) ≤ 1 := (div_le_one hd).2 (by linarith)
  have h0 : 0 < ε / (ε + M + 1) := div_pos hε hd
  refine ⟨⟨1 - ε / (ε + M + 1), by linarith, by linarith⟩, fun u =>
    ⟨fun e => ?_, fun l hj hk => ?_⟩⟩
  · have := congrArg Subtype.val e
    simp only [Icc.coe_one] at this
    linarith
  · refine lt_of_lt_of_le ?_ (hsep (u, ()) l k hk)
    rw [sub_sub_cancel]
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hM u (mem_univ _)) h0.le) ?_
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd]
    nlinarith

/-- **Conjugation by a half turn.**  If the `j`-th point sees the `k`-th at every time of the half
turn, the class of its lasso is the conjugate of the class of the lasso between the places at the
end. -/
theorem cls_lassoLoop_conj (hx : IsClear x) {i : Fin (n - 1)}
    (hs : ∀ u : I, Sees (turn x i u) j k) {j' k' : Fin n}
    (hj : Equiv.swap (left i) (right i) j = j') (hk : Equiv.swap (left i) (right i) k = k')
    (h0 : Sees x j k) (h1 : Sees x j' k') {g : (FundamentalGroup _ (conf x hx.1))ᵐᵒᵖ}
    (hg : ∀ (τ : I) (hτ : IsNear x j' k' τ), cls (lassoLoop hx.1 h1 hτ) = g)
    (hτ : IsNear x j k τ) :
    cls (lassoLoop hx.1 h0 hτ) = cls (turnLoop hx i) * g * (cls (turnLoop hx i))⁻¹ := by
  obtain ⟨τ', hτ'⟩ := exists_isNear hx i j k
  have hτ0 : IsNear x j k τ' := by simpa [turn_zero] using hτ' 0
  have hτ1 : IsNear x j' k' τ' := by
    have h := hτ' 1
    rw [Icc.coe_one, turn_one] at h
    subst hj hk
    refine ⟨h.1, fun l hlj hlk => ?_⟩
    have := h.2 (Equiv.swap (left i) (right i) l)
      (fun e => hlj (by rw [← e, Equiv.swap_apply_self]))
      (fun e => hlk (by rw [← e, Equiv.swap_apply_self]))
    simpa using this
  rw [cls_lassoLoop_eq hx.1 h0 hτ hτ0, ← hg τ' hτ1]
  exact eq_mul_inv_of_mul_eq
    (cls_congr (lassoLoop_trans_turnLoop hx hs hτ' hj hk h0 hτ0 h1 hτ1))

/-- After another half turn the two points have changed places. -/
theorem turn_add_one (x : Fin n → ℂ) (i : Fin (n - 1)) (t : ℝ) :
    turn x i (t + 1) = turn x i t ∘ Equiv.swap (left i) (right i) := by
  have e : Complex.exp (Real.pi * (t + 1 : ℝ) * Complex.I) =
      -Complex.exp (Real.pi * t * Complex.I) := by
    push_cast
    rw [mul_add, add_mul, Complex.exp_add, mul_one, Complex.exp_pi_mul_I, mul_neg_one]
  rw [turn, turn, e]
  funext l
  rcases eq_or_ne l (left i) with rfl | hl
  · rw [pair_left, comp_apply, Equiv.swap_apply_left, pair_right]; ring
  rcases eq_or_ne l (right i) with rfl | hr
  · rw [pair_right, comp_apply, Equiv.swap_apply_right, pair_left]; ring
  · rw [comp_apply, Equiv.swap_apply_of_ne_of_ne hl hr, pair_of_ne x _ _ hl hr,
      pair_of_ne x _ _ hl hr]

/-- Two half turns make a full turn. -/
theorem turnLoop_trans_self (hx : IsClear x) (i : Fin (n - 1)) (s : I) :
    (turnLoop hx i).trans (turnLoop hx i) s =
      conf (turn x i (2 * s)) (hx.turn_injective i _) := by
  rw [Path.trans_apply]
  split_ifs with h
  · rfl
  · refine mk_eq_mk_iff.2 ⟨Equiv.swap (left i) (right i), ?_⟩
    show turn x i (2 * s) = turn x i (2 * s - 1) ∘ _
    rw [← turn_add_one, sub_add_cancel]

/-- The lasso that starts on its small circle. -/
theorem lasso_bot (w : Fin n → ℂ) (j k : Fin n) (v : I) :
    lasso w j k 0 v = w k + (w j - w k) *
      Complex.exp (2 * Real.pi * (projIcc (0 : ℝ) 1 zero_le_one (3 * v - 1) : ℝ) * Complex.I) := by
  have h0 : ∀ t : ℝ, straightArc (w j) (w k) (projIcc 0 1 zero_le_one (t * (0 : I))) = w j :=
    fun t => by simp [straightArc_apply]
  rw [lasso, meridianCurve]
  split_ifs with h1 h2
  · rw [h0, projIcc_of_le_left _ (by linarith)]
    simp
  · rw [projIcc_of_mem _ ⟨by linarith, by linarith⟩, Circle.coe_exp]
    simp [straightArc_apply]
  · rw [h0, projIcc_of_right_le _ (by linarith)]
    simp

/-- **The lasso around a neighbour is the full turn.** -/
theorem cls_lassoLoop_neighbours (hx : IsClear x) (i : Fin (n - 1))
    (h0 : Sees x (right i) (left i)) (hτ : IsNear x (right i) (left i) τ) :
    cls (lassoLoop hx.1 h0 hτ) = cls (turnLoop hx i) ^ 2 := by
  have hτ1 : (τ : ℝ) < 1 := lt_of_le_of_ne τ.2.2 fun e => hτ.1 (Subtype.ext e)
  have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
  -- the parameter half way to the end
  obtain ⟨ρ, hρ⟩ : ∃ ρ : I, (ρ : ℝ) = (1 + τ) / 2 := ⟨⟨_, by linarith, by linarith⟩, rfl⟩
  have hρ1 : (ρ : ℝ) < 1 := by linarith
  have hρ0 : 0 ≤ (ρ : ℝ) := ρ.2.1
  have hρN : IsNear x (right i) (left i) ρ :=
    hτ.mono (Subtype.coe_le_coe.1 (by linarith)) fun e => hρ1.ne (congrArg Subtype.val e)
  rw [cls_lassoLoop_eq hx.1 h0 hτ hρN, pow_two, ← cls_trans]
  refine (cls_congr ?_).symm
  -- the neighbour drawn nearer
  let y : I → Fin n → ℂ := fun u =>
    update x (right i) (straightArc (x (right i)) (x (left i)) (u * ρ))
  have hu : ∀ u : I, (u : ℝ) * ρ < 1 := fun u =>
    lt_of_le_of_lt (mul_le_of_le_one_left hρ0 u.2.2) hρ1
  have hy : ∀ u, Injective (y u) := fun u => update_injective hx.1 fun l hl =>
    straightArc_ne hx.1 h0 hl fun e => (hu u).ne (by simpa using congrArg Subtype.val e)
  have hyl : ∀ u, y u (left i) = x (left i) := fun u => update_of_ne (left_ne_right i) _ _
  have hyr : ∀ u, y u (right i) =
      x (right i) + ((u : ℝ) * ρ : ℝ) * (x (left i) - x (right i)) := fun u => by
    simp [y, straightArc_apply]
  have hyo : ∀ u l, l ≠ right i → y u l = x l := fun u l hl => update_of_ne hl _ _
  have hy0 : y 0 = x := by simp [y, straightArc_apply]
  have hyc : ∀ l, Continuous fun u => y u l := fun l => by
    rcases eq_or_ne l (right i) with rfl | hl
    · simp only [hyr]; fun_prop
    · simp only [hyo _ l hl]; exact continuous_const
  have hclear : ∀ u k, k ≠ left i → k ≠ right i →
      ‖radius (y u) i‖ < ‖y u k - mid (y u) i‖ := fun u k hl hr => by
    have e1 : radius (y u) i = (1 - (u : ℝ) * ρ : ℝ) * radius x i := by
      simp only [radius, hyl, hyr]; push_cast; ring
    have e2 : y u k - mid (y u) i = (x k - mid x i) + ((u : ℝ) * ρ : ℝ) * radius x i := by
      simp only [radius, mid, hyl, hyr, hyo u k hr]; push_cast; ring
    have h1 := hx.2 i k hl hr
    have h2 := norm_sub_le_norm_add (x k - mid x i) (((u : ℝ) * ρ : ℝ) * radius x i)
    have h3 : 0 ≤ (u : ℝ) * ρ := mul_nonneg u.2.1 hρ0
    rw [e1, e2, norm_mul, Complex.norm_of_nonneg (by linarith [hu u])]
    rw [norm_mul, Complex.norm_of_nonneg h3] at h2
    nlinarith
  let F : C(I × I, UnorderedConfigurationSpace (Fin n) ℂ) :=
    ⟨fun q => conf (turn (y q.1) i (2 * q.2)) (HalfTurns.turn_injective (hy _) (hclear _) _),
      continuous_mk.comp (continuous_tuple fun k => continuous_turn
        (fun l => (hyc l).comp continuous_fst) (by fun_prop) i k)⟩
  -- the rest of the lasso
  have hT : ∀ u : I, (1 - (ρ : ℝ)) / (1 - u * ρ) ∈ Ioc (0 : ℝ) 1 := fun u =>
    ⟨div_pos (by linarith) (by linarith [hu u]), (div_le_one (by linarith [hu u])).2
      (by linarith [mul_le_of_le_one_left hρ0 u.2.2])⟩
  let T : I → I := fun u => ⟨1 - (1 - (ρ : ℝ)) / (1 - u * ρ),
    by linarith [(hT u).2], by linarith [(hT u).1]⟩
  have hTc : Continuous T := Continuous.subtype_mk (continuous_const.sub
    (continuous_const.div (by fun_prop) fun u => by linarith [hu u])) _
  have hsee : ∀ u, Sees (y u) (right i) (left i) := fun u =>
    ⟨(left_ne_right i).symm, fun l hr hl s => by
      have h3 : 0 ≤ (u : ℝ) * ρ := mul_nonneg u.2.1 hρ0
      have h4 := s.2.1
      have h5 := s.2.2
      have h6 := hu u
      have := h0.2 l hr hl ⟨u * ρ + s * (1 - u * ρ), by nlinarith, by nlinarith⟩
      rw [hyo u l hr]
      convert this using 1
      simp only [straightArc_apply, hyl, hyr, Complex.real_smul]
      push_cast
      ring⟩
  have hnear : ∀ u, IsNear (y u) (right i) (left i) (T u) := fun u =>
    ⟨fun e => by
      have := congrArg Subtype.val e
      simp only [T, Icc.coe_one] at this
      linarith [(hT u).1], fun l hr hl => by
      have e1 : y u (left i) - y u (right i) =
          (1 - (u : ℝ) * ρ : ℝ) * (x (left i) - x (right i)) := by
        rw [hyl, hyr]; push_cast; ring
      have h6 := hu u
      rw [hyo u l hr, e1, hyl, norm_mul, Complex.norm_of_nonneg (by linarith), ← mul_assoc]
      simp only [T]
      rw [sub_sub_cancel, div_mul_cancel₀ _ (by linarith)]
      exact hρN.2 l hr hl⟩
  let F' : C(I × I, UnorderedConfigurationSpace (Fin n) ℂ) :=
    ⟨fun q => conf (update (y q.1) (right i) (lasso (y q.1) (right i) (left i) (T q.1) q.2))
      (update_injective (hy _) fun l hl => lasso_ne (hy _) (hsee _) (hnear _) hl _),
      continuous_mk.comp (continuous_tuple fun l =>
        (continuous_update_lasso hyc hTc (right i) (left i) l).comp continuous_swap)⟩
  -- near each other the two points may turn about any point between them
  obtain ⟨e, he⟩ : ∃ e, e = y 1 (right i) - x (left i) := ⟨_, rfl⟩
  have hen : e = (1 - (ρ : ℝ) : ℝ) * (x (right i) - x (left i)) := by
    rw [he, hyr]; push_cast; ring
  have he0 : e ≠ 0 := by
    rw [he, ← hyl 1]
    exact sub_ne_zero.2 ((hy 1).ne (left_ne_right i).symm)
  have hfar : ∀ l, l ≠ left i → l ≠ right i → 2 * ‖e‖ < ‖x l - x (left i)‖ := fun l hl hr => by
    rw [hen, norm_mul, Complex.norm_of_nonneg (by linarith), norm_sub_rev, ← mul_assoc,
      show 2 * (1 - (ρ : ℝ)) = 1 - τ by rw [hρ]; ring]
    exact hτ.2 l hr hl
  let θ : I → ℝ := fun s => projIcc (0 : ℝ) 1 zero_le_one (3 * s - 1)
  have hθ : Continuous θ := continuous_subtype_val.comp (continuous_projIcc.comp (by fun_prop))
  let E : I × I → ℂ := fun q =>
    Complex.exp (2 * Real.pi * ((1 - (q.1 : ℝ)) * q.2 + q.1 * θ q.2 : ℝ) * Complex.I)
  have hE : ∀ q, ‖E q‖ = 1 := fun q => by
    simp only [E]
    rw [show (2 * Real.pi * ((1 - (q.1 : ℝ)) * q.2 + q.1 * θ q.2 : ℝ) * Complex.I : ℂ) =
      (2 * Real.pi * ((1 - (q.1 : ℝ)) * q.2 + q.1 * θ q.2) : ℝ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hEc : Continuous E := by fun_prop
  let L : I × I → ℂ := fun q => x (left i) + ((1 - (q.1 : ℝ)) / 2 : ℝ) * (e - e * E q)
  have hL : ∀ q, ‖L q - x (left i)‖ ≤ ‖e‖ := fun q => by
    have h1 := q.1.2.1
    have h2 := q.1.2.2
    have h3 := norm_sub_le e (e * E q)
    rw [norm_mul, hE, mul_one] at h3
    simp only [L, add_sub_cancel_left]
    rw [norm_mul, Complex.norm_of_nonneg (by linarith)]
    nlinarith [norm_nonneg e]
  let G : C(I × I, UnorderedConfigurationSpace (Fin n) ℂ) :=
    ⟨fun q => conf (pair x i (L q) (L q + e * E q)) (pair_injective hx.1
      (fun h => mul_ne_zero he0 (Complex.exp_ne_zero _) (left_eq_add.1 h)) fun l hl hr =>
        ⟨fun h => by
          have := hL q
          rw [h] at this
          linarith [hfar l hl hr, norm_nonneg e], fun h => by
          have h1 := hL q
          have h2 := norm_add_le (L q - x (left i)) (e * E q)
          rw [norm_mul, hE, mul_one, sub_add_eq_add_sub, h] at h2
          linarith [hfar l hl hr]⟩),
      continuous_mk.comp (continuous_tuple fun k => continuous_pair (X := fun _ => x)
        (fun _ => continuous_const) (by fun_prop) (by fun_prop) i k)⟩
  have hmk : ∀ {f g : Fin n → ℂ} (hf : Injective f) (hg : Injective g), f = g →
      conf f hf = conf g hg := fun _ _ h => congrArg UnorderedConfigurationSpace.mk (Subtype.ext h)
  have hpair : ∀ u z z', pair (y u) i z z' = pair x i z z' := fun u z z' => funext fun k => by
    rcases eq_or_ne k (left i) with rfl | hl
    · rw [pair_left, pair_left]
    rcases eq_or_ne k (right i) with rfl | hr
    · rw [pair_right, pair_right]
    · rw [pair_of_ne _ _ _ hl hr, pair_of_ne _ _ _ hl hr, hyo u k hr]
  have hup : ∀ z, pair x i (x (left i)) z = update (y 1) (right i) z := fun z => funext fun k => by
    rcases eq_or_ne k (right i) with rfl | hr
    · rw [pair_right, update_self]
    rcases eq_or_ne k (left i) with rfl | hl
    · rw [pair_left, update_of_ne hr, hyl]
    · rw [pair_of_ne _ _ _ hl hr, update_of_ne hr, hyo 1 k hr]
  have hmid : mid (y 1) i = x (left i) + e / 2 := by rw [mid, hyl, he]; ring
  have hrad : radius (y 1) i = e / 2 := by rw [radius, hyl, he]
  have hend : ∀ u s : I, E (u, s) = 1 →
      pair x i (L (u, s)) (L (u, s) + e * E (u, s)) = turn (y 1) i (2 * (0 : I)) := fun u s h => by
    have hL1 : L (u, s) = x (left i) := by simp [L, h]
    rw [h, hL1, mul_one, hup, he, add_sub_cancel, update_eq_self, Icc.coe_zero, mul_zero, turn_zero]
  refine Path.Homotopic.of_three_squares _ _ F F' G (fun s => ?_) (fun s => ?_) (fun u => ?_)
    (fun u => ?_) (fun u => ?_) (fun s => ?_) (fun s => ?_) (fun u => ?_) fun u => ?_
  · rw [turnLoop_trans_self]
    exact hmk _ _ (by rw [hy0])
  · exact hmk _ _ (by
      show update (y 0) (right i) (lasso (y 0) (right i) (left i) (T 0) s) = _
      rw [hy0, show T 0 = ρ from Subtype.ext (by simp [T])])
  · exact hmk _ _ (by simp [lasso_zero, turn_zero])
  · exact hmk _ _ (by
      show turn (y u) i (2 * (1 : I)) = turn (y u) i (2 * (0 : I))
      rw [Icc.coe_one, Icc.coe_zero, mul_zero, show (2 * 1 : ℝ) = 0 + 1 + 1 by norm_num,
        turn_add_one, turn_add_one]
      funext l
      simp)
  · exact hmk _ _ (by simp [lasso_zero, lasso_one])
  · refine hmk _ _ ?_
    show pair x i (L (0, s)) (L (0, s) + e * E (0, s)) = turn (y 1) i (2 * s)
    have e1 : E (0, s) = Complex.exp (Real.pi * (2 * s : ℝ) * Complex.I) := by
      simp only [E, Icc.coe_zero]
      congr 1
      push_cast
      ring
    rw [turn, hpair, hmid, hrad, ← e1]
    simp only [L, Icc.coe_zero]
    congr 1 <;> push_cast <;> ring
  · refine hmk _ _ ?_
    show pair x i (L (1, s)) (L (1, s) + e * E (1, s)) =
      update (y 1) (right i) (lasso (y 1) (right i) (left i) (T 1) s)
    have hT1 : T 1 = 0 := Subtype.ext (by
      simp only [T, Icc.coe_one, one_mul, Icc.coe_zero]
      rw [div_self (by linarith), sub_self])
    have hL1 : L (1, s) = x (left i) := by simp [L]
    have e1 : E (1, s) = Complex.exp (2 * Real.pi * (θ s : ℝ) * Complex.I) := by simp [E]
    rw [hT1, lasso_bot, hyl, ← he, hL1, e1, ← hup]
  · exact hmk _ _ (hend u 0 (by
      have : θ 0 = 0 := by
        simp only [θ, Icc.coe_zero]
        rw [projIcc_of_le_left _ (by norm_num)]
      simp [E, this]))
  · exact hmk _ _ (hend u 1 (by
      have : θ 1 = 1 := by
        simp only [θ, Icc.coe_one]
        rw [projIcc_of_right_le _ (by norm_num)]
      simp [E, this, Complex.exp_two_pi_mul_I]))

end Published3.Links.HalfTurns

end
