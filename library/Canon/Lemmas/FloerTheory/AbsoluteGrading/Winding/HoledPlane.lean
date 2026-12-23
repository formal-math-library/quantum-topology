/-
The turns of functions without zeros on the plane with round holes.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Winding.CircleTurning
import Canon.Lemmas.Topology.LogPieces

/-!
# Turns on the plane with round holes

A function without zeros on the plane less finitely many disjoint open discs, with no turns on any
of their rims, has a logarithm: it extends without zeros into every disc along the radii.  So the
turns of any such function along a loop are the sum over the discs of its turns on the rim times
the turns of the loop round the centre.

## Main definitions

* `FloerTheory.AbsoluteGrading.holedPlane P r`: the plane less the open discs.

## Main results

* `FloerTheory.AbsoluteGrading.exists_exp_mul_prod_eq`: the function.
* `FloerTheory.AbsoluteGrading.loopTurns_comp_eq_sum`: the sum.
-/

noncomputable section

open Set Filter Metric Topology FloerAnalysis.Increment
open scoped Topology Real

namespace FloerTheory.AbsoluteGrading

variable {f : Circle → ℂ}

/-- A continuous function on the circle with a logarithm has no turns. -/
theorem loopTurns_exp {L : Circle → ℂ} (hL : Continuous L) :
    loopTurns (fun t => Complex.exp (L t)) = 0 := by
  have e := loopTurns_mul_two_pi (f := fun t => Complex.exp (L t)) (Complex.continuous_exp.comp hL)
    (fun t => Complex.exp_ne_zero _) 0
  rw [zero_add, increment_eq (L := fun t => L (Circle.exp t)) (continuous_angle hL).continuousOn
    fun t _ => rfl, Circle.exp_two_pi, Circle.exp_zero, sub_self, mul_eq_zero,
    or_iff_left Complex.two_pi_I_ne_zero] at e
  exact_mod_cast e

/-- **A function on the circle without turns has a logarithm.** -/
theorem exists_log_of_loopTurns_eq_zero (hc : Continuous f) (h0 : ∀ t, f t ≠ 0)
    (h : loopTurns f = 0) : ∃ L : Circle → ℂ, Continuous L ∧ ∀ t, Complex.exp (L t) = f t := by
  obtain ⟨L, hL', hLe⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_univ (𝕜 := ℝ) (E := ℝ)).starConvex (mem_univ 0)) (mem_univ 0)
    (F := fun t => f (Circle.exp t)) (continuous_angle hc).continuousOn fun t _ => h0 _
  have hL : Continuous L := continuousOn_univ.1 hL'
  have hper : Function.Periodic L (2 * π) := fun t => by
    have e := loopTurns_mul_two_pi hc h0 t
    rw [h, Int.cast_zero, zero_mul,
      increment_eq hL.continuousOn fun u _ => hLe u (mem_univ u)] at e
    exact sub_eq_zero.1 e.symm
  have he : ∀ t : ℝ, L (Complex.arg (Circle.exp t)) = L t := fun t => by
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
    rw [hm]
    exact hper.int_mul m t
  refine ⟨fun z => L (Complex.arg z), ?_, fun z => ?_⟩
  · rw [(Circle.isCoveringMap_exp.isQuotientMap Circle.exp_surjective).continuous_iff]
    exact hL.congr fun t => (he t).symm
  · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    exact (congrArg Complex.exp (he t)).trans (hLe t (mem_univ t))

/-- Turns of integral powers. -/
theorem loopTurns_zpow (hc : Continuous f) (h0 : ∀ t, f t ≠ 0) (k : ℤ) :
    loopTurns (fun t => f t ^ k) = k * loopTurns f := by
  have hp : ∀ k : ℤ, Continuous fun t => f t ^ k := fun k => hc.zpow₀ k fun t => .inl (h0 t)
  have h1 : ∀ k : ℤ, loopTurns (fun t => f t ^ (k + 1)) =
      loopTurns (fun t => f t ^ k) + loopTurns f := fun k => by
    rw [← loopTurns_mul (hp k) (fun t => zpow_ne_zero _ (h0 t)) hc h0]
    exact congrArg loopTurns (funext fun t => zpow_add_one₀ (h0 t) k)
  induction k with
  | zero => simpa using loopTurns_const (one_ne_zero : (1 : ℂ) ≠ 0)
  | succ n ih => rw [h1, ih]; ring
  | pred n ih =>
    have := h1 (-(n : ℤ) - 1)
    rw [sub_add_cancel, ih] at this
    linarith

/-- Turns of a product of finitely many functions. -/
theorem loopTurns_prod {ι : Type*} (s : Finset ι) {F : ι → Circle → ℂ}
    (hc : ∀ i, Continuous (F i)) (h0 : ∀ i t, F i t ≠ 0) :
    loopTurns (fun t => ∏ i ∈ s, F i t) = ∑ i ∈ s, loopTurns (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using loopTurns_const (one_ne_zero : (1 : ℂ) ≠ 0)
  | @insert a s ha ih =>
    simp only [Finset.prod_insert ha, Finset.sum_insert ha]
    rw [← ih, ← loopTurns_mul (hc a) (h0 a) (continuous_finsetProd s fun i _ => hc i)
      fun t => Finset.prod_ne_zero_iff.2 fun i _ => h0 i t]
    rfl

/-- A round loop turns once round its centre. -/
theorem loopTurns_round {r : ℝ} (hr : 0 < r) :
    loopTurns (fun t : Circle => (r : ℂ) * t) = 1 := by
  have e := loopTurns_mul_two_pi (f := fun t : Circle => (r : ℂ) * t) (by fun_prop)
    (fun t => mul_ne_zero (Complex.ofReal_ne_zero.2 hr.ne') (Circle.coe_ne_zero t)) 0
  rw [zero_add, increment_eq (L := fun t : ℝ => Complex.log r + t * Complex.I)
    (by fun_prop) fun t _ => by
      rw [Complex.exp_add, Complex.exp_log (Complex.ofReal_ne_zero.2 hr.ne'), Circle.coe_exp]] at e
  refine Int.cast_injective (α := ℂ) (mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_)
  rw [e]
  push_cast
  ring

variable {ι : Type*} {P : ι → ℂ} {r : ι → ℝ}

/-- The plane less the open discs. -/
def holedPlane (P : ι → ℂ) (r : ι → ℝ) : Set ℂ := {w | ∀ q, r q ≤ ‖w - P q‖}

/-- The point of the rim of a disc in the direction `t`. -/
theorem norm_rim_sub (hr : ∀ q, 0 < r q) (q : ι) (t : Circle) :
    ‖P q + r q * t - P q‖ = r q := by
  rw [add_sub_cancel_left, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (hr q).le]

/-- The rims lie in the holed plane. -/
theorem rim_mem_holedPlane (hr : ∀ q, 0 < r q)
    (hd : Pairwise fun p q => r p + r q < ‖P p - P q‖) (q : ι) (t : Circle) :
    P q + r q * t ∈ holedPlane P r := by
  intro j
  rcases eq_or_ne q j with rfl | hne
  · exact (norm_rim_sub hr q t).ge
  · have h := norm_sub_le_norm_sub_add_norm_sub (P j) (P q + r q * t) (P q)
    rw [norm_rim_sub hr q t, norm_sub_rev (P j) (P q + _), norm_sub_rev (P j)] at h
    linarith [hd hne]

variable [Fintype ι]

/-- **A function without turns on the rims has a logarithm** on the holed plane. -/
theorem exists_log_holedPlane (hr : ∀ q, 0 < r q)
    (hd : Pairwise fun p q => r p + r q < ‖P p - P q‖) {h : ℂ → ℂ}
    (hc : ContinuousOn h (holedPlane P r)) (h0 : ∀ w ∈ holedPlane P r, h w ≠ 0)
    (hκ : ∀ q, loopTurns (fun t => h (P q + r q * t)) = 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ w ∈ holedPlane P r, Complex.exp (L w) = h w := by
  classical
  have hrim : ∀ q, Continuous fun t : Circle => h (P q + r q * t) := fun q =>
    hc.comp_continuous (by fun_prop) (rim_mem_holedPlane hr hd q)
  choose L hL hLe using fun q => exists_log_of_loopTurns_eq_zero (hrim q)
    (fun t => h0 _ (rim_mem_holedPlane hr hd q t)) (hκ q)
  -- the direction from a centre and the radial extension into a disc
  let dir : ι → ℂ → Circle := fun q w => Circle.exp (Complex.arg (w - P q))
  let G : ι → ℂ → ℂ := fun q w => ((‖w - P q‖ / r q : ℝ) : ℂ) * L q (dir q w)
  have hdir : ∀ q w, w ≠ P q → (dir q w : ℂ) = (w - P q) / ‖w - P q‖ := fun q w hw => by
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hw))), mul_comm]
    exact Complex.norm_mul_exp_arg_mul_I _
  have hG : ∀ q, Continuous (G q) := fun q => continuous_iff_continuousAt.2 fun w => by
    rcases eq_or_ne w (P q) with rfl | hw
    · obtain ⟨M, hM⟩ := (isCompact_range (hL q)).exists_bound_of_continuousOn continuousOn_id
      have h1 : Tendsto (fun w => ‖w - P q‖ / r q * M) (𝓝 (P q)) (𝓝 0) :=
        Continuous.tendsto' (by fun_prop) _ _ (by simp)
      have : G q (P q) = 0 := by simp [G]
      rw [ContinuousAt, this]
      refine squeeze_zero_norm (fun w => ?_) h1
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (hr q).le)]
      exact mul_le_mul_of_nonneg_left (hM _ (mem_range_self _))
        (div_nonneg (norm_nonneg _) (hr q).le)
    · have hev : ∀ᶠ u in 𝓝 w, u ≠ P q := isOpen_ne.mem_nhds hw
      have hval : IsInducing ((↑) : Circle → ℂ) := IsInducing.subtypeVal
      have h2 : ContinuousAt (fun u => (u - P q) / (‖u - P q‖ : ℂ)) w :=
        (continuousAt_id.sub continuousAt_const).div (by fun_prop)
          (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (sub_ne_zero.2 hw)))
      have h3 : ContinuousAt (dir q) w := by
        refine hval.continuousAt_iff.2 (h2.congr ?_)
        filter_upwards [hev] with u hu
        exact (hdir q u hu).symm
      exact ((Complex.continuous_ofReal.comp (by fun_prop :
        Continuous fun u : ℂ => ‖u - P q‖ / r q)).continuousAt).mul
        ((hL q).continuousAt.comp h3)
  let H : ℂ → ℂ := fun w =>
    if hw : ∃ q, ‖w - P q‖ < r q then Complex.exp (G hw.choose w) else h w
  have huniq : ∀ {p q} {w : ℂ}, ‖w - P p‖ ≤ r p → ‖w - P q‖ ≤ r q → p = q := fun {p q w} hp hq => by
    by_contra hne
    have := norm_sub_le_norm_sub_add_norm_sub (P p) w (P q)
    rw [norm_sub_rev (P p) w] at this
    linarith [hd hne]
  have hHK : EqOn H h (holedPlane P r) := fun w hw => by
    simp only [H]
    rw [dif_neg fun ⟨q, hq⟩ => (hw q).not_gt hq]
  have hHB : ∀ q, EqOn H (fun w => Complex.exp (G q w)) (closedBall (P q) (r q)) := fun q w hw => by
    rw [mem_closedBall, dist_eq_norm] at hw
    simp only [H]
    split_ifs with h'
    · rw [huniq h'.choose_spec.le hw]
    · have he : ‖w - P q‖ = r q := le_antisymm hw (not_lt.1 fun hlt => h' ⟨q, hlt⟩)
      have hne : w ≠ P q := fun e => (hr q).ne' (by rw [← he, e, sub_self, norm_zero])
      have hw' : P q + r q * (dir q w : ℂ) = w := by
        rw [hdir q w hne, he, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (hr q).ne')]
        exact add_sub_cancel _ _
      simp only [G, he, div_self (hr q).ne', Complex.ofReal_one, one_mul, hLe, hw']
  have hHc : Continuous H := by
    have hK : IsClosed (holedPlane P r) := by
      simp only [holedPlane, ofPred_forall]
      exact isClosed_iInter fun q => isClosed_le continuous_const (by fun_prop)
    rw [← continuousOn_univ, show (univ : Set ℂ) =
      holedPlane P r ∪ ⋃ q, closedBall (P q) (r q) from (eq_univ_of_forall fun w => ?_).symm]
    · exact (hc.congr hHK).union_of_isClosed
        ((locallyFinite_of_finite _).continuousOn_iUnion (fun q => isClosed_closedBall)
          fun q => (Complex.continuous_exp.comp (hG q)).continuousOn.congr (hHB q)) hK
        (isClosed_iUnion_of_finite fun q => isClosed_closedBall)
    · by_cases hw : ∃ q, ‖w - P q‖ < r q
      · obtain ⟨q, hq⟩ := hw
        exact .inr (mem_iUnion.2 ⟨q, by rw [mem_closedBall, dist_eq_norm]; exact hq.le⟩)
      · push Not at hw
        exact .inl hw
  have hH0 : ∀ w, H w ≠ 0 := fun w => by
    simp only [H]
    split_ifs with hw
    · exact Complex.exp_ne_zero _
    · push Not at hw
      exact h0 w hw
  obtain ⟨K, hK, hKe⟩ := Complex.exists_continuousOn_log_of_starConvex
    ((convex_univ (𝕜 := ℝ) (E := ℂ)).starConvex (mem_univ 0)) (mem_univ 0)
    (F := H) hHc.continuousOn fun w _ => hH0 w
  exact ⟨K, continuousOn_univ.1 hK, fun w hw => (hKe w (mem_univ w)).trans (hHK hw)⟩

/-- **A function without zeros on the holed plane** is an exponential times the powers of the
distances to the centres by its turns on the rims. -/
theorem exists_exp_mul_prod_eq (hr : ∀ q, 0 < r q)
    (hd : Pairwise fun p q => r p + r q < ‖P p - P q‖) {h : ℂ → ℂ}
    (hc : ContinuousOn h (holedPlane P r)) (h0 : ∀ w ∈ holedPlane P r, h w ≠ 0) :
    ∃ L : ℂ → ℂ, Continuous L ∧ ∀ w ∈ holedPlane P r, h w =
      Complex.exp (L w) * ∏ q, (w - P q) ^ loopTurns (fun t => h (P q + r q * t)) := by
  set κ : ι → ℤ := fun q => loopTurns fun t => h (P q + r q * t)
  set E : ℂ → ℂ := fun w => ∏ q, (w - P q) ^ κ q
  have hne : ∀ w ∈ holedPlane P r, ∀ q, w - P q ≠ 0 := fun w hw q e => by
    have := hw q
    rw [e, norm_zero] at this
    linarith [hr q]
  have hE0 : ∀ w ∈ holedPlane P r, E w ≠ 0 := fun w hw =>
    Finset.prod_ne_zero_iff.2 fun q _ => zpow_ne_zero _ (hne w hw q)
  have hEc : ContinuousOn E (holedPlane P r) := continuousOn_finsetProd _ fun q _ =>
    (continuous_id.sub continuous_const).continuousOn.zpow₀ _ fun w hw => .inl (hne w hw q)
  -- the turns of the product along any loop
  have hEturn : ∀ {α : Circle → ℂ}, Continuous α → (∀ t, α t ∈ holedPlane P r) →
      loopTurns (E ∘ α) = ∑ q, κ q * loopTurns (fun t => α t - P q) := fun {α} hα hαK => by
    have hs : ∀ q, Continuous fun t => α t - P q := fun q => hα.sub continuous_const
    refine (loopTurns_prod Finset.univ (F := fun q t => (α t - P q) ^ κ q)
      (fun q => (hs q).zpow₀ _ fun t => .inl (hne _ (hαK t) q))
      fun q t => zpow_ne_zero _ (hne _ (hαK t) q)).trans ?_
    exact Finset.sum_congr rfl fun q _ => loopTurns_zpow (hs q) (fun t => hne _ (hαK t) q) _
  classical
  set h' : ℂ → ℂ := fun w => h w / E w
  have hc' : ContinuousOn h' (holedPlane P r) := hc.div hEc hE0
  have h0' : ∀ w ∈ holedPlane P r, h' w ≠ 0 := fun w hw => div_ne_zero (h0 w hw) (hE0 w hw)
  have hsplit : ∀ {α : Circle → ℂ}, Continuous α → (∀ t, α t ∈ holedPlane P r) →
      loopTurns (h ∘ α) = loopTurns (h' ∘ α) + loopTurns (E ∘ α) := fun {α} hα hαK => by
    rw [← loopTurns_mul (hc'.comp_continuous hα hαK) (fun t => h0' _ (hαK t))
      (hEc.comp_continuous hα hαK) fun t => hE0 _ (hαK t)]
    exact congrArg loopTurns (funext fun t => (div_mul_cancel₀ _ (hE0 _ (hαK t))).symm)
  have hone : ∀ q j, loopTurns (fun t : Circle => P q + r q * t - P j) =
      if q = j then 1 else 0 := fun q j => by
    split_ifs with hqj
    · subst hqj
      simpa using loopTurns_round (hr q)
    · have hlt : r q < ‖P q - P j‖ := by linarith [hd hqj, hr j]
      have hcj : P q - P j ≠ 0 := norm_pos_iff.1 ((hr q).trans hlt)
      have hc1 : Continuous fun t : Circle => 1 + (r q : ℂ) * t / (P q - P j) := by fun_prop
      have hre : ∀ t : Circle, 0 < (1 + (r q : ℂ) * t / (P q - P j)).re := fun t => by
        have h1 : ‖(r q : ℂ) * t / (P q - P j)‖ < 1 := by
          rw [norm_div, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
            Real.norm_of_nonneg (hr q).le, div_lt_one (norm_pos_iff.2 hcj)]
          exact hlt
        rw [Complex.add_re, Complex.one_re]
        exact neg_lt_iff_pos_add'.1 (abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt h1)).1
      rw [show (fun t : Circle => P q + r q * t - P j) =
          (fun _ => P q - P j) * fun t : Circle => 1 + (r q : ℂ) * t / (P q - P j) from
          funext fun t => by simp only [Pi.mul_apply]; field_simp; exact add_sub_right_comm _ _ _,
        loopTurns_mul continuous_const (fun _ => hcj) hc1
          fun t e => (hre t).ne' (by rw [e, Complex.zero_re]),
        loopTurns_const hcj, loopTurns_eq_zero_of_re_pos hc1 hre, add_zero]
  have hrim : ∀ q, loopTurns (fun t : Circle => h' (P q + r q * t)) = 0 := fun q => by
    have e := hsplit (α := fun t : Circle => P q + r q * t) (by fun_prop)
      (rim_mem_holedPlane hr hd q)
    rw [hEturn (by fun_prop) (rim_mem_holedPlane hr hd q)] at e
    simp only [hone, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true] at e
    have : κ q = loopTurns (h' ∘ fun t : Circle => P q + r q * t) + κ q := e
    exact (add_eq_right.1 this.symm)
  obtain ⟨L, hL, hLe⟩ := exists_log_holedPlane hr hd hc' h0' hrim
  exact ⟨L, hL, fun w hw => by rw [hLe w hw]; exact (div_mul_cancel₀ _ (hE0 w hw)).symm⟩

/-- **The turns along a loop** are the sum over the discs of the turns on the rim times the turns
of the loop round the centre. -/
theorem loopTurns_comp_eq_sum (hr : ∀ q, 0 < r q)
    (hd : Pairwise fun p q => r p + r q < ‖P p - P q‖) {h : ℂ → ℂ}
    (hc : ContinuousOn h (holedPlane P r)) (h0 : ∀ w ∈ holedPlane P r, h w ≠ 0) {γ : Circle → ℂ}
    (hγ : Continuous γ) (hγK : ∀ t, γ t ∈ holedPlane P r) :
    loopTurns (h ∘ γ) = ∑ q, loopTurns (fun t => h (P q + r q * t)) *
      loopTurns (fun t => γ t - P q) := by
  obtain ⟨L, hL, hLe⟩ := exists_exp_mul_prod_eq hr hd hc h0
  have hne : ∀ q t, γ t - P q ≠ 0 := fun q t e => by
    have := hγK t q
    rw [e, norm_zero] at this
    exact (hr q).not_ge this
  have hs : ∀ q, Continuous fun t => γ t - P q := fun q => hγ.sub continuous_const
  have hp : ∀ q, Continuous fun t => (γ t - P q) ^ loopTurns (fun t => h (P q + r q * t)) :=
    fun q => (hs q).zpow₀ _ fun t => .inl (hne q t)
  rw [show h ∘ γ = (fun t => Complex.exp (L (γ t))) * fun t =>
      ∏ q, (γ t - P q) ^ loopTurns (fun t => h (P q + r q * t)) from
    funext fun t => hLe _ (hγK t)]
  refine (loopTurns_mul (Complex.continuous_exp.comp (hL.comp hγ)) (fun t => Complex.exp_ne_zero _)
    (continuous_finsetProd Finset.univ fun q _ => hp q)
    (fun t => Finset.prod_ne_zero_iff.2 fun q _ => zpow_ne_zero _ (hne q t))).trans ?_
  refine Eq.trans (congrArg₂ (· + ·) (loopTurns_exp (hL.comp hγ))
    (loopTurns_prod Finset.univ hp fun q t => zpow_ne_zero _ (hne q t))) ?_
  rw [zero_add]
  exact Finset.sum_congr rfl fun q _ => loopTurns_zpow (hs q) (hne q) _

end FloerTheory.AbsoluteGrading
