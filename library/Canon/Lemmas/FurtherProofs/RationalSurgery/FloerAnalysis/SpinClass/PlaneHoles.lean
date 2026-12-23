/-
Turns of functions without zeros on a convex set with finitely many round holes.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass.PuncturedTurns

/-!
# Turns about several holes

A function without zeros on a closed convex set of the plane less disjoint discs turns along a
loop there the sum, over the discs, of its turns round the disc times those of the loop about the
centre.  For, divided by powers of the distances to the centres it extends over the discs.

## Main results

* `FloerAnalysis.SpinClass.winds_circle_inside`, `winds_circle_outside`: round circles.
* `FloerAnalysis.SpinClass.exists_extension_ball`: functions without turns extend over a disc.
* `FloerAnalysis.SpinClass.winds_of_holes`: the sum formula.
* `FloerAnalysis.SpinClass.winds_round_of_holes`: the sum formula for round loops.
* `FloerAnalysis.SpinClass.winds_ring`: a hole on a circle between two others.
-/

open scoped Topology Real
open Set Filter Metric Function PoleDegree EulerVect

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass

open _root_.FloerAnalysis.SpinClass

/-- A circle goes once about the points inside. -/
theorem winds_circle_inside {c p : ℂ} {ρ : ℝ} (h : dist p c < ρ) :
    Winds (fun θ => c + ρ * rim θ - p) 1 := by
  have hρ : 0 < ρ := dist_nonneg.trans_lt h
  have hne : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ θ, (ρ : ℂ) * rim θ + (τ : ℂ) * (c - p) ≠ 0 := fun τ hτ θ e => by
    have h1 := congrArg (‖·‖) (eq_neg_of_add_eq_zero_left e)
    simp only [norm_neg, norm_mul, norm_rim, mul_one, Complex.norm_real, Real.norm_of_nonneg hρ.le,
      Real.norm_of_nonneg hτ.1, ← dist_eq_norm] at h1
    rw [dist_comm] at h
    nlinarith [hτ.2, dist_nonneg (x := c) (y := p)]
  have hc : Winds (fun _ : ℝ => (ρ : ℂ)) 0 :=
    ⟨fun _ => Complex.log ρ, continuous_const,
      fun _ => Complex.exp_log (Complex.ofReal_ne_zero.2 hρ.ne'), by simp⟩
  have h1 := winds_of_homotopy (G := fun τ θ => (ρ : ℂ) * rim θ + (τ : ℂ) * (c - p))
    (by fun_prop [rim]) hne (fun τ _ θ => by simp only [periodic_rim θ]) (n := 1)
    (by simpa using hc.mul winds_rim)
  convert h1 using 1
  funext θ
  push_cast
  ring

/-- A circle does not go about the points outside. -/
theorem winds_circle_outside {c p : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h : ρ < dist p c) :
    Winds (fun θ => c + ρ * rim θ - p) 0 := by
  refine winds_zero_of_convex (μ := fun z => z - p) (convex_closedBall c ρ) (by fun_prop)
    (fun z hz e => ?_) (η := fun θ => c + ρ * rim θ) (by fun_prop [rim]) (fun θ => ?_)
    (fun θ => by simp only [periodic_rim θ])
  · rw [sub_eq_zero.1 e] at hz
    exact (mem_closedBall.1 hz).not_gt h
  · rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hρ]

/-- **Extension over a disc.**  A function without zeros on a closed set less an open disc which
does not turn round the disc extends without zeros. -/
theorem exists_extension_ball {C : Set ℂ} (hC : IsClosed C) {g : ℂ → ℂ} {c : ℂ} {ρ : ℝ}
    (hρ : 0 < ρ) (hg : ContinuousOn g (C \ ball c ρ)) (h0 : ∀ z ∈ C \ ball c ρ, g z ≠ 0)
    (h : Winds (fun θ => g (c + ρ * rim θ)) 0) :
    ∃ g' : ℂ → ℂ, ContinuousOn g' C ∧ (∀ z ∈ C, g' z ≠ 0) ∧ ∀ z ∈ C \ ball c ρ, g' z = g z := by
  classical
  obtain ⟨l, hl, hle⟩ := exists_log_extension (g := fun ζ => g (c + ρ * ζ)) h
  set e : ℂ → ℂ := fun z => Complex.exp (l ((z - c) / ρ))
  have he : Continuous e := Complex.continuous_exp.comp (hl.comp (by fun_prop))
  have hρ' : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hρ.ne'
  have hsphere : ∀ z, dist z c = ρ → e z = g z := fun z hz => by
    have hu : ‖(z - c) / (ρ : ℂ)‖ = 1 := by
      rw [norm_div, ← dist_eq_norm, hz, Complex.norm_real, Real.norm_of_nonneg hρ.le,
        div_self hρ.ne']
    have hrim : rim (Complex.arg ((z - c) / (ρ : ℂ))) = (z - c) / ρ := by
      have := Complex.norm_mul_exp_arg_mul_I ((z - c) / (ρ : ℂ))
      rw [hu, Complex.ofReal_one, one_mul] at this
      exact this
    show Complex.exp (l _) = _
    rw [← hrim, hle, hrim, mul_div_cancel₀ _ hρ', add_sub_cancel]
  refine ⟨fun z => if z ∈ ball c ρ then e z else g z, ?_, fun z hz => ?_, fun z hz => if_neg hz.2⟩
  · refine ContinuousOn.mono ?_
      (show C ⊆ closedBall c ρ ∪ C \ ball c ρ from fun z hz => by
        by_cases h : z ∈ ball c ρ
        exacts [Or.inl (ball_subset_closedBall h), Or.inr ⟨hz, h⟩])
    refine ContinuousOn.union_of_isClosed ?_ (hg.congr fun z hz => if_neg hz.2) isClosed_closedBall
      (hC.sdiff isOpen_ball)
    refine he.continuousOn.congr fun z hz => ?_
    by_cases h : z ∈ ball c ρ
    · exact if_pos h
    · show (if _ then _ else _) = _
      rw [if_neg h, hsphere z (le_antisymm hz (not_lt.1 h))]
  · show (if _ then _ else _) ≠ _
    split_ifs with h
    exacts [Complex.exp_ne_zero _, h0 z ⟨hz, h⟩]

/-- **The sum formula.** -/
theorem winds_of_holes {C : Set ℂ} (hC : Convex ℝ C) (hCc : IsClosed C) {κ : Type*}
    (s : Finset κ) {c : κ → ℂ} {ρ : κ → ℝ} (hρ : ∀ i ∈ s, 0 < ρ i)
    (hsub : ∀ i ∈ s, closedBall (c i) (ρ i) ⊆ C)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (closedBall (c i) (ρ i)) (closedBall (c j) (ρ j)))
    {η : ℝ → ℂ} (hη : Continuous η) (hηp : Periodic η (2 * π))
    (hηC : ∀ θ, η θ ∈ C \ ⋃ i ∈ s, ball (c i) (ρ i)) {k : κ → ℤ}
    (hk : ∀ i ∈ s, Winds (fun θ => η θ - c i) (k i)) {g : ℂ → ℂ}
    (hg : ContinuousOn g (C \ ⋃ i ∈ s, ball (c i) (ρ i)))
    (h0 : ∀ z ∈ C \ ⋃ i ∈ s, ball (c i) (ρ i), g z ≠ 0) {m : κ → ℤ}
    (hm : ∀ i ∈ s, Winds (fun θ => g (c i + ρ i * rim θ)) (m i)) :
    Winds (fun θ => g (η θ)) (∑ i ∈ s, m i * k i) := by
  classical
  induction s using Finset.induction generalizing g with
  | empty =>
    simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty, sdiff_empty] at hg h0 hηC
    simpa using winds_zero_of_convex hC hg h0 hη hηC hηp
  | @insert a s ha ih =>
    set U : Set ℂ := ⋃ i ∈ s, ball (c i) (ρ i) with hU
    rw [show ⋃ i ∈ insert a s, ball (c i) (ρ i) = ball (c a) (ρ a) ∪ U by
      simp [hU]] at hg h0 hηC
    rw [show C \ (ball (c a) (ρ a) ∪ U) = (C \ U) \ ball (c a) (ρ a) by ext z; simp; tauto]
      at hg h0 hηC
    have has : a ∈ insert a s := Finset.mem_insert_self a s
    have his : ∀ i ∈ s, i ∈ insert a s := fun i hi => Finset.mem_insert_of_mem hi
    have hρa := hρ a has
    set D : Set ℂ := (C \ U) \ ball (c a) (ρ a)
    set f : ℂ → ℂ := fun z => (z - c a) ^ (-m a) with hf
    have hne : ∀ z ∈ D, z - c a ≠ 0 := fun z hz e => hz.2 (by
      rw [sub_eq_zero.1 e]
      exact mem_ball_self hρa)
    have hfc : ContinuousOn f D := fun z hz =>
      ((continuousAt_zpow₀ (z - c a) (-m a) (Or.inl (hne z hz))).comp
        (f := fun z => z - c a) (by fun_prop)).continuousWithinAt
    have hgm : Winds (fun θ => g (c a + ρ a * rim θ) * f (c a + ρ a * rim θ)) 0 := by
      have h1 := (hm a has).mul
        (winds_zpow (winds_circle_inside (c := c a) (p := c a) (ρ := ρ a) (by simpa using hρa))
          (-m a))
      simpa [hf] using h1
    have hcl : IsClosed (C \ U) := hCc.sdiff (isOpen_biUnion fun i _ => isOpen_ball)
    obtain ⟨G, hG, hG0, hGe⟩ := exists_extension_ball hcl hρa (hg.mul hfc)
      (fun z hz => mul_ne_zero (h0 z hz) (zpow_ne_zero _ (hne z hz))) hgm
    have hcirc : ∀ i ∈ s, ∀ θ, c i + ρ i * rim θ ∈ D := fun i hi θ => by
      have hmem : c i + ρ i * rim θ ∈ closedBall (c i) (ρ i) := by
        rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one,
          Complex.norm_real, Real.norm_of_nonneg (hρ i (his i hi)).le]
      refine ⟨⟨hsub i (his i hi) hmem, fun h => ?_⟩, fun h => ?_⟩
      · obtain ⟨j, hj, hjb⟩ := mem_iUnion₂.1 h
        by_cases e : j = i
        · subst e
          rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one,
            Complex.norm_real, Real.norm_of_nonneg (hρ j (his j hi)).le] at hjb
          exact lt_irrefl _ hjb
        · exact disjoint_left.1 (hd j (his j hj) i (his i hi) e) (ball_subset_closedBall hjb) hmem
      · exact disjoint_left.1 (hd a has i (his i hi) fun e => ha (e ▸ hi))
          (ball_subset_closedBall h) hmem
    have hrest := ih (fun i hi => hρ i (his i hi)) (fun i hi => hsub i (his i hi))
      (fun i hi j hj => hd i (his i hi) j (his j hj)) (fun θ => (hηC θ).1)
      (fun i hi => hk i (his i hi)) hG hG0 (fun i hi => by
        have hout : Winds (fun θ => c i + ρ i * rim θ - c a) 0 := by
          refine winds_circle_outside (hρ i (his i hi)).le (lt_of_not_ge fun hle => ?_)
          exact disjoint_left.1 (hd a has i (his i hi) fun e => ha (e ▸ hi))
            (mem_closedBall_self hρa.le) (mem_closedBall.2 hle)
        have h1 := (hm i (his i hi)).mul (winds_zpow hout (-m a))
        simp only [mul_zero, add_zero] at h1
        convert h1 using 1
        funext θ
        exact hGe _ (hcirc i hi θ))
    have h2 := hrest.mul (winds_zpow (hk a has) (m a))
    rw [Finset.sum_insert ha, add_comm]
    convert h2 using 1
    funext θ
    rw [hGe _ (hηC θ), Pi.mul_apply, hf, mul_assoc, ← zpow_add₀ (hne _ (hηC θ)), neg_add_cancel,
      zpow_zero, mul_one]

/-- **The sum formula for round loops.**  A circle in a disc less smaller discs, each of which it
holds or leaves out, turns the sum of the turns round those it holds. -/
theorem winds_round_of_holes {c₀ : ℂ} {R₀ : ℝ} {κ : Type*} [Fintype κ] {c : κ → ℂ} {ρ : κ → ℝ}
    (hρ : ∀ i, 0 < ρ i) (hsub : ∀ i, dist (c i) c₀ + ρ i ≤ R₀)
    (hd : ∀ i j, i ≠ j → ρ i + ρ j < dist (c i) (c j)) {p : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hp : dist p c₀ + r ≤ R₀) {k : κ → ℤ}
    (hk : ∀ i, (k i = 1 ∧ dist (c i) p + ρ i ≤ r) ∨ (k i = 0 ∧ r + ρ i ≤ dist (c i) p))
    {g : ℂ → ℂ} (hg : ContinuousOn g (closedBall c₀ R₀ \ ⋃ i, ball (c i) (ρ i)))
    (h0 : ∀ z ∈ closedBall c₀ R₀ \ ⋃ i, ball (c i) (ρ i), g z ≠ 0) {m : κ → ℤ}
    (hm : ∀ i, Winds (fun θ => g (c i + ρ i * rim θ)) (m i)) :
    Winds (fun θ => g (p + r * rim θ)) (∑ i, m i * k i) := by
  have hU : ⋃ i, ball (c i) (ρ i) = ⋃ i ∈ (Finset.univ : Finset κ), ball (c i) (ρ i) := by simp
  rw [hU] at hg h0
  have hon : ∀ θ, dist (p + r * rim θ) p = r := fun θ => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hr]
  refine winds_of_holes (convex_closedBall c₀ R₀) isClosed_closedBall Finset.univ
    (fun i _ => hρ i) (fun i _ => closedBall_subset_closedBall' (by linarith [hsub i]))
    (fun i _ j _ hij => closedBall_disjoint_closedBall (hd i j hij))
    (η := fun θ => p + r * rim θ) (by fun_prop [rim]) (fun θ => by simp only [periodic_rim θ])
    (fun θ => ⟨?_, fun h => ?_⟩) (fun i _ => ?_) hg h0 fun i _ => hm i
  · exact mem_closedBall.2 ((dist_triangle _ p c₀).trans (by rw [hon]; linarith))
  · obtain ⟨i, -, hi⟩ := mem_iUnion₂.1 h
    have h1 := hon θ
    have h2 := dist_triangle (c i) (p + r * rim θ) p
    have h3 := dist_triangle (p + r * rim θ) (c i) p
    rw [mem_ball] at hi
    rw [dist_comm (c i) (p + r * rim θ)] at h2
    rcases hk i with ⟨-, h⟩ | ⟨-, h⟩ <;> linarith
  · rcases hk i with ⟨e, h⟩ | ⟨e, h⟩ <;> rw [e]
    · exact winds_circle_inside (by linarith [hρ i])
    · exact winds_circle_outside hr (by linarith [hρ i])

/-- **A hole on a circle.**  Between two circles about one centre with a hole at a point between
them, the turns round the hole are those round the outer less those round the inner, and the
inner ones are those round every smaller circle of the domain. -/
theorem winds_ring {g : ℂ → ℂ} {G : Set ℂ} (hg : ContinuousOn g G) (h0 : ∀ u ∈ G, g u ≠ 0)
    {c z : ℂ} {R r a b ε : ℝ} (hz : dist z c = R) (hr : 0 < r) (hε : 0 < ε) (hra : r ≤ a)
    (haR : a + ε < R) (hRb : R + ε ≤ b)
    (hG : ∀ u, r ≤ dist u c → dist u c ≤ b → u ∉ ball z ε → u ∈ G) {m p : ℤ}
    (ha : Winds (fun θ => g (c + a * rim θ)) m) (hb : Winds (fun θ => g (c + b * rim θ)) p) :
    Winds (fun θ => g (c + r * rim θ)) m ∧ Winds (fun θ => g (z + ε * rim θ)) (p - m) := by
  have hon : ∀ (x : ℂ) (t θ : ℝ), 0 ≤ t → dist (x + t * rim θ) x = t := fun x t θ h => by
    rw [dist_eq_norm, add_sub_cancel_left, norm_mul, norm_rim, mul_one, Complex.norm_real,
      Real.norm_of_nonneg h]
  have hoff : ∀ u : ℂ, dist u c ≤ a → u ∉ ball z ε := fun u hu h => by
    rw [mem_ball] at h
    have e := dist_triangle z u c
    rw [hz, dist_comm z u] at e
    linarith
  have hex : ∀ (x : ℂ) (t : ℝ), (∀ θ, x + t * rim θ ∈ G) →
      ∃ n, Winds (fun θ => g (x + t * rim θ)) n := fun x t h =>
    exists_winds (g := fun θ => g (x + t * rim θ))
      (hg.comp_continuous (f := fun θ => x + t * rim θ) (by fun_prop [rim]) h)
      (fun θ => h0 _ (h θ)) fun θ => by simp only [periodic_rim θ]
  obtain ⟨n, hn⟩ := hex c r fun θ => hG _ (hon c r θ hr.le).ge
    ((hon c r θ hr.le).le.trans (by linarith)) (hoff _ ((hon c r θ hr.le).le.trans hra))
  obtain ⟨n', hn'⟩ := hex z ε fun θ => by
    have e := _root_.abs_dist_sub_le (z + ε * rim θ) z c
    rw [hon z ε θ hε.le, hz, abs_le] at e
    refine hG _ (by linarith) (by linarith) fun h => ?_
    rw [mem_ball, hon z ε θ hε.le] at h
    exact lt_irrefl _ h
  have hsub₁ : closedBall c a \ ⋃ _ : Fin 1, ball c r ⊆ G := fun u hu => by
    simp only [iUnion_const, Set.mem_sdiff, mem_closedBall, mem_ball, not_lt] at hu
    exact hG u hu.2 (hu.1.trans (by linarith)) (hoff u hu.1)
  have e1 := (winds_round_of_holes (κ := Fin 1) (c₀ := c) (R₀ := a) (c := fun _ => c)
    (ρ := fun _ => r) (fun _ => hr) (fun _ => by rw [dist_self]; linarith)
    (fun i j h => absurd (Subsingleton.elim i j) h) (p := c) (r := a) (by linarith) (by simp)
    (k := fun _ => 1) (fun _ => Or.inl ⟨rfl, by simpa using hra⟩) (hg.mono hsub₁)
    (fun u hu => h0 u (hsub₁ hu)) (m := fun _ => n) fun _ => hn).unique ha
  have hsub₂ : closedBall c b \ ⋃ i : Fin 2, ball (![c, z] i) (![r, ε] i) ⊆ G := fun u hu => by
    simp only [Set.mem_sdiff, mem_iUnion, Fin.exists_fin_two, mem_closedBall, Matrix.cons_val_zero,
      Matrix.cons_val_one, mem_ball, not_or, not_lt] at hu
    exact hG u hu.2.1 hu.1 (by simpa using hu.2.2)
  have e2 := (winds_round_of_holes (κ := Fin 2) (c₀ := c) (R₀ := b) (c := ![c, z]) (ρ := ![r, ε])
    (Fin.forall_fin_two.2 ⟨by simpa using hr, by simpa using hε⟩)
    (Fin.forall_fin_two.2 ⟨by simp; linarith, by simp [hz]; linarith⟩)
    (fun i j h => by
      fin_cases i <;> fin_cases j <;> first | exact absurd rfl h | skip
      all_goals simp [dist_comm c z, hz]
      all_goals linarith)
    (p := c) (r := b) (by linarith) (by simp) (k := fun _ => 1)
    (Fin.forall_fin_two.2
      ⟨Or.inl ⟨rfl, by simp; linarith⟩, Or.inl ⟨rfl, by simp [hz]; linarith⟩⟩)
    (hg.mono hsub₂) (fun u hu => h0 u (hsub₂ hu)) (m := ![n, n'])
    (Fin.forall_fin_two.2 ⟨by simpa using hn, by simpa using hn'⟩)).unique hb
  simp [Fin.sum_univ_two] at e1 e2
  subst e1
  exact ⟨hn, by rwa [show p - n = n' by omega]⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.SpinClass
