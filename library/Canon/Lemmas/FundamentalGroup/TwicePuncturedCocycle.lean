import Canon.Lemmas.FundamentalGroup.CocycleUnion
import Canon.Lemmas.Manifold3.SeifertFibred.TubeModel
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.Topology.LogChange

/-!
# Cocycles on a sphere without three points

A cocycle on the paths off a point `c 0` of the image of a chart `c` of the plane is read on the
punctured image through `exp`: its values on loops there are powers of its value on one turn, up
to conjugation, and one turn in another chart at the same point is such a power. On the Riemann
sphere without `0`, `1`, `∞` there is a cocycle with any two given values `g`, `h` on the turns
about `0` and `1`; on a turn about `∞` it takes the value `(h * g)⁻¹`.

* `VanKampen.IsCocycleOn.exists_eq_conj_turn`: loops in a punctured chart.
* `VanKampen.exists_isCocycleOn_thricePunctured`: the cocycle on the sphere without three points.
-/

open Set Topology unitInterval
open scoped Real

namespace VanKampen

variable {X H : Type*} [TopologicalSpace X] [Group H] {s : Set X} {Φ : ∀ a b : X, Path a b → H}

section Periodic

variable {e : C(ℂ, X)}

/-- The value on the images of segments is additive. -/
theorem IsCocycleOn.segment_mul (hΦ : IsCocycleOn s Φ) (he : ∀ z, e z ∈ s) (a b c : ℂ) :
    Φ _ _ ((Path.segment a c).map e.continuous) =
      Φ _ _ ((Path.segment a b).map e.continuous) *
        Φ _ _ ((Path.segment b c).map e.continuous) := by
  rw [← hΦ.map_trans e he]
  exact hΦ.map_eq e he _ _

omit [Group H] in
/-- The value on the image of a segment does not change under a period. -/
theorem segment_add_period (Φ : ∀ a b : X, Path a b → H) {T : ℂ} (hT : ∀ z, e (z + T) = e z)
    (a b : ℂ) :
    Φ _ _ ((Path.segment (a + T) (b + T)).map e.continuous) =
      Φ _ _ ((Path.segment a b).map e.continuous) :=
  congr_of_forall_eq Φ _ _ fun t => by
    simp only [Path.map_coe, Function.comp_apply, Path.segment_apply]
    rw [← hT (AffineMap.lineMap a b (t : ℝ))]
    congr 1
    simp only [AffineMap.lineMap_apply_module, smul_add]
    module

/-- Along any number of periods the value is conjugate to a power of the value along one. -/
theorem IsCocycleOn.segment_int_period (hΦ : IsCocycleOn s Φ) (he : ∀ z, e z ∈ s) {T : ℂ}
    (hT : ∀ z, e (z + T) = e z) (a b : ℂ) (n : ℤ) :
    Φ _ _ ((Path.segment a (a + n * T)).map e.continuous) =
      Φ _ _ ((Path.segment a b).map e.continuous) *
          Φ _ _ ((Path.segment b (b + T)).map e.continuous) ^ n *
        (Φ _ _ ((Path.segment a b).map e.continuous))⁻¹ := by
  let F : ℂ → ℂ → H := fun u v => Φ _ _ ((Path.segment u v).map e.continuous)
  have hF : ∀ u v w, F u w = F u v * F v w := hΦ.segment_mul he
  have hF1 : ∀ u, F u u = 1 := fun u => mul_eq_left.1 (hF u u u).symm
  have hFi : ∀ u v, F v u = (F u v)⁻¹ := fun u v =>
    eq_inv_of_mul_eq_one_right (by rw [← hF, hF1])
  have hTn : ∀ (m : ℤ) z, e (z + m * T) = e z := by
    intro m
    induction m using Int.induction_on with
    | zero => simp
    | succ m ih => exact fun z => by rw [← ih z, ← hT (z + (m : ℤ) * T)]; push_cast; ring_nf
    | pred m ih =>
      intro z
      rw [← ih z, ← hT (z + ((-(m : ℤ) - 1 : ℤ) : ℂ) * T)]
      push_cast
      ring_nf
  have hshift : ∀ (m : ℤ) u v, F (u + m * T) (v + m * T) = F u v := fun m =>
    segment_add_period Φ (hTn m)
  have hpow : ∀ m : ℤ, F b (b + m * T) = F b (b + T) ^ m := by
    intro m
    induction m using Int.induction_on with
    | zero => simpa using hF1 b
    | succ m ih =>
      rw [zpow_add, zpow_one, hF b (b + (m : ℤ) * T) (b + ((m : ℤ) + 1 : ℤ) * T), ih,
        show b + (((m : ℤ) + 1 : ℤ) : ℂ) * T = b + T + ((m : ℤ) : ℂ) * T by push_cast; ring,
        hshift]
    | pred m ih =>
      have h := hF b (b + ((-(m : ℤ) - 1 : ℤ) : ℂ) * T) (b + ((-(m : ℤ) : ℤ) : ℂ) * T)
      rw [show F (b + ((-(m : ℤ) - 1 : ℤ) : ℂ) * T) (b + ((-(m : ℤ) : ℤ) : ℂ) * T) =
        F b (b + T) by rw [← hshift (-(m : ℤ) - 1) b (b + T)]; congr 1; push_cast; ring, ih] at h
      rw [zpow_sub, zpow_one, eq_mul_inv_iff_mul_eq, h]
  change F a (a + n * T) = F a b * F b (b + T) ^ n * (F a b)⁻¹
  rw [hF a b, hF b (b + n * T) (a + n * T), hshift, hpow, hFi a b, mul_assoc]

end Periodic

/-- The turn `exp` of a chart. -/
noncomputable abbrev chartExp {c : ℂ → X} (hc : Continuous c) : C(ℂ, X) :=
  ⟨fun z => c (Complex.exp z), hc.comp Complex.continuous_exp⟩

/-- A loop inside a punctured chart has, up to conjugation, the value of a power of one turn. -/
theorem IsCocycleOn.exists_eq_conj_turn (hΦ : IsCocycleOn s Φ) {c : ℂ → X} (hc : Continuous c)
    (hcs : ∀ z, z ≠ 0 → c z ∈ s) (a : ℂ) {x : X} (l : Path x x) {v : I → ℂ} (hv : Continuous v)
    (hv0 : ∀ t, v t ≠ 0) (hloop : v 0 = v 1) (hl : ∀ t, l t = c (v t)) :
    ∃ (u : H) (n : ℤ), Φ _ _ l =
      u * Φ _ _ ((Path.segment a (a + (2 * π * Complex.I))).map (chartExp hc).continuous) ^ n * u⁻¹ := by
  obtain ⟨L, hL, hexp⟩ := Complex.exists_continuous_log_of_ne_zero hv hv0
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (show Complex.exp (L 1) = Complex.exp (L 0) by rw [hexp, hexp, hloop])
  have he : ∀ z, chartExp hc z ∈ s := fun z => hcs _ (Complex.exp_ne_zero _)
  have hT : ∀ z, chartExp hc (z + (2 * π * Complex.I)) = chartExp hc z := fun z => by
    simp [Complex.exp_add, Complex.exp_two_pi_mul_I]
  let P : Path (L 0) (L 0 + n * (2 * π * Complex.I)) := ⟨⟨L, hL⟩, rfl, hn⟩
  refine ⟨Φ _ _ ((Path.segment (L 0) a).map (chartExp hc).continuous), n, ?_⟩
  rw [← hΦ.segment_int_period he hT, ← hΦ.map_eq _ he P]
  exact congr_of_forall_eq Φ _ _ fun t => by simp [P, hl, hexp]

/-- A turn of a chart is conjugate to a power of a turn of any other chart at the same point. -/
theorem IsCocycleOn.exists_turn_eq_conj (hΦ : IsCocycleOn s Φ) {c d : ℂ → X}
    (hc : IsOpenEmbedding c) (hd : IsOpenEmbedding d) (h0 : c 0 = d 0)
    (hcs : ∀ z, z ≠ 0 → c z ∈ s) (hds : ∀ z, z ≠ 0 → d z ∈ s) (a b : ℂ) :
    ∃ (u : H) (n : ℤ), Φ _ _ ((Path.segment a (a + (2 * π * Complex.I))).map (chartExp hc.continuous).continuous) =
      u * Φ _ _ ((Path.segment b (b + (2 * π * Complex.I))).map (chartExp hd.continuous).continuous) ^ n * u⁻¹ := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hd.isOpen_range.preimage hc.continuous) 0
    ⟨0, h0.symm⟩
  -- a small turn of the first chart inside the second
  set a' : ℂ := ((Real.log (ε / 2) : ℝ) : ℂ) with ha'
  have he : ∀ z, chartExp hc.continuous z ∈ s := fun z => hcs _ (Complex.exp_ne_zero _)
  have hT : ∀ z, chartExp hc.continuous (z + (2 * π * Complex.I)) = chartExp hc.continuous z := fun z => by
    simp [Complex.exp_add, Complex.exp_two_pi_mul_I]
  let l : Path (chartExp hc.continuous a') (chartExp hc.continuous a') :=
    ((Path.segment a' (a' + (2 * π * Complex.I))).map (chartExp hc.continuous).continuous).cast rfl (hT a').symm
  have hmem : ∀ t, l t ∈ range d := by
    intro t
    refine hball ?_
    rw [mem_ball_zero_iff, Complex.norm_exp, show ((Path.segment a' (a' + (2 * π * Complex.I))) t).re =
      Real.log (ε / 2) by simp [AffineMap.lineMap_apply_module, ha']; ring,
      Real.exp_log (half_pos hε)]
    linarith
  choose v hv using hmem
  have hvc : Continuous v := hd.isEmbedding.continuous_iff.2 (by
    rw [show d ∘ v = fun t => l t from funext hv]
    exact l.continuous)
  have hv0 : ∀ t, v t ≠ 0 := fun t h => by
    have h1 : c (Complex.exp (Path.segment a' (a' + (2 * π * Complex.I)) t)) = c 0 := by
      rw [h0, ← h, hv]
      rfl
    exact Complex.exp_ne_zero _ (hc.injective h1)
  obtain ⟨u, n, hu⟩ := hΦ.exists_eq_conj_turn hd.continuous hds b l hvc hv0
    (hd.injective (by rw [hv, hv, l.source, l.target])) fun t => (hv t).symm
  refine ⟨Φ _ _ ((Path.segment a a').map (chartExp hc.continuous).continuous) * u, n, ?_⟩
  have hone := hΦ.segment_int_period he hT a a' 1
  have hl : Φ _ _ ((Path.segment a' (a' + (2 * π * Complex.I))).map (chartExp hc.continuous).continuous) =
      Φ _ _ l := congr_of_forall_eq Φ _ _ fun t => rfl
  rw [zpow_one, hl, hu] at hone
  rw [show Φ _ _ ((Path.segment a (a + (2 * π * Complex.I))).map (chartExp hc.continuous).continuous) =
    Φ _ _ ((Path.segment a (a + ((1 : ℤ) : ℂ) * (2 * π * Complex.I))).map (chartExp hc.continuous).continuous) from
      congr_of_forall_eq Φ _ _ fun t => by simp, hone]
  group

open Classical in
/-- The cocycle which counts turns about the zeros of a function, weighted by `g`. -/
theorem exists_isCocycleOn_turns {f : X → ℂ} {s : Set X} (hf : ContinuousOn f s)
    (h0 : ∀ x ∈ s, f x ≠ 0) (g : H) :
    ∃ Φ : ∀ a b : X, Path a b → H, IsCocycleOn s Φ ∧
      ∀ {a b : X} (p : Path a b) (L : I → ℂ) (n : ℤ), (∀ t, p t ∈ s) → Continuous L →
        (∀ t, Complex.exp (L t) = f (p t)) →
        L 1 - L 0 = Complex.log (f b) - Complex.log (f a) + n * (2 * π * Complex.I) → Φ _ _ p = g ^ n := by
  let P : ∀ a b : X, Path a b → ℤ → Prop := fun a b p n =>
    Complex.logChange (fun t => f (p t)) = Complex.log (f b) - Complex.log (f a) + n * (2 * π * Complex.I)
  let Φ : ∀ a b : X, Path a b → H := fun a b p =>
    if h : ∃ n, P a b p n then g ^ h.choose else 1
  have hperiod : (2 * π * Complex.I) ≠ 0 := by simp [Real.pi_ne_zero]
  have hval : ∀ {a b : X} (p : Path a b) (n : ℤ), P a b p n → Φ _ _ p = g ^ n := by
    intro a b p n hn
    have h : ∃ n, P a b p n := ⟨n, hn⟩
    simp only [Φ, dif_pos h]
    have h1 := h.choose_spec.symm.trans hn
    rw [Int.cast_injective (α := ℂ) (mul_right_cancel₀ hperiod (add_left_cancel h1))]
  have hcont : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ s) → Continuous fun t => f (p t) :=
    fun p hp => hf.comp_continuous p.continuous hp
  have hex : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ s) → ∃ n, P a b p n := by
    intro a b p hp
    have ha : f a ≠ 0 := h0 _ (by simpa using hp 0)
    have hb : f b ≠ 0 := h0 _ (by simpa using hp 1)
    obtain ⟨L, hL, hexp⟩ :=
      Complex.exists_continuous_log_of_ne_zero (hcont p hp) fun t => h0 _ (hp t)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (L 1 - L 0) = Complex.exp (Complex.log (f b) - Complex.log (f a)) by
        rw [Complex.exp_sub, Complex.exp_sub, hexp, hexp, Complex.exp_log ha,
          Complex.exp_log hb, p.source, p.target])
    exact ⟨n, by simp only [P, Complex.logChange_eq hL hexp, hn]⟩
  refine ⟨Φ, ⟨fun {a b c} p q hp hq => ?_, fun {a b} p q hp hq hpq => ?_⟩,
    fun {a b} p L n hp hL hexp hn => hval p n ?_⟩
  · obtain ⟨m, hm⟩ := hex p hp
    obtain ⟨n, hn⟩ := hex q hq
    obtain ⟨L, hL, hLe⟩ :=
      Complex.exists_continuous_log_of_ne_zero (hcont p hp) fun t => h0 _ (hp t)
    obtain ⟨M, hM, hMe⟩ :=
      Complex.exists_continuous_log_of_ne_zero (hcont q hq) fun t => h0 _ (hq t)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
      (show Complex.exp (L 1) = Complex.exp (M 0) by rw [hLe, hMe, p.target, q.source])
    let L' : Path (L 0) (L 1) := ⟨⟨L, hL⟩, rfl, rfl⟩
    let M' : Path (L 1) (M 1 + k * (2 * π * Complex.I)) :=
      ⟨⟨fun t => M t + k * (2 * π * Complex.I), hM.add continuous_const⟩, hk.symm, rfl⟩
    rw [hval p m hm, hval q n hn, ← zpow_add]
    refine hval _ _ ?_
    simp only [P, Complex.logChange_eq hL hLe, Complex.logChange_eq hM hMe] at hm hn
    simp only [P]
    rw [Complex.logChange_eq (ℓ := fun t => (L'.trans M') t) (L'.trans M').continuous
      (γ := fun t => f (p.trans q t)) fun t => ?_, Path.target, Path.source]
    · push_cast
      linear_combination hm + hn - hk
    · simp only [Path.trans_apply]
      split_ifs
      · exact hLe _
      · simp [M', Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, hMe]
  · obtain ⟨m, hm⟩ := hex p hp
    obtain ⟨F⟩ := hpq
    have hFc : Continuous fun x : I × I => f (F x : X) :=
      hf.comp_continuous (continuous_subtype_val.comp F.continuous) fun x => (F x).2
    obtain ⟨L, hL, hLe⟩ := Complex.exists_continuous_log_square hFc fun x => h0 _ (F x).2
    have hconst : ∀ r : I, (r = 0 ∨ r = 1) → ∀ t, L (t, r) = L (0, r) := by
      intro r hr t
      have key := Complex.eq_of_continuous_of_forall_exists_int_mul
        (g := fun t => L (t, r) - L (0, r))
        ((hL.comp (continuous_id.prodMk continuous_const)).sub continuous_const) (fun t => ?_) t 0
      · simpa [sub_eq_zero] using key
      obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1
        (show Complex.exp (L (t, r)) = Complex.exp (L (0, r)) by
          rw [hLe, hLe]
          rcases hr with rfl | rfl <;> simp)
      exact ⟨k, sub_eq_iff_eq_add'.2 hk⟩
    rw [hval p m hm, hval q m]
    have e0 : Complex.logChange (fun t => f (p t)) = L (0, 1) - L (0, 0) :=
      Complex.logChange_eq (ℓ := fun t => L (0, t))
        (hL.comp (continuous_const.prodMk continuous_id)) fun t => by rw [hLe]; simp
    have e1 : Complex.logChange (fun t => f (q t)) = L (1, 1) - L (1, 0) :=
      Complex.logChange_eq (ℓ := fun t => L (1, t))
        (hL.comp (continuous_const.prodMk continuous_id)) fun t => by rw [hLe]; simp
    simp only [P] at hm ⊢
    rw [e1, hconst 1 (Or.inr rfl) 1, hconst 0 (Or.inl rfl) 1, ← e0, hm]
  · simp only [P, Complex.logChange_eq hL hexp, hn]

/-- On the clockwise half circle about `1 / 2` on the side of negative real part the logarithm
changes by one clockwise turn more than its principal value. -/
theorem exists_log_half_turn {R : ℝ} (hR : 1 / 2 < R) :
    ∃ L : I → ℂ, Continuous L ∧
      (∀ t : I, Complex.exp (L t) =
        1 / 2 + R * Complex.exp (-(((π / 2 + t * π : ℝ) : ℂ) * Complex.I))) ∧
      L 1 - L 0 = Complex.log (1 / 2 + R * Complex.I) - Complex.log (1 / 2 - R * Complex.I) +
        (-1 : ℤ) * (2 * π * Complex.I) := by
  have hR0 : (0 : ℝ) < R := lt_trans (by norm_num) hR
  let w : I → ℂ := fun t => 1 / 2 + R * Complex.exp (-(((π / 2 + t * π : ℝ) : ℂ) * Complex.I))
  have hexp : ∀ x : ℝ, (Complex.exp (-((x : ℂ) * Complex.I))).re = Real.cos x ∧
      (Complex.exp (-((x : ℂ) * Complex.I))).im = -Real.sin x := fun x => by
    simp [Complex.exp_re, Complex.exp_im]
  have hre : ∀ t, (w t).re = 1 / 2 - R * Real.sin (t * π) := fun t => by
    simp only [w, Complex.add_re, Complex.re_ofReal_mul, (hexp _).1, add_comm (π / 2) _,
      Real.cos_add_pi_div_two]
    norm_num [sub_eq_add_neg]
  have him : ∀ t, (w t).im = -(R * Real.cos (t * π)) := fun t => by
    simp only [w, Complex.add_im, Complex.im_ofReal_mul, (hexp _).2, add_comm (π / 2) _,
      Real.sin_add_pi_div_two]
    norm_num
  have hslit : ∀ t, -(w t) ∈ Complex.slitPlane := by
    intro t
    rw [Complex.mem_slitPlane_iff, Complex.neg_re, Complex.neg_im, hre, him]
    by_cases h : Real.cos (t * π) = 0
    · left
      have h1 : Real.sin (t * π) = 1 := by
        have h2 := Real.sin_sq_add_cos_sq (t * π)
        have h3 : 0 ≤ Real.sin (t * π) := Real.sin_nonneg_of_nonneg_of_le_pi
          (mul_nonneg t.2.1 Real.pi_nonneg) (mul_le_of_le_one_left Real.pi_nonneg t.2.2)
        rw [h] at h2
        nlinarith
      rw [h1]
      linarith
    · right
      simp [h, hR0.ne']
  have hc : Continuous fun t => -(w t) := by fun_prop
  refine ⟨fun t => Complex.log (-(w t)) + π * Complex.I, (hc.clog hslit).add continuous_const,
    fun t => ?_, ?_⟩
  · rw [Complex.exp_add, Complex.exp_log (Complex.slitPlane_ne_zero (hslit t)),
      Complex.exp_pi_mul_I]
    simp [w]
  · have h0 : w 0 = 1 / 2 - R * Complex.I :=
      Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
    have h1 : w 1 = 1 / 2 + R * Complex.I :=
      Complex.ext (by rw [hre]; simp) (by rw [him]; simp)
    simp only [h0, h1, Complex.log, norm_neg]
    rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos (by simpa using hR0),
      Complex.arg_neg_eq_arg_add_pi_of_im_neg (by simpa using hR0)]
    push_cast
    ring

section Sphere

open OnePoint Canon.Models.RiemannSphereOnePoint

/-- A chart of the Riemann sphere at the point `∞` around `1 / 2`. -/
noncomputable def inftyShift : OnePoint ℂ ≃ₜ OnePoint ℂ :=
  sphereInvHomeomorph.trans (Homeomorph.addRight (1 / 2 : ℂ)).onePointCongr

/-- **The cocycle of the sphere without three points.** For `g, h` in a group there are a
cocycle on the paths of the Riemann sphere off `0, 1, ∞` and charts at these points, whose turns
have the values `g`, `h` and, up to conjugation, `(h * g)⁻¹`. -/
theorem exists_isCocycleOn_thricePunctured (g h : H) :
    ∃ (Φ : ∀ a b : OnePoint ℂ, Path a b → H) (d : Fin 3 → ℂ → OnePoint ℂ)
      (hd : ∀ i, IsOpenEmbedding (d i)) (a : Fin 3 → ℂ),
      IsCocycleOn ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}ᶜ) Φ ∧
      (∀ i, d i 0 = ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞] i) ∧
      (∀ i z, z ≠ 0 → d i z ∈ ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}ᶜ : Set _)) ∧
      ∀ i, Φ _ _ ((Path.segment (a i) (a i + (2 * π * Complex.I))).map (chartExp (hd i).continuous).continuous) =
        ![g, h, (h * g)⁻¹] i := by
  let f₀ : OnePoint ℂ → ℂ := fun x => x.elim 0 id
  let f₁ : OnePoint ℂ → ℂ := fun x => x.elim 0 fun z => 1 - z
  let A : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {z | z ≠ 0 ∧ z.re < 2 / 3}
  let B : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' {z | z ≠ 1 ∧ 1 / 3 < z.re}
  have hA : IsOpen A := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_ne.inter (isOpen_lt Complex.continuous_re continuous_const))
  have hB : IsOpen B := OnePoint.isOpenEmbedding_coe.isOpenMap _
    (isOpen_ne.inter (isOpen_lt continuous_const Complex.continuous_re))
  have hf : ∀ φ : ℂ → ℂ, Continuous φ → ∀ S : Set ℂ,
      ContinuousOn (fun x : OnePoint ℂ => x.elim 0 φ) (((↑) : ℂ → OnePoint ℂ) '' S) := by
    rintro φ hφ S _ ⟨z, -, rfl⟩
    exact ((OnePoint.isOpenEmbedding_coe.continuousAt_iff
      (g := fun x : OnePoint ℂ => x.elim 0 φ)).1 hφ.continuousAt).continuousWithinAt
  obtain ⟨Φ₀, hΦ₀, hv₀⟩ := exists_isCocycleOn_turns (f := f₀) (hf id continuous_id _)
    (s := A) (by rintro _ ⟨z, hz, rfl⟩; exact hz.1) g
  obtain ⟨Φ₁, hΦ₁, hv₁⟩ := exists_isCocycleOn_turns (f := f₁)
    (hf (fun z => 1 - z) (by fun_prop) _) (s := B)
    (by rintro _ ⟨z, hz, rfl⟩; exact sub_ne_zero.2 (Ne.symm hz.1)) h
  -- on the common strip both are trivial
  obtain ⟨Φ, hΦ, hΦA, hΦB⟩ := exists_isCocycleOn_union_of_eq hA hB hΦ₀ hΦ₁ fun {a b} p hpA hpB => by
    have hreal : ∀ t, f₀ (p t) ∈ Complex.slitPlane ∧ f₁ (p t) ∈ Complex.slitPlane := by
      intro t
      obtain ⟨z, ⟨-, hz⟩, hzp⟩ := hpA t
      obtain ⟨z', ⟨-, hz'⟩, hzp'⟩ := hpB t
      obtain rfl : z' = z := OnePoint.coe_injective (hzp'.trans hzp.symm)
      rw [← hzp]
      exact ⟨Or.inl (show (0 : ℝ) < z'.re by linarith),
        Or.inl (show (0 : ℝ) < (1 - z').re by simp; linarith)⟩
    rw [hv₀ p (fun t => Complex.log (f₀ (p t))) 0 hpA
        (((hf id continuous_id _).comp_continuous p.continuous hpA).clog fun t => (hreal t).1)
        (fun t => Complex.exp_log (Complex.slitPlane_ne_zero (hreal t).1)) (by simp),
      hv₁ p (fun t => Complex.log (f₁ (p t))) 0 hpB
        (((hf (fun z => 1 - z) (by fun_prop) _).comp_continuous p.continuous hpB).clog
          fun t => (hreal t).2)
        (fun t => Complex.exp_log (Complex.slitPlane_ne_zero (hreal t).2)) (by simp)]
    simp
  have hAB : A ∪ B = ({((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), ∞}ᶜ : Set _) := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp [A, B]
    | coe z =>
      simp only [A, B, mem_union, OnePoint.coe_injective.mem_set_image, mem_ofPred_eq,
        mem_compl_iff, mem_insert_iff, mem_singleton_iff, OnePoint.coe_eq_coe,
        OnePoint.coe_ne_infty, or_false, not_or]
      constructor
      · rintro (⟨h0, hz⟩ | ⟨h1, hz⟩)
        · exact ⟨h0, fun e => by rw [e] at hz; norm_num at hz⟩
        · exact ⟨fun e => by rw [e] at hz; norm_num at hz, h1⟩
      · intro hz
        rcases lt_or_ge z.re (2 / 3) with h | h
        · exact Or.inl ⟨hz.1, h⟩
        · exact Or.inr ⟨hz.2, lt_of_lt_of_le (by norm_num) h⟩
  rw [hAB] at hΦ
  -- the three charts
  let D : ℂ → ℂ := Manifold3.discMap 0 (1 / 4)
  have hD : IsOpenEmbedding D := Manifold3.isOpenEmbedding_discMap 0 (by norm_num)
  have hDn : ∀ z, ‖D z‖ < 1 / 4 := fun z =>
    mem_ball_zero_iff.1 (Manifold3.discMap_mem_ball 0 (by norm_num) z)
  have hD0 : D 0 = 0 := Manifold3.discMap_zero _ _
  have hDne : ∀ z, z ≠ 0 → D z ≠ 0 := fun z hz h => hz (hD.injective (h.trans hD0.symm))
  set r : ℝ := 1 / 4 * (√2)⁻¹ with hr
  have hr0 : 0 < r := by positivity
  have hDexp : ∀ θ : ℝ, D (Complex.exp (θ * Complex.I)) = r * Complex.exp (θ * Complex.I) := by
    intro θ
    simp [D, Manifold3.discMap, Complex.norm_exp_ofReal_mul_I, hr]
    norm_num
  let d : Fin 3 → ℂ → OnePoint ℂ :=
    ![fun z => (D z : ℂ), fun z => ((1 - D z : ℂ) : OnePoint ℂ),
      fun z => inftyShift ((D z : ℂ) : OnePoint ℂ)]
  have hd : ∀ i, IsOpenEmbedding (d i) := by
    intro i
    fin_cases i
    · exact OnePoint.isOpenEmbedding_coe.comp hD
    · exact OnePoint.isOpenEmbedding_coe.comp
        ((Homeomorph.subLeft (1 : ℂ)).isOpenEmbedding.comp hD)
    · exact inftyShift.isOpenEmbedding.comp (OnePoint.isOpenEmbedding_coe.comp hD)
  have hd2 : ∀ z, z ≠ 0 → d 2 z = (((D z)⁻¹ + 1 / 2 : ℂ) : OnePoint ℂ) := fun z hz => by
    simp [d, inftyShift, sphereInvHomeomorph, sphereInv_coe_of_ne (hDne z hz)]
  refine ⟨Φ, d, hd, ![0, 0, (π / 2 : ℝ) * Complex.I], hΦ, fun i => ?_, fun i z hz => ?_,
    fun i => ?_⟩
  · fin_cases i <;> simp [d, hD0, inftyShift, sphereInvHomeomorph]
  · have h1 := hDn z
    have h0 := hDne z hz
    fin_cases i
    · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, d, Matrix.cons_val_zero,
        OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false, not_or, Fin.zero_eta]
      exact ⟨h0, fun e => by rw [e] at h1; norm_num at h1⟩
    · simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, d, Fin.mk_one,
        Matrix.cons_val_one, Matrix.cons_val_zero, OnePoint.coe_eq_coe, OnePoint.coe_ne_infty,
        or_false, not_or]
      exact ⟨fun e => by rw [← sub_eq_zero.1 e] at h1; norm_num at h1,
        fun e => h0 (by simpa using e)⟩
    · change d 2 z ∈ _
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, hd2 z hz,
        OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false, not_or]
      have h4 : 4 < ‖(D z)⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)]
        linarith
      constructor <;> intro e
      · rw [add_eq_zero_iff_eq_neg.1 e] at h4
        norm_num at h4
      · rw [eq_sub_of_add_eq e] at h4
        norm_num at h4
  · have hturn : ∀ t : I, (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I)) t) =
        (((t : ℝ) * (2 * π) : ℝ) : ℂ) * Complex.I := fun t => by
      simp [AffineMap.lineMap_apply_module]
      ring
    -- a turn of a chart centred at `0` or at `1`
    have hloop : ∀ (f : OnePoint ℂ → ℂ) (c : ℂ → OnePoint ℂ) (hc : Continuous c),
        (∀ z, f (c z) = D z) → ∀ t : I,
        Complex.exp ((Real.log r : ℂ) + (t : ℝ) * (2 * π * Complex.I)) =
          f ((Path.segment (0 : ℂ) (0 + (2 * π * Complex.I))).map (chartExp hc).continuous t) := by
      intro f c hc hfc t
      change _ = f (c (Complex.exp (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I)) t)))
      rw [hfc, hturn, hDexp, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr0]
      congr 2
      push_cast
      ring
    have hend : ∀ c : ℂ → OnePoint ℂ, c (Complex.exp (0 + (2 * π * Complex.I))) = c (Complex.exp 0) := fun c => by
      simp [Complex.exp_two_pi_mul_I]
    fin_cases i
    · -- the turn about `0`
      have hin : ∀ t, (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I))).map (chartExp (hd 0).continuous).continuous t ∈
          A := fun t => ⟨_, ⟨hDne _ (Complex.exp_ne_zero _), by
        linarith [Complex.re_le_norm (D (Complex.exp (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I)) t))),
          hDn (Complex.exp (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I)) t))]⟩, rfl⟩
      refine (hΦA _ hin).trans ((hv₀ _ (fun t => (Real.log r : ℂ) + (t : ℝ) * (2 * π * Complex.I)) 1 hin
        (by fun_prop) (hloop f₀ _ (hd 0).continuous fun z => rfl) ?_).trans (zpow_one g))
      change _ = Complex.log (f₀ (d 0 (Complex.exp (0 + (2 * π * Complex.I))))) -
        Complex.log (f₀ (d 0 (Complex.exp 0))) + _
      rw [hend (d 0)]
      simp
    · -- the turn about `1`
      have hin : ∀ t, (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I))).map (chartExp (hd 1).continuous).continuous t ∈
          B := fun t => ⟨_, ⟨fun e => hDne _ (Complex.exp_ne_zero _) (sub_eq_self.1 e), by
        simp only [Complex.sub_re, Complex.one_re]
        linarith [Complex.re_le_norm (D (Complex.exp (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I)) t))),
          hDn (Complex.exp (Path.segment (0 : ℂ) (0 + (2 * π * Complex.I)) t))]⟩, rfl⟩
      refine (hΦB _ hin).trans ((hv₁ _ (fun t => (Real.log r : ℂ) + (t : ℝ) * (2 * π * Complex.I)) 1 hin
        (by fun_prop) (hloop f₁ _ (hd 1).continuous fun z => sub_sub_cancel 1 (D z)) ?_).trans
          (zpow_one h))
      change _ = Complex.log (f₁ (d 1 (Complex.exp (0 + (2 * π * Complex.I))))) -
        Complex.log (f₁ (d 1 (Complex.exp 0))) + _
      rw [hend (d 1)]
      simp
    · -- the turn about `∞`
      have hR : 1 / 2 < r⁻¹ := by
        rw [one_div, inv_lt_inv₀ (by norm_num) hr0, hr]
        have : (√2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (Real.one_le_sqrt.2 (by norm_num))
        linarith
      obtain ⟨L, hL, hLe, hLn⟩ := exists_log_half_turn hR
      let w : I → ℂ := fun t =>
        1 / 2 + ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-(((π / 2 + t * π : ℝ) : ℂ) * Complex.I))
      have hw : ∀ t : I, (w t).re ≤ 1 / 2 ∧ w t ≠ 0 := by
        refine fun t => ⟨?_, fun e => Complex.exp_ne_zero (L t) ((hLe t).trans e)⟩
        have h1 : Real.cos (π / 2 + t * π) ≤ 0 := Real.cos_nonpos_of_pi_div_two_le_of_le
          (le_add_of_nonneg_right (mul_nonneg t.2.1 Real.pi_nonneg))
          (by linarith [mul_le_of_le_one_left Real.pi_nonneg t.2.2, Real.pi_pos])
        simp only [w, Complex.add_re, Complex.re_ofReal_mul, ← neg_mul, ← Complex.ofReal_neg,
          Complex.exp_ofReal_mul_I_re, Real.cos_neg]
        norm_num
        exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hr0.le) h1
      set a : ℂ := (π / 2 : ℝ) * Complex.I with ha
      set m : ℂ := a + π * Complex.I with hm
      have hd2' : ∀ θ : ℝ, d 2 (Complex.exp (θ * Complex.I)) = ((1 / 2 +
          ((r⁻¹ : ℝ) : ℂ) * Complex.exp (-((θ : ℂ) * Complex.I)) : ℂ) : OnePoint ℂ) := fun θ => by
        rw [hd2 _ (Complex.exp_ne_zero _), hDexp, mul_inv, Complex.exp_neg, Complex.ofReal_inv,
          add_comm]
      have hfst : ∀ t : I, (Path.segment a m).map (chartExp (hd 2).continuous).continuous t =
          ((w t : ℂ) : OnePoint ℂ) := fun t => by
        change d 2 (Complex.exp (Path.segment a m t)) = _
        rw [show Path.segment a m t = ((π / 2 + t * π : ℝ) : ℂ) * Complex.I by
          simp [AffineMap.lineMap_apply_module, ha, hm]; ring, hd2']
      have hsnd : ∀ t : I, (Path.segment m (a + (2 * π * Complex.I))).map (chartExp (hd 2).continuous).continuous t =
          ((1 - w t : ℂ) : OnePoint ℂ) := fun t => by
        change d 2 (Complex.exp (Path.segment m (a + (2 * π * Complex.I)) t)) = _
        rw [show Path.segment m (a + (2 * π * Complex.I)) t = ((π + (π / 2 + t * π) : ℝ) : ℂ) * Complex.I by
          simp [AffineMap.lineMap_apply_module, ha, hm]; ring, hd2']
        congr 1
        simp only [w, Complex.ofReal_add, add_mul, neg_add, Complex.exp_add, Complex.exp_neg,
          Complex.exp_pi_mul_I]
        ring
      have hw0 : w 0 = 1 / 2 - ((r⁻¹ : ℝ) : ℂ) * Complex.I := by
        simp [w, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
        ring
      have hw1 : w 1 = 1 / 2 + ((r⁻¹ : ℝ) : ℂ) * Complex.I := by
        simp [w, Complex.exp_neg, Complex.exp_add, add_mul, Complex.exp_pi_mul_I,
          Complex.exp_pi_div_two_mul_I, Complex.inv_I]
      have hsA : ∀ t, (Path.segment a m).map (chartExp (hd 2).continuous).continuous t ∈ A :=
        fun t => ⟨w t, ⟨(hw t).2, by linarith [(hw t).1]⟩, (hfst t).symm⟩
      have hsB : ∀ t, (Path.segment m (a + (2 * π * Complex.I))).map (chartExp (hd 2).continuous).continuous t ∈ B :=
        fun t => ⟨1 - w t, ⟨fun e => (hw t).2 (sub_eq_self.1 e), by
          rw [Complex.sub_re, Complex.one_re]; linarith [(hw t).1]⟩, (hsnd t).symm⟩
      have hv₀' : Φ _ _ ((Path.segment a m).map (chartExp (hd 2).continuous).continuous) =
          g ^ (-1 : ℤ) := by
        refine (hΦA _ hsA).trans (hv₀ _ L (-1) hsA hL (fun t => ?_) ?_)
        · rw [hfst]
          exact hLe t
        · rw [hLn, ← hw0, ← hw1]
          have e0 := hfst 0
          have e1 := hfst 1
          rw [Path.source] at e0
          rw [Path.target] at e1
          rw [e0, e1]
          rfl
      have hv₁' : Φ _ _ ((Path.segment m (a + (2 * π * Complex.I))).map (chartExp (hd 2).continuous).continuous) =
          h ^ (-1 : ℤ) := by
        refine (hΦB _ hsB).trans (hv₁ _ L (-1) hsB hL (fun t => ?_) ?_)
        · rw [hsnd]
          exact (hLe t).trans (sub_sub_cancel 1 (w t)).symm
        · rw [hLn, ← hw0, ← hw1]
          have e0 := hsnd 0
          have e1 := hsnd 1
          rw [Path.source] at e0
          rw [Path.target] at e1
          rw [e0, e1]
          simp [f₁]
      change Φ _ _ ((Path.segment a (a + (2 * π * Complex.I))).map (chartExp (hd 2).continuous).continuous) =
        (h * g)⁻¹
      rw [hΦ.segment_mul (fun z => ?_) a m (a + (2 * π * Complex.I)), hv₀', hv₁', zpow_neg_one, zpow_neg_one,
        mul_inv_rev]
      rw [← hAB]
      change d 2 (Complex.exp z) ∈ A ∪ B
      rw [hAB]
      have h0 := hDne _ (Complex.exp_ne_zero z)
      have h1 := hDn (Complex.exp z)
      simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff,
        hd2 _ (Complex.exp_ne_zero z), OnePoint.coe_eq_coe, OnePoint.coe_ne_infty, or_false,
        not_or]
      have h4 : 4 < ‖(D (Complex.exp z))⁻¹‖ := by
        rw [norm_inv, lt_inv_comm₀ (by norm_num) (norm_pos_iff.2 h0)]
        linarith
      constructor <;> intro e
      · rw [add_eq_zero_iff_eq_neg.1 e] at h4
        norm_num at h4
      · rw [eq_sub_of_add_eq e] at h4
        norm_num at h4

end Sphere

end VanKampen
