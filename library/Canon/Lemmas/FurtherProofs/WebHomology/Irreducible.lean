/-
Bundles which are that of the Hopf link on a ball have no reducible connections.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Stabilizer
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Components
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Part
import Canon.Lemmas.FurtherProofs.WebHomology.HopfFunctions
import Canon.Lemmas.FurtherProofs.WebHomology.Visible

/-!
# Connections on marked bundles

The Hopf link in the ball of a marked bundle consists of two circles.  The isotropy of the bundle
acts as conjugation by `i` at the first circle, and by `j` when one goes round it.  So a connection
has no parallel imaginary section.

## Main result

* `FurtherProofs.WebHomology.IsMarked.isIrreducibleOver`
-/

open scoped Manifold Quaternion Topology RealInnerProductSpace
open Set Metric Filter

noncomputable section

namespace FurtherProofs.WebHomology

open Orbifold TightWeb
open InstantonKnot (re_apply_of_map_mul)

/-! ### Roots of functions on the circle -/

/-- The function `a` has a continuous square root. -/
private def HasRoot (a : Circle → ℂ) : Prop :=
  ∃ ρ : Circle → ℂ, Continuous ρ ∧ ∀ z, ρ z ^ 2 = a z

private theorem re_div_pos {a b : ℂ} (h : 0 < ⟪a, b⟫) : 0 < (b / a).re := by
  have h1 : (b / a).re = ⟪a, b⟫ / Complex.normSq a := by
    rw [Complex.div_re, Complex.inner, ← add_div]
    simp [mul_comm]
  rw [h1]
  exact div_pos h (Complex.normSq_pos.2 fun h2 => h.ne' (by rw [h2, inner_zero_left]))

/-- Functions which point to the same side have roots together. -/
private theorem HasRoot.of_re_pos {a b : Circle → ℂ} (h : HasRoot a) (ha : Continuous a)
    (hb : Continuous b) (hab : ∀ z, 0 < (b z / a z).re) : HasRoot b := by
  obtain ⟨ρ, hρ, hρa⟩ := h
  have h0 (z) : a z ≠ 0 := fun h => (hab z).ne' (by rw [h, div_zero, Complex.zero_re])
  refine ⟨fun z => ρ z * (b z / a z) ^ (1 / 2 : ℂ), hρ.mul ?_, fun z => ?_⟩
  · exact (hb.div ha h0).cpow continuous_const fun z => .inl (hab z)
  · rw [mul_pow, hρa, ← Complex.cpow_nat_mul]
    simp [mul_div_cancel₀ _ (h0 z)]

/-- The inclusion of the unit circle has no continuous root. -/
private theorem not_hasRoot_coe : ¬ HasRoot fun z => (z : ℂ) := by
  rintro ⟨ρ, hρ, h⟩
  let g (t : ℝ) : ℂ := Complex.exp (t / 2 * Complex.I)
  have h1 (t : ℝ) : ρ (Circle.exp t) ^ 2 = g t ^ 2 := by
    rw [← Complex.exp_nat_mul]
    refine (h _).trans ((Circle.coe_exp t).trans (congrArg Complex.exp ?_))
    push_cast
    ring
  have h2 : ρ (Circle.exp (2 * Real.pi)) = ρ (Circle.exp 0) := by simp
  have h3 : g (2 * Real.pi) = g 0 := by
    obtain h3 | h3 := isPreconnected_univ.eq_or_eq_neg_of_sq_eq
      (hρ.comp Circle.exp.continuous).continuousOn (by fun_prop) (fun t _ => h1 t)
      fun _ => Complex.exp_ne_zero _
    · exact (h3 trivial).symm.trans (h2.trans (h3 trivial))
    · exact neg_injective ((h3 trivial).symm.trans (h2.trans (h3 trivial)))
  have h4 : g (2 * Real.pi) = -1 := by
    simp only [g]
    push_cast
    rw [mul_div_cancel_left₀ _ two_ne_zero, Complex.exp_pi_mul_I]
  have h5 : g 0 = 1 := by simp [g]
  norm_num [h4, h5] at h3

/-- The signs of two square roots act on three units of the imaginary quaternions. -/
private theorem exists_units : ∃ i j k : ℍ[ℝ], (∀ a b : ℤˣ, signTurn a b i = ((b : ℤ) : ℝ) • i ∧
    signTurn a b j = ((a : ℤ) : ℝ) • j ∧ signTurn a b k = (((a * b : ℤˣ) : ℤ) : ℝ) • k) ∧
      ∀ q : ℍ[ℝ], q.re = 0 → ⟪i, q⟫ = 0 → ⟪j, q⟫ = 0 → ⟪k, q⟫ = 0 → q = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : ℍ[ℝ], i.re = 0 ∧ i.imI = 1 ∧ i.imJ = 0 ∧ i.imK = 0 :=
    ⟨⟨0, 1, 0, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨j, hj⟩ : ∃ j : ℍ[ℝ], j.re = 0 ∧ j.imI = 0 ∧ j.imJ = 1 ∧ j.imK = 0 :=
    ⟨⟨0, 0, 1, 0⟩, rfl, rfl, rfl, rfl⟩
  obtain ⟨k, hk⟩ : ∃ k : ℍ[ℝ], k.re = 0 ∧ k.imI = 0 ∧ k.imJ = 0 ∧ k.imK = 1 :=
    ⟨⟨0, 0, 0, 1⟩, rfl, rfl, rfl, rfl⟩
  refine ⟨i, j, k, fun a b => ⟨?_, ?_, ?_⟩, fun q h0 h1 h2 h3 => ?_⟩
  iterate 3 rw [signTurn_apply]; ext <;> simp [hi, hj, hk]
  rw [Quaternion.inner_def] at h1 h2 h3
  ext <;> simp_all

/-! ### Loops in the ball -/

variable {N : Type*} [TopologicalSpace N] {φ : OpenPartialHomeomorph N Space}

/-- Continuous maps to the ball are continuous maps to the part over the ball. -/
private theorem exists_continuous (hφ : closedBall 0 1 ⊆ φ.target) {Z : Type*} [TopologicalSpace Z]
    {y : Z → Space} (hy : Continuous y) (h : ∀ z, y z ∈ ball 0 1) :
    ∃ c : Z → unitPart φ, Continuous c ∧ ∀ z, φ (c z) = y z := by
  have h1 (z) : y z ∈ φ.target := hφ (ball_subset_closedBall (h z))
  refine ⟨fun z => ⟨φ.symm (y z), φ.map_target (h1 z), ?_⟩, ?_, fun z => φ.right_inv (h1 z)⟩
  · rw [mem_preimage, φ.right_inv (h1 z)]
    exact h z
  · exact (φ.continuousOn_symm.comp_continuous hy h1).subtype_mk _

/-- The first circle of the Hopf link goes once round the second one. -/
private theorem exists_circle (hφ : closedBall 0 1 ⊆ φ.target) :
    ∃ c : Circle → unitPart φ, Continuous c ∧ ∀ z, (hopfFunctions (φ (c z))).1 = 0 ∧
      0 < ⟪(hopfFunctions (φ (c z))).2, -(starRingEnd ℂ) z⟫ := by
  have h1 (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have h2 := Circle.normSq_coe z
    rwa [Complex.normSq_apply, ← sq, ← sq] at h2
  have h2 (z : Circle) : (hopfFunctions !₂[(z : ℂ).re / 4 - 1 / 8, (z : ℂ).im / 4, 0]).1 = 0 := by
    refine Complex.ext ?_ ?_
    · simp [hopfFunctions]
      linarith [h1 z]
    · simp [hopfFunctions]
  obtain ⟨c, hc, h⟩ := exists_continuous hφ
    (y := fun z : Circle => !₂[(z : ℂ).re / 4 - 1 / 8, (z : ℂ).im / 4, 0]) (by fun_prop)
    fun z => mem_ball_zero_iff.2 ((norm_lt_of_mem_hopfLink (mem_hopfLink_iff.2 (.inl (h2 z)))).trans
      one_half_lt_one)
  refine ⟨c, hc, fun z => ⟨by rw [h, h2], ?_⟩⟩
  rw [h]
  simp [hopfFunctions, Complex.inner]
  nlinarith [h1 z]

/-- Small loops round the first circle of the Hopf link. -/
private theorem exists_small_circle (hφ : closedBall 0 1 ⊆ φ.target) {x : unitPart φ}
    (hx : (hopfFunctions (φ x)).1 = 0) {P : unitPart φ → Prop} (hP : ∀ᶠ y in 𝓝 x, P y) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ c : Circle → unitPart φ, Continuous c ∧
      ∀ z, P (c z) ∧ (hopfFunctions (φ (c z))).1 = ε • (z : ℂ) := by
  -- a disc which meets the circle in the given point
  let s (w : ℂ) : ℝ := √(1 - 16 * (w.re + w.im ^ 2))
  let y (w : ℂ) : Space := !₂[s w * (φ x 0 + 1 / 8) - 1 / 8, s w * φ x 1, w.im]
  have hy : Continuous y := by fun_prop
  have h1 : 1 / 16 - ((φ x 0 + 1 / 8) ^ 2 + φ x 1 ^ 2 + φ x 2 ^ 2) = 0 := congrArg Complex.re hx
  have h2 : φ x 2 = 0 := congrArg Complex.im hx
  have hy0 : y 0 = φ x := by
    ext i
    fin_cases i <;> simp [y, s, h2]
  have h0 : y 0 ∈ ball 0 1 := hy0 ▸ x.2.2
  obtain ⟨c, hc, hcy⟩ := exists_continuous hφ (y := fun w : y ⁻¹' ball 0 1 => y w)
    (hy.comp continuous_subtype_val) fun w => w.2
  have hc0 : c ⟨0, h0⟩ = x := Subtype.ext (φ.injOn (c _).2.1 x.2.1 ((hcy _).trans hy0))
  have h3 : ∀ᶠ w in 𝓝 (0 : ℂ), ∀ a : y ⁻¹' ball 0 1, (a : ℂ) = w → P (c a) := by
    rw [← eventually_comap, ← nhds_subtype_eq_comap (x := (0 : ℂ)) (h := h0)]
    exact hc.continuousAt.eventually (hc0 ▸ hP)
  have h4 : ∀ᶠ w in 𝓝 (0 : ℂ), 16 * (w.re + w.im ^ 2) < 1 :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simp)
  obtain ⟨ε, hε, h⟩ := nhds_basis_closedBall.eventually_iff.1
    ((hy.continuousAt.eventually_mem (isOpen_ball.mem_nhds h0)).and (h3.and h4))
  have h5 (z : Circle) : ε • (z : ℂ) ∈ closedBall 0 ε := by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hε.le]
  refine ⟨ε, hε, fun z => c ⟨ε • z, (h (h5 z)).1⟩, hc.comp (by fun_prop), fun z =>
    ⟨(h (h5 z)).2.1 _ rfl, ?_⟩⟩
  rw [hcy]
  have h6 := Real.sq_sqrt (sub_nonneg.2 (h (h5 z)).2.2.le)
  refine Complex.ext ?_ rfl
  show 1 / 16 - ((s _ * _ - 1 / 8 + 1 / 8) ^ 2 + (s _ * _) ^ 2 + (ε • (z : ℂ)).im ^ 2) = _
  linear_combination s (ε • z) ^ 2 * h1 - h6 / 16 + s (ε • z) ^ 2 * φ x 2 * h2

/-- Near the first circle of the Hopf link the first function has no root, nor has it with a
factor. -/
private theorem false_of_sq_eq (hφ : closedBall 0 1 ⊆ φ.target) {ψ : unitPart φ → ℂ × ℂ}
    (hψ : Continuous ψ) (hn : IsNearHopf φ ψ) {x : unitPart φ} (hx : (ψ x).1 = 0)
    {v ρ : unitPart φ → ℂ} (hv : Continuous v) (hv0 : v x ≠ 0)
    (h : ∀ᶠ y in 𝓝 x, ContinuousAt ρ y ∧ ρ y ^ 2 = (ψ y).1 * v y) : False := by
  have h1 : ∀ᶠ y in 𝓝 x, v y ≠ 0 ∧ 0 < (v x / v y).re := by
    refine (hv.continuousAt.eventually_ne hv0).and (continuousAt_const.eventually_lt
      (Complex.continuous_re.continuousAt.comp (continuousAt_const.div hv.continuousAt hv0)) ?_)
    simp [hv0]
  obtain ⟨ε, hε, c, hc, hcP⟩ := exists_small_circle hφ ((eq_zero_iff (hn.1 x)).1 hx) (h.and h1)
  have h2 (z : Circle) : 0 < ⟪(ψ (c z)).1, (z : ℂ)⟫ := by
    have h3 := hn.1 (c z)
    rw [(hcP z).2] at h3
    exact h3.elim (fun h4 => absurd h4.2 (smul_ne_zero hε.ne' z.coe_ne_zero)) fun h4 =>
      (mul_pos_iff_of_pos_left hε).1 (h4.trans_eq (real_inner_smul_right _ _ _))
  have h3 (z : Circle) : (ψ (c z)).1 ≠ 0 := fun h => (h2 z).ne' (by rw [h, inner_zero_left])
  have h4 : HasRoot fun z => (ψ (c z)).1 * v (c z) :=
    ⟨ρ ∘ c, continuous_iff_continuousAt.2 fun z => (hcP z).1.1.1.comp hc.continuousAt,
      fun z => (hcP z).1.1.2⟩
  have h5 : HasRoot fun z => (ψ (c z)).1 * v x := h4.of_re_pos (by fun_prop) (by fun_prop) fun z =>
    (mul_div_mul_left _ _ (h3 z)).symm ▸ (hcP z).1.2.2
  obtain ⟨σ, hσ, h6⟩ : HasRoot fun z => z * v x := h5.of_re_pos (by fun_prop) (by fun_prop) fun z =>
    (mul_div_mul_right _ _ hv0).symm ▸ re_div_pos (h2 z)
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (v x)⁻¹ two_pos
  exact not_hasRoot_coe ⟨fun z => σ z * s, by fun_prop, fun z => by
    rw [mul_pow, h6, hs, mul_inv_cancel_right₀ hv0]⟩

variable [ChartedSpace Space N] [OrbifoldSpace (𝓡 3) N]

/-- Imaginary sections of the bundle of the Hopf link have zeros. -/
private theorem exists_eq_zero (hφ : closedBall 0 1 ⊆ φ.target)
    {T : MetricFrame (𝓡 3) (unitPart φ) 3} {F : QuaternionBundle T} {ψ : unitPart φ → ℂ × ℂ}
    {U : unitPart φ → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F.IsHopfBy ψ U) (hψ : IsHopfMap (𝓡 3) ψ)
    (hn : IsNearHopf φ ψ) {f : unitPart φ → ℍ[ℝ]} (hf : F.IsSmooth f) (hre : ∀ x, (f x).re = 0) :
    ∃ x, f x = 0 := by
  by_contra! h0
  have hψc := hψ.contMDiff.continuous
  obtain ⟨i, j, k, hs, hq⟩ := exists_units
  -- two components vanish at the first circle
  have hj {x : unitPart φ} (hx : (ψ x).1 = 0) : ⟪U x j, f x⟫ = 0 := by
    by_contra h1
    obtain ⟨ρ, hρ⟩ := h.exists_root hf (k := fun a _ => a) (m := Prod.fst) (fun a b => (hs a b).2.1)
      contDiff_fst fun _ _ _ _ => rfl
    refine false_of_sq_eq hφ hψc hn hx (v := 1) (ρ := ρ) continuous_one one_ne_zero
      ((hρ x h1).mono fun y ⟨h2, u, v, h3, h4⟩ => ⟨h2, ?_⟩)
    simp [h4, ← h3]
  have hk {x : unitPart φ} (hx : (ψ x).1 = 0) : ⟪U x k, f x⟫ = 0 := by
    by_contra h1
    obtain ⟨ρ, hρ⟩ := h.exists_root hf (k := fun a b => a * b) (m := fun p => p.1 * p.2)
      (fun a b => (hs a b).2.2) (contDiff_fst.mul contDiff_snd) fun a b u v => by push_cast; ring
    refine false_of_sq_eq hφ hψc hn hx (v := fun y => (ψ y).2) (ρ := ρ) hψc.snd
      (fun h2 => hψ.ne_zero x (Prod.ext hx h2))
      ((hρ x h1).mono fun y ⟨h2, u, v, h3, h4⟩ => ⟨h2, ?_⟩)
    simp [h4, ← h3, mul_pow]
  have hi {x : unitPart φ} (hx : (ψ x).1 = 0) : ⟪U x i, f x⟫ ≠ 0 := fun h1 => by
    have h2 (p : ℍ[ℝ]) : ⟪p, (U x).symm (f x)⟫ = ⟪U x p, f x⟫ := by
      rw [← (U x).inner_map_map, (U x).apply_symm_apply]
    have h3 := re_apply_of_map_mul (h.map_mul x) ((U x).symm (f x))
    rw [(U x).apply_symm_apply, hre] at h3
    exact h0 x ((U x).symm.map_eq_zero_iff.1 (hq _ h3.symm ((h2 i).trans h1)
      ((h2 j).trans (hj hx)) ((h2 k).trans (hk hx))))
  -- the other one gives a root along the circle
  obtain ⟨ρ, hρ⟩ := h.exists_root hf (k := fun _ b => b) (m := Prod.snd) (fun a b => (hs a b).1)
    contDiff_snd fun _ _ _ _ => rfl
  obtain ⟨c, hc, hcP⟩ := exists_circle hφ
  have h1 (z : Circle) := (hρ _ (hi ((eq_zero_iff (hn.1 (c z))).2 (hcP z).1))).self_of_nhds
  have h2 : HasRoot fun z => (ψ (c z)).2 :=
    ⟨ρ ∘ c, continuous_iff_continuousAt.2 fun z => (h1 z).1.comp hc.continuousAt, fun z => by
      obtain ⟨-, u, v, h3, h4⟩ := h1 z
      exact h4.trans (congrArg Prod.snd h3)⟩
  have h3 : Continuous fun z => (hopfFunctions (φ (c z))).2 :=
    isHopfMap_hopfFunctions.contMDiff.continuous.snd.comp (φ.continuousOn.comp_continuous
      (continuous_subtype_val.comp hc) fun z => (c z).2.1)
  have h4 : HasRoot fun z => (hopfFunctions (φ (c z))).2 := h2.of_re_pos (by fun_prop) h3 fun z =>
    re_div_pos ((hn.2 (c z)).resolve_left fun h => (hcP z).2.ne' (by rw [h.2, inner_zero_left]))
  obtain ⟨σ, hσ, h5⟩ : HasRoot fun z => -(starRingEnd ℂ) z :=
    h4.of_re_pos h3 (by fun_prop) fun z => re_div_pos (hcP z).2
  exact not_hasRoot_coe ⟨fun z => Complex.I * (starRingEnd ℂ) (σ z), by fun_prop, fun z => by
    rw [mul_pow, ← map_pow, h5]
    simp⟩

/-- **Connections on marked bundles are irreducible**, also over the ball. -/
theorem IsMarked.isIrreducibleOver {T : MetricFrame (𝓡 3) N 3} {F : QuaternionBundle T}
    (h : IsMarked F φ) (hφ : closedBall 0 1 ⊆ φ.target) {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (ha : F.IsConnection A) : F.IsIrreducibleOver (unitPart φ) A := by
  obtain ⟨ψ, hψ, hn, U, hU⟩ := h
  intro f hf x hx
  have h1 : IsPreconnected (unitPart φ : Set N) := by
    have h1 : ball 0 1 ⊆ φ.target := ball_subset_closedBall.trans hφ
    rw [show (unitPart φ : Set N) = φ.symm '' ball 0 1 from
      (φ.symm_image_eq_source_inter_preimage h1).symm]
    exact (convex_ball _ _).isPreconnected.image _ (φ.continuousOn_symm.mono h1)
  obtain ⟨y, hy⟩ := exists_eq_zero (f := fun y => f y.1) hφ hU hψ hn
    (MetricBundle.isSmooth_iff.2 fun y => ((F.isIdentification_onPart
      (j := (unitPart φ).openPartialHomeomorphSubtypeCoe ⟨y⟩) fun _ _ => rfl).isSmoothAt_comp_iff
        (mem_univ y)).2 (hf y.1 y.2).1) fun y => (hf y.1 y.2).2.1
  have h2 := MetricBundle.norm_eq_of_deriv_eq_zero (F := (F.recentre ha.1).toMetricBundle) (f := f)
    (unitPart φ).isOpen h1 (fun z hz => (hf z hz).1.isDiffAt) (fun z hz i =>
      (QuaternionBundle.deriv_recentre ha.1 i f z).trans
        (congrArg (fun v : PiLp 2 fun _ : Fin 3 => ℍ[ℝ] => v i) (hf z hz).2.2)) hx y.2
  rwa [hy, norm_zero, norm_eq_zero] at h2

end FurtherProofs.WebHomology
