/-
The framing of a parked curve after the displacement of the binding.
-/
import Canon.Lemmas.Knot.TubeBoundary
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.FurtherProofs.ContactClass.ContactFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.FingerPhase
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.LegSystem
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Knot

/-!
# The framing of a displaced knot

The strip along a parked curve goes along with the displacement of the binding.  In the fingers it
lies on the side of the turning field, bent along the binding, and elsewhere it starts in the
direction of the turning field.  So if the parked curve has a null push, this field is a null field
of the displaced knot.

## Main results

* `FurtherProofs.ContactClass.isNullField_displaced`: the null field.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A derivative without zeros on an interval has one sign there. -/
theorem deriv_mul_deriv_pos {t : ℝ → ℝ} (ht : ContDiff ℝ ∞ t) {a b u v : ℝ}
    (h : ∀ x ∈ Icc a b, deriv t x ≠ 0) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    0 < deriv t u * deriv t v := by
  have hc : ContinuousOn (deriv t) (Icc a b) :=
    (contDiff_infty_iff_deriv.1 ht).2.continuous.continuousOn
  have key : ∀ {u v}, u ∈ Icc a b → v ∈ Icc a b → deriv t u < 0 → ¬0 < deriv t v :=
    fun {u v} hu hv h1 h2 => by
      obtain ⟨x, hx, hx0⟩ := isPreconnected_Icc.intermediate_value hu hv hc ⟨h1.le, h2.le⟩
      exact h x hx hx0
  rcases (h u hu).lt_or_gt with h1 | h1 <;> rcases (h v hv).lt_or_gt with h2 | h2
  · exact mul_pos_of_neg_of_neg h1 h2
  · exact absurd h2 (key hu hv h1)
  · exact absurd h1 (key hv hu h2)
  · exact mul_pos h1 h2

/-- On the legs a finger stands still. -/
theorem deriv_foldProfile_eq_zero {y : ℝ} (h1 : 1 ≤ |y|) (h3 : |y| ≤ 3) :
    deriv foldProfile y = 0 := by
  have hd : ∀ y, HasDerivAt foldProfile (deriv foldProfile y) y := fun y =>
    (contDiff_foldProfile.differentiable (by simp) y).hasDerivAt
  have key : ∀ {y : ℝ}, 1 ≤ y → y ≤ 3 → deriv foldProfile y = 0 := fun {y} h1 h3 => by
    have h : HasDerivWithinAt foldProfile 0 (Icc 1 3) y :=
      (hasDerivWithinAt_const y (Icc 1 3) (-1 : ℝ)).congr
        (fun x hx => foldProfile_of_mem hx.1 hx.2) (foldProfile_of_mem h1 h3)
    exact (uniqueDiffOn_Icc (by norm_num) y ⟨h1, h3⟩).eq_deriv _ (hd y).hasDerivWithinAt h
  obtain ⟨h4, h5⟩ := abs_le.1 h3
  rcases le_abs'.1 h1 with h | h
  · have h2 := deriv_comp_neg foldProfile y
    rw [show (fun x => foldProfile (-x)) = fun x => -foldProfile x from funext foldProfile_neg,
      deriv.fun_neg, key (y := -y) (by linarith) (by linarith)] at h2
    linarith
  · exact key h h5

/-- In a finger the strip and the bent turning field lie on one side of the curve. -/
theorem false_of_finger_eq {a B R c χ ψ' ζ ξ σ x : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hR : 0 < R)
    (hζ : 0 ≤ ζ) (hχ : 0 ≤ χ) (hχψ : χ * ψ' < 1) (hψ : 0 ≤ ψ' * ζ) (hσ : σ = B - R)
    (h1 : (1 - a) * ζ + a * χ = x * ξ)
    (h2 : (1 - a) * (B * (ψ' * ζ) - R * (1 - 2 * c)) + a * σ = x * (σ * (ψ' * ξ)))
    (h : c = 1 ∧ 0 < σ ∨ ξ = 0 ∧ ψ' = 0 ∧ (ζ = 0 → c = 0) ∧ (χ = 0 → σ < 0)) : False := by
  rcases h with ⟨rfl, h0⟩ | ⟨rfl, rfl, hc, h0⟩
  · have h3 : (1 - a) * (R * (ψ' * ζ + 1)) + a * (σ * (1 - χ * ψ')) = 0 := by
      rw [hσ] at h2 ⊢
      linear_combination h2 - (B - R) * ψ' * h1
    have h4 : 0 < R * (ψ' * ζ + 1) := mul_pos hR (by linarith)
    have h5 : 0 < σ * (1 - χ * ψ') := mul_pos h0 (by linarith)
    nlinarith [ha.1, ha.2, mul_nonneg (sub_nonneg.2 ha.2) h4.le, mul_nonneg ha.1 h5.le]
  · have h3 := mul_nonneg (sub_nonneg.2 ha.2) hζ
    have h4 := mul_nonneg ha.1 hχ
    have h5 : (1 - a) * ζ = 0 := by linarith
    have h6 : a * χ = 0 := by linarith
    rcases mul_eq_zero.1 h6 with rfl | h6
    · rw [hc (by simpa using h5)] at h2
      linarith
    · have h7 := h0 h6
      rcases mul_eq_zero.1 h5 with h8 | h8
      · obtain rfl : a = 1 := by linarith
        linarith
      · rw [hc h8] at h2
        rcases ha.2.eq_or_lt with rfl | h9
        · linarith
        · linarith [mul_pos (sub_pos.2 h9) hR, mul_nonpos_of_nonneg_of_nonpos ha.1 h7.le]

/-- The derivative of the strip in a finger, in the coordinates of the tube. -/
theorem exists_hasDerivAt_strip {E R ψ β : ℝ → ℝ} {x y C h ε : ℝ} (hE : DifferentiableAt ℝ E x)
    (hR : DifferentiableAt ℝ R x) (hψ : DifferentiableAt ℝ ψ (E x))
    (hβ : DifferentiableAt ℝ β (C * R x)) :
    ∃ p : ℝ, HasDerivAt (fun s : ℝ => (E (x + y * s), β (C * R (x + y * s)) *
        (ε * Complex.exp (ψ (E (x + y * s)) * Complex.I)) - (C * R (x + y * s) : ℝ) *
          Complex.exp ((ψ (E x) + h * s : ℝ) * Complex.I)))
      (deriv E x * y, Complex.exp (ψ (E x) * Complex.I) * (p + (β (C * R x) * ε *
        (deriv ψ (E x) * (deriv E x * y)) - C * R x * h : ℝ) * Complex.I)) 0 := by
  have h0 : ∀ x y : ℝ, HasDerivAt (fun s : ℝ => x + y * s) y 0 := fun x y => by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul y).const_add x
  have h1 : HasDerivAt (fun s : ℝ => E (x + y * s)) (deriv E x * y) 0 :=
    hE.hasDerivAt.comp_of_eq 0 (h0 x y) (by simp)
  have h2 : HasDerivAt (fun s : ℝ => C * R (x + y * s)) (C * (deriv R x * y)) 0 :=
    (hR.hasDerivAt.comp_of_eq 0 (h0 x y) (by simp)).const_mul C
  have h3 : HasDerivAt (fun s : ℝ => β (C * R (x + y * s)))
      (deriv β (C * R x) * (C * (deriv R x * y))) 0 :=
    hβ.hasDerivAt.comp_of_eq 0 h2 (by simp)
  have h4 : HasDerivAt (fun s : ℝ => ψ (E (x + y * s))) (deriv ψ (E x) * (deriv E x * y)) 0 :=
    hψ.hasDerivAt.comp_of_eq 0 h1 (by simp)
  refine ⟨deriv β (C * R x) * (C * (deriv R x * y)) * ε - C * (deriv R x * y),
    h1.prodMk ((((h3.ofReal_comp.mul ((h4.ofReal_comp.mul_const Complex.I).cexp.const_mul
      (ε : ℂ))).sub (h2.ofReal_comp.mul ((h0 _ h).ofReal_comp.mul_const
        Complex.I).cexp))).congr_deriv ?_)⟩
  simp only [mul_zero, add_zero]
  push_cast
  ring

/-- The derivative of the curve in a finger, in the coordinates of the tube. -/
theorem exists_hasDerivAt_curve {E F ψ σ : ℝ → ℝ} {u F' : ℝ} (hE : DifferentiableAt ℝ E (F u))
    (hF : HasDerivAt F F' u) (hψ : DifferentiableAt ℝ ψ (E (F u))) (hσ : DifferentiableAt ℝ σ u) :
    ∃ p : ℝ, HasDerivAt (fun x : ℝ => (E (F x), σ x * Complex.exp (ψ (E (F x)) * Complex.I)))
      (deriv E (F u) * F', Complex.exp (ψ (E (F u)) * Complex.I) *
        (p + (σ u * (deriv ψ (E (F u)) * (deriv E (F u) * F')) : ℝ) * Complex.I)) u := by
  have h1 : HasDerivAt (fun x => E (F x)) (deriv E (F u) * F') u := hE.hasDerivAt.comp u hF
  have h2 : HasDerivAt (fun x => ψ (E (F x))) (deriv ψ (E (F u)) * (deriv E (F u) * F')) u :=
    hψ.hasDerivAt.comp u h1
  refine ⟨deriv σ u, h1.prodMk ((hσ.hasDerivAt.ofReal_comp.mul
    (h2.ofReal_comp.mul_const Complex.I).cexp).congr_deriv ?_)⟩
  push_cast
  ring

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}

/-- The velocity of a curve in a tube. -/
theorem mfderiv_tube_comp (T : Knot.Tube L) (i : Fin n) {γ : ℝ → ℝ × ℂ} {γ' p : ℝ × ℂ} {s : ℝ}
    (h : HasDerivAt γ γ' s) (hp : γ s = p) :
    (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun x => T i (γ x)) s (1 : ℝ)) =
      (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p γ') := by
  subst hp
  exact (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (HasMFDerivAt.comp s
    ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
      h.hasFDerivAt.hasMFDerivAt).mfderiv).trans
    (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) (γ s)) (one_smul ℝ γ'))

variable [IsManifold (𝓡 3) ∞ M]
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {q : ℝ → M} {t Θ W : ℝ → ℝ}
  {O : Set ℝ} {N m : ℕ} {l : ℕ → ℝ} {b ρ : ℤ → ℝ} {δ r c s₀ K Ξ ε : ℝ} {ι : ℤ → Fin n}
  {E R : ℤ → ℝ → ℝ} {ψ : Fin n → ℝ → ℝ} {β : ℝ → ℝ} {f : M → M}

/-- In a finger the displaced strip is on the side of the bent turning field. -/
theorem displaced_ne_smul_of_abs_le (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hf : IsDisplacement T ψ ε β f) (hK0 : 0 < K)
    (hK1 : s₀ < 7 * K) (hK2 : r * Real.exp (s₀ - 15 * K) < ε)
    (hK3 : 16 * ε < r * Real.exp (-(8 * K))) (hΞ : 0 < Ξ)
    {X : (x : M) → TangentSpace (𝓡 3) x} {χ : ℂ → ℝ} (hXT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      X (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2))
    (hχ : ∀ w, 0 ≤ χ w) (hχ0 : ∀ w, ‖w‖ < ε → 0 < χ w) (hχψ : ∀ w i e, χ w * deriv (ψ i) e < 1)
    {k : ℤ} {u : ℝ} (hu : |u - b k| ≤ 3 * ρ k) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    (1 - a) • (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s))) 0 (1 : ℝ)) +
      a • (show Space3 from X (f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)))) ≠
    x • (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun y => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (y, 0))) u (1 : ℝ)) := by
  have ht := hL.contDiff_height
  have h0 := hN.radius_pos k
  have hk := hN.nodeIndex_eq_of_abs_le (hu.trans (by linarith))
  have hX₀ := (hN.abs_fold_sub_le hu).le
  obtain ⟨hRpos, hRr, -⟩ := (hF.eventually_eq k _ hX₀).self_of_nhds
  have hE := (hF.contDiffAt_place k _ hX₀).differentiableAt (by simp)
  have hR := (hF.contDiffAt_dist k _ hX₀).differentiableAt (by simp)
  have hψd := (hF.contDiff_phase (ι k)).differentiable (by simp)
  have hβ := hf.contDiff.differentiable (by simp)
  have hψe := hF.phase_eq k _ hX₀
  have hψu : ψ (ι k) (E k (fingerFold b ρ u)) = Θ u :=
    hψe.self_of_nhds.trans (hN.eventually_phase_fold hu).self_of_nhds
  obtain ⟨p₁, h₁⟩ := exists_hasDerivAt_strip (y := -(Ξ * fingerBump b ρ u * deriv t u))
    (C := Real.exp (s₀ - K * (W u + fingerRise b ρ u))) (h := 1 - 2 * fingerBump b ρ u) (ε := ε)
    hE hR (hψd _) (hβ _)
  have hσ : DifferentiableAt ℝ (fun x =>
      β (Real.exp (s₀ - K * (W x + fingerRise b ρ x)) * R k (fingerFold b ρ x)) * ε -
        Real.exp (s₀ - K * (W x + fingerRise b ρ x)) * R k (fingerFold b ρ x)) u := by
    have h2 : DifferentiableAt ℝ (fun x =>
        Real.exp (s₀ - K * (W x + fingerRise b ρ x)) * R k (fingerFold b ρ x)) u :=
      (((hN.contDiff_depth.differentiable (by simp) u).add
        (hN.contDiff_rise.differentiable (by simp) u)).const_mul K |>.const_sub s₀).exp.mul
          (hR.comp u (hN.contDiff_fold.differentiable (by simp) u))
    exact (((hβ _).comp u h2).mul_const ε).sub h2
  obtain ⟨p₂, h₂⟩ := exists_hasDerivAt_curve hE (hN.hasDerivAt_fold u) (hψd _) hσ
  have hpl : ∀ s, parkedPlace t Θ W b ρ K Ξ 1 (u, s) =
      (ψ (ι k) (E k (fingerFold b ρ u)) + (1 - 2 * fingerBump b ρ u) * s,
        K * (W u + fingerRise b ρ u),
        fingerFold b ρ u + -(Ξ * fingerBump b ρ u * deriv t u) * s) := fun s => by
    simp only [parkedPlace, Prod.mk.injEq, hψu]
    refine ⟨by ring, by ring, by ring⟩
  have hc : Continuous fun s : ℝ => (u, s) := by fun_prop
  have e₁ := hc.continuousAt.eventually
    (eventually_displaced_eq (Ξ := Ξ) h hΦ ht hN hF hf hK0 hK1 hu)
  simp only [hpl] at e₁
  have e₂ := eventually_displaced_curve_eq (Ξ := Ξ) h hΦ ht hN hF hf hK0 hK1 hu
  set R₀ := Real.exp (s₀ - K * (W u + fingerRise b ρ u)) * R k (fingerFold b ρ u) with hR₀
  set z := Complex.exp (ψ (ι k) (E k (fingerFold b ρ u)) * Complex.I) with hz
  set w : ℂ := (β R₀ * ε - R₀ : ℝ) * z with hw
  have hR₀0 : 0 < R₀ := mul_pos (Real.exp_pos _) hRpos
  have hwn : ‖w‖ = |β R₀ * ε - R₀| := by
    rw [hw, norm_mul, hz, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
  have hβε : β R₀ * ε ∈ Icc 0 ε := ⟨mul_nonneg (hf.mem _).1 hf.pos.le,
    mul_le_of_le_one_left hf.pos.le (hf.mem _).2⟩
  have hw1 : ‖w‖ ≤ 1 := by
    have h3 := mul_le_mul_of_nonneg_left (hN.le_depth_add_rise hu) hK0.le
    have h4 : R₀ ≤ 1 := mul_le_one₀ (Real.exp_le_one_iff.2 (by linarith)) hRpos.le
      (hRr.trans hΦ.radius_le)
    have h5 : r * Real.exp (-(8 * K)) ≤ 1 := mul_le_one₀ hΦ.radius_le (Real.exp_pos _).le
      (Real.exp_le_one_iff.2 (by linarith))
    rw [hwn, abs_le]
    constructor <;> linarith [hβε.1, hβε.2, hf.pos]
  let D : ℝ × ℂ →L[ℝ] Space3 :=
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T (ι k)) (E k (fingerFold b ρ u), w)
  intro hx
  have e₃ : (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s))) 0 (1 : ℝ)) = D _ :=
    (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (EventuallyEq.mfderiv_eq e₁)).trans
      (mfderiv_tube_comp T (ι k) h₁ (by simp [hw, hz, hR₀]; ring))
  have e₄ : (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun y => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (y, 0))) u (1 : ℝ)) = D _ :=
    (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (EventuallyEq.mfderiv_eq e₂)).trans
      (mfderiv_tube_comp T (ι k) h₂ rfl)
  have e₅ : (show Space3 from X (f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)))) =
      D (χ w, Complex.I * w) :=
    (congrArg (fun y => (show Space3 from X y)) e₂.self_of_nhds).trans (hXT (ι k) (_, w) hw1)
  rw [e₃, e₄, e₅, ← map_smul, ← map_smul, ← map_smul, ← map_add] at hx
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 ((T.mfderiv_self_bijective (ι k) _).1 hx)
  -- signs
  have hsign : ∀ {x y}, |x - b k| ≤ 5 * ρ k → |y - b k| ≤ 5 * ρ k → 0 < deriv t x * deriv t y :=
    fun {x y} hx hy => by
      refine deriv_mul_deriv_pos ht (a := b k - 5 * ρ k) (b := b k + 5 * ρ k) (fun z hz => ?_)
        (mem_Icc_iff_abs_le.1 ((abs_sub_comm _ _).trans_le hx))
        (mem_Icc_iff_abs_le.1 ((abs_sub_comm _ _).trans_le hy))
      obtain ⟨i, hi, h5⟩ := hN.mem k z ((abs_sub_comm _ _).trans_le (mem_Icc_iff_abs_le.2 hz))
      exact hL.deriv_ne_zero i hi z h5
  have hX5 : |fingerFold b ρ u - b k| ≤ 5 * ρ k := by linarith
  have hu5 : |u - b k| ≤ 5 * ρ k := by linarith
  have hX5' : |2 * b k - fingerFold b ρ u - b k| ≤ 5 * ρ k := by
    rw [abs_sub_comm] at hX5
    convert hX5 using 2
    ring
  have h6 : deriv (E k) (fingerFold b ρ u) * deriv t u < 0 := by
    have h5 := hF.deriv_mul_neg k _ hX₀
    by_contra! h7
    nlinarith [mul_nonneg h7 (sq_nonneg (deriv t (fingerFold b ρ u))), hsign hX5 hu5]
  have h7 : deriv (ψ (ι k)) (E k (fingerFold b ρ u)) * deriv (E k) (fingerFold b ρ u) =
      -deriv Θ (2 * b k - fingerFold b ρ u) := by
    have h5 := (hψd _).hasDerivAt.comp _ hE.hasDerivAt
    have h8 := (hN.contDiff_phase.differentiable (by simp) _).hasDerivAt.comp (fingerFold b ρ u)
      ((hasDerivAt_id _).const_sub (2 * b k))
    exact (h5.unique (h8.congr_of_eventuallyEq hψe)).trans (by simp)
  have h8 : 0 ≤ deriv Θ (2 * b k - fingerFold b ρ u) * deriv t u := by
    have h5 := mul_nonneg (hN.deriv_mul_nonneg (2 * b k - fingerFold b ρ u)) (hsign hX5' hu5).le
    by_contra! h7
    linarith [mul_neg_of_neg_of_pos h7 (hsign hX5' hX5')]
  have hc0 : fingerBump b ρ u ∈ Icc (0 : ℝ) 1 := bumpProfile_mem _
  refine false_of_finger_eq (a := a) (B := β R₀ * ε) (R := R₀) (c := fingerBump b ρ u) (χ := χ w)
    (ψ' := deriv (ψ (ι k)) (E k (fingerFold b ρ u))) (x := x) ha hR₀0 ?_ (hχ w) (hχψ _ _ _) ?_ rfl
    h3 ?_ ?_
  · nlinarith [mul_nonneg (mul_nonneg hΞ.le hc0.1) (neg_nonneg.2 h6.le)]
  · have h10 := mul_nonneg (mul_nonneg hΞ.le hc0.1) h8
    rw [← mul_assoc, h7]
    linarith
  · have h9 : ((1 - a : ℝ) : ℂ) * (p₁ + (β R₀ * ε * (deriv (ψ (ι k)) (E k (fingerFold b ρ u)) *
        (deriv (E k) (fingerFold b ρ u) * -(Ξ * fingerBump b ρ u * deriv t u))) -
          R₀ * (1 - 2 * fingerBump b ρ u) : ℝ) * Complex.I) + a * (β R₀ * ε - R₀ : ℝ) * Complex.I =
        x * (p₂ + ((β R₀ * ε - R₀) * (deriv (ψ (ι k)) (E k (fingerFold b ρ u)) *
          (deriv (E k) (fingerFold b ρ u) *
            deriv foldProfile ((u - b (nodeIndex b ρ u)) / ρ (nodeIndex b ρ u)))) : ℝ) *
              Complex.I) := by
      refine mul_left_cancel₀ (Complex.exp_ne_zero _ : z ≠ 0) (Eq.trans ?_ (h4.trans ?_))
      · rw [hw]
        simp only [Prod.snd_add, Prod.smul_snd, Complex.real_smul]
        ring
      · simp only [Prod.smul_snd, Complex.real_smul]
        ring
    have h10 := congrArg Complex.im h9
    simpa using h10
  · have hy : fingerBump b ρ u = bumpProfile ((u - b k) / ρ k) := by rw [fingerBump, hk]
    have hy3 : |(u - b k) / ρ k| ≤ 3 := by rwa [abs_div, abs_of_pos h0, div_le_iff₀ h0]
    rcases le_total |(u - b k) / ρ k| 1 with h9 | h9
    · refine Or.inl ⟨hy.trans (bumpProfile_eq_one h9), ?_⟩
      have h10 : 15 ≤ W u + fingerRise b ρ u := by
        rw [fingerRise, hk, riseProfile_of_le hy3, ← sq_abs]
        nlinarith [abs_nonneg ((u - b k) / ρ k), (hN.depth_mem u).1]
      have h11 : R₀ < ε := by
        refine lt_of_le_of_lt ?_ hK2
        rw [hR₀, mul_comm r]
        exact mul_le_mul (Real.exp_le_exp.2 (by nlinarith)) hRr hRpos.le (Real.exp_pos _).le
      rw [hf.eq_one _ (by linarith [hf.pos]), one_mul]
      exact sub_pos.2 h11
    · refine Or.inr ⟨?_, ?_, fun h10 => ?_, fun h10 => ?_⟩
      · rw [hk, deriv_foldProfile_eq_zero h9 hy3, mul_zero]
      · have hf : fingerFold b ρ u = b k + ρ k * foldProfile ((u - b k) / ρ k) := by
          rw [fingerFold, hk]
        have h10 : deriv Θ (2 * b k - fingerFold b ρ u) = 0 := by
          refine (EventuallyEq.deriv_eq (f := fun _ => Θ (2 * b k - fingerFold b ρ u)) ?_).trans
            (deriv_const _ _)
          rcases le_abs'.1 h9 with h10 | h10
          · have h11 := foldProfile_of_mem (y := -((u - b k) / ρ k)) (by linarith)
              (by linarith [(abs_le.1 hy3).1])
            rw [foldProfile_neg, neg_inj] at h11
            have h12 := hN.lt (k - 1)
            have h13 := hN.radius_pos (k - 1)
            rw [sub_add_cancel] at h12
            refine hN.eventually_phase_eq (k := k - 1) ?_
            rw [sub_add_cancel, hf, h11]
            constructor <;> linarith
          · rw [hf, foldProfile_of_mem h10 (abs_le.1 hy3).2]
            have h12 := hN.lt k
            have h13 := hN.radius_pos (k + 1)
            refine hN.eventually_phase_eq (k := k) ?_
            constructor <;> linarith
        rw [h10, neg_zero] at h7
        refine (mul_eq_zero.1 h7).resolve_right fun h11 => ?_
        rw [h11, zero_mul] at h6
        exact lt_irrefl 0 h6
      · rcases mul_eq_zero.1 h10 with h11 | h11
        · rw [h11, zero_mul] at h6
          exact absurd h6 (lt_irrefl 0)
        · rcases mul_eq_zero.1 (neg_eq_zero.1 h11) with h12 | h12
          · exact (mul_eq_zero.1 h12).resolve_left hΞ.ne'
          · rw [h12, mul_zero] at h6
            exact absurd h6 (lt_irrefl 0)
      · have h11 : ε ≤ |β R₀ * ε - R₀| := hwn ▸ not_lt.1 fun h => (hχ0 w h).ne' h10
        rcases le_abs'.1 h11 with h12 | h12
        · linarith [hf.pos]
        · linarith [hβε.2]

/-- Off the fingers the parked curve is far from the binding, and the displacement rests. -/
theorem IsDisplacement.eventuallyEq_id [T2Space M] (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W) (hf : IsDisplacement T ψ ε β f)
    (hK0 : 0 < K) (hK3 : 16 * ε < r * Real.exp (-(8 * K))) {u : ℝ}
    (hu : ∀ k, 3 * ρ k < |u - b k|) :
    (∀ i e w, parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0) = T i (e, w) → 16 * ε < ‖w‖) ∧
      f =ᶠ[𝓝 (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0))] id := by
  have h1 : parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0) =
      H (Θ u) (Φ (K * (W u + fingerRise b ρ u)) (q (fingerFold b ρ u))) := by
    simp [parkedCurve, parkedPlace, legMap]
  have h3 : 0 ≤ fingerRise b ρ u := riseProfile_nonneg _
  have h2 : ∀ i e w, parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0) = T i (e, w) → 16 * ε < ‖w‖ :=
    fun i e w he => by
      refine hK3.trans (lt_of_le_of_lt ?_ (hΦ.exp_lt_norm h (hL.lt_norm _)
        (mul_nonneg hK0.le (add_nonneg (hN.depth_mem u).1 h3)) (h1 ▸ he)))
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hΦ.radius_pos.le
      nlinarith [hN.depth_add_rise_lt hu]
  refine ⟨h2, ?_⟩
  have hC : IsClosed (⋃ i, T i '' (univ ×ˢ Metric.closedBall (0 : ℂ) (16 * ε))) :=
    (isCompact_iUnion fun i => T.isCompact_image_closedBall i _).isClosed
  refine eventuallyEq_of_mem (hC.isOpen_compl.mem_nhds fun hx => ?_) fun y hy =>
    hf.apply_eq_self y fun i e w he => ?_
  · obtain ⟨i, ⟨e, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hx
    exact (h2 i e w he.symm).not_ge (mem_closedBall_zero_iff.1 hw)
  · by_contra! hw
    exact hy (mem_iUnion.2 ⟨i, (e, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw.le⟩, he.symm⟩)

/-- Off the fingers the strip starts in the direction of the turning field. -/
theorem mfderiv_parkedCurve_snd (h : IsBookPage o π T H j B lam φ) {Z : Set ℝ}
    (hN : IsNodes t Z m b ρ Θ W) {v : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ∀ x, IsMIntegralCurve (fun s => H s x) v) {u : ℝ} (hu : ∀ k, 3 * ρ k < |u - b k|) :
    (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s)) 0 (1 : ℝ)) =
        v (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)) := by
  have h0 := hN.radius_pos (nodeIndex b ρ u)
  have hc : fingerBump b ρ u = 0 := bumpProfile_eq_zero <| by
    rw [abs_div, abs_of_pos h0, le_div_iff₀ h0]
    linarith [hu (nodeIndex b ρ u)]
  have h1 : ∀ s, parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s) = H (s + Θ u)
      (Φ (K * (W u + fingerRise b ρ u)) (q (fingerFold b ρ u))) := fun s => by
    simp [parkedCurve, parkedPlace, legMap, hc, add_comm]
  have h1 : (fun s => parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s)) =
      fun s => H s (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)) := funext fun s => by
    rw [h1, h1, zero_add, h.turn_add]
  rw [h1]
  exact (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (hv _ 0).mfderiv).trans ((one_smul ℝ _).trans
    (congrArg (fun x => (show Space3 from v x)) (h.turn_zero _)))

/-- In the closed tubes the turning field is that of a rotation. -/
theorem turningField_tube (h : IsBookPage o π T H j B lam φ) {v : (x : M) → TangentSpace (𝓡 3) x}
    (hv : ∀ x, IsMIntegralCurve (fun s => H s x) v) (i : Fin n) {p : ℝ × ℂ} (hp : ‖p.2‖ ≤ 1) :
    v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2) := by
  have h1 : HasDerivAt (fun s : ℝ => (p.1, Complex.exp (s * Complex.I) * p.2))
      ((0 : ℝ), Complex.I * p.2) 0 := by
    have h2 := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      Complex.I).cexp.mul_const p.2
    exact (hasDerivAt_const (0 : ℝ) p.1).prodMk (h2.congr_deriv (by simp))
  refine Eq.trans ?_ (mfderiv_tube_comp T i h1 (by simp))
  rw [show (fun s : ℝ => T i (p.1, Complex.exp (s * Complex.I) * p.2)) = fun s => H s (T i p) from
    funext fun s => (h.turn_tube i p hp s).symm]
  exact ((congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (hv _ 0).mfderiv).trans ((one_smul ℝ _).trans
    (congrArg (fun x => (show Space3 from v x)) (h.turn_zero _)))).symm

/-- **The displaced strip is on the side of the bent turning field** where it is immersed. -/
theorem displaced_ne_smul [T2Space M] (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hf : IsDisplacement T ψ ε β f) (hK0 : 0 < K)
    (hK1 : s₀ < 7 * K) (hK2 : r * Real.exp (s₀ - 15 * K) < ε)
    (hK3 : 16 * ε < r * Real.exp (-(8 * K)))
    (hΞ : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2) {u : ℝ}
    (himm : Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (parkedCurve H Φ q t Θ W b ρ K Ξ 1) (u, 0)))
    {v X : (x : M) → TangentSpace (𝓡 3) x} (hv : ∀ x, IsMIntegralCurve (fun s => H s x) v)
    {χ : ℂ → ℝ} (hXT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      X (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2))
    (hXv : ∀ x ∉ T.closedTube, X x = v x) (hχ : ∀ w, 0 ≤ χ w) (hχ0 : ∀ w, ‖w‖ < ε → 0 < χ w)
    (hχ1 : ∀ w, ε ≤ ‖w‖ → χ w = 0) (hχψ : ∀ w i e, χ w * deriv (ψ i) e < 1) {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (x : ℝ) :
    (1 - a) • (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun s => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s))) 0 (1 : ℝ)) +
      a • (show Space3 from X (f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)))) ≠
    x • (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
        (fun y => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (y, 0))) u (1 : ℝ)) := by
  have hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (parkedCurve H Φ q t Θ W b ρ K Ξ 1) :=
    (contMDiff_parkedCurve (K := K) (Ξ := Ξ) h hΦ hL.contMDiff hL.contDiff_height hN).comp
      (f := fun p : ℝ × ℝ => ((1 : ℝ), p)) (contDiff_const.prodMk contDiff_id).contMDiff
  by_cases hu : ∃ k, |u - b k| ≤ 3 * ρ k
  · obtain ⟨k, hk⟩ := hu
    have hk5 : |b k - b k| ≤ 5 * ρ k := by
      rw [sub_self, abs_zero]
      linarith [hN.radius_pos k]
    obtain ⟨i, hi, h1⟩ := hN.mem k (b k) hk5
    have hΞ0 : 0 < Ξ := by
      by_contra! h2
      linarith [hΞ i hi _ h1, mul_nonneg (neg_nonneg.2 h2) (sq_nonneg (deriv t (b k)))]
    exact displaced_ne_smul_of_abs_le h hΦ hL hN hF hf hK0 hK1 hK2 hK3 hΞ0 hXT hχ hχ0 hχψ hk ha x
  push Not at hu
  obtain ⟨h1, h2⟩ := hf.eventuallyEq_id (Ξ := Ξ) h hΦ hL hN hK0 hK3 hu
  -- nothing is displaced
  have h3 : ∀ {g : ℝ → ℝ × ℝ} {s : ℝ}, Continuous g → g s = (u, 0) →
      (fun y => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (g y))) =ᶠ[𝓝 s]
        fun y => parkedCurve H Φ q t Θ W b ρ K Ξ 1 (g y) := fun {g s} hg hs => by
    have h4 := (hP.continuous.comp hg).continuousAt (x := s)
    rw [ContinuousAt, comp_apply, hs] at h4
    exact h4.eventually h2
  have h4 : X (f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0))) =
      (show Space3 from v (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0))) := by
    rw [h2.self_of_nhds, id]
    by_cases hx : parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0) ∈ T.closedTube
    · obtain ⟨i, ⟨e, w⟩, ⟨-, hw⟩, he⟩ := mem_iUnion.1 hx
      have hw1 : ‖w‖ ≤ 1 := mem_closedBall_zero_iff.1 hw
      rw [← he, hXT i (e, w) hw1, hχ1 w (by linarith [h1 i e w he.symm, hf.pos])]
      exact (turningField_tube h hv i (p := (e, w)) hw1).symm
    · exact hXv _ hx
  have h5 := mfderiv_parkedCurve_snd (q := q) (Φ := Φ) (K := K) (Ξ := Ξ) h hN hv hu
  intro hx
  have h6 : (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s))) 0 (1 : ℝ)) =
        v (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)) :=
    (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (h3 (g := fun s => (u, s)) (by fun_prop)
      rfl).mfderiv_eq).trans h5
  have h7 : (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun y => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (y, 0))) u (1 : ℝ)) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (parkedCurve H Φ q t Θ W b ρ K Ξ 1) (u, 0) ((1, 0) : ℝ × ℝ) :=
    (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) (h3 (g := fun y => (y, 0)) (by fun_prop)
      rfl).mfderiv_eq).trans (mfderiv_surface_fst hP u 0).symm
  have h8 : (show Space3 from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (parkedCurve H Φ q t Θ W b ρ K Ξ 1) (u, 0)
      ((0, 1) : ℝ × ℝ)) = v (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)) :=
    (mfderiv_surface_snd hP u 0).trans h5
  let D : ℝ × ℝ →L[ℝ] Space3 :=
    mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (parkedCurve H Φ q t Θ W b ρ K Ξ 1) (u, 0)
  have h9 : (1 - a) • D (0, 1) + a • D (0, 1) = x • D (1, 0) :=
    (congrArg₂ (fun y z : Space3 => (1 - a) • y + a • z) (h6.trans h8.symm)
      (h4.trans h8.symm)).symm.trans (hx.trans (congrArg (fun y : Space3 => x • y) h7))
  rw [← add_smul, sub_add_cancel, one_smul, ← map_smul] at h9
  have h10 := congrArg Prod.snd (himm h9)
  simp at h10

/-- **The displaced knot has a null field**: the turning field, bent along the binding. -/
theorem isNullField_displaced [T2Space M] [CompactSpace M] (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hL : IsLegSystem π T V Φ q t N l δ r s₀ O)
    (hN : IsNodes t {u | ∃ i ≤ N, |t u - l i| ≤ δ} m b ρ Θ W)
    (hF : IsFeet T Φ q t Θ b ρ r s₀ ι E R ψ) (hf : IsDisplacement T ψ ε β f) (hK0 : 0 < K)
    (hK1 : s₀ < 7 * K) (hK2 : r * Real.exp (s₀ - 15 * K) < ε)
    (hK3 : 16 * ε < r * Real.exp (-(8 * K)))
    (hΞ : ∀ i ≤ N, ∀ u, |t u - l i| ≤ δ → 1 < Ξ * deriv t u ^ 2)
    (himm : ∀ u, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (parkedCurve H Φ q t Θ W b ρ K Ξ 1) (u, 0)))
    (hpush : HasNullPush (parkedCurve H Φ q t Θ W b ρ K Ξ 1)) {Γ : Knot.Link (𝓡 3) M 1}
    (hΓ : ∀ u, Γ 0 u = f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0)))
    {v X : (x : M) → TangentSpace (𝓡 3) x} (hv : ∀ x, IsMIntegralCurve (fun s => H s x) v)
    {χ : ℂ → ℝ} (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      X (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2))
    (hXv : ∀ x ∉ T.closedTube, X x = v x) (hχ : ∀ w, 0 ≤ χ w) (hχ0 : ∀ w, ‖w‖ < ε → 0 < χ w)
    (hχ1 : ∀ w, ε ≤ ‖w‖ → χ w = 0) (hχψ : ∀ w i e, χ w * deriv (ψ i) e < 1) :
    IsNullField Γ X := by
  have ht := hL.contDiff_height
  have hP : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (parkedCurve H Φ q t Θ W b ρ K Ξ 1) :=
    (contMDiff_parkedCurve (K := K) (Ξ := Ξ) h hΦ hL.contMDiff ht hN).comp
      (f := fun p : ℝ × ℝ => ((1 : ℝ), p)) (contDiff_const.prodMk contDiff_id).contMDiff
  have hA := hf.contMDiff.comp hP
  obtain ⟨F, hF₁, hF0, hFc, -⟩ := Manifold.exists_contMDiff_flow hX isCompact_univ
    (fun x _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  have hB : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ fun p : ℝ × ℝ => F p.2 (Γ 0 p.1) :=
    hF₁.comp (contDiff_snd.contMDiff.prodMk ((Γ.contMDiff 0).comp contDiff_fst.contMDiff))
  have hd : ∀ u, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) (fun p : ℝ × ℝ => F p.2 (Γ 0 p.1)) (u, 0)
      ((0, 1) : ℝ × ℝ) = X (Γ 0 u) := fun u => by
    rw [mfderiv_surface_snd hB]
    exact ((congrArg (fun L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => L 1)
      (hFc (Γ 0 u) 0).mfderiv).trans (one_smul ℝ _)).trans
        (congrArg (fun x => (show EuclideanSpace ℝ (Fin 3) from X x)) (hF0 _))
  have hpush' : HasNullPush (f ∘ parkedCurve H Φ q t Θ W b ρ K Ξ 1) := by
    filter_upwards [hpush] with s ⟨D, hD, hDs, hD0⟩
    exact ⟨f ∘ D, hf.contMDiff.continuous.comp hD, fun u => congrArg f (hDs u),
      fun z u he => hD0 z u (hf.injective he)⟩
  refine ⟨_, hB, fun u s => congrArg (F s) (Γ.periodic 0 u), fun u => hF0 _, hd, ?_⟩
  refine hpush'.of_sameSide hA hB
    (fun u s => congrArg f (parkedCurve_add hL.periodic hL.height_add hN 1 u s))
    (fun u s => congrArg (F s) (Γ.periodic 0 u)) (fun u => (hF0 _).trans (hΓ u))
    (fun u v huv => (Γ.injective ((hΓ u).trans (huv.trans (hΓ v).symm))).2)
    (t := fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun y => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (y, 0))) u (1 : ℝ))
    (v := fun u => mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s => f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, s))) 0 (1 : ℝ))
    (w := fun u => X (f (parkedCurve H Φ q t Θ W b ρ K Ξ 1 (u, 0))))
    (fun u => mfderiv_surface_fst hA u 0) (fun u h0 => ?_) (fun u => mfderiv_surface_snd hA u 0)
    (fun u => (hd u).trans (congrArg (fun x => (show Space3 from X x)) (hΓ u))) fun u a ha x => ?_
  · refine Γ.mfderiv_ne_zero 0 u (ContinuousLinearMap.ext_ring (Eq.trans ?_ h0))
    exact congrArg (fun g : ℝ → M => (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g u (1 : ℝ)))
      (funext hΓ)
  exact displaced_ne_smul h hΦ hL hN hF hf hK0 hK1 hK2 hK3 hΞ (himm u) hv hXT hXv hχ hχ0 hχ1 hχψ
    ha x

end FurtherProofs.ContactClass
