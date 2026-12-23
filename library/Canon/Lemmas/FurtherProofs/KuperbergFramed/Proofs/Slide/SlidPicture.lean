/-
The reading of a diagram after a slide in a ring.
-/
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.RayReading
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlideCopy
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.Slide.SlidRotation
import Canon.Lemmas.FurtherProofs.KuperbergFramed.Proofs.SlideReading

/-!
# A slide in a ring of the surface

In a ring of the surface one upper circle is slid over another one, which the lower circles cross in
rays. Every ray also crosses the slid circle once, with the label that Kuperberg's rule asks for.

## Main definitions

* `polarMap κ`: the chart `κ` of the ring in logarithmic coordinates.
* `IsSlidePicture α β γ m j κ`: the circles in the ring.

## Main results

* `IsSlidePicture.exists_reading`: the endomorphism for the slid circle.
-/

open Set Filter Metric CategoryTheory MonoidalCategory Kuperberg
open scoped Manifold ContDiff Topology Real

noncomputable section

universe v u

namespace FurtherProofs.KuperbergFramed

/-- The chart `κ` of a ring in logarithmic coordinates: horizontal lines are circles around the
centre of the ring, and vertical lines are rays. -/
def polarMap {M : Type*} (κ : ℂ → M) (z : ℂ) : M := κ (Complex.exp (Complex.I * z))

/-- The circle `γ` is slid over `β m` in the chart `κ` of a ring: there `β m` is the unit circle,
`β j` is the line `x = 2` and `γ` is the slid line, and the circles `α` are rays near the negative
axis. -/
structure IsSlidePicture {M : Type*} {g : ℕ} (α β : Fin g → Circle → M) (γ : Circle → M)
    (m j : Fin g) (κ : ℂ → M) : Prop where
  injOn : InjOn κ slideRing
  circle : ∀ t : ℝ, β m (Circle.exp t) = polarMap κ t
  line : ∀ v ∈ slideRing, κ v ∈ range (β j) → v.re = 2
  disjoint : ∀ l, l ≠ m → l ≠ j → ∀ v ∈ slideRing, κ v ∉ range (β l)
  graph : ∀ z, (γ z ∈ range (β j) ∧ γ z ∉ κ '' slideRing) ∨
    ∃ v ∈ slideRing, v.re = slideProfile v.im ∧ γ z = κ v
  rays : ∀ i, ∀ v ∈ slideRing, κ v ∈ range (α i) → |v.im| < -v.re ∧
    ∀ r : ℝ, 0 < r → r • v ∈ slideRing → κ (r • v) ∈ range (α i)

/-- The rays in logarithmic coordinates. -/
theorem polarMap_ray {M : Type*} (κ : ℂ → M) (u : ℝ) {r : ℝ} (hr : 0 < r) :
    polarMap κ (u - Complex.I * Real.log r) = κ (r * Complex.exp (u * Complex.I)) := by
  have h1 : Complex.I * (u - Complex.I * Real.log r) = Real.log r + u * Complex.I := by
    rw [mul_sub, ← mul_assoc, Complex.I_mul_I]
    ring
  rw [polarMap, h1, Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]

/-- The points of a ray in the ring. -/
theorem mul_exp_mem_slideRing {r : ℝ} (hr : r ∈ Ioo (1 / 2 : ℝ) 5) (u : ℝ) :
    (r * Complex.exp (u * Complex.I) : ℂ) ∈ slideRing := by
  have h1 : ‖(r * Complex.exp (u * Complex.I) : ℂ)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hr.1])]
  exact ⟨h1.symm ▸ hr.1, h1.symm ▸ hr.2.trans (by norm_num)⟩

variable {M : Type*} {κ : ℂ → M} {g : ℕ} {α β : Fin g → Circle → M} {γ : Circle → M} {m j : Fin g}

namespace IsSlidePicture

/-- The circle in the middle. -/
theorem apply_exp (hP : IsSlidePicture α β γ m j κ) (t : ℝ) :
    β m (Circle.exp t) = κ (Complex.exp (t * Complex.I)) := by
  rw [hP.circle, polarMap, mul_comm]

/-- The crossings of the lower circles with the circle in the middle. -/
theorem ray (hP : IsSlidePicture α β γ m j κ) {i : Fin g} {z : Circle} {u : ℝ}
    (hu : u ∈ Ioo 0 (2 * π)) (h : α i z = β m (Circle.exp u)) :
    u ∈ Ioo (3 * π / 4) (5 * π / 4) ∧ ∀ r ∈ Ioo (1 / 2 : ℝ) 5,
      polarMap κ (u - Complex.I * Real.log r) ∈ range (α i) := by
  have h1 := mul_exp_mem_slideRing (r := 1) (by norm_num) u
  rw [Complex.ofReal_one, one_mul] at h1
  obtain ⟨h2, h3⟩ := hP.rays i _ h1 ⟨z, h.trans (hP.apply_exp u)⟩
  rw [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] at h2
  refine ⟨mem_Ioo_of_abs_sin_lt hu h2, fun r hr => ?_⟩
  have h4 := h3 r (by linarith [hr.1])
  rw [Complex.real_smul] at h4
  rw [polarMap_ray κ u (by linarith [hr.1])]
  exact h4 (mul_exp_mem_slideRing hr u)

/-- Between the circle in the middle and the slid circle a ray meets no upper circle. -/
theorem off (hP : IsSlidePicture α β γ m j κ) {u r : ℝ} (hu : u ∈ Ioo (3 * π / 4) (5 * π / 4))
    (hr : 1 < r) (hr' : r * -Real.cos u < 2) (z : Circle) :
    (∀ l, polarMap κ (u - Complex.I * Real.log r) ≠ β l z) ∧
      polarMap κ (u - Complex.I * Real.log r) ≠ γ z := by
  obtain ⟨h1, h2⟩ := cos_lt_of_mem_Ioo hu
  have hr5 : r < 5 := by nlinarith
  have hv := mul_exp_mem_slideRing (r := r) ⟨by linarith, hr5⟩ u
  rw [polarMap_ray κ u (by linarith)]
  have hre : (r * Complex.exp (u * Complex.I) : ℂ).re = r * Real.cos u := by
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have him : (r * Complex.exp (u * Complex.I) : ℂ).im = r * Real.sin u := by
    rw [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  refine ⟨fun l hl => ?_, fun hz => ?_⟩
  · rcases eq_or_ne l m with rfl | hlm
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z
      rw [hP.apply_exp] at hl
      have h3 := mul_exp_mem_slideRing (r := 1) (by norm_num) t
      rw [Complex.ofReal_one, one_mul] at h3
      have h4 := congrArg norm (hP.injOn hv h3 hl)
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (by linarith)] at h4
      linarith
    · rcases eq_or_ne l j with rfl | hlj
      · have h3 := hP.line _ hv ⟨z, hl.symm⟩
        rw [hre] at h3
        nlinarith
      · exact hP.disjoint l hlm hlj _ hv ⟨z, hl.symm⟩
  · rcases hP.graph z with ⟨-, h3⟩ | ⟨w, hw, h3, h4⟩
    · exact h3 ⟨_, hv, hz⟩
    · rw [← hP.injOn hv hw (hz.trans h4), hre, him, slideProfile_of_le] at h3
      · linarith
      · rw [abs_mul, abs_of_pos (by linarith)]
        nlinarith

/-- The crossings of the lower circles with the slid line. -/
theorem exists_angle (hP : IsSlidePicture α β γ m j κ) {i : Fin g} {z : Circle} {y : ℝ}
    (hy : |y| ≤ 4) (h : α i z = κ ⟨slideProfile y, -y⟩) :
    ∃ u ∈ Ioo 0 (2 * π), 2 * Real.tan u = y ∧ ∃ z', α i z' = β m (Circle.exp u) := by
  have hπ := Real.pi_pos
  set v : ℂ := ⟨slideProfile y, -y⟩ with hv
  have h2 : 2 ≤ ‖v‖ := by
    have := two_le_norm_slideProfile (-y)
    rwa [slideProfile_neg] at this
  have h10 : ‖v‖ ≤ 2 + 4 := (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (abs_le.2 (slideProfile_mem y)) (by rwa [hv, abs_neg]))
  obtain ⟨h3, h4⟩ := hP.rays i v ⟨by linarith, by linarith⟩ ⟨z, h⟩
  have h5 : slideProfile y = -2 := slideProfile_of_le (by
    rw [← abs_neg y]
    linarith [(slideProfile_mem y).1, show |-y| < -slideProfile y from h3])
  have h6 : 0 < (-v).re := by
    rw [Complex.neg_re, hv]
    linarith
  have h7 := abs_lt.1 (Complex.abs_arg_lt_pi_div_two_iff.2 (.inl h6))
  have h8 : (‖v‖⁻¹ : ℝ) • v = Complex.exp (((-v).arg + π : ℝ) * Complex.I) := by
    have h9 := Complex.norm_mul_exp_arg_mul_I (-v)
    rw [norm_neg] at h9
    have h0 : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (by linarith)
    rw [Complex.ofReal_add, add_mul, Complex.exp_add, Complex.exp_pi_mul_I, Complex.real_smul,
      Complex.ofReal_inv, inv_mul_eq_iff_eq_mul₀ h0]
    linear_combination h9
  refine ⟨(-v).arg + π, ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [Real.tan_add_pi, Complex.tan_arg, Complex.neg_re, Complex.neg_im, hv]
    simp only [h5]
    ring
  · obtain ⟨z', hz'⟩ := h4 ‖v‖⁻¹ (inv_pos.2 (by linarith)) (by
      have := mul_exp_mem_slideRing (r := 1) (by norm_num) ((-v).arg + π)
      rwa [Complex.ofReal_one, one_mul, ← h8] at this)
    exact ⟨z', hz'.trans (by rw [hP.apply_exp, h8])⟩

/-- The slid circle is off the other upper circles. -/
theorem slid_ne (hP : IsSlidePicture α β γ m j κ)
    (hβ : ∀ l z l' z', β l z = β l' z' → l = l' ∧ z = z') {l : Fin g} (hl : l ≠ j) (z z' : Circle) :
    γ z ≠ β l z' := by
  intro hz
  rcases hP.graph z with ⟨⟨w, hw⟩, -⟩ | ⟨v, hv, h2, h3⟩
  · exact hl (hβ l z' j w (hz.symm.trans hw.symm)).1
  · rcases eq_or_ne l m with rfl | hlm
    · obtain ⟨t, rfl⟩ := Circle.exp_surjective z'
      have h4 := mul_exp_mem_slideRing (r := 1) (by norm_num) t
      rw [Complex.ofReal_one, one_mul] at h4
      have h5 := hP.injOn hv h4 (h3.symm.trans (hz.trans (hP.apply_exp t)))
      have h6 := two_le_norm_slideProfile v.im
      rw [← h2, Complex.eta, h5, Complex.norm_exp_ofReal_mul_I] at h6
      linarith
    · exact hP.disjoint l hlm hl v hv ⟨z', hz.symm.trans h3⟩

/-- The lower circles do not cross the line before it is slid. -/
theorem ne_line (hP : IsSlidePicture α β γ m j κ) {y : ℝ} (hy : |y| ≤ 4) (i : Fin g) (z : Circle) :
    α i z ≠ κ ⟨2, -y⟩ := by
  intro hz
  have h1 : ‖(⟨2, -y⟩ : ℂ)‖ ≤ 2 + 4 := (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (by norm_num) (by simpa using hy))
  have h2 : (2 : ℝ) ≤ ‖(⟨2, -y⟩ : ℂ)‖ := by simpa using Complex.abs_re_le_norm ⟨2, -y⟩
  have h3 : |-y| < -2 := (hP.rays i _ ⟨by linarith, by linarith⟩ ⟨z, hz⟩).1
  linarith [abs_nonneg (-y)]

end IsSlidePicture

/-- **The place of the copies** on the strand, whose height is `y`. -/
theorem exists_copyParameter {y : ℝ → ℝ} {τ₀ τ₁ : ℝ} (h₀₁ : τ₀ ≤ τ₁) (hy₀ : y τ₀ = -4)
    (hy₁ : y τ₁ = 4) (hyc : ContinuousOn y (Icc τ₀ τ₁)) (u : ℝ) :
    ∃ τ, u ∈ Ioo (3 * π / 4) (5 * π / 4) → τ ∈ Ioo τ₀ τ₁ ∧ y τ = 2 * Real.tan u := by
  by_cases hu : u ∈ Ioo (3 * π / 4) (5 * π / 4)
  · obtain ⟨h2, h3⟩ := cos_lt_of_mem_Ioo hu
    have h4 : |Real.tan u| < 1 := by
      rw [Real.tan_eq_sin_div_cos, abs_div, div_lt_one (abs_pos.2 (by linarith)),
        abs_of_neg (by linarith : Real.cos u < 0)]
      exact h3
    obtain ⟨τ, hτ, hτy⟩ := intermediate_value_Ioo h₀₁ hyc
      (show 2 * Real.tan u ∈ Ioo (y τ₀) (y τ₁) by
        rw [hy₀, hy₁]
        constructor <;> linarith [(abs_lt.1 h4).1, (abs_lt.1 h4).2])
    exact ⟨τ, fun _ => ⟨hτ, hτy⟩⟩
  · exact ⟨0, fun h => absurd h hu⟩

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [SymmetricCategory C]
  [Preadditive C] {H L : C} [HopfObj H] {P : TypedIntegrals H L} {B : Type*} [TopologicalSpace B]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B} [TopologicalSpace M] [ChartedSpace B M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p} {h : M → ℝ} {D : Set ℂ}
  {Λ : ℂ → ℝ → ℝ} {Ψ : ℂ → ℝ}

/-- **The crossings of a ray** with the circle in the middle and with the slid circle. The ray runs
outwards if `ε = 1`. -/
theorem IsSlidePicture.exists_crossings (hP : IsSlidePicture α β γ m j κ)
    (hbase : ∀ i v, 2 / 3 < ‖v‖ → ‖v‖ < 5 → κ v ≠ α i 1)
    (hD : ∀ z, z ∈ D ↔
      z.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) ∧ (z.im < 0 ∨ z.re ∈ Ioo 0 (2 * π)))
    (hG : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (polarMap κ) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (polarMap κ) z))
    (hΛ : IsTurnLift
      (fun z => turnVector F h (polarMap κ z) (mfderiv 𝓘(ℝ, ℂ) I (polarMap κ) z (1 : ℂ)))
      (fun z => turnVector F h (polarMap κ z) (mfderiv 𝓘(ℝ, ℂ) I (polarMap κ) z Complex.I)) Λ D)
    (hΨ : IsAngleOn (fun z => (⟨frameGradient F h (polarMap κ z) 1,
      frameGradient F h (polarMap κ z) 2⟩ : ℂ)) Ψ D) {i : Fin g} (hα : IsBasedCircle I (α i))
    {θ ψ₀ : ℝ} {ϑ ψ : ℝ → ℝ} (hl : IsLowerCircle o F h (α i) θ ϑ ψ ψ₀) {s u : ℝ}
    (hs : s ∈ Ioo 0 (2 * π)) (hu : u ∈ Ioo 0 (2 * π))
    (hsu : α i (Circle.exp s) = β m (Circle.exp u)) :
    ∃ (r s' ε : ℝ) (L L' : ℤ), 0 < r ∧ r * Real.cos u = -2 ∧ (u : ℂ) ∈ D ∧
      (u - Complex.I * Real.log r : ℂ) ∈ D ∧ s' ∈ Ioo 0 (2 * π) ∧ (ε = 1 ∨ ε = -1) ∧
      ε * s < ε * s' ∧ α i (Circle.exp s') = polarMap κ (u - Complex.I * Real.log r) ∧
      ϑ s = Λ u (-ε / 4) + L ∧ ψ s = Ψ u + L' ∧
      ϑ s' = Λ (u - Complex.I * Real.log r) (-ε / 4) + L ∧
      ψ s' = Ψ (u - Complex.I * Real.log r) + L' ∧
      ∀ τ ∈ Ioo (min s s') (max s s'), ∀ z,
        (∀ l, α i (Circle.exp τ) ≠ β l z) ∧ α i (Circle.exp τ) ≠ γ z := by
  have hπ := Real.pi_pos
  obtain ⟨hus, hray⟩ := hP.ray hu hsu
  obtain ⟨hcos, hsin⟩ := cos_lt_of_mem_Ioo hus
  have hc1 : -Real.cos u ≤ 1 := by linarith [Real.neg_one_le_cos u]
  obtain ⟨r, hr, hr1, hr5⟩ : ∃ r : ℝ, r * Real.cos u = -2 ∧ 1 < r ∧ r < 5 := by
    refine ⟨2 / -Real.cos u, ?_, ?_, ?_⟩
    · have : Real.cos u ≠ 0 := by linarith
      field_simp
    · rw [lt_div_iff₀ (by linarith)]
      linarith
    · rw [div_lt_iff₀ (by linarith)]
      linarith
  have hlog : ∀ r ∈ Ioo (2 / 3 : ℝ) 5, (u - Complex.I * Real.log r : ℂ) ∈ D := fun r hr => by
    have h2 : (u - Complex.I * Real.log r : ℂ).im = -Real.log r := by simp
    have h3 : (u - Complex.I * Real.log r : ℂ).re = u := by simp
    refine (hD _).2 ⟨?_, .inr (h3.symm ▸ hu)⟩
    rw [h2]
    refine ⟨neg_lt_neg (Real.log_lt_log (by linarith [hr.1]) hr.2), ?_⟩
    rw [← Real.log_inv]
    refine Real.log_lt_log (inv_pos.2 (by linarith [hr.1])) ?_
    rw [inv_lt_comm₀ (by linarith [hr.1]) (by norm_num)]
    linarith [hr.1]
  have hsub : Ioo (2 / 3 : ℝ) 5 ⊆ Ioo (1 / 2) 5 := Ioo_subset_Ioo_left (by norm_num)
  have hbase' : ∀ r ∈ Ioo (2 / 3 : ℝ) 5, polarMap κ (u - Complex.I * Real.log r) ≠ α i 1 :=
    fun r hr => by
      rw [polarMap_ray κ u (by linarith [hr.1])]
      have h2 : ‖(r * Complex.exp (u * Complex.I) : ℂ)‖ = r := by
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [hr.1])]
      exact hbase i _ (h2.symm ▸ hr.1) (h2.symm ▸ hr.2)
  have hinj : InjOn (fun r : ℝ => polarMap κ (u - Complex.I * Real.log r)) (Ioo (2 / 3) 5) := by
    intro r hr r' hr' h2
    beta_reduce at h2
    rw [polarMap_ray κ u (by linarith [hr.1]), polarMap_ray κ u (by linarith [hr'.1])] at h2
    exact Complex.ofReal_injective (mul_right_cancel₀ (Complex.exp_ne_zero _)
      (hP.injOn (mul_exp_mem_slideRing (hsub hr) u) (mul_exp_mem_slideRing (hsub hr') u) h2))
  obtain ⟨f, ε, L, L', hε, hf, hfm, hfr⟩ := exists_rayReading hΛ hΨ hG hα hl
    (by norm_num) (by norm_num) (fun r hr => ⟨hlog r hr, hray r (hsub hr), hbase' r hr⟩) hinj
  have h1m : (1 : ℝ) ∈ Ioo (2 / 3 : ℝ) 5 := by norm_num
  have hrm : r ∈ Ioo (2 / 3 : ℝ) 5 := ⟨by linarith, hr5⟩
  have hu0 : (u - Complex.I * Real.log 1 : ℂ) = u := by simp
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hfr 1 h1m
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hfr r hrm
  rw [hu0] at ha2 ha3 ha4
  obtain rfl : f 1 = s := Circle.exp_injOn_Ico (a := 0) (b := 2 * π) (by linarith)
    (Ioo_subset_Ico_self ha1) (Ioo_subset_Ico_self hs) (hα.isEmbedding.injective
      (ha2.trans ((hP.circle u).symm.trans hsu.symm)))
  refine ⟨r, f r, ε, L, L', by linarith, hr, hu0 ▸ hlog 1 h1m, hlog r hrm, hb1, hε,
    hfm h1m hrm hr1, hb2, ha3, ha4, hb3, hb4, fun τ hτ z => ?_⟩
  have hfc : ContinuousOn f (Icc 1 r) := hf.mono fun x hx => ⟨by linarith [hx.1], hx.2.trans_lt hr5⟩
  obtain ⟨x, hx, rfl⟩ : ∃ x ∈ Ioo 1 r, f x = τ := by
    rcases le_total (f 1) (f r) with h2 | h2
    · rw [min_eq_left h2, max_eq_right h2] at hτ
      exact intermediate_value_Ioo hr1.le hfc hτ
    · rw [min_eq_right h2, max_eq_left h2] at hτ
      exact intermediate_value_Ioo' hr1.le hfc hτ
  rw [(hfr x ⟨by linarith [hx.1], hx.2.trans hr5⟩).2.1]
  exact hP.off hus hx.1 (by nlinarith [hx.2]) z

/-- **The endomorphism for the slid circle.** -/
theorem IsSlidePicture.exists_reading (hP : IsSlidePicture α β γ m j κ) (hmj : m ≠ j)
    (hβ : ∀ l z l' z', β l z = β l' z' → l = l' ∧ z = z') (hγ : IsBasedCircle I γ)
    (hα : ∀ i, IsBasedCircle I (α i)) (hbase : ∀ i v, 2 / 3 < ‖v‖ → ‖v‖ < 5 → κ v ≠ α i 1)
    (hD : ∀ z, z ∈ D ↔
      z.im ∈ Ioo (-Real.log 5) (Real.log (3 / 2)) ∧ (z.im < 0 ∨ z.re ∈ Ioo 0 (2 * π)))
    (hG : ∀ z ∈ D, ContMDiffAt 𝓘(ℝ, ℂ) I ∞ (polarMap κ) z ∧
      Function.Injective (mfderiv 𝓘(ℝ, ℂ) I (polarMap κ) z))
    (hΛ : IsTurnLift
      (fun z => turnVector F h (polarMap κ z) (mfderiv 𝓘(ℝ, ℂ) I (polarMap κ) z (1 : ℂ)))
      (fun z => turnVector F h (polarMap κ z) (mfderiv 𝓘(ℝ, ℂ) I (polarMap κ) z Complex.I)) Λ D)
    (hΨ : IsAngleOn (fun z => (⟨frameGradient F h (polarMap κ z) 1,
      frameGradient F h (polarMap κ z) 2⟩ : ℂ)) Ψ D) {k : ℤ}
    (hper : ∀ z : ℂ, z.im ∈ Ioo (-Real.log 5) 0 →
      (∀ φ, Λ (z + (2 * π : ℝ)) φ = Λ z φ + (k + 1)) ∧ Ψ (z + (2 * π : ℝ)) = Ψ z + k)
    {θl θu ψl₀ : Fin g → ℝ} {ϑl ψl ϑu ψu : Fin g → ℝ → ℝ} {ψ₀ : ℝ} (hk : (k : ℝ) + 1 / 2 = θu m)
    (hl : ∀ i, IsLowerCircle o F h (α i) (θl i) (ϑl i) (ψl i) (ψl₀ i))
    (hu : IsUpperCircle o F h (β j) (θu j) (ϑu j) (ψu j) ψ₀)
    (hm : ∀ x : ℝ, x ∈ Ioo 0 (2 * π) → Λ x 0 = ϑu m x ∧ Ψ x = ψu m x) {y : ℝ → ℝ} {τ₀ τ₁ : ℝ}
    (h₀ : 0 < τ₀) (h₀₁ : τ₀ < τ₁) (h₁ : τ₁ < 2 * π) (hy₀ : y τ₀ = -4) (hy₁ : y τ₁ = 4)
    (hy : ∀ τ ∈ Icc τ₀ τ₁, DifferentiableAt ℝ y τ ∧ 0 < deriv y τ)
    (hyb : ∀ᶠ τ in 𝓝ˢ (Icc τ₀ τ₁), β j (Circle.exp τ) = κ ⟨2, -y τ⟩ ∧
      γ (Circle.exp τ) = κ ⟨slideProfile (y τ), -y τ⟩)
    (hout : ∀ τ ∈ Icc 0 (2 * π), τ ∉ Ioo τ₀ τ₁ →
      (fun s : ℝ => γ (Circle.exp s)) =ᶠ[𝓝 τ] fun s => β j (Circle.exp s)) {w : End (𝟙_ C)}
    (hw : IsReadingElement P α β θl ϑl ψl θu ϑu ψu w) :
    ∃ ϑ ψ, IsUpperCircle o F h γ (θu j + k) ϑ ψ ψ₀ ∧
      IsReadingElement P α (Function.update β j γ) θl ϑl ψl (Function.update θu j (θu j + k))
        (Function.update ϑu j ϑ) (Function.update ψu j ψ) w := by
  have hlog2 : 0 < Real.log (3 / 2) := Real.log_pos (by norm_num)
  have hD' : ∀ z : ℂ, z.im ∈ Ioo (-Real.log 5) 0 → z ∈ D := fun z hz =>
    (hD z).2 ⟨⟨hz.1, hz.2.trans hlog2⟩, .inl hz.2⟩
  have hline : ∀ y : ℝ, polarMap κ (slideLift 0 (fun _ => 2) y) = κ ⟨2, -y⟩ := fun y =>
    congrArg κ (exp_slideLift fun h => by simpa using congrArg Complex.re h)
  have hslid : ∀ y : ℝ, polarMap κ (slideLift π slideProfile y) = κ ⟨slideProfile y, -y⟩ := fun y =>
    congrArg κ (exp_slideLift fun h => by
      have h2 := two_le_norm_slideProfile (-y)
      rw [slideProfile_neg, h, norm_zero] at h2
      linarith)
  obtain ⟨ϑ, ψ, K, K', hup, hbef, haft, hin⟩ := exists_slidRotation hΛ hΨ
    (fun z hz => (hG z hz).1.mdifferentiableAt (by simp)) hD' hper hu hγ.contMDiff h₀ h₀₁ h₁ hy₀ hy₁
    hy (hyb.mono fun τ h => ⟨(hline _).trans h.1.symm, (hslid _).trans h.2.symm⟩) hout
  refine ⟨ϑ, ψ, hup, ?_⟩
  have hyb' := eventually_nhdsSet_iff_forall.1 hyb
  -- the height on the strand
  have hyc : ContinuousOn y (Icc τ₀ τ₁) := fun τ hτ => (hy τ hτ).1.continuousAt.continuousWithinAt
  have hymono : StrictMonoOn y (Icc τ₀ τ₁) := strictMonoOn_of_deriv_pos (convex_Icc _ _) hyc
    fun τ hτ => (hy τ (interior_subset hτ)).2
  have hy4 : ∀ τ ∈ Icc τ₀ τ₁, |y τ| ≤ 4 := fun τ hτ => abs_le.2
    ⟨hy₀ ▸ hymono.monotoneOn (left_mem_Icc.2 h₀₁.le) hτ hτ.1,
      hy₁ ▸ hymono.monotoneOn hτ (right_mem_Icc.2 h₀₁.le) hτ.2⟩
  choose V hV using exists_copyParameter h₀₁.le hy₀ hy₁ hyc
  refine hw.slide hβ hmj hγ.isEmbedding.injective (fun l hl => hP.slid_ne hβ hl) h₀ h₀₁ h₁
    (fun τ hτ h => (hout τ hτ h).eq_of_nhds) (fun τ hτ i z hz => ?_) (V := V) (a := 1 - K)
    (b := K') hk (fun τ hτ _ _ _ => hbef τ hτ.2) (fun τ hτ _ _ _ => haft τ hτ.1) ?_ ?_ ?_
  · have hτ' := Ioo_subset_Icc_self hτ
    exact hP.ne_line (hy4 τ hτ') i z (hz.trans (hyb' τ hτ').self_of_nhds.1)
  · rintro u hu u' hu' ⟨i, z, hz⟩ ⟨i', z', hz'⟩ huu
    have h2 := (hP.ray hu hz).1
    have h3 := (hP.ray hu' hz').1
    refine (hymono.lt_iff_lt (Ioo_subset_Icc_self (hV u h2).1)
      (Ioo_subset_Icc_self (hV u' h3).1)).1 ?_
    rw [(hV u h2).2, (hV u' h3).2]
    linarith [strictMonoOn_tan h2 h3 huu]
  · intro i s hs u hu hsu
    have hus := (hP.ray hu hsu).1
    have hcos := cos_lt_of_mem_Ioo hus
    obtain ⟨hVI, hyV⟩ := hV u hus
    obtain ⟨r, s', ε, L, L', hr0, hr, hu0, hr', hs', hε, hss, hc, e1, e2, e3, e4, hoff⟩ :=
      hP.exists_crossings hbase hD hG hΛ hΨ (hα i) (hl i) hs hu hsu
    have hrs : |r * Real.sin u| ≤ 2 := by
      rw [abs_mul, abs_of_pos hr0]
      nlinarith [hcos.2]
    have hyV' : y (V u) = -(r * Real.sin u) := by
      rw [hyV, Real.tan_eq_sin_div_cos]
      have : Real.cos u ≠ 0 := by linarith [hcos.1]
      field_simp
      linear_combination Real.sin u * hr
    obtain ⟨hz, hφ⟩ := slideLift_copy hr0 hu hr hrs
    obtain ⟨f1, f2⟩ := hin (V u) (Ioo_subset_Icc_self hVI)
    rw [hyV', hz] at f1 f2
    rw [hφ] at f1
    obtain ⟨m1, m2⟩ := hm u hu
    have hη : |1 / 2 - u / (2 * π)| < 1 / 4 := by
      have h2 : 3 / 8 < u / (2 * π) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith [hus.1]
      have h3 : u / (2 * π) < 5 / 8 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith [hus.2]
      exact abs_lt.2 ⟨by linarith, by linarith⟩
    obtain ⟨N, n1, n2, n3, n4⟩ := hΛ.exists_copy hu0 hr' hε hη L K
    refine ⟨hVI, s', hs', ?_, ?_, N, ?_, ?_, fun hN => ?_, fun hN => ?_, hoff⟩
    · rw [hc, (hyb' _ (Ioo_subset_Icc_self hVI)).self_of_nhds.2, ← hslid, hyV', hz]
    · rw [f2, e4, ← m2, e2]
      ring
    · rwa [e1, ← m1]
    · rw [f1, e3]
      convert n2 using 5
      ring
    · simpa only [n3 hN, one_mul] using hss
    · simpa only [n4 hN, neg_one_mul, neg_lt_neg_iff] using hss
  · intro τ hτ i z hz
    have hτ' := Ioo_subset_Icc_self hτ
    obtain ⟨u, hu, h2, z', hz'⟩ := hP.exists_angle (hy4 τ hτ')
      (hz.trans (hyb' τ hτ').self_of_nhds.2)
    have h3 := hV u (hP.ray hu hz').1
    exact ⟨u, hu, hymono.injOn (Ioo_subset_Icc_self h3.1) hτ' (h3.2.trans h2), i, z', hz'⟩

end FurtherProofs.KuperbergFramed
