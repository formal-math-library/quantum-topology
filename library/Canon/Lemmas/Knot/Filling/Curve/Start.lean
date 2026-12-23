/-
A filled polygon near a transverse ℂ-link.
-/
import Canon.Lemmas.Knot.Filling.Curve.Perturb
import Canon.Lemmas.Knot.Filling.Curve.Tube
import Mathlib.Topology.MetricSpace.HolderNorm

/-!
# The initial filled polygon

A fine inscribed polygon of a transverse ℂ-link in Cayley coordinates is fitted by a small shift
of a generic perturbation of the curve: over each point of the polygon the perturbed curve has a
point near the link, and the shifts that take the polygon there have small Lipschitz constants,
since the edges follow the velocities of the link.  So it is filled
(`Knot.IsHalfspaceCLink.exists_isFilledPath`).
-/

open scoped Manifold ContDiff InnerProductSpace ComplexConjugate
open Topology PolyLink Filter

noncomputable section

namespace Knot

namespace Filling

/-- Small enough numbers exist. -/
theorem exists_isSmall {m D e M : ℝ} (hm : 0 < m) (hD : 0 < D) (he : 0 < e) (hM : 0 ≤ M) :
    ∃ θ, IsSmall m D e M θ := by
  set Q := (M * D + m) * (16 * D / e ^ 2)
  have hQ : 0 ≤ Q := by positivity
  set θ := min (1 / 16) (min (e ^ 2 / (4 * D)) (min (m / 2 / ((2 * M + 5) * D)) (m / 4 / (1 + Q))))
  have h2 : θ ≤ e ^ 2 / (4 * D) := (min_le_right _ _).trans (min_le_left _ _)
  have h3 : θ ≤ m / 2 / ((2 * M + 5) * D) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have h4 : θ ≤ m / 4 / (1 + Q) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  rw [le_div_iff₀ (by positivity)] at h2 h3 h4
  refine ⟨θ, lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) (by positivity))),
    min_le_left _ _, by linarith, by linarith, ?_⟩
  rw [show θ + (M * D + m) * (16 * D * θ / e ^ 2) = θ * (1 + Q) by simp only [Q]; ring]
  exact h4

/-- Uniform continuity of the lift of a link and of its velocity. -/
theorem exists_modulus {n : ℕ} (K : Link (𝓡 3) R3 n) {r ε : ℝ} (hr : 0 < r) (hε : 0 < ε) :
    ∃ δ > 0, ∀ i t u, |u - t| ≤ δ → ‖halfspaceLift (K i u) - halfspaceLift (K i t)‖ ≤ r ∧
      ‖deriv (K i) u - deriv (K i) t‖ ≤ ε := by
  have hmod : ∀ i, ∃ δ > 0, ∀ ⦃u t : ℝ⦄, dist u t < δ →
      dist (halfspaceLift (K i u)) (halfspaceLift (K i t)) < r ∧
        dist (deriv (K i) u) (deriv (K i) t) < ε := fun i => by
    obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuous_iff.1
      (Perturbation.uniformContinuous_of_periodic Real.two_pi_pos
        (f := fun t => halfspaceLift (K i t))
        (continuous_halfspaceLift.comp (K.contDiff i).continuous)
        fun t => congrArg halfspaceLift (K.periodic i t)) r hr
    obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuous_iff.1
      (Perturbation.uniformContinuous_of_periodic Real.two_pi_pos
        ((K.contDiff i).continuous_deriv (by simp))
        (Perturbation.periodic_deriv (K.periodic i))) ε hε
    exact ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u t hut =>
      ⟨h1 (hut.trans_le (min_le_left _ _)), h2 (hut.trans_le (min_le_right _ _))⟩⟩
  choose δ hδ0 hδ using hmod
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_forall_le_of_finite δ hδ0
  refine ⟨δ₀ / 2, half_pos hδ₀, fun i t u hut => ?_⟩
  have hlt : dist u t < δ i := by
    rw [Real.dist_eq]
    linarith [hδ₀le i]
  rw [← dist_eq_norm, ← dist_eq_norm]
  exact ⟨(hδ i hlt).1.le, (hδ i hlt).2.le⟩

/-- Values chosen along an injective periodic family are values of its points. -/
theorem exists_values {n : ℕ} {q : Fin n → ℝ → R3}
    (hinj : ∀ i j s t, q i s = q j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi))
    {P : Fin n → ℝ → R3 → ℂ → Prop} (h : ∀ i t, ∃ η, P i t (q i t) η)
    (hper : ∀ i t (k : ℤ), P i (t + k * (2 * Real.pi)) = P i t) :
    ∃ η : R3 → ℂ, ∀ i t, P i t (q i t) (η (q i t)) := by
  have h' : ∀ X, ∃ η, ∀ i t, q i t = X → P i t X η := fun X => by
    by_cases hX : ∃ i t, q i t = X
    · obtain ⟨j, u, rfl⟩ := hX
      obtain ⟨η, hη⟩ := h j u
      refine ⟨η, fun i t hit => ?_⟩
      obtain ⟨rfl, k, hk⟩ := hinj i j t u hit
      rwa [show t = u + k * (2 * Real.pi) by linarith, hper]
    · exact ⟨0, fun i t hit => absurd ⟨i, t, hit⟩ hX⟩
  choose η hη using h'
  exact ⟨η, fun i t => hη _ i t rfl⟩

/-- A bounded Lipschitz function on a set extends with the same bound and constant. -/
theorem exists_bounded_extension {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} {s : Set α}
    {κ : NNReal} (hf : LipschitzOnWith κ f s) {S : ℝ} (hS : 0 ≤ S) (hb : ∀ x ∈ s, |f x| ≤ S) :
    ∃ g, LipschitzWith κ g ∧ (∀ x ∈ s, g x = f x) ∧ ∀ x, |g x| ≤ S := by
  obtain ⟨g, hg, heq⟩ := hf.extend_real
  refine ⟨fun x => max (-S) (min (g x) S), (hg.min_const S).const_max (-S), fun x hx => ?_,
    fun x => abs_le.2 ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩⟩
  obtain ⟨h1, h2⟩ := abs_le.1 (hb x hx)
  show max (-S) (min (g x) S) = f x
  rw [← heq hx, min_eq_left h2, max_eq_right h1]

/-- **The shifts between nearby points**, when the curve has nearly the slope `A` and the polygon
nearly the velocity `(E, z')`. -/
theorem abs_shift_change_le {A E W w w' η η' : ℂ} {x z' dz ε D M : ℝ} (hε1 : ε ≤ 1)
    (hA : ‖A‖ ≤ M) (hE : ‖E‖ ≤ D) (hW : ‖W‖ ≤ M) (hAE : A * E = ⟨z', (conj W * E).re⟩)
    (hroot : ‖η' - η - A * (w' - w)‖ ≤ ε * ‖w' - w‖) (hw : ‖w' - w - x * E‖ ≤ ε * |x|)
    (hz : |dz - x * z'| ≤ ε * |x|) (hW' : ‖w - W‖ ≤ ε) (hW'' : ‖w' - W‖ ≤ ε) :
    |η'.re - η.re - dz| ≤ ε * (2 * D + 2 * M + 2) * |x| ∧
      |η'.im - η.im - (‖w'‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2)| ≤ ε * (2 * D + 2 * M + 2) * |x| := by
  have hε : 0 ≤ ε := (norm_nonneg _).trans hW'
  have hD : 0 ≤ D := (norm_nonneg _).trans hE
  have hM : 0 ≤ M := (norm_nonneg _).trans hA
  have hu : ‖w' - w‖ ≤ (D + 1) * |x| := by
    have h1 := norm_sub_norm_le (w' - w) (x * E)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    linarith [mul_le_mul_of_nonneg_left hE (abs_nonneg x),
      mul_le_mul_of_nonneg_right hε1 (abs_nonneg x)]
  have hd : ‖η' - η - x * (A * E)‖ ≤ ε * (D + 1 + M) * |x| := by
    rw [show η' - η - x * (A * E) = η' - η - A * (w' - w) + A * (w' - w - x * E) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    linarith [mul_le_mul_of_nonneg_left hu hε, mul_le_mul hA hw (norm_nonneg _) hM]
  have hre := (Complex.abs_re_le_norm _).trans hd
  have him := (Complex.abs_im_le_norm _).trans hd
  simp only [hAE, Complex.sub_re, Complex.sub_im, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
    at hre him
  obtain ⟨hre1, hre2⟩ := abs_le.1 hre
  obtain ⟨him1, him2⟩ := abs_le.1 him
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  have hεx : 0 ≤ ε * |x| := mul_nonneg hε (abs_nonneg x)
  constructor
  · rw [abs_le]
    constructor <;> linarith [mul_nonneg hD hεx, mul_nonneg hM hεx]
  · set Wm := (w + w') / 2 with hWm
    have e1 : ‖w'‖ ^ 2 / 2 - ‖w‖ ^ 2 / 2 - x * (conj W * E).re =
        (conj (Wm - W) * (w' - w)).re + (conj W * (w' - w - x * E)).re := by
      rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
      simp [hWm, Complex.normSq_apply, map_ofNat]
      ring
    have b1 : |(conj (Wm - W) * (w' - w)).re| ≤ ε * ((D + 1) * |x|) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      refine mul_le_mul ?_ hu (norm_nonneg _) hε
      rw [hWm, show (w + w') / 2 - W = (w - W + (w' - W)) / 2 by ring, norm_div, Complex.norm_two]
      linarith [norm_add_le (w - W) (w' - W)]
    have b2 : |(conj W * (w' - w - x * E)).re| ≤ M * (ε * |x|) := by
      refine (Complex.abs_re_le_norm _).trans ?_
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_mul hW hw (norm_nonneg _) hM
    obtain ⟨b11, b12⟩ := abs_le.1 b1
    obtain ⟨b21, b22⟩ := abs_le.1 b2
    rw [abs_le]
    constructor <;> linarith

/-- **The shifts at nearby points of a polygon** change little against their distance. -/
theorem abs_shift_pair_le {X Y V : R3} {A W η η' : ℂ} {x ε θ D M e : ℝ} (hθ : 0 ≤ θ)
    (hε1 : ε ≤ 1) (hεe : ε ≤ e / 2) (hεθ : ε * (2 * D + 2 * M + 2) ≤ θ * (e / 2))
    (hA : ‖A‖ ≤ M) (hV : ‖V‖ ≤ D) (he : e ≤ ‖proj V‖) (hW : ‖W‖ ≤ M)
    (hAV : A * proj V = ⟨V 2, (conj W * proj V).re⟩)
    (hroot : ‖η' - η - A * (proj Y - proj X)‖ ≤ ε * ‖proj Y - proj X‖)
    (hchord : ‖Y - X - x • V‖ ≤ ε * |x|) (hX : ‖proj X - W‖ ≤ ε) (hY : ‖proj Y - W‖ ≤ ε) :
    |η'.re - Y 2 - (η.re - X 2)| ≤ θ * ‖Y - X‖ ∧
      |η'.im - ‖proj Y‖ ^ 2 / 2 - (η.im - ‖proj X‖ ^ 2 / 2)| ≤ θ * ‖Y - X‖ := by
  have hz := (abs_apply_le_norm _ 2).trans hchord
  have hp := (norm_proj_le _).trans hchord
  simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hz
  rw [proj_sub, proj_sub, proj_smul] at hp
  obtain ⟨ka, kb⟩ := abs_shift_change_le hε1 hA ((norm_proj_le _).trans hV) hW hAV hroot hp hz hX hY
  have hlow : e / 2 * |x| ≤ ‖Y - X‖ := by
    have h1 := norm_sub_norm_le ((x : ℂ) * proj V) (proj Y - proj X)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_sub_rev ((x : ℂ) * proj V)] at h1
    have h2 := (norm_proj_le (Y - X))
    rw [proj_sub] at h2
    linarith [mul_le_mul_of_nonneg_left he (abs_nonneg x),
      mul_le_mul_of_nonneg_right hεe (abs_nonneg x)]
  have hfin : ε * (2 * D + 2 * M + 2) * |x| ≤ θ * ‖Y - X‖ := by
    linarith [mul_le_mul_of_nonneg_right hεθ (abs_nonneg x),
      mul_le_mul_of_nonneg_left hlow hθ]
  refine ⟨(le_of_eq_of_le ?_ ka).trans hfin, (le_of_eq_of_le ?_ kb).trans hfin⟩ <;>
    (congr 1; ring)

end Filling

/-- A chord of a polygon follows a vector that all its edges in the range follow. -/
theorem IsTransPath.norm_chord_sub_le {n : ℕ} {B : Fin n → Set ℝ} {γ μ C : ℝ}
    {q : Fin n → ℝ → R3} (h : IsTransPath B γ μ C q) {i : Fin n} {V : R3} {θ lo hi : ℝ}
    (hgap : ∀ a b, IsGap (B i) a b → ∀ τ ∈ Set.Icc a b, τ ∈ Set.Icc lo hi →
      ‖q i b - q i a - (b - a) • V‖ ≤ θ * (b - a))
    {u u' : ℝ} (hu : u ∈ Set.Icc lo hi) (hu' : u' ∈ Set.Icc lo hi) :
    ‖q i u' - q i u - (u' - u) • V‖ ≤ θ * |u' - u| := by
  wlog hle : u ≤ u' generalizing u u'
  · rw [abs_sub_comm, show q i u' - q i u - (u' - u) • V =
      -(q i u - q i u' - (u - u') • V) by module, norm_neg]
    exact this hu' hu (le_of_not_ge hle)
  rw [abs_of_nonneg (sub_nonneg.2 hle)]
  choose lft rgt hg hlft hrgt using (h.breaks i).exists_gap
  have hder : ∀ y ∈ Set.Ico u u', HasDerivWithinAt (fun z => q i z - z • V)
      ((rgt y - lft y)⁻¹ • (q i (rgt y) - q i (lft y)) - V) (Set.Ici y) y := fun y _ => by
    have hd := sub_pos.2 (hg y).2.2.1
    have h0 : HasDerivAt (fun z => q i (lft y) +
        ((z - lft y) / (rgt y - lft y)) • (q i (rgt y) - q i (lft y)) - z • V)
        ((rgt y - lft y)⁻¹ • (q i (rgt y) - q i (lft y)) - V) y := by
      have h1 := ((((hasDerivAt_id y).sub_const (lft y)).div_const (rgt y - lft y)).smul_const
        (q i (rgt y) - q i (lft y))).const_add (q i (lft y))
      refine (h1.fun_sub ((hasDerivAt_id y).smul_const V)).congr_deriv ?_
      simp
    refine h0.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [Ico_mem_nhdsGE (hrgt y)] with z hz
      rw [h.apply_of_gap (hg y) ⟨(hlft y).trans hz.1, hz.2.le⟩]
    · rw [h.apply_of_gap (hg y) ⟨hlft y, (hrgt y).le⟩]
  have hbd : ∀ y ∈ Set.Ico u u',
      ‖(rgt y - lft y)⁻¹ • (q i (rgt y) - q i (lft y)) - V‖ ≤ θ := fun y hy => by
    have hd := sub_pos.2 (hg y).2.2.1
    have h1 := hgap _ _ (hg y) y ⟨hlft y, (hrgt y).le⟩
      ⟨hu.1.trans hy.1, hy.2.le.trans hu'.2⟩
    rw [show (rgt y - lft y)⁻¹ • (q i (rgt y) - q i (lft y)) - V =
      (rgt y - lft y)⁻¹ • (q i (rgt y) - q i (lft y) - (rgt y - lft y) • V) by
        rw [smul_sub (rgt y - lft y)⁻¹ _ ((rgt y - lft y) • V), inv_smul_smul₀ hd.ne'],
      norm_smul, norm_inv, Real.norm_of_nonneg hd.le, inv_mul_le_iff₀ hd]
    linarith
  have key := norm_image_sub_le_of_norm_deriv_right_le_segment
    (((h.continuous i).sub (continuous_id.smul continuous_const)).continuousOn) hder hbd u'
    ⟨hle, le_rfl⟩
  rw [show q i u' - q i u - (u' - u) • V = q i u' - u' • V - (q i u - u • V) by module]
  exact key

open Filling

variable {F : ℂ × ℂ → ℂ} {n : ℕ} {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The initial filled polygon.**  A transverse ℂ-link in Cayley coordinates has a filled
transverse polygon near it. -/
theorem IsHalfspaceCLink.exists_isFilledPath (h : IsHalfspaceCLink F K) :
    ∃ (B : Fin n → Set ℝ) (γ μ C : ℝ) (q : Fin n → ℝ → R3),
      IsFilledPath B γ μ C q ∧ NearTransverseIso q K := by
  obtain ⟨m, D, e, M, b₀, hA, hb₀, hb⟩ := h.exists_hasSlopes
  have hD : 0 < D := one_pos.trans_le hA.one_le_speed
  have he := hA.proj_pos
  have hM : 0 ≤ M := zero_le_one.trans hA.one_le
  obtain ⟨θ, hθ⟩ := exists_isSmall hA.contact_pos hD he hM
  have hθ0 := hθ.pos
  obtain ⟨R₀, hR₀, hpert⟩ := h.exists_perturbation
  have hlift : ∀ i t, ‖halfspaceLift (K i t)‖ ≤ R₀ := fun i t =>
    hR₀ _ (by rw [halfspaceHeight_lift]; norm_num) (h.eq_zero i t)
  -- the accuracy of slopes and chords
  set Λ := 2 * D + 2 * M + 2
  have hΛ : 0 < Λ := by positivity
  set ε₁ := min (min θ 1) (min (e / 2) (θ * e / (2 * Λ)))
  have hε₁0 : 0 < ε₁ := lt_min (lt_min hθ0 one_pos) (lt_min (by positivity) (by positivity))
  have hε₁θ : ε₁ ≤ θ := (min_le_left _ _).trans (min_le_left _ _)
  have hε₁1 : ε₁ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
  have hε₁e : ε₁ ≤ e / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hε₁Λ : ε₁ * Λ ≤ θ * (e / 2) := by
    have h1 : ε₁ ≤ θ * e / (2 * Λ) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  set κ := min (b₀ / 2) (ε₁ * b₀ / (2 * (1 + M)))
  have hκ0 : 0 < κ := lt_min (half_pos hb₀) (by positivity)
  have hκb : κ ≤ b₀ / 2 := min_le_left _ _
  have hκε : κ * (1 + M) ≤ ε₁ * (b₀ / 2) := by
    have h1 : κ ≤ ε₁ * b₀ / (2 * (1 + M)) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    linarith
  obtain ⟨r₁, hr₁, hF'⟩ := exists_radius K
    (h.contDiff.continuous_fderiv (by simp)) (half_pos hκ0)
  set r := min r₁ ε₁
  have hr0 : 0 < r := lt_min hr₁ hε₁0
  -- the range of parameters
  obtain ⟨δ₀, hδ₀, hclose'⟩ := exists_modulus K (show 0 < r / 8 by positivity) (half_pos hε₁0)
  set δ := min δ₀ (θ / (2 * D))
  have hδ0 : 0 < δ := lt_min hδ₀ (by positivity)
  have hclose := fun i t u (hut : |u - t| ≤ δ) => hclose' i t u (hut.trans (min_le_left _ _))
  obtain ⟨c, hc, hfar⟩ := exists_farSep (K := Unit) (fun _ i t => K i t)
    (fun i => ((K.contDiff i).continuous).comp continuous_snd) (fun _ i => K.periodic i)
    (fun _ i j s t hst => K.injective hst) hδ0
  -- the sizes
  set r₂ := min (r / 4) (e * δ / 8)
  obtain ⟨s, hs, hsep⟩ := h.exists_separation R₀
    (show 0 < r₂ from lt_min (by positivity) (by positivity))
  set S₀ := min (1 / 4) (min s (θ * c / 8))
  have hS₀ : 0 < S₀ := lt_min (by norm_num) (lt_min hs (by positivity))
  have hS₀4 : S₀ ≤ 1 / 4 := min_le_left _ _
  have hS₀s : S₀ ≤ s := (min_le_right _ _).trans (min_le_left _ _)
  have hS₀c : S₀ ≤ θ * c / 8 := (min_le_right _ _).trans (min_le_right _ _)
  set ρ := min (r / 4) (S₀ / 2)
  have hρ0 : 0 < ρ := lt_min (by positivity) (half_pos hS₀)
  have hρr : ρ ≤ r / 4 := min_le_left _ _
  have hρS : ρ ≤ S₀ / 2 := min_le_right _ _
  obtain ⟨r₃, hr₃, hF0⟩ := exists_radius K h.contDiff.continuous
    (show 0 < b₀ * ρ / 8 by positivity)
  obtain ⟨G, hG, hGbd, hGF, hsimple, hfin⟩ :=
    hpert (min (κ / 2) (min (b₀ * ρ / 8) s)) (lt_min (by positivity) (lt_min (by positivity) hs))
  set T := min (min ρ r₃)
    (min (min (ε₁ / 2) (min δ (c / 4))) (min (e * δ / 8) (S₀ / (2 * (M + 1)))))
  have hT : 0 < T := lt_min (lt_min hρ0 hr₃) (lt_min (lt_min (by positivity)
    (lt_min hδ0 (by positivity))) (lt_min (by positivity) (by positivity)))
  obtain ⟨μ, C, hpoly⟩ := h.transverse.exists_polygon_near
  obtain ⟨B, γ, q, htr, hinj, hne, hiso, hqK, hedge⟩ := hpoly T hT
  have hTρ : T ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  have hT3 : T ≤ r₃ := (min_le_left _ _).trans (min_le_right _ _)
  have hTε : T ≤ ε₁ / 2 := (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hTδ : T ≤ δ :=
    (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTc : T ≤ c / 4 :=
    (min_le_right _ _).trans ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hTe : T ≤ e * δ / 8 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTS : T ≤ S₀ / (2 * (M + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hrε : r ≤ ε₁ := min_le_right _ _
  -- the derivative of `G` in the tube
  have hball : ∀ i t x, ‖x - halfspaceLift (K i t)‖ ≤ r → ‖x‖ ≤ R₀ + 1 := fun i t x hx => by
    linarith [norm_sub_norm_le x (halfspaceLift (K i t)), hlift i t]
  have hG' : ∀ i t, ∀ x ∈ Metric.closedBall (halfspaceLift (K i t)) r,
      ‖fderiv ℂ G x - fderiv ℂ F (halfspaceLift (K i t))‖ ≤ κ := fun i t x hx => by
    rw [Metric.mem_closedBall, dist_eq_norm] at hx
    refine (norm_sub_le_norm_sub_add_norm_sub _ (fderiv ℂ F x) _).trans ?_
    linarith [(hGF x (hball i t x hx)).2, min_le_left (κ / 2) (min (b₀ * ρ / 8) s),
      hF' i t x (hx.trans (min_le_left _ _))]
  have hGd : Differentiable ℂ G := hG.differentiable (by simp)
  have hslope : ∀ i t x x', ‖x - halfspaceLift (K i t)‖ ≤ r → ‖x' - halfspaceLift (K i t)‖ ≤ r →
      G x = 0 → G x' = 0 →
      ‖x'.2 - x.2 - curveSlope F K i t * (x'.1 - x.1)‖ ≤ ε₁ * ‖x'.1 - x.1‖ := by
    intro i t x x' hx hx' h0 h0'
    refine (norm_sub_slope_mul_le (convex_closedBall (halfspaceLift (K i t)) r)
      (fun y _ => hGd y) (hG' i t) (lt_of_lt_of_le (by linarith) (hb i t))
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx)
      (by simpa [Metric.mem_closedBall, dist_eq_norm] using hx') h0 h0').trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [div_le_iff₀ (by linarith [hb i t])]
    have h1 := mul_le_mul_of_nonneg_left (hA.slope_le i t) hκ0.le
    have h2 := mul_le_mul_of_nonneg_left
      (show b₀ / 2 ≤ ‖fderiv ℂ F (halfspaceLift (K i t)) (0, 1)‖ - κ by linarith [hb i t]) hε₁0.le
    rw [curveSlope] at h1
    linarith
  -- a root over every point of the polygon
  have hfst : ∀ i t, ‖proj (q i t) - (halfspaceLift (K i t)).1‖ ≤ T := fun i t => by
    show ‖proj (q i t) - proj (K i t)‖ ≤ T
    rw [← proj_sub]
    exact (norm_proj_le _).trans (hqK i t)
  have hroot : ∀ i t, ∃ η, ‖η - (halfspaceLift (K i t)).2‖ ≤ ρ ∧ G (proj (q i t), η) = 0 := by
    intro i t
    obtain ⟨η, hη, hη0⟩ := exists_root (G := G) (c := halfspaceLift (K i t)) hρ0.le
      (fun y _ => hGd y)
      (fun y hy => hG' i t y (Metric.closedBall_subset_closedBall (by linarith) hy))
      (lt_of_lt_of_le (by linarith) (hb i t)) (w := proj (q i t))
      (by rw [Metric.mem_closedBall, dist_eq_norm]; exact (hfst i t).trans hTρ) (by
        set x : ℂ × ℂ := (proj (q i t), (halfspaceLift (K i t)).2)
        have hx : ‖x - halfspaceLift (K i t)‖ ≤ T := by
          rw [Prod.norm_def]
          exact max_le (hfst i t) (by simp [x, hT.le])
        have h1 := hF0 i t x (hx.trans hT3)
        rw [h.eq_zero, sub_zero] at h1
        have h2 := (hGF x (hball i t x (hx.trans (by linarith)))).1
        have h3 := mul_le_mul_of_nonneg_right
          (show b₀ / 2 ≤ ‖fderiv ℂ F (halfspaceLift (K i t)) (0, 1)‖ - κ by linarith [hb i t])
          hρ0.le
        linarith [norm_sub_norm_le (G x) (F x), mul_pos hb₀ hρ0, (min_le_right (κ / 2) _).trans
          (min_le_left (b₀ * ρ / 8) s)])
    exact ⟨η, by rwa [Metric.mem_closedBall, dist_eq_norm] at hη, hη0⟩
  obtain ⟨η, hη⟩ := exists_values
    (P := fun i t X η => ‖η - (halfspaceLift (K i t)).2‖ ≤ ρ ∧ G (proj X, η) = 0) hinj hroot
    fun i t k => by
      funext X η
      rw [(K.periodic i).int_mul k t]
  -- the shifts
  set fa : R3 → ℝ := fun X => (η X).re - X 2 with hfa
  set fb : R3 → ℝ := fun X => (η X).im - ‖proj X‖ ^ 2 / 2 with hfb
  set rng := ⋃ i, Set.range (q i)
  have hpt : ∀ i t u, |u - t| ≤ δ →
      ‖((proj (q i u), η (q i u)) : ℂ × ℂ) - halfspaceLift (K i t)‖ ≤ r / 2 := fun i t u hut => by
    refine (norm_sub_le_norm_sub_add_norm_sub _ (halfspaceLift (K i u)) _).trans ?_
    have h1 : ‖((proj (q i u), η (q i u)) : ℂ × ℂ) - halfspaceLift (K i u)‖ ≤ r / 4 := by
      rw [Prod.norm_def]
      exact max_le ((hfst i u).trans (hTρ.trans hρr)) ((hη i u).1.trans hρr)
    linarith [(hclose i t u hut).1]
  have hchord : ∀ i t u u', |u - t| ≤ δ → |u' - t| ≤ δ →
      ‖q i u' - q i u - (u' - u) • deriv (K i) t‖ ≤ ε₁ * |u' - u| := by
    intro i t u u' hu hu'
    refine htr.norm_chord_sub_le (lo := t - δ) (hi := t + δ) (fun a b hg τ hτ hτt => ?_)
      ⟨by linarith [(abs_le.1 hu).1], by linarith [(abs_le.1 hu).2]⟩
      ⟨by linarith [(abs_le.1 hu').1], by linarith [(abs_le.1 hu').2]⟩
    have hL := sub_pos.2 hg.2.2.1
    have h1 := (hedge i a b hg).2 τ hτ
    have h2 := (hclose i t τ (abs_le.2 ⟨by linarith [hτt.1], by linarith [hτt.2]⟩)).2
    rw [show q i b - q i a - (b - a) • deriv (K i) t = (q i b - q i a - (b - a) • deriv (K i) τ) +
      (b - a) • (deriv (K i) τ - deriv (K i) t) by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hL.le]
    linarith [mul_le_mul_of_nonneg_left h2 hL.le, mul_le_mul_of_nonneg_right hTε hL.le]
  have hsup : ∀ X ∈ rng, |fa X| ≤ S₀ ∧ |fb X| ≤ S₀ := by
    intro X hX
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hX
    have h1 := (hη i t).1
    have h2 := (Complex.abs_re_le_norm _).trans h1
    have h3 := (Complex.abs_im_le_norm _).trans h1
    have h4 := (abs_apply_le_norm _ 2).trans (hqK i t)
    simp only [Complex.sub_re, Complex.sub_im, PiLp.sub_apply] at h2 h3 h4
    have hl1 : (halfspaceLift (K i t)).2.re = K i t 2 := rfl
    have hl2 : (halfspaceLift (K i t)).2.im = ‖proj (K i t)‖ ^ 2 / 2 := by
      rw [← Complex.normSq_eq_norm_sq]
      simp [halfspaceLift, proj, Complex.normSq_apply, sq]
    rw [hl1] at h2
    rw [hl2] at h3
    have hTS' : T * (2 * (M + 1)) ≤ S₀ := (le_div_iff₀ (by positivity)).1 hTS
    have h5 : |‖proj (K i t)‖ ^ 2 / 2 - ‖proj (q i t)‖ ^ 2 / 2| ≤ T * (M + 1) := by
      have e1 := abs_norm_sub_norm_le (proj (K i t)) (proj (q i t))
      rw [norm_sub_rev] at e1
      have e2 := e1.trans (hfst i t)
      obtain ⟨e21, e22⟩ := abs_le.1 e2
      have e3 : ‖proj (K i t)‖ + ‖proj (q i t)‖ ≤ 2 * (M + 1) := by
        linarith [hA.pos_le i t]
      rw [show ‖proj (K i t)‖ ^ 2 / 2 - ‖proj (q i t)‖ ^ 2 / 2 =
        (‖proj (K i t)‖ - ‖proj (q i t)‖) * ((‖proj (K i t)‖ + ‖proj (q i t)‖) / 2) by ring,
        abs_mul, abs_of_nonneg (show 0 ≤ (‖proj (K i t)‖ + ‖proj (q i t)‖) / 2 by positivity)]
      exact mul_le_mul e2 (by linarith) (by positivity) hT.le
    have hTM := mul_nonneg hM hT.le
    obtain ⟨a1, a2⟩ := abs_le.1 h2
    obtain ⟨b1, b2⟩ := abs_le.1 h3
    obtain ⟨c1, c2⟩ := abs_le.1 h4
    obtain ⟨d1, d2⟩ := abs_le.1 h5
    constructor <;> rw [abs_le] <;> constructor <;> simp only [hfa, hfb] <;> linarith
  have hlip : ∀ X ∈ rng, ∀ Y ∈ rng,
      |fa X - fa Y| ≤ θ * ‖X - Y‖ ∧ |fb X - fb Y| ≤ θ * ‖X - Y‖ := by
    intro X hX Y hY
    obtain ⟨i, t, rfl⟩ := Set.mem_iUnion.1 hX
    obtain ⟨j, u, rfl⟩ := Set.mem_iUnion.1 hY
    by_cases hnear : i = j ∧ ∃ k : ℤ, |t - u - k * (2 * Real.pi)| < δ
    · obtain ⟨rfl, k, hk⟩ := hnear
      set u' := u + k * (2 * Real.pi)
      have hu' : |u' - t| ≤ δ := by
        rw [abs_sub_comm, show t - u' = t - u - k * (2 * Real.pi) by simp only [u']; ring]
        exact hk.le
      rw [← show q i u' = q i u from (htr.periodic i).int_mul k u]
      have ht0 : |t - t| ≤ δ := by simpa using hδ0.le
      have h0 := hpt i t t ht0
      have h1 := hpt i t u' hu'
      obtain ⟨ka, kb⟩ := abs_shift_pair_le (X := q i t) (Y := q i u') (V := deriv (K i) t)
        (η := η (q i t)) (η' := η (q i u')) (x := u' - t) hθ0.le hε₁1 hε₁e hε₁Λ (hA.slope_le i t)
        (hA.speed_le i t) (hA.le_proj i t) (hA.pos_le i t) (hA.slope_mul i t)
        (hslope i t _ _ (h0.trans (by linarith)) (h1.trans (by linarith))
          (hη i t).2 (hη i u').2) (hchord i t t u' ht0 hu')
        (((norm_fst_le (((proj (q i t), η (q i t)) : ℂ × ℂ) - halfspaceLift (K i t))).trans
          h0).trans (by linarith))
        (((norm_fst_le (((proj (q i u'), η (q i u')) : ℂ × ℂ) - halfspaceLift (K i t))).trans
          h1).trans (by linarith))
      rw [abs_sub_comm (fa _), abs_sub_comm (fb _), norm_sub_rev]
      simp only [hfa, hfb]
      exact ⟨ka, kb⟩
    · have hK : c ≤ ‖K i t - K j u‖ := hfar () i j t u (by
        by_cases hij : i = j
        · exact Or.inr fun k => le_of_not_gt fun hk => hnear ⟨hij, k, hk⟩
        · exact Or.inl hij)
      have hd : c / 2 ≤ ‖q i t - q j u‖ := by
        have h1 := norm_sub_le_norm_sub_add_norm_sub (K i t) (q i t) (K j u)
        have h2 := norm_sub_le_norm_sub_add_norm_sub (q i t) (q j u) (K j u)
        rw [norm_sub_rev (K i t) (q i t)] at h1
        linarith [hqK i t, hqK j u]
      have h3 := mul_le_mul_of_nonneg_left hd hθ0.le
      obtain ⟨a1, b1⟩ := hsup _ hX
      obtain ⟨a2, b2⟩ := hsup _ hY
      constructor <;> refine (abs_sub _ _).trans ?_ <;> linarith
  set κθ : NNReal := ⟨θ, hθ0.le⟩
  obtain ⟨a, ha, hae, hab⟩ := exists_bounded_extension (κ := κθ) (f := fa) (s := rng)
    (LipschitzOnWith.of_dist_le_mul fun X hX Y hY => by
      rw [Real.dist_eq, dist_eq_norm]; exact (hlip X hX Y hY).1) hS₀.le fun X hX => (hsup X hX).1
  obtain ⟨b, hbl, hbe, hbb⟩ := exists_bounded_extension (κ := κθ) (f := fb) (s := rng)
    (LipschitzOnWith.of_dist_le_mul fun X hX Y hY => by
      rw [Real.dist_eq, dist_eq_norm]; exact (hlip X hX Y hY).2) hS₀.le fun X hX => (hsup X hX).2
  have hshift : ∀ i t, shift a b (lift (q i t)) = (proj (q i t), η (q i t)) := fun i t => by
    have hm : q i t ∈ rng := Set.mem_iUnion.2 ⟨i, t, rfl⟩
    refine Prod.ext rfl (Complex.ext ?_ ?_)
    · simp [shift, hae _ hm, hfa]
    · simp [shift, hbe _ hm, hfb, show (lift (q i t)).1 = proj (q i t) from rfl]
  have hheight : ∀ y, halfspaceHeight (shift a b y) = y.2.im + b (drop y) := fun y => by
    simp [halfspaceHeight, shift]
  have hbound : ∀ y, 0 ≤ y.2.im → G (shift a b y) = 0 → ‖shift a b y‖ ≤ R₀ := fun y hy h0 =>
    hGbd _ (by rw [hheight]; linarith [(abs_le.1 (hbb (drop y))).1]) h0
  refine ⟨B, γ, μ, C, q, IsFitted.isFilledPath (θ := κθ) (δ := δ) (r := r)
    (G := G) (a := a) (b := b) ?_ hA hθ htr hinj hne, hiso⟩
  refine ⟨hG, hsimple, ⟨R₀, fun y hy => hbound y hy.1 hy.2, hfin⟩, ha, hbl, hδ0, hr0,
    hrε.trans hε₁θ, fun i u v hg => (hedge i u v hg).1.trans hTδ,
    fun i t u u' hu hu' => (hchord i t u u' hu hu').trans
      (mul_le_mul_of_nonneg_right hε₁θ (abs_nonneg _)), fun i t u hut => ?_,
    fun i t => by rw [hshift]; exact (hη i t).2,
    fun i t u hut => by rw [hshift]; exact hpt i t u hut,
    fun i t x x' hx hx' h0 h0' => (hslope i t x x' hx hx' h0 h0').trans
      (mul_le_mul_of_nonneg_right hε₁θ (norm_nonneg _)), fun i t x hx h0 => ?_,
    fun y hy h0 => ?_⟩
  · have h1 : ‖K i u - K i t‖ ≤ D * |u - t| := by
      have := Convex.norm_image_sub_le_of_norm_deriv_le
        (fun x (_ : x ∈ Set.univ) => ((K.contDiff i).differentiable (by simp)) x)
        (fun x _ => hA.speed_le i x) convex_univ (Set.mem_univ t) (Set.mem_univ u)
      rwa [Real.norm_eq_abs] at this
    have h2 : D * δ ≤ θ / 2 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) hD.le).trans (le_of_eq ?_)
      field_simp
    show ‖q i u - K i t‖ ≤ θ
    linarith [norm_sub_le_norm_sub_add_norm_sub (q i u) (K i u) (K i t), hqK i u,
      mul_le_mul_of_nonneg_left hut hD.le]
  · have h1 := ((fderiv ℂ G x - fderiv ℂ F (halfspaceLift (K i t))).le_opNorm (0, 1)).trans
      (mul_le_mul_of_nonneg_right
        (hG' i t x (by rwa [Metric.mem_closedBall, dist_eq_norm])) (norm_nonneg _))
    rw [sub_apply, h0, zero_sub, norm_neg, Prod.norm_mk, norm_zero, norm_one,
      max_eq_right zero_le_one, mul_one] at h1
    linarith [hb i t]
  · have hx := hbound y hy.ge h0
    have h1 : ‖F (shift a b y)‖ ≤ s := by
      have := (hGF _ (hx.trans (by linarith))).1
      rw [h0, zero_sub, norm_neg] at this
      exact this.trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨i, t, hit⟩ := hsep _ hx h1 (by
      rw [hheight, hy, zero_add]
      exact (hbb _).trans hS₀s)
    refine ⟨i, t, hit.trans ((min_le_left _ _).trans (by linarith)), ?_⟩
    have h2 := (norm_fst_le _).trans hit
    simp only [Prod.fst_sub, shift_fst] at h2
    have h3 := norm_sub_le_norm_sub_add_norm_sub y.1 (halfspaceLift (K i t)).1 (proj (q i t))
    rw [norm_sub_rev (halfspaceLift (K i t)).1] at h3
    linarith [hfst i t, min_le_right (r / 4) (e * δ / 8)]

end Knot
