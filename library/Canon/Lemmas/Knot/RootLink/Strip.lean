/-
Simple roots over an annulus, followed along a strip that covers it.
-/
import Canon.Lemmas.Knot.RootLink.Polynomial
import Canon.Lemmas.Analysis.MonicRoots.Lift
import Canon.Lemmas.Braid.ConfLoop
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The roots over a strip

If the roots of a family of monic polynomials are simple on the unit circle, they are simple on
an annulus around it, and along the covering `(s, θ) ↦ exp (η sin s + i θ)` of the annulus they
are given by smooth functions that continue given roots over the circle.

## Main results

* `Knot.RootLink.exists_eta`: simple roots on an annulus.
* `Knot.RootLink.exists_strip`: the roots over the strip, with bounds.
-/

open scoped ContDiff Topology
open Set Filter

noncomputable section

namespace Knot.RootLink

variable {n : ℕ}

/-- The point `exp (η sin s + i θ)` over the point `(s, θ)` of the strip. -/
def stripPoint (η : ℝ) (p : ℝ × ℝ) : ℂ :=
  Complex.exp ((η * Real.sin p.1 : ℝ) + p.2 * Complex.I)

/-- The modulus of `stripPoint`. -/
theorem norm_stripPoint (η : ℝ) (p : ℝ × ℝ) : ‖stripPoint η p‖ = Real.exp (η * Real.sin p.1) := by
  simp [stripPoint, Complex.norm_exp, -Complex.ofReal_sin]

/-- `stripPoint` is periodic in the angle. -/
theorem stripPoint_add_two_pi (η : ℝ) (s θ : ℝ) :
    stripPoint η (s, θ + 2 * Real.pi) = stripPoint η (s, θ) := by
  rw [stripPoint, stripPoint, Complex.exp_eq_exp_iff_exists_int]
  exact ⟨1, by push_cast; ring⟩

/-- The middle of the strip covers the unit circle. -/
theorem stripPoint_zero (η θ : ℝ) : stripPoint η (0, θ) = Complex.exp (θ * Complex.I) := by
  simp [stripPoint]

/-- `stripPoint` is smooth. -/
theorem contDiff_stripPoint (η : ℝ) : ContDiff ℝ ∞ (stripPoint η) :=
  ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul (Real.contDiff_sin.comp contDiff_fst))).add
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)).cexp

/-- The coefficients are continuous in `z`. -/
theorem continuous_coeffs (A : Fin n → Polynomial ℂ) (l : Fin n) :
    Continuous fun z => coeffs A z l := (A l).continuous

/-- A bound for the roots over the disc of radius `2`. -/
theorem exists_root_bound (A : Fin n → Polynomial ℂ) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ z u, ‖z‖ ≤ 2 → MonicRoots.eval (coeffs A z) u = 0 → ‖u‖ ≤ B := by
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 2).bddAbove_image
    (f := fun z => 1 + ∑ l, ‖coeffs A z l‖)
    (continuous_const.add
      (continuous_finsetSum _ fun l _ => (continuous_coeffs A l).norm)).continuousOn
  refine ⟨max 1 B, le_max_left _ _, fun z u hz hu => ?_⟩
  exact (MonicRoots.norm_le_of_eval_eq_zero hu).trans
    ((hB ⟨z, mem_closedBall_zero_iff.2 hz, rfl⟩).trans (le_max_right _ _))

/-- Roots that are simple on the circle are simple on an annulus. -/
theorem exists_eta (A : Fin n → Polynomial ℂ)
    (h : ∀ z u, ‖z‖ = 1 → MonicRoots.eval (coeffs A z) u = 0 →
      MonicRoots.evalDeriv (coeffs A z) u ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ z u, Real.exp (-η) ≤ ‖z‖ → ‖z‖ ≤ Real.exp η →
      ‖z‖ ≤ 2 ∧ (MonicRoots.eval (coeffs A z) u = 0 →
        MonicRoots.evalDeriv (coeffs A z) u ≠ 0) := by
  obtain ⟨B, -, hB⟩ := exists_root_bound A
  have h1 : Continuous fun p : ℂ × ℂ => MonicRoots.eval (coeffs A p.1) p.2 :=
    (continuous_snd.pow n).add (continuous_finsetSum _ fun l _ =>
      ((continuous_coeffs A l).comp continuous_fst).mul (continuous_snd.pow _))
  have h2 : Continuous fun p : ℂ × ℂ => MonicRoots.evalDeriv (coeffs A p.1) p.2 :=
    (continuous_const.mul (continuous_snd.pow _)).add (continuous_finsetSum _ fun l _ =>
      ((continuous_coeffs A l).comp continuous_fst).mul
        (continuous_const.mul (continuous_snd.pow _)))
  set T : Set (ℂ × ℂ) := (Metric.closedBall (0 : ℂ) 2 ×ˢ Metric.closedBall (0 : ℂ) B) ∩
    ({p | MonicRoots.eval (coeffs A p.1) p.2 = 0} ∩
      {p | MonicRoots.evalDeriv (coeffs A p.1) p.2 = 0})
  have hT : IsCompact T := ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).inter_right
    ((isClosed_eq h1 continuous_const).inter (isClosed_eq h2 continuous_const))
  have hopen : IsOpen ((fun p : ℂ × ℂ => ‖p.1‖) '' T)ᶜ :=
    ((hT.image continuous_fst.norm).isClosed).isOpen_compl
  have hone : (1 : ℝ) ∈ ((fun p : ℂ × ℂ => ‖p.1‖) '' T)ᶜ := by
    rintro ⟨p, hp, hp1⟩
    exact h p.1 p.2 hp1 hp.2.1 hp.2.2
  have hev : ∀ᶠ x in 𝓝 (0 : ℝ),
      Real.exp x ∈ ((fun p : ℂ × ℂ => ‖p.1‖) '' T)ᶜ ∩ Iio 2 :=
    Real.continuous_exp.continuousAt.eventually ((hopen.inter isOpen_Iio).mem_nhds
      (by rw [Real.exp_zero]; exact ⟨hone, Set.mem_Iio.2 one_lt_two⟩))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨δ / 2, by positivity, fun z u hz1 hz2 => ?_⟩
  have hz : 0 < ‖z‖ := (Real.exp_pos _).trans_le hz1
  have hl1 := (Real.le_log_iff_exp_le hz).2 hz1
  have hl2 := (Real.log_le_iff_le_exp hz).2 hz2
  have hmem := hball (y := Real.log ‖z‖)
    (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith)
  rw [Real.exp_log hz] at hmem
  refine ⟨le_of_lt hmem.2, fun hu hd => hmem.1 ⟨(z, u), ⟨⟨?_, ?_⟩, hu, hd⟩, rfl⟩⟩
  · exact mem_closedBall_zero_iff.2 (le_of_lt hmem.2)
  · exact mem_closedBall_zero_iff.2 (hB z u (le_of_lt hmem.2) hu)

/-- Two lists of the same simple roots along a connected parameter differ by one permutation. -/
theorem exists_perm_of_isRoots {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {c : X → Fin n → ℂ} {U ρ : Fin n → X → ℂ} (hU : ∀ b, Continuous (U b))
    (hρ : ∀ a, Continuous (ρ a)) (hinj : ∀ x, Function.Injective fun a => ρ a x)
    (hUr : ∀ x, MonicRoots.IsRoots (c x) fun b => U b x)
    (hρr : ∀ x a, MonicRoots.eval (c x) (ρ a x) = 0) :
    ∃ e : Equiv.Perm (Fin n), ∀ x a, U (e a) x = ρ a x := by
  obtain ⟨e, he⟩ := MonicRoots.exists_equiv_of_disc_on (isPreconnected_univ (α := X))
    (U := U) (ρ := ρ) (d := fun _ _ => 0) (fun b => (hU b).continuousOn)
    (fun a => (hρ a).continuousOn) (fun _ => continuousOn_const)
    (fun x _ a a' hne => by
      rw [add_zero, norm_pos_iff, sub_ne_zero]
      exact fun heq => hne (hinj x heq))
    (fun x _ a => by
      obtain ⟨b, hb⟩ := (hUr x).eval_eq_zero_iff.1 (hρr x a)
      exact ⟨b, by simp [hb]⟩)
  exact ⟨e, fun x a => by simpa [sub_eq_zero] using he x (mem_univ x) a⟩

/-- The roots over a strip that covers an annulus around the unit circle, with their derivative
across the strip and bounds. -/
structure Strip (A : Fin n → Polynomial ℂ) (π : Equiv.Perm (Fin n)) where
  /-- The width parameter of the annulus. -/
  η : ℝ
  η_pos : 0 < η
  /-- The roots over the strip. -/
  root : Fin n → ℝ × ℝ → ℂ
  /-- The derivative of the roots across the strip. -/
  root' : Fin n → ℝ × ℝ → ℂ
  contDiff_root : ∀ b, ContDiff ℝ ∞ (root b)
  hasDerivAt_root : ∀ b s θ, HasDerivAt (fun x => root b (x, θ)) (root' b (s, θ)) s
  injective_root : ∀ p, Function.Injective fun b => root b p
  isRoots : ∀ p, MonicRoots.IsRoots (coeffs A (stripPoint η p)) fun b => root b p
  root_shift : ∀ b s θ, root b (s, θ + 2 * Real.pi) = root (π b) (s, θ)
  /-- The bound of the roots. -/
  bound : ℝ
  one_le_bound : 1 ≤ bound
  norm_le_bound : ∀ z u, ‖z‖ ≤ 2 → MonicRoots.eval (coeffs A z) u = 0 → ‖u‖ ≤ bound
  norm_stripPoint_le : ∀ p, ‖stripPoint η p‖ ≤ 2
  /-- The bound of the derivative of the roots across the middle of the strip. -/
  bound' : ℝ
  bound'_nonneg : 0 ≤ bound'
  norm_root'_le : ∀ b, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ θ, ‖root' b (s, θ)‖ ≤ bound'

/-- Roots that are simple on the circle extend over a strip, with the same monodromy. -/
theorem exists_strip (A : Fin n → Polynomial ℂ) (π : Equiv.Perm (Fin n)) (U : Fin n → ℝ → ℂ)
    (hU : ∀ b, ContDiff ℝ ∞ (U b)) (hinj : ∀ θ, Function.Injective fun b => U b θ)
    (hroots : ∀ θ : ℝ, MonicRoots.IsRoots (coeffs A (Complex.exp (θ * Complex.I))) fun b => U b θ)
    (hπ : ∀ b θ, U b (θ + 2 * Real.pi) = U (π b) θ) :
    ∃ D : Strip A π, ∀ b θ, D.root b (0, θ) = U b θ := by
  have hcircle : ∀ z u, ‖z‖ = 1 → MonicRoots.eval (coeffs A z) u = 0 →
      MonicRoots.evalDeriv (coeffs A z) u ≠ 0 := by
    intro z u hz hu
    have hzθ : Complex.exp (z.arg * Complex.I) = z := by
      have h := Complex.norm_mul_exp_arg_mul_I z
      rwa [hz, Complex.ofReal_one, one_mul] at h
    rw [← hzθ] at hu ⊢
    obtain ⟨b, rfl⟩ := (hroots _).eval_eq_zero_iff.1 hu
    exact (hroots _).evalDeriv_ne_zero (hinj _) b
  obtain ⟨η, hη, hsimple⟩ := exists_eta A hcircle
  have hmem : ∀ p : ℝ × ℝ, Real.exp (-η) ≤ ‖stripPoint η p‖ ∧ ‖stripPoint η p‖ ≤ Real.exp η := by
    intro p
    rw [norm_stripPoint, Real.exp_le_exp, Real.exp_le_exp]
    constructor <;> nlinarith [Real.neg_one_le_sin p.1, Real.sin_le_one p.1]
  have hc : ∀ l, ContDiff ℝ ∞ fun p => coeffs A (stripPoint η p) l := fun l => by
    have h : (fun p => coeffs A (stripPoint η p) l) =
        fun p => ∑ i ∈ Finset.range ((A l).natDegree + 1), (A l).coeff i * stripPoint η p ^ i :=
      funext fun p => Polynomial.eval_eq_sum_range _
    rw [h]
    exact ContDiff.sum fun i _ => contDiff_const.mul ((contDiff_stripPoint η).pow i)
  obtain ⟨V, hV, hVinj, hVr⟩ := MonicRoots.exists_contDiff_isRoots hc
    fun p u => (hsimple _ u (hmem p).1 (hmem p).2).2
  obtain ⟨e, he⟩ := exists_perm_of_isRoots (c := fun θ => coeffs A (stripPoint η (0, θ)))
    (U := fun b θ => V b (0, θ)) (ρ := U)
    (fun b => (hV b).continuous.comp (continuous_const.prodMk continuous_id))
    (fun a => (hU a).continuous) hinj (fun θ => hVr (0, θ))
    (fun θ a => by simpa only [stripPoint_zero] using (hroots θ).eval_apply a)
  have hWr : ∀ p, MonicRoots.IsRoots (coeffs A (stripPoint η p)) fun b => V (e b) p :=
    fun p u => (hVr p u).trans (Fintype.prod_equiv e _ _ fun _ => rfl).symm
  obtain ⟨k, hk⟩ := exists_perm_of_isRoots (c := fun p : ℝ × ℝ => coeffs A (stripPoint η p))
    (U := fun b (p : ℝ × ℝ) => V (e b) (p.1, p.2 + 2 * Real.pi)) (ρ := fun b => V (e b))
    (fun b => (hV _).continuous.comp
      (continuous_fst.prodMk (continuous_snd.add continuous_const)))
    (fun a => (hV _).continuous) (fun p => (hVinj p).comp e.injective)
    (fun p => by simpa [stripPoint_add_two_pi] using hWr (p.1, p.2 + 2 * Real.pi))
    (fun p a => (hWr p).eval_apply a)
  have hkπ : ∀ a, k (π a) = a := fun a => by
    have h := hk (0, 0) (π a)
    simp only [he, hπ] at h
    exact π.injective (hinj 0 h)
  have hshift : ∀ b s θ, V (e b) (s, θ + 2 * Real.pi) = V (e (π b)) (s, θ) := fun b s θ => by
    have h := hk (s, θ) (π b)
    rwa [hkπ] at h
  set V' : Fin n → ℝ × ℝ → ℂ := fun b p => fderiv ℝ (V (e b)) p (1, 0) with hV'
  have hder : ∀ b s θ, HasDerivAt (fun x => V (e b) (x, θ)) (V' b (s, θ)) s := fun b s θ =>
    (((hV _).differentiable (by simp) (s, θ)).hasFDerivAt).comp_hasDerivAt
      (f := fun x => (x, θ)) s ((hasDerivAt_id s).prodMk (hasDerivAt_const s θ))
  have hV'c : ∀ b, Continuous (V' b) := fun b =>
    ((hV _).continuous_fderiv (by simp)).clm_apply continuous_const
  have hV'shift : ∀ b s θ, V' b (s, θ + 2 * Real.pi) = V' (π b) (s, θ) := fun b s θ => by
    have h := hder b s (θ + 2 * Real.pi)
    simp only [hshift] at h
    exact h.unique (hder (π b) s θ)
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod
    (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))).bddAbove_image
      (f := fun p => ∑ b, ‖V' b p‖) (continuous_finsetSum _ fun b _ => (hV'c b).norm).continuousOn
  have hbd : ∀ b, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ θ, ‖V' b (s, θ)‖ ≤ max 0 C := by
    intro b s hs θ
    obtain ⟨j, θ₀, hθ₀, rfl⟩ := Braid.exists_int_mul_add_mem_Ico θ
    rw [Braid.shift_int_mul (π := π) (f := fun b θ => ‖V' b (s, θ)‖)
      (fun b θ => by rw [hV'shift]) j b θ₀]
    exact ((Finset.single_le_sum (f := fun b => ‖V' b (s, θ₀)‖) (fun _ _ => norm_nonneg _)
      (Finset.mem_univ _)).trans (hC ⟨(s, θ₀), ⟨hs, hθ₀.1, hθ₀.2.le⟩, rfl⟩)).trans
      (le_max_right _ _)
  obtain ⟨B, hB1, hB⟩ := exists_root_bound A
  exact ⟨{ η := η, η_pos := hη, root := fun b => V (e b), root' := V'
           contDiff_root := fun b => hV (e b)
           hasDerivAt_root := hder
           injective_root := fun p => (hVinj p).comp e.injective
           isRoots := hWr
           root_shift := hshift
           bound := B, one_le_bound := hB1, norm_le_bound := hB
           norm_stripPoint_le := fun p => (hsimple _ 0 (hmem p).1 (hmem p).2).1
           bound' := max 0 C, bound'_nonneg := le_max_left _ _
           norm_root'_le := hbd }, fun b θ => he θ b⟩

end Knot.RootLink
