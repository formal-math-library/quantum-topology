/-
Square roots of factors of the form of a curve of genus two.
-/
import Canon.Lemmas.FloerAnalysis.Diag.HyperellipticType
import Canon.Lemmas.FurtherProofs.PropertyP.Number.NullVector
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Square roots on a curve of genus two

The curve `y² = - ∏ (x - a)` with the six real roots `± 1`, `± 12 / 13` and `± 3 / 5` has genus two.
Its form is a product of three linear factors, whose sum is zero, and a cubic one.  Near every point
of the curve the factors have holomorphic square roots `v` with the product `y`.  The first three
are the components of a null vector.  Two systems of roots at a point differ by a scale and two
signs, and there are two functions of the roots without zeros which only change these signs.

## Main definitions

* `FurtherProofs.PropertyP.IsCurveLift r v`: the numbers `v` are roots at the point `r`.
* `FurtherProofs.PropertyP.scaleLift`: the change of the roots by a scale and two signs.
* `FurtherProofs.PropertyP.liftFun`: the two functions.
* `FurtherProofs.PropertyP.liftNormal`: the direction of the null vector.

## Main results

* `FurtherProofs.PropertyP.exists_isCurveLift`: holomorphic roots near a point.
* `FurtherProofs.PropertyP.IsCurveLift.exists_scaleLift`,
  `FurtherProofs.PropertyP.liftFun_scaleLift`.
* `FurtherProofs.PropertyP.IsCurveLift.liftFun_ne_zero`.
-/

open FloerAnalysis.Diag.Hyperelliptic
open Set Filter Topology
open scoped ComplexConjugate Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

/-- The factors of the form of the curve of genus two: three linear ones, whose sum is zero, and a
cubic one. -/
def curveFactor (p q : ℂ) : Fin 4 → ℂ :=
  ![21 * (p + q), 5 * p + 3 * q, -(26 * p + 24 * q),
    (p - q) * (5 * p - 3 * q) * (13 * p - 12 * q) / 177450]

theorem prod_curveFactor (p q : ℂ) : ∏ m, curveFactor p q m = form 2 p q := by
  have h : form 2 p q = -((p + q) * (p + 12 / 13 * q) * (p - 3 / 5 * q) *
      ((p - q) * (p + 3 / 5 * q) * (p - 12 / 13 * q))) := by
    simp only [form, Fintype.prod_prod_type, Fin.prod_univ_two, Fintype.prod_option, root,
      axisPoint]
    norm_num
    ring
  rw [h, Fin.prod_univ_four]
  simp [curveFactor]
  ring

/-- At most one of the factors is zero. -/
theorem curveFactor_ne_zero {p q : ℂ} (h : p ≠ 0 ∨ q ≠ 0) {m m' : Fin 4} (hm : m ≠ m')
    (h0 : curveFactor p q m = 0) : curveFactor p q m' ≠ 0 := by
  let S : Fin 4 → Finset ℚ := ![{-1}, {-3 / 5}, {-12 / 13}, {1, 3 / 5, 12 / 13}]
  have h1 : ∀ m, curveFactor p q m = 0 → ∃ s ∈ S m, p = s * q := by
    intro m h2
    fin_cases m <;> simp [curveFactor, S] at h2 ⊢
    · linear_combination h2
    · linear_combination h2 / 5
    · linear_combination -h2 / 26
    · rcases h2 with (h2 | h2) | h2
      · exact Or.inl (by linear_combination h2)
      · exact Or.inr (Or.inl (by linear_combination h2 / 5))
      · exact Or.inr (Or.inr (by linear_combination h2 / 13))
  have h2 : ∀ m m', m ≠ m' → Disjoint (S m) (S m') := by decide +kernel
  intro h3
  obtain ⟨s, hs, h4⟩ := h1 m h0
  obtain ⟨s', hs', h5⟩ := h1 m' h3
  have hq : q ≠ 0 := fun hq => by simp [hq, h4] at h
  have h6 : s = s' := by exact_mod_cast mul_right_cancel₀ hq (h4.symm.trans h5)
  exact Finset.disjoint_left.1 (h2 m m' hm) hs (h6 ▸ hs')

/-- The numbers `v` are square roots of the factors in homogeneous coordinates of the point `r` of
the curve, and their product is its third coordinate. -/
def IsCurveLift (r : Curve 2) (v : Fin 4 → ℂ) : Prop :=
  ∃ p q, (p ≠ 0 ∨ q ≠ 0) ∧ (∀ m, v m ^ 2 = curveFactor p q m) ∧ val r = enc 2 p q (∏ m, v m)

/-! ### Holomorphic roots -/

/-- A function without zeros has a holomorphic square root near every point. -/
theorem exists_mdifferentiableAt_sq_eq {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {F : X → ℂ} {x : X} (hF : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y) (h0 : F x ≠ 0) :
    ∃ s : X → ℂ, ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s y ∧ s y ^ 2 = F y := by
  refine ⟨fun y => F x ^ (2⁻¹ : ℂ) * (F y / F x) ^ (2⁻¹ : ℂ), ?_⟩
  have h1 : ∀ᶠ y in 𝓝 x, F y / F x ∈ Complex.slitPlane := by
    refine (hF.self_of_nhds.continuousAt.div_const (F x)).eventually
      (Complex.isOpen_slitPlane.mem_nhds ?_)
    simp only [div_self h0]
    exact Complex.one_mem_slitPlane
  filter_upwards [hF, h1] with y hy hy'
  refine ⟨?_, ?_⟩
  · have h2 : DifferentiableAt ℂ (fun z : ℂ => F x ^ (2⁻¹ : ℂ) * (z / F x) ^ (2⁻¹ : ℂ)) (F y) :=
      ((differentiableAt_id.div_const _).cpow_const hy').const_mul _
    exact (mdifferentiableAt_iff_differentiableAt.2 h2).comp y hy
  · rw [mul_pow, Complex.cpow_ofNat_inv_pow, Complex.cpow_ofNat_inv_pow]
    exact mul_div_cancel₀ _ h0

/-- The homogeneous coordinates of the points of a piece. -/
def affineCoord (k : Bool) (z : ℂ) : ℂ × ℂ := bif k then (1, z) else (z, 1)

/-- Functions which are differentiable near a point are holomorphic. -/
theorem contMDiffAt_of_eventually_mdifferentiableAt {X : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) ω X] {f : X → ℂ} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f x := by
  have h1 : ∀ᶠ z in 𝓝 (chartAt ℂ x x), DifferentiableAt ℂ (f ∘ (chartAt ℂ x).symm) z := by
    have h2 := ((chartAt ℂ x).continuousAt_symm (mem_chart_target ℂ x))
    rw [ContinuousAt, (chartAt ℂ x).left_inv (mem_chart_source ℂ x)] at h2
    filter_upwards [h2.eventually hf, (chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)]
      with z hz hz'
    have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ x).symm z :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas ℂ x) hz'
    exact mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp z hz h3)
  have h2 := (Complex.analyticAt_iff_eventually_differentiableAt.2 h1).contDiffAt (n := ω)
  rw [contMDiffAt_iff]
  exact ⟨hf.self_of_nhds.continuousAt, h2.contDiffWithinAt⟩

/-- **Square roots of the factors** which depend holomorphically on the point. -/
theorem exists_isCurveLift (r₀ : Curve 2) : ∃ v : Curve 2 → Fin 4 → ℂ,
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ, Fin 4 → ℂ) ω v r₀ ∧ ∀ᶠ r in 𝓝 r₀, IsCurveLift r (v r) := by
  suffices h : ∃ v : Curve 2 → Fin 4 → ℂ, ∀ᶠ r in 𝓝 r₀,
      IsCurveLift r (v r) ∧ ∀ m, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun r => v r m) r by
    obtain ⟨v, hv⟩ := h
    exact ⟨v, contMDiffAt_pi_space.2 fun m => contMDiffAt_of_eventually_mdifferentiableAt
      (hv.mono fun r h => h.2 m), hv.mono fun r h => h.1⟩
  obtain ⟨k, hk⟩ := exists_mem_piece r₀
  have hc : ∀ r ∈ piece (g := 2) k, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ, ℂ × ℂ) (coords k) r :=
    fun r hr => (mdifferentiableOn_coords k r hr).mdifferentiableAt ((isOpen_piece k).mem_nhds hr)
  have hpq : ∀ z, (affineCoord k z).1 ≠ 0 ∨ (affineCoord k z).2 ≠ 0 := fun z => by
    cases k <;> simp [affineCoord]
  let F : Fin 4 → Curve 2 → ℂ := fun m r =>
    curveFactor (affineCoord k (coords k r).1).1 (affineCoord k (coords k r).1).2 m
  have hF : ∀ m, ∀ r ∈ piece (g := 2) k, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F m) r := fun m r hr => by
    have h1 : Differentiable ℂ fun c : ℂ × ℂ =>
        curveFactor (affineCoord k c.1).1 (affineCoord k c.1).2 m := by
      cases k <;> fin_cases m <;> simp [affineCoord, curveFactor] <;> fun_prop
    exact (mdifferentiableAt_iff_differentiableAt.2 (h1 _)).comp r (hc r hr)
  have hy : ∀ r ∈ piece (g := 2) k, (coords k r).2 ^ 2 = ∏ m, F m r := fun r hr => by
    rw [(coords_spec hr).1, prod_curveFactor]
    cases k <;> rfl
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, ∀ m, m ≠ m₀ → F m r₀ ≠ 0 := by
    by_cases h : ∃ m, F m r₀ = 0
    · obtain ⟨m₀, h0⟩ := h
      exact ⟨m₀, fun m hm => curveFactor_ne_zero (hpq _) hm.symm h0⟩
    · exact ⟨0, fun m _ h0 => h ⟨m, h0⟩⟩
  have hs : ∀ m, ∃ s : Curve 2 → ℂ, m ≠ m₀ → ∀ᶠ r in 𝓝 r₀,
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) s r ∧ s r ^ 2 = F m r := fun m => by
    by_cases hm : m = m₀
    · exact ⟨0, fun h => absurd hm h⟩
    · obtain ⟨s, hs⟩ := exists_mdifferentiableAt_sq_eq
        (((isOpen_piece k).eventually_mem hk).mono fun r hr => hF m r hr) (hm₀ m hm)
      exact ⟨s, fun _ => hs⟩
  choose s hs using hs
  let P : Curve 2 → ℂ := fun r => ∏ m ∈ Finset.univ.erase m₀, s m r
  refine ⟨fun r m => if m = m₀ then (coords k r).2 / P r else s m r, ?_⟩
  have h1 : ∀ᶠ r in 𝓝 r₀, ∀ m, m ≠ m₀ →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s m) r ∧ s m r ^ 2 = F m r ∧ s m r ≠ 0 := by
    refine eventually_all.2 fun m => ?_
    by_cases hm : m = m₀
    · exact Eventually.of_forall fun r h => absurd hm h
    · filter_upwards [hs m hm, (hF m r₀ hk).continuousAt.eventually_ne (hm₀ m hm)] with r hr hr' _
      exact ⟨hr.1, hr.2, fun h0 => hr' (by rw [← hr.2, h0, zero_pow two_ne_zero])⟩
  filter_upwards [h1, (isOpen_piece k).eventually_mem hk] with r hr hrk
  have hP : P r ≠ 0 := Finset.prod_ne_zero_iff.2 fun m hm => (hr m (Finset.mem_erase.1 hm).1).2.2
  have hP2 : P r ^ 2 = ∏ m ∈ Finset.univ.erase m₀, F m r := by
    rw [← Finset.prod_pow]
    exact Finset.prod_congr rfl fun m hm => (hr m (Finset.mem_erase.1 hm).1).2.1
  refine ⟨⟨_, _, hpq (coords k r).1, fun m => ?_, ?_⟩, fun m => ?_⟩
  · by_cases hm : m = m₀
    · simp only [hm, if_true]
      rw [div_pow, hy r hrk, ← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀), ← hP2,
        mul_div_cancel_right₀ _ (pow_ne_zero 2 hP)]
    · simp only [hm, if_false]
      exact (hr m hm).2.1
  · have h2 : ∏ m, (if m = m₀ then (coords k r).2 / P r else s m r) = (coords k r).2 := by
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀), if_pos rfl,
        Finset.prod_congr rfl fun m hm => if_neg (Finset.mem_erase.1 hm).1]
      exact div_mul_cancel₀ _ hP
    rw [h2, ← (coords_spec hrk).2]
    cases k <;> rfl
  · by_cases hm : m = m₀
    · simp only [hm, if_true]
      have h3 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) P r := by
        have h4 : P = ∏ m ∈ Finset.univ.erase m₀, s m := funext fun r => by simp [P]
        exact h4 ▸ MDifferentiableAt.prod fun m hm => (hr m (Finset.mem_erase.1 hm).1).1
      exact ((mdifferentiableAt_iff_differentiableAt.2 differentiableAt_snd).comp r
        (hc r hrk)).div h3 hP
    · simp only [hm, if_false]
      exact (hr m hm).1

/-! ### Functions of the roots -/

/-- The sum of the squares of the first three roots. -/
def liftSize (v : Fin 4 → ℂ) : ℝ := ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2

/-- Two functions of the roots which only change their signs with the roots. -/
def liftFun (v : Fin 4 → ℂ) : Fin 2 → ℂ :=
  ![⟨(v 2 * conj (v 0)).im / liftSize v, (v 3 * conj (v 1) ^ 3).re / liftSize v ^ 3⟩,
    ⟨(v 1 * conj (v 2)).im / liftSize v, (v 3 * conj (v 0) ^ 3).im / liftSize v ^ 3⟩]

theorem IsCurveLift.liftSize_pos {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v) :
    0 < liftSize v := by
  obtain ⟨p, q, hpq, hv, -⟩ := h
  have h1 : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
    by_contra h0
    push Not at h0
    exact curveFactor_ne_zero hpq (m := 0) (m' := 1) (by decide) (by rw [← hv, h0.1]; simp)
      (by rw [← hv, h0.2]; simp)
  rw [liftSize]
  rcases h1 with h1 | h1 <;> positivity

/-- The functions of the roots have no zeros. -/
theorem IsCurveLift.liftFun_ne_zero {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v)
    (i : Fin 2) : liftFun v i ≠ 0 := by
  have hN := h.liftSize_pos
  obtain ⟨p, q, hpq, hv, -⟩ := h
  have v0 : v 0 ^ 2 = 21 * (p + q) := hv 0
  have v1 : v 1 ^ 2 = 5 * p + 3 * q := hv 1
  have v2 : v 2 ^ 2 = -(26 * p + 24 * q) := hv 2
  have v3 : v 3 ^ 2 = (p - q) * (5 * p - 3 * q) * (13 * p - 12 * q) / 177450 := hv 3
  set s := Complex.normSq p with hs
  set t := Complex.normSq q with ht
  set ρ := (p * conj q).re with hρ
  have e1 : p * conj p = s := Complex.mul_conj p
  have e2 : q * conj q = t := Complex.mul_conj q
  have hst : 0 < s + t := normSq_add_pos hpq
  have hs0 : 0 ≤ s := Complex.normSq_nonneg p
  have ht0 : 0 ≤ t := Complex.normSq_nonneg q
  have key : (p * conj q).im = 0 → p * conj q = ρ ∧ q * conj p = ρ ∧ ρ ^ 2 = s * t := fun h0 => by
    have h1 : p * conj q = ρ := Complex.ext rfl (by simpa using h0)
    have h2 : q * conj p = ρ := by
      have := congrArg conj h1
      rwa [map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_comm] at this
    refine ⟨h1, h2, ?_⟩
    have h3 : ((ρ ^ 2 : ℝ) : ℂ) = ((s * t : ℝ) : ℂ) := by
      push_cast
      rw [← e1, ← e2, sq]
      nth_rewrite 1 [← h1]
      rw [← h2]
      ring
    exact_mod_cast h3
  have real : ∀ z : ℂ, z.im = 0 → z ^ 2 = ((z.re ^ 2 : ℝ) : ℂ) := fun z hz => by
    have : z = (z.re : ℂ) := Complex.ext rfl (by simpa using hz)
    conv_lhs => rw [this]
    push_cast
    rfl
  have imag : ∀ z : ℂ, z.re = 0 → z ^ 2 = ((-z.im ^ 2 : ℝ) : ℂ) := fun z hz => by
    have : z = z.im * Complex.I := Complex.ext (by simpa using hz) (by simp)
    conv_lhs => rw [this, mul_pow, Complex.I_sq]
    push_cast
    ring
  intro h0
  fin_cases i
  · have h1 : (v 2 * conj (v 0)).im = 0 := by
      have := congrArg Complex.re h0
      simpa [liftFun, hN.ne'] using this
    have h2 : (v 3 * conj (v 1) ^ 3).re = 0 := by
      have := congrArg Complex.im h0
      simpa [liftFun, hN.ne'] using this
    have h3 := real _ h1
    have h4 := imag _ h2
    rw [mul_pow, ← map_pow, v2, v0] at h3
    rw [mul_pow, ← pow_mul, mul_comm 3, pow_mul, ← map_pow, v3, v1] at h4
    simp only [map_mul, map_add, map_ofNat] at h3 h4
    have h5 : (p * conj q).im = 0 := by
      have h6 : -21 * (26 * (s : ℂ) + 24 * t + 26 * (p * conj q) + 24 * conj (p * conj q)) =
          (((v 2 * conj (v 0)).re ^ 2 : ℝ) : ℂ) := by
        rw [← h3, ← e1, ← e2]
        simp only [map_mul, Complex.conj_conj]
        ring
      have h7 := congrArg Complex.im h6
      rw [Complex.ofReal_im] at h7
      simp at h7
      simp
      linarith
    obtain ⟨h6, h7, h8⟩ := key h5
    have h9 : -42 * (13 * s + 12 * t + 25 * ρ) = (v 2 * conj (v 0)).re ^ 2 := by
      have : ((-42 * (13 * s + 12 * t + 25 * ρ) : ℝ) : ℂ) = ((v 2 * conj (v 0)).re ^ 2 : ℝ) := by
        rw [← h3]
        push_cast
        linear_combination 546 * e1 + 504 * e2 + 546 * h6 + 504 * h7
      exact_mod_cast this
    have a1 : (p - q) * (5 * conj p + 3 * conj q) = ((5 * s - 3 * t - 2 * ρ : ℝ) : ℂ) := by
      push_cast
      linear_combination 5 * e1 - 3 * e2 + 3 * h6 - 5 * h7
    have a2 : (5 * p - 3 * q) * (5 * conj p + 3 * conj q) = ((25 * s - 9 * t : ℝ) : ℂ) := by
      push_cast
      linear_combination 25 * e1 - 9 * e2 + 15 * h6 - 15 * h7
    have a3 : (13 * p - 12 * q) * (5 * conj p + 3 * conj q) =
        ((65 * s - 36 * t - 21 * ρ : ℝ) : ℂ) := by
      push_cast
      linear_combination 65 * e1 - 36 * e2 + 39 * h6 - 60 * h7
    have h10 : (5 * s - 3 * t - 2 * ρ) * (25 * s - 9 * t) * (65 * s - 36 * t - 21 * ρ) / 177450 =
        -(v 3 * conj (v 1) ^ 3).im ^ 2 := by
      have : (((5 * s - 3 * t - 2 * ρ) * (25 * s - 9 * t) * (65 * s - 36 * t - 21 * ρ) / 177450 :
          ℝ) : ℂ) = ((-(v 3 * conj (v 1) ^ 3).im ^ 2 : ℝ) : ℂ) := by
        rw [← h4]
        push_cast at a1 a2 a3 ⊢
        rw [← a1, ← a2, ← a3]
        ring
      exact_mod_cast this
    have h11 : 13 * s + 12 * t + 25 * ρ ≤ 0 := by
      nlinarith [sq_nonneg (v 2 * conj (v 0)).re]
    have h12 : 144 * t ≤ 169 * s := by
      by_contra h13
      push Not at h13
      have h14 : (169 * s - 144 * t) * (s - t) ≤ 0 := by nlinarith
      nlinarith
    have h13 : 0 < s := by linarith
    have h14 : 0 < (5 * s - 3 * t - 2 * ρ) * (25 * s - 9 * t) * (65 * s - 36 * t - 21 * ρ) :=
      mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith [sq_nonneg (v 3 * conj (v 1) ^ 3).im]
  · have h1 : (v 1 * conj (v 2)).im = 0 := by
      have := congrArg Complex.re h0
      simpa [liftFun, hN.ne'] using this
    have h2 : (v 3 * conj (v 0) ^ 3).im = 0 := by
      have := congrArg Complex.im h0
      simpa [liftFun, hN.ne'] using this
    have h3 := real _ h1
    have h4 := real _ h2
    rw [mul_pow, ← map_pow, v1, v2] at h3
    rw [mul_pow, ← pow_mul, mul_comm 3, pow_mul, ← map_pow, v3, v0] at h4
    simp only [map_neg, map_mul, map_add, map_ofNat] at h3 h4
    have h5 : (p * conj q).im = 0 := by
      have h6 : -(130 * (s : ℂ) + 72 * t + 120 * (p * conj q) + 78 * conj (p * conj q)) =
          (((v 1 * conj (v 2)).re ^ 2 : ℝ) : ℂ) := by
        rw [← h3, ← e1, ← e2]
        simp only [map_mul, Complex.conj_conj]
        ring
      have h7 := congrArg Complex.im h6
      rw [Complex.ofReal_im] at h7
      simp at h7
      simp
      linarith
    obtain ⟨h6, h7, h8⟩ := key h5
    have h9 : -2 * (65 * s + 36 * t + 99 * ρ) = (v 1 * conj (v 2)).re ^ 2 := by
      have : ((-2 * (65 * s + 36 * t + 99 * ρ) : ℝ) : ℂ) = ((v 1 * conj (v 2)).re ^ 2 : ℝ) := by
        rw [← h3]
        push_cast
        linear_combination 130 * e1 + 72 * e2 + 120 * h6 + 78 * h7
      exact_mod_cast this
    have a1 : (p - q) * (conj p + conj q) = ((s - t : ℝ) : ℂ) := by
      push_cast
      linear_combination e1 - e2 + h6 - h7
    have a2 : (5 * p - 3 * q) * (conj p + conj q) = ((5 * s - 3 * t + 2 * ρ : ℝ) : ℂ) := by
      push_cast
      linear_combination 5 * e1 - 3 * e2 + 5 * h6 - 3 * h7
    have a3 : (13 * p - 12 * q) * (conj p + conj q) = ((13 * s - 12 * t + ρ : ℝ) : ℂ) := by
      push_cast
      linear_combination 13 * e1 - 12 * e2 + 13 * h6 - 12 * h7
    have h10 : (s - t) * (5 * s - 3 * t + 2 * ρ) * (13 * s - 12 * t + ρ) * (9261 / 177450) =
        (v 3 * conj (v 0) ^ 3).re ^ 2 := by
      have : (((s - t) * (5 * s - 3 * t + 2 * ρ) * (13 * s - 12 * t + ρ) * (9261 / 177450) : ℝ) :
          ℂ) = (((v 3 * conj (v 0) ^ 3).re ^ 2 : ℝ) : ℂ) := by
        rw [← h4]
        push_cast at a1 a2 a3 ⊢
        rw [← a1, ← a2, ← a3]
        ring
      exact_mod_cast this
    have h11 : 65 * s + 36 * t + 99 * ρ ≤ 0 := by
      nlinarith [sq_nonneg (v 1 * conj (v 2)).re]
    have h12 : 169 * s ≤ 144 * t := by
      by_contra h13
      push Not at h13
      have h14 : (25 * s - 9 * t) * (169 * s - 144 * t) ≤ 0 := by nlinarith
      nlinarith
    have h13 : 0 < t := by linarith
    have h14 : (s - t) * (5 * s - 3 * t + 2 * ρ) * (13 * s - 12 * t + ρ) < 0 :=
      mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith)
    nlinarith [sq_nonneg (v 3 * conj (v 0) ^ 3).re]

/-- The functions of the roots are smooth. -/
theorem contDiffAt_liftFun {v : Fin 4 → ℂ} (h : liftSize v ≠ 0) (i : Fin 2) :
    ContDiffAt ℝ ∞ (fun v => liftFun v i) v := by
  have hc : ∀ m, ContDiffAt ℝ ∞ (fun v : Fin 4 → ℂ => v m) v := fun m =>
    (contDiff_apply ℝ ℂ m).contDiffAt
  have hd : ∀ m, ContDiffAt ℝ ∞ (fun v : Fin 4 → ℂ => conj (v m)) v := fun m =>
    Complex.conjCLE.contDiff.contDiffAt.comp v (hc m)
  have hs : ContDiffAt ℝ ∞ liftSize v :=
    (((hc 0).norm_sq ℝ).add ((hc 1).norm_sq ℝ)).add ((hc 2).norm_sq ℝ)
  have h1 : ∀ {f k : (Fin 4 → ℂ) → ℝ}, ContDiffAt ℝ ∞ f v → ContDiffAt ℝ ∞ k v →
      ContDiffAt ℝ ∞ (fun v => (⟨f v / liftSize v, k v / liftSize v ^ 3⟩ : ℂ)) v :=
    fun hf hk => Complex.equivRealProdCLM.symm.contDiff.contDiffAt.comp v
      ((hf.div hs h).prodMk (hk.div (hs.pow 3) (pow_ne_zero 3 h)))
  fin_cases i
  · exact h1 (Complex.imCLM.contDiff.contDiffAt.comp v ((hc 2).mul (hd 0)))
      (Complex.reCLM.contDiff.contDiffAt.comp v ((hc 3).mul ((hd 1).pow 3)))
  · exact h1 (Complex.imCLM.contDiff.contDiffAt.comp v ((hc 1).mul (hd 2)))
      (Complex.imCLM.contDiff.contDiffAt.comp v ((hc 3).mul ((hd 0).pow 3)))

/-! ### The change of the roots -/

/-- The change of the roots by a complex number and two signs. -/
def scaleLift (μ : ℂ) (g : Fin 2 → ℤˣ) (v : Fin 4 → ℂ) : Fin 4 → ℂ :=
  ![(g 0 : ℤ) * (μ * v 0), (g 1 : ℤ) * (μ * v 1), μ * v 2, (g 0 * g 1 : ℤ) * (μ ^ 3 * v 3)]

theorem contDiff_scaleLift (μ : ℂ) (g : Fin 2 → ℤˣ) : ContDiff ℂ ω (scaleLift μ g) := by
  refine contDiff_pi.2 fun m => ?_
  have h : ∀ m, ContDiff ℂ ω fun v : Fin 4 → ℂ => v m := fun m => contDiff_apply ℂ ℂ m
  fin_cases m
  exacts [contDiff_const.mul (contDiff_const.mul (h 0)),
    contDiff_const.mul (contDiff_const.mul (h 1)), contDiff_const.mul (h 2),
    contDiff_const.mul (contDiff_const.mul (h 3))]

/-- Two systems of roots at the same point. -/
theorem IsCurveLift.exists_scaleLift {r : Curve 2} {v v' : Fin 4 → ℂ} (h : IsCurveLift r v)
    (h' : IsCurveLift r v') : ∃ (μ : ℂ) (g : Fin 2 → ℤˣ), μ ≠ 0 ∧ v' = scaleLift μ g v := by
  obtain ⟨p, q, hpq, hv, hr⟩ := h
  obtain ⟨p', q', hpq', hv', hr'⟩ := h'
  obtain ⟨l, hl, hp, hq, hY⟩ := exists_scale hpq' hpq (by
    rw [← Finset.prod_pow, ← prod_curveFactor]
    exact Finset.prod_congr rfl fun m _ => hv' m) (hr'.symm.trans hr)
  obtain ⟨μ, rfl⟩ : ∃ μ : ℂ, μ ^ 2 = l := ⟨l ^ (2⁻¹ : ℂ), Complex.cpow_ofNat_inv_pow _ 2⟩
  have hμ : μ ≠ 0 := fun h0 => hl (by rw [h0, zero_pow two_ne_zero])
  have h1 : ∀ m, ∃ s : ℤˣ, v' m = (s : ℤ) * (μ ^ (![1, 1, 1, 3] m : ℕ) * v m) := fun m => by
    have h2 : v' m ^ 2 = (μ ^ (![1, 1, 1, 3] m : ℕ) * v m) ^ 2 := by
      rw [mul_pow, hv, hv', hp, hq]
      fin_cases m <;> simp [curveFactor] <;> ring
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h3 | h3
    · exact ⟨1, by simp [h3]⟩
    · exact ⟨-1, by simp [h3]⟩
  choose s hs using h1
  obtain ⟨t, ht, ht1⟩ : ∃ t : Fin 4 → ℤˣ,
      (∀ m, v' m = (t m : ℤ) * (μ ^ (![1, 1, 1, 3] m : ℕ) * v m)) ∧ ∏ m, t m = 1 := by
    by_cases h0 : ∏ m, v m = 0
    · obtain ⟨m₀, -, hm₀⟩ := Finset.prod_eq_zero_iff.1 h0
      refine ⟨Function.update s m₀ (∏ m ∈ Finset.univ.erase m₀, s m), fun m => ?_, ?_⟩
      · by_cases hm : m = m₀
        · rw [hs, hm, hm₀, mul_zero, mul_zero, mul_zero]
        · rw [hs, Function.update_of_ne hm]
      · rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ m₀), Function.update_self,
          Finset.prod_congr rfl fun m hm => Function.update_of_ne (Finset.mem_erase.1 hm).1 _ _,
          Int.units_mul_self]
    · refine ⟨s, hs, ?_⟩
      have h3 : ((∏ m, s m : ℤˣ) : ℤ) * (μ ^ 6 * ∏ m, v m) = μ ^ 6 * ∏ m, v m := by
        rw [← pow_mul] at hY
        refine Eq.trans ?_ hY
        rw [Finset.prod_congr rfl fun m _ => hs m]
        simp only [Fin.prod_univ_four]
        simp
        ring
      have h4 := mul_right_cancel₀ (mul_ne_zero (pow_ne_zero 6 hμ) h0) (h3.trans (one_mul _).symm)
      exact Units.ext (Int.cast_injective (α := ℂ) (h4.trans Int.cast_one.symm))
  refine ⟨(t 2 : ℤ) * μ, ![t 0 * t 2, t 1 * t 2], ?_, funext fun m => ?_⟩
  · rcases Int.units_eq_one_or (t 2) with h0 | h0 <;> simp [h0, hμ]
  · have h3 : t 3 = t 0 * t 1 * t 2 := by
      rw [Fin.prod_univ_four] at ht1
      exact (mul_eq_one_iff_inv_eq.1 ht1).symm.trans (Int.units_inv_eq_self _)
    rw [ht]
    rcases Int.units_eq_one_or (t 0) with h4 | h4 <;>
      rcases Int.units_eq_one_or (t 1) with h5 | h5 <;>
      rcases Int.units_eq_one_or (t 2) with h6 | h6 <;>
      fin_cases m <;> simp [scaleLift, h3, h4, h5, h6, Odd.neg_pow (by decide : Odd 3)]

/-- The changed roots are roots. -/
theorem IsCurveLift.scaleLift {r : Curve 2} {v : Fin 4 → ℂ} (h : IsCurveLift r v) {μ : ℂ}
    (hμ : μ ≠ 0) (g : Fin 2 → ℤˣ) : IsCurveLift r (scaleLift μ g v) := by
  obtain ⟨p, q, hpq, hv, hr⟩ := h
  have h0 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ
  refine ⟨μ ^ 2 * p, μ ^ 2 * q, hpq.imp (mul_ne_zero h0) (mul_ne_zero h0), fun m => ?_, ?_⟩
  · have h1 : ∀ s : ℤˣ, ((s : ℤ) : ℂ) ^ 2 = 1 := fun s => by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    have h2 := hv m
    fin_cases m <;> simp [PropertyP.scaleLift, curveFactor, mul_pow, h1] at h2 ⊢ <;> rw [h2] <;>
      ring
  · have h1 : ∏ m, PropertyP.scaleLift μ g v m = (μ ^ 2) ^ (2 + 1) * ∏ m, v m := by
      rcases Int.units_eq_one_or (g 0) with h2 | h2 <;>
        rcases Int.units_eq_one_or (g 1) with h3 | h3 <;>
        simp [PropertyP.scaleLift, Fin.prod_univ_four, h2, h3] <;> ring
    rw [h1, enc_mul h0, hr]

theorem liftSize_scaleLift (μ : ℂ) (g : Fin 2 → ℤˣ) (v : Fin 4 → ℂ) :
    liftSize (scaleLift μ g v) = ‖μ‖ ^ 2 * liftSize v := by
  rcases Int.units_eq_one_or (g 0) with h0 | h0 <;>
    rcases Int.units_eq_one_or (g 1) with h1 | h1 <;>
    simp [liftSize, scaleLift, h0, h1, mul_pow] <;> ring

/-- The functions of the roots change their signs. -/
theorem liftFun_scaleLift {μ : ℂ} (hμ : μ ≠ 0) (g : Fin 2 → ℤˣ) (v : Fin 4 → ℂ) (i : Fin 2) :
    liftFun (scaleLift μ g v) i = (g i : ℤ) * liftFun v i := by
  have h0 : ‖μ‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hμ)
  have h1 : μ * conj μ = ((‖μ‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have h2 : ∀ x y : ℂ, (μ * x * conj (μ * y)).im / (‖μ‖ ^ 2 * liftSize v) =
      (x * conj y).im / liftSize v := fun x y => by
    have : μ * x * conj (μ * y) = (‖μ‖ ^ 2 : ℝ) * (x * conj y) := by
      rw [← h1, map_mul]
      ring
    rw [this, Complex.im_ofReal_mul, mul_div_mul_left _ _ h0]
  have h3 : ∀ x y : ℂ, μ ^ 3 * x * conj (μ * y) ^ 3 = ((‖μ‖ ^ 2) ^ 3 : ℝ) * (x * conj y ^ 3) :=
    fun x y => by
      rw [Complex.ofReal_pow, ← h1, map_mul]
      ring
  have h4 : ∀ x y : ℂ, (μ ^ 3 * x * conj (μ * y) ^ 3).re / (‖μ‖ ^ 2 * liftSize v) ^ 3 =
      (x * conj y ^ 3).re / liftSize v ^ 3 := fun x y => by
    rw [h3, Complex.re_ofReal_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 3 h0)]
  have h5 : ∀ x y : ℂ, (μ ^ 3 * x * conj (μ * y) ^ 3).im / (‖μ‖ ^ 2 * liftSize v) ^ 3 =
      (x * conj y ^ 3).im / liftSize v ^ 3 := fun x y => by
    rw [h3, Complex.im_ofReal_mul, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 3 h0)]
  have h6 : Odd 3 := by decide
  rw [liftFun, liftSize_scaleLift, liftFun]
  rcases Int.units_eq_one_or (g 0) with h7 | h7 <;>
    rcases Int.units_eq_one_or (g 1) with h8 | h8 <;> fin_cases i <;> refine Complex.ext ?_ ?_ <;>
    simp [scaleLift, h7, h8, h6.neg_pow, neg_div, -map_mul, h2, h4, h5, -Complex.mul_re,
      -Complex.mul_im]

/-! ### The null vector -/

/-- The direction of the first three roots. -/
def liftNormal (v : Fin 4 → ℂ) : ℍ[ℝ] := nullMap (Fin.init v)

variable {r : Curve 2} {v : Fin 4 → ℂ}

theorem IsCurveLift.sum_sq (h : IsCurveLift r v) : ∑ m, Fin.init v m ^ 2 = 0 := by
  obtain ⟨p, q, -, hv, -⟩ := h
  have h1 : ∀ m : Fin 3, Fin.init v m ^ 2 = curveFactor p q m.castSucc := fun m => hv m.castSucc
  rw [Fin.sum_univ_three, h1, h1, h1]
  simp [curveFactor]
  ring

theorem IsCurveLift.init_ne_zero (h : IsCurveLift r v) : (Fin.init v : Fin 3 → ℂ) ≠ 0 := by
  intro h0
  have h1 : ∀ m : Fin 3, v m.castSucc = 0 := fun m => congrFun h0 m
  have h2 := h.liftSize_pos
  have h3 : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := ⟨h1 0, h1 1, h1 2⟩
  simp [liftSize, h3] at h2

theorem liftNormal_scaleLift (h : IsCurveLift r v) {μ : ℂ} (hμ : μ ≠ 0) (g : Fin 2 → ℤˣ) :
    liftNormal (scaleLift μ g v) = pairTwist g * liftNormal v * (pairTwist g)⁻¹ := by
  have h1 : (Fin.init (scaleLift μ g v) : Fin 3 → ℂ) = signs g (μ • Fin.init v) := by
    funext m
    fin_cases m <;> rfl
  have h2 : ∑ m, (μ • (Fin.init v : Fin 3 → ℂ)) m ^ 2 = 0 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, h.sum_sq, mul_zero]
  rw [liftNormal, h1, nullMap_signs h2 (smul_ne_zero hμ h.init_ne_zero),
    nullMap_smul h.sum_sq h.init_ne_zero hμ, liftNormal]

end FurtherProofs.PropertyP
