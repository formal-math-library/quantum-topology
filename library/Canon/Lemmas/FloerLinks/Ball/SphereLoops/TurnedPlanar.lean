/-
A turned arc seen on the sphere.
-/
import Canon.Lemmas.FloerLinks.Ball.SphereLoops.Interface
import Canon.Knot.Sphere
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Lemmas.Manifold.SphereIsometry
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Turned arcs on the sphere

Carried to the three-sphere, a turned arc runs with positive last coordinate in a great two-sphere
from one pole of the fixed circle of the turns to the opposite one, and the rest of the link has
last coordinate at most zero.  As the arc turns smoothly, its distance from the axis, continued by
zero, is smooth.

## Main definitions and results

* `FloerLinks.SphereLoops.IsPlanarArc`: such an arc of a link of the sphere.
* `FloerLinks.SphereLoops.exists_isPlanarArc`: turned arcs give them.
-/

open scoped Manifold ContDiff Topology Real RealInnerProductSpace
open Knot Metric Set Filter

noncomputable section

namespace FloerLinks.SphereLoops

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- Euclidean space of three dimensions. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- Euclidean space of four dimensions. -/
private abbrev E₄ : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of four-space. -/
private abbrev S₃ : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- The arc `a < θ < b` of the component `i` lies in the great sphere of vanishing coordinate one,
with positive coordinates zero and three, between the two points of sign `s` and `-s` on the axis
of coordinate two; `ξ` is its coordinate zero, continued by zero, and off the arc the last
coordinate is not positive. -/
structure IsPlanarArc (K : Link (𝓡 3) S₃ n) (i : Fin n) (a b : ℝ) (ξ : ℝ → ℝ) (s : ℝ) : Prop where
  lt : a < b
  lt_period : b < a + 2 * π
  smooth : ContDiff ℝ ∞ ξ
  sign : s = 1 ∨ s = -1
  plane : ∀ θ ∈ Icc a b, (K i θ : E₄) 0 = ξ θ ∧ (K i θ : E₄) 1 = 0
  pos : ∀ θ ∈ Ioo a b, 0 < ξ θ ∧ 0 < (K i θ : E₄) 3
  start : s * (K i a : E₄) 2 = 1 ∧ (K i a : E₄) 3 = 0
  finish : s * (K i b : E₄) 2 = -1 ∧ (K i b : E₄) 3 = 0
  zero : ∀ θ, θ ∉ Ioo a b → b - 2 * π ≤ θ → θ ≤ a + 2 * π → ξ θ = 0
  rest : ∀ j θ, OffArc i a b j θ → (K j θ : E₄) 3 ≤ 0
  injOn : InjOn (fun θ => Complex.arg ⟨ξ θ, s * (K i θ : E₄) 2⟩) (Icc a b)

/-- Off the open arc, near it on either side, a parameter stands for one off the arc. -/
theorem exists_offArc {a b θ : ℝ} (i : Fin n) (h : θ ∉ Ioo a b)
    (h1 : b - 2 * π ≤ θ) (h2 : θ ≤ a + 2 * π) :
    ∃ k : ℤ, OffArc i a b i (θ + k * (2 * π)) := by
  rcases le_or_gt θ a with hθ | hθ
  · exact ⟨1, Or.inr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
  · exact ⟨0, Or.inr ⟨by simpa using not_lt.1 fun hb => h ⟨hθ, hb⟩, by simpa using h2⟩⟩

/-- The point of the sphere of a turned point of space. -/
theorem stereoInv_axisTurn (φ : ℝ) {x : E₃} (h : x 1 = 0) :
    (stereoInv (Lasagna.axisTurn φ x) : E₄) =
      !₂[(stereoInv x : E₄) 0 * Real.cos φ, (stereoInv x : E₄) 0 * Real.sin φ,
        (stereoInv x : E₄) 2, (stereoInv x : E₄) 3] := by
  have hx : Lasagna.axisTurn φ x = !₂[x 0 * Real.cos φ, x 0 * Real.sin φ, x 2] := by
    ext m
    fin_cases m <;> simp [Lasagna.axisTurn, Lasagna.blockMap_apply, Lasagna.turnColumn,
      Lasagna.turnColumn', Lasagna.axisVec, h]
  have hn : ‖Lasagna.axisTurn φ x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [hx, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three,
      Fin.sum_univ_three]
    simp [h]
    linear_combination x 0 ^ 2 * Real.sin_sq_add_cos_sq φ
  rw [stereoInv_apply, stereoInv_apply, hn, hx]
  ext m
  fin_cases m <;> simp <;> ring

/-- **Turned arcs give planar arcs on the sphere.** -/
theorem exists_isPlanarArc {L : Link (𝓡 3) E₃ n} {i : Fin n} {a b : ℝ}
    (hL : IsTurnedArc L i a b) (f : Link.Isotopy L L) (hfix : FixesOffArc f i a b)
    (hturn : ∀ t, ∀ θ ∈ Icc a b,
      f.toFun t i θ = Lasagna.axisTurn (2 * π * Link.Isotopy.profile t) (L i θ)) :
    ∃ ξ s, IsPlanarArc L.toSphere i a b ξ s := by
  have hab := hL.lt
  have hX : ∀ θ, (L.toSphere i θ : E₄) = stereoInv (L i θ) := fun θ => rfl
  have hc : Continuous (L i) := (L.contMDiff i).continuous
  have hper : ∀ θ (k : ℤ), L i (θ + k * (2 * π)) = L i θ := fun θ k =>
    (L.periodic i).int_mul k θ
  -- the ends lie on the unit sphere
  have hend : ∀ c, (c = a ∨ c = b) → ‖L i c‖ = 1 ∧ L i c 0 = 0 ∧ L i c 1 = 0 := fun c hc' => by
    have h0 : L i c 0 = 0 := by rcases hc' with rfl | rfl; exacts [hL.axis_start, hL.axis_finish]
    have hmem : c ∈ Icc a b := by
      rcases hc' with rfl | rfl
      exacts [left_mem_Icc.2 hab.le, right_mem_Icc.2 hab.le]
    refine ⟨le_antisymm ?_ ?_, h0, hL.plane c hmem⟩
    · obtain ⟨k, hk⟩ := exists_offArc (a := a) (b := b) i (θ := c)
        (fun h => by rcases hc' with e | e <;> rw [e] at h <;>
          exact lt_irrefl _ (by first | exact h.1 | exact h.2))
        (by rcases hc' with e | e <;> rw [e] <;> linarith [hL.lt_period, Real.pi_pos])
        (by rcases hc' with e | e <;> rw [e] <;> linarith [hL.lt_period, Real.pi_pos])
      rw [← hper c k]
      exact hL.inside i _ hk
    · have hcl : closure (Ioo a b) ⊆ {θ | 1 ≤ ‖L i θ‖} :=
        closure_minimal (fun θ h => (hL.outside θ h).le) (isClosed_le continuous_const hc.norm)
      rw [closure_Ioo hab.ne] at hcl
      exact hcl hmem
  have haxis : ∀ c, (c = a ∨ c = b) → L i c 2 = 1 ∨ L i c 2 = -1 := fun c hc' => by
    obtain ⟨hn, h0, h1⟩ := hend c hc'
    have h := EuclideanSpace.real_norm_sq_eq (L i c)
    rw [Fin.sum_univ_three, hn, h0, h1] at h
    exact sq_eq_one_iff.1 (by linarith)
  set s := L i a 2 with hs
  have hs1 : s = 1 ∨ s = -1 := haxis a (Or.inl rfl)
  have hsb : L i b 2 = -s := by
    rcases eq_or_ne (L i b 2) s with h | h
    · exfalso
      refine hab.ne (hL.injOn (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) ?_)
      have : L i a = L i b := by
        obtain ⟨-, a0, a1⟩ := hend a (Or.inl rfl)
        obtain ⟨-, b0, b1⟩ := hend b (Or.inr rfl)
        ext m
        fin_cases m
        · simp [a0, b0]
        · simp [a1, b1]
        · simpa [hs] using h.symm
      simp only [this]
    · rcases haxis b (Or.inr rfl) with hb | hb <;> rcases hs1 with h1 | h1 <;>
        rw [hb, h1] at h ⊢ <;> first | exact absurd rfl h | norm_num
  -- the time of the half turn
  obtain ⟨th, -, hth⟩ : (1 / 2 : ℝ) ∈ Link.Isotopy.profile '' Icc 0 1 :=
    intermediate_value_Icc zero_le_one Link.Isotopy.contDiff_profile.continuous.continuousOn
      ⟨by rw [Link.Isotopy.profile_of_le (by norm_num)]; norm_num,
        by rw [Link.Isotopy.profile_of_ge (by norm_num)]; norm_num⟩
  set ξ : ℝ → ℝ := fun θ =>
    ((stereoInv (L i θ) : E₄) 0 - (stereoInv (f.toFun th i θ) : E₄) 0) / 2 with hξ
  have hξarc : ∀ θ ∈ Icc a b, ξ θ = (stereoInv (L i θ) : E₄) 0 := fun θ hθ => by
    simp only [hξ, hturn th θ hθ, hth]
    rw [show 2 * π * (1 / 2) = π by ring, stereoInv_axisTurn π (hL.plane θ hθ)]
    simp
  have hξs : ContDiff ℝ ∞ ξ := by
    have h : ∀ (M : Link (𝓡 3) E₃ n), ContDiff ℝ ∞ fun θ => (stereoInv (M i θ) : E₄) 0 := fun M =>
      contDiff_euclidean.1 (((contMDiff_coe_sphere (n := 3)).comp
        (contMDiff_stereoInv.comp (M.contMDiff i))).contDiff) 0
    exact ((h L).sub (h (f.toFun th))).div_const _
  have hzero : ∀ θ, θ ∉ Ioo a b → b - 2 * π ≤ θ → θ ≤ a + 2 * π → ξ θ = 0 := fun θ h h1 h2 => by
    obtain ⟨k, hk⟩ := exists_offArc i h h1 h2
    have e := hfix th i _ hk
    rw [hper θ k, ((f.toFun th).periodic i).int_mul k θ] at e
    simp only [hξ, e, sub_self, zero_div]
  have h2 : ∀ θ, (stereoInv (L i θ) : E₄) 2 = 2 * L i θ 2 / (‖L i θ‖ ^ 2 + 1) := fun θ => by
    rw [stereoInv_apply]; simp
  have h3 : ∀ j θ, (stereoInv (L j θ) : E₄) 3 = (‖L j θ‖ ^ 2 - 1) / (‖L j θ‖ ^ 2 + 1) :=
    fun j θ => by rw [stereoInv_apply]; simp
  have h0 : ∀ θ, (stereoInv (L i θ) : E₄) 0 = 2 * L i θ 0 / (‖L i θ‖ ^ 2 + 1) := fun θ => by
    rw [stereoInv_apply]; simp
  refine ⟨ξ, s, hab, hL.lt_period, hξs, hs1, fun θ hθ => ⟨(hξarc θ hθ).symm, ?_⟩,
    fun θ hθ => ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hzero, fun j θ h => ?_, fun θ hθ φ hφ e => ?_⟩
  · rw [hX, stereoInv_apply]
    simp [hL.plane θ hθ]
  · rw [hξarc θ (Ioo_subset_Icc_self hθ), h0]
    have := hL.side θ hθ
    positivity
  · rw [hX, h3]
    have := hL.outside θ hθ
    exact div_pos (by nlinarith) (by positivity)
  · rw [hX, h2, (hend a (Or.inl rfl)).1, ← hs]
    rcases hs1 with h | h <;> rw [h] <;> norm_num
  · rw [hX, h3, (hend a (Or.inl rfl)).1]
    norm_num
  · rw [hX, h2, (hend b (Or.inr rfl)).1, hsb]
    rcases hs1 with h | h <;> rw [h] <;> norm_num
  · rw [hX, h3, (hend b (Or.inr rfl)).1]
    norm_num
  · show (stereoInv (L j θ) : E₄) 3 ≤ 0
    rw [h3]
    exact div_nonpos_of_nonpos_of_nonneg (by nlinarith [hL.inside j θ h, norm_nonneg (L j θ)])
      (by positivity)
  · -- equal angles are equal directions
    refine hL.injOn hθ hφ ?_
    have key : ∀ θ ∈ Icc a b, 0 < ‖L i θ‖ ∧
        (⟨ξ θ, s * (L.toSphere i θ : E₄) 2⟩ : ℂ) =
          ((2 / (‖L i θ‖ ^ 2 + 1) : ℝ) : ℂ) * ⟨L i θ 0, s * L i θ 2⟩ ∧
        ‖(⟨L i θ 0, s * L i θ 2⟩ : ℂ)‖ = ‖L i θ‖ := fun θ hθ => by
      have hpos : 1 ≤ ‖L i θ‖ := by
        have hcl : closure (Ioo a b) ⊆ {θ | 1 ≤ ‖L i θ‖} :=
          closure_minimal (fun θ h => (hL.outside θ h).le) (isClosed_le continuous_const hc.norm)
        rw [closure_Ioo hab.ne] at hcl
        exact hcl hθ
      refine ⟨by linarith, Complex.ext ?_ ?_, ?_⟩
      · rw [Complex.re_ofReal_mul]
        show ξ θ = _
        rw [hξarc θ hθ, h0]
        ring
      · rw [Complex.im_ofReal_mul]
        show s * (stereoInv (L i θ) : E₄) 2 = _
        rw [h2]
        ring
      · rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm,
          EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, hL.plane θ hθ, Complex.normSq_mk]
        rcases hs1 with h | h <;> rw [h] <;> ring
    obtain ⟨pθ, eθ, nθ⟩ := key θ hθ
    obtain ⟨pφ, eφ, nφ⟩ := key φ hφ
    simp only at e
    rw [eθ, eφ, Complex.arg_real_mul _ (by positivity), Complex.arg_real_mul _ (by positivity)] at e
    have c0 : L i θ 0 / ‖L i θ‖ = L i φ 0 / ‖L i φ‖ := by
      have h := congrArg Real.cos e
      rwa [Complex.cos_arg (fun z => by rw [z, norm_zero] at nθ; linarith),
        Complex.cos_arg (fun z => by rw [z, norm_zero] at nφ; linarith), nθ, nφ] at h
    have c2 : L i θ 2 / ‖L i θ‖ = L i φ 2 / ‖L i φ‖ := by
      have h := congrArg Real.sin e
      rw [Complex.sin_arg, Complex.sin_arg, nθ, nφ] at h
      simp only [mul_div_assoc] at h
      exact mul_left_cancel₀ (by rcases hs1 with h | h <;> rw [h] <;> norm_num) h
    ext m
    fin_cases m
    · simpa [inv_mul_eq_div] using c0
    · simp [hL.plane θ hθ, hL.plane φ hφ]
    · simpa [inv_mul_eq_div] using c2

end FloerLinks.SphereLoops

end
