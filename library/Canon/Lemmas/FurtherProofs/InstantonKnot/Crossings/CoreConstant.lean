/-
Maps to the circle that are made constant near a knot.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Knot.TubeTopology
import Canon.Lemmas.Manifold.LocalRightInverse
import Canon.Lemmas.Manifold.PeriodExact
import Mathlib.Analysis.Convex.Contractible

/-!
# Maps to the circle near a knot

A map of a 3-manifold to the circle that has degree zero on a knot can be changed in a solid torus
about the knot so that it is constant near the knot.

## Main results

* `InstantonKnot.exists_eq_const_near_core`: the changed map.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A map of a solid torus to the circle that has degree zero on a parallel of the core has an
angle. -/
theorem exists_periodic_angle {X : ℝ × ℂ → ℂ} (hX : ContDiff ℝ ∞ X) (h1 : ∀ p, ‖X p‖ = 1)
    (hper : ∀ t w, X (t + 2 * Real.pi, w) = X (t, w)) {h : ℝ → ℝ} (hh : Continuous h)
    (hp : h.Periodic (2 * Real.pi)) {w₀ : ℂ}
    (hlog : ∀ t, X (t, w₀) = Complex.exp (h t * Complex.I)) :
    ∃ L : ℝ × ℂ → ℝ, ContDiff ℝ ∞ L ∧ (∀ t w, L (t + 2 * Real.pi, w) = L (t, w)) ∧
      ∀ p, X p = Circle.exp (L p) := by
  let f : C(ℝ × ℂ, Circle) :=
    ⟨fun p => ⟨X p, mem_sphere_zero_iff_norm.2 (h1 p)⟩, hX.continuous.subtype_mk _⟩
  have hf : ∀ t, f (t, w₀) = Circle.exp (h t) := fun t =>
    Circle.ext (by rw [Circle.coe_exp]; exact hlog t)
  obtain ⟨L, ⟨h0, hL⟩, -⟩ := Circle.isCoveringMap_exp.existsUnique_continuousMap_lifts
    f (0, w₀) (h 0) (hf 0).symm
  have hL' : ∀ p, Circle.exp (L p) = f p := fun p => congrFun hL p
  have e1 : (fun t => L (t, w₀)) = h := Circle.isCoveringMap_exp.eq_of_comp_eq
    (L.continuous.comp (by fun_prop)) hh (funext fun t => (hL' _).trans (hf t)) 0 h0
  have e2 : (fun p : ℝ × ℂ => L (p.1 + 2 * Real.pi, p.2)) = L :=
    Circle.isCoveringMap_exp.eq_of_comp_eq (L.continuous.comp (by fun_prop)) L.continuous
      (funext fun p => (hL' _).trans ((Circle.ext (hper p.1 p.2)).trans (hL' p).symm)) (0, w₀)
      ((congrFun e1 _).trans ((hp 0).trans (congrFun e1 0).symm))
  have e3 : ∀ p, X p = Circle.exp (L p) := fun p => (congrArg Subtype.val (hL' p)).symm
  have hπ := Real.two_pi_pos.ne'
  have h2 := Manifold.contMDiff_of_contMDiff_exp 𝓘(ℝ, ℝ × ℂ)
    (g := fun p => L p / (2 * Real.pi)) (L.continuous.div_const _) (hX.contMDiff.congr fun p => by
      rw [e3, Circle.coe_exp, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_mul,
        mul_div_cancel₀ _ hπ])
  exact ⟨L, by simpa only [mul_div_cancel₀ _ hπ] using
    (contDiff_const (c := 2 * Real.pi)).mul h2.contDiff, fun t w => congrFun e2 (t, w), e3⟩

/-- **A map to the circle of degree zero on a knot is made constant near the knot.**  It does not
change outside the solid torus, and it keeps its class. -/
theorem exists_eq_const_near_core {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Link (𝓡 3) Y 1} (T : Tube K) {θ : Y → ℂ}
    (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (h1 : ∀ y, ‖θ y‖ = 1) {h : ℝ → ℝ} (hh : Continuous h)
    (hp : h.Periodic (2 * Real.pi)) (hlog : ∀ t, θ (K 0 t) = Complex.exp (h t * Complex.I)) :
    ∃ η : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ η ∧ (∀ y, ‖η y‖ = 1) ∧
      (∀ y ∉ T 0 '' {p | ‖p.2‖ < 1}, η y = θ y) ∧ (∀ p : ℝ × ℂ, ‖p.2‖ < 1 / 2 → η (T 0 p) = 1) ∧
        ∃ g : Y → ℝ, Continuous g ∧ ∀ y, η y = θ y * Complex.exp (g y * Complex.I) := by
  obtain ⟨L, hL, hLp, hLθ⟩ := exists_periodic_angle (X := θ ∘ T 0)
    (contMDiff_iff_contDiff.1 (hθ.comp (T.contMDiff_self 0))) (fun p => h1 _)
    (fun t w => congrArg θ (T.periodic 0 t w)) hh hp
    fun t => (congrArg θ (T.core 0 t)).trans (hlog t)
  let ρ : ℝ × ℂ → ℝ := fun p => Real.smoothTransition (2 * ‖p.2‖ ^ 2 - 1 / 2)
  let F : ℝ × ℂ → ℝ := fun p => (ρ p - 1) * L p
  have hF : ContDiff ℝ ∞ F := ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.mul (contDiff_snd.norm_sq ℝ)).sub contDiff_const)).sub contDiff_const).mul hL
  have hFp : ∀ p q, T 0 p = T 0 q → F p = F q := by
    rintro ⟨t, w⟩ ⟨s, w'⟩ e
    obtain ⟨-, rfl, k, hk⟩ := T.injective e
    have h2 : (fun r => L (r, w)).Periodic (2 * Real.pi) := fun r => hLp r w
    have h3 : L (t, w) = L (s, w) := by
      rw [show t = s + k * (2 * Real.pi) by linarith]
      exact h2.int_mul k s
    simp only [F, ρ, h3]
  have key : ∀ y, ∃ z, (∀ p, T 0 p = y → z = F p) ∧ (y ∉ range (T 0) → z = 0) := fun y => by
    by_cases hy : y ∈ range (T 0)
    · obtain ⟨q, rfl⟩ := hy
      exact ⟨F q, fun p e => (hFp p q e).symm, fun h => absurd ⟨q, rfl⟩ h⟩
    · exact ⟨0, fun p e => absurd ⟨p, e⟩ hy, fun _ => rfl⟩
  choose g hg hg' using key
  have hgF : ∀ p, g (T 0 p) = F p := fun p => hg _ p rfl
  have hg0 : ∀ y ∉ T 0 '' {p | ‖p.2‖ < 1}, g y = 0 := fun y hy => by
    by_cases hy' : y ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hy'
      have hp1 : 1 ≤ ‖p.2‖ := not_lt.1 fun h2 => hy ⟨p, h2, rfl⟩
      have h2 : ρ p = 1 := Real.smoothTransition.one_of_one_le (by nlinarith)
      rw [hgF]
      simp only [F, h2, sub_self, zero_mul]
    · exact hg' y hy'
  have hgs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := fun y => by
    by_cases hy : y ∈ range (T 0)
    · obtain ⟨p, rfl⟩ := hy
      exact Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (T.contMDiff_self 0 p)
        (T.mfderiv_self_bijective 0 p) hF.contDiffAt.contMDiffAt (.of_forall hgF)
    · have hy' : y ∉ T.closedTube := fun h2 => by
        obtain ⟨i, p, -, e⟩ := mem_iUnion.1 h2
        exact hy ⟨p, Subsingleton.elim i 0 ▸ e⟩
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hy'] with z hz
      refine hg0 z fun ⟨p, hp, e⟩ => hz (mem_iUnion.2 ⟨0, p, ⟨trivial, ?_⟩, e⟩)
      exact mem_closedBall_zero_iff.2 (le_of_lt hp)
  have he : ContDiff ℝ ∞ fun p : ℂ × ℝ => p.1 * Complex.exp (p.2 * Complex.I) :=
    contDiff_fst.mul ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const).cexp
  refine ⟨fun y => θ y * Complex.exp (g y * Complex.I), he.contMDiff.comp (hθ.prodMk_space hgs),
    fun y => ?_, fun y hy => ?_, fun p hp => ?_, g, hgs.continuous, fun _ => rfl⟩
  · rw [norm_mul, h1, Complex.norm_exp_ofReal_mul_I, one_mul]
  · simp [hg0 y hy]
  · have h2 : ρ p = 0 := Real.smoothTransition.zero_of_nonpos (by nlinarith [norm_nonneg p.2])
    have h3 : θ (T 0 p) = Circle.exp (L p) := hLθ p
    show θ (T 0 p) * Complex.exp (g (T 0 p) * Complex.I) = 1
    rw [hgF, h3, Circle.coe_exp, ← Complex.exp_add]
    simp [F, h2]

end FurtherProofs.InstantonKnot
