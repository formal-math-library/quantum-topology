/-
A collar of the boundary of the handlebody and a circle map in normal form near the cores.
-/
import Canon.Lemmas.CassonGordon.Filling.SurgeryMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Filling.HandleMaps
import Canon.Lemmas.FurtherProofs.RationalSurgery.Manifold3.GenusBound.SurfaceBicollar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The data of a handlebody filling

For a smooth map of the standard surface to the circle, a collar of the surface in the open
handlebody away from thin tubes about the cores, and a map to the circle on the complement of the
cores which is the given map on the collar and a product of powers of the two angles in thinner
tubes.

## Main results

* `Knot.CassonGordon.Filling.exists_collar`: the collar.
* `Knot.CassonGordon.Filling.exists_normalisedMap`: the map.
-/

open Set Function Surface.StandardModel
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling

open _root_.Knot.CassonGordon.Filling

variable {g : ℕ}

/-- A decreasing time change of the line onto `(-c, 0)`. -/
def shrink (c t : ℝ) : ℝ := -(c / (1 + Real.exp t))

/-- The time change has image in `(-c, 0)`. -/
theorem shrink_mem {c : ℝ} (hc : 0 < c) (t : ℝ) : shrink c t ∈ Ioo (-c) 0 := by
  have h1 := Real.exp_pos t
  refine ⟨neg_lt_neg ?_, neg_neg_of_pos (by positivity)⟩
  rw [div_lt_iff₀ (by positivity)]
  nlinarith

/-- The derivative of the time change. -/
theorem hasDerivAt_shrink (c t : ℝ) :
    HasDerivAt (shrink c) (c * Real.exp t / (1 + Real.exp t) ^ 2) t := by
  have h := ((hasDerivAt_const t c).fun_div ((Real.hasDerivAt_exp t).const_add 1)
    (by positivity)).fun_neg
  exact h.congr_deriv (by ring)

/-- The time change increases. -/
theorem strictMono_shrink {c : ℝ} (hc : 0 < c) : StrictMono (shrink c) :=
  strictMono_of_hasDerivAt_pos (hasDerivAt_shrink c) fun t => by positivity

/-- The time change is smooth. -/
theorem contDiff_shrink (c : ℝ) : ContDiff ℝ ∞ (shrink c) :=
  (contDiff_const.div (contDiff_const.add Real.contDiff_exp)
    fun t => by positivity).neg

/-- The time change is a local diffeomorphism. -/
theorem isLocalDiffeomorph_shrink {c : ℝ} (hc : 0 < c) :
    IsLocalDiffeomorph 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (shrink c) := fun t =>
  Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
    BoundarylessManifold.isInteriorPoint
    (Filter.Eventually.of_forall fun _ => (contDiff_shrink c).contMDiff.contMDiffAt) (by
      have hd : c * Real.exp t / (1 + Real.exp t) ^ 2 ≠ 0 := by positivity
      rw [mfderiv_eq_fderiv, (hasDerivAt_shrink c t).hasFDerivAt.fderiv]
      change Function.Bijective fun x : ℝ => x • (c * Real.exp t / (1 + Real.exp t) ^ 2)
      exact mulRight_bijective₀ _ hd)

/-- The standard surface is connected. -/
theorem preconnectedSpace_standard (g : ℕ) : PreconnectedSpace (Surface.standard g) :=
  isPreconnected_iff_preconnectedSpace.1 (isPathConnected_carrier g).isConnected.isPreconnected

/-- **A collar of the surface away from the tubes**, inside the handlebody at negative times. -/
theorem exists_collar {δ : ℝ} (hδ : IsThinRadius g δ) :
    ∃ b : ℝ × Surface.standard g → E3,
      IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ b ∧ Injective b ∧
      (∀ p, defect g (b p) ≤ 0 ↔ p.1 ≤ 0) ∧ (∀ y, b (0, y) = y) ∧
      ∀ p, ∀ i : Fin g, toAxis i (b p) ≠ 0 ∧ δ < ‖toCore i (b p)‖ := by
  have hU : IsOpen {q : E3 | ∀ i : Fin g, toAxis i q ≠ 0 ∧ δ < ‖toCore i q‖} := by
    rw [ofPred_forall]
    exact isOpen_iInter_of_finite fun i =>
      (isOpen_ne.preimage (contDiff_toAxis (n := 0) i).continuous).inter
        (isOpen_lt continuous_const (continuous_toCore i).norm)
  have hSU : Surface.standard g ⊆ {q : E3 | ∀ i : Fin g, toAxis i q ≠ 0 ∧ δ < ‖toCore i q‖} :=
    fun q hq i => ⟨toAxis_ne_zero_of_mem i hq, lt_of_not_ge fun hle =>
      ((hδ.2 i).2 q hle).ne (sub_eq_zero.2 hq)⟩
  obtain ⟨b, hb, hinj, hr, h0, hneg⟩ := Manifold3.GenusBound.exists_standardCollar g hU hSU
  refine ⟨b, hb, hinj, fun p => ?_, h0, fun p => hr (mem_range_self p)⟩
  have h := hneg p
  rwa [Manifold3.smoothHandlebody_eq] at h

/-- The constant correction of the argument of a complementary angle. -/
def crossArg (a b : Fin g → ℤ) (i : Fin g) (q : E3) : ℝ :=
  ∑ j ∈ Finset.univ.erase i, ((a j : ℝ) * ((toAxis j q / ((centre i - centre j : ℝ) : ℂ)).arg +
    (((centre i - centre j : ℝ) : ℂ)).arg) + (b j : ℝ) * (toCore j q).arg)

variable {i : Fin g} {q : E3}

/-- Near a core the position relative to another axis lies in a half-plane. -/
theorem toAxis_div_mem_slitPlane {j : Fin g} (hij : i ≠ j) (h : ‖toCore i q‖ ≤ coreRadius g / 2) :
    toAxis j q / ((centre i - centre j : ℝ) : ℂ) ∈ Complex.slitPlane := by
  have hne : centre i - centre j ≠ 0 := fun h0 => by
    have := four_coreRadius_le hij
    rw [h0, abs_zero] at this
    linarith [coreRadius_pos i]
  have h1 : toAxis j q = toAxis i q + ((centre i - centre j : ℝ) : ℂ) := by
    apply Complex.ext <;> simp [toAxis]
  have h2 : ‖toAxis i q‖ ≤ 3 / 2 * coreRadius g := by
    have : ‖toAxis i q‖ - coreRadius g ≤ coreRadius g / 2 :=
      (le_abs_self _).trans ((Complex.abs_re_le_norm (toCore i q)).trans h)
    linarith
  refine Complex.mem_slitPlane_iff.2 (Or.inl ?_)
  rw [h1, add_div, div_self (Complex.ofReal_ne_zero.2 hne), Complex.add_re, Complex.one_re,
    Complex.div_ofReal_re]
  have h3 : |(toAxis i q).re / (centre i - centre j)| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.2 hne)]
    linarith [Complex.abs_re_le_norm (toAxis i q), four_coreRadius_le hij, coreRadius_pos i]
  linarith [(abs_lt.1 h3).1]

/-- Near a core the position relative to another core lies in a half-plane. -/
theorem toCore_mem_slitPlane {j : Fin g} (hij : i ≠ j) (h : ‖toCore i q‖ ≤ coreRadius g / 2) :
    toCore j q ∈ Complex.slitPlane :=
  Complex.mem_slitPlane_iff.2
    (Or.inl ((coreRadius_pos i).trans_le (coreRadius_le_re_toCore hij h)))

/-- Near a core the product of powers is that of the hole times an exponential. -/
theorem handleMap_eq_mul_exp (a b : Fin g → ℤ) (h : ‖toCore i q‖ ≤ coreRadius g / 2) :
    handleMap a b q =
      angle i q ^ a i * meridian i q ^ b i * Circle.exp (crossArg a b i q) := by
  rw [handleMap, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  congr 1
  rw [crossArg, circleExp_sum]
  refine Finset.prod_congr rfl fun j hj => ?_
  have hij := (Finset.ne_of_mem_erase hj).symm
  have hne : ((centre i - centre j : ℝ) : ℂ) ≠ 0 := fun h0 =>
    Complex.slitPlane_ne_zero (toAxis_div_mem_slitPlane hij h) (by rw [h0, div_zero])
  have h1 : angle j q = Circle.exp ((toAxis j q / ((centre i - centre j : ℝ) : ℂ)).arg +
      (((centre i - centre j : ℝ) : ℂ)).arg) := by
    rw [Circle.exp_add, angle]
    conv_lhs => rw [← div_mul_cancel₀ (toAxis j q) hne]
    exact Complex.circleArg_mul (Complex.slitPlane_ne_zero (toAxis_div_mem_slitPlane hij h)) hne
  rw [h1, meridian, Complex.circleArg, ← Circle.exp_zsmul, ← Circle.exp_zsmul, ← Circle.exp_add,
    zsmul_eq_mul, zsmul_eq_mul]

/-- The correction is smooth near its core. -/
theorem contDiffAt_crossArg (a b : Fin g → ℤ) (h : ‖toCore i q‖ ≤ coreRadius g / 2) :
    ContDiffAt ℝ ∞ (crossArg a b i) q := by
  refine ContDiffAt.sum fun j hj => ?_
  have hij := (Finset.ne_of_mem_erase hj).symm
  have hs := toAxis_div_mem_slitPlane hij h
  have hax : toAxis j q ≠ 0 := fun h0 => Complex.slitPlane_ne_zero hs (by rw [h0, zero_div])
  have h1 := (Complex.contDiffAt_arg (n := ∞) hs).comp q
    (f := fun p => toAxis j p / ((centre i - centre j : ℝ) : ℂ))
    ((contDiff_toAxis j).contDiffAt.div_const _)
  have h2 := (Complex.contDiffAt_arg (n := ∞) (toCore_mem_slitPlane hij h)).comp q
    (contDiffAt_toCore j hax)
  exact (contDiffAt_const.mul (h1.add contDiffAt_const)).add (contDiffAt_const.mul h2)

/-- A product of powers composed with a smooth map which avoids the axes and cores is smooth. -/
theorem contMDiffAt_handleMap_comp {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    (a c : Fin g → ℤ) {f : M → E3} {x : M} (hf : ContMDiffAt I 𝓘(ℝ, E3) ∞ f x)
    (hax : ∀ i : Fin g, toAxis i (f x) ≠ 0) (hco : ∀ i : Fin g, toCore i (f x) ≠ 0) :
    ContMDiffAt I (𝓡 1) ∞ (fun y => handleMap a c (f y)) x :=
  ContMDiffAt.comp x (g := handleMap a c) (f := f) (contMDiffAt_handleMap a c hax hco) hf

/-- **A normalised map.**  A product of powers times an exponential can be changed on the
complement of the cores so that it is given on a collar and is the product of the powers of the
two angles of the hole in thinner tubes. -/
theorem exists_normalisedMap {δ : ℝ} (hδ : IsThinRadius g δ) {b : ℝ × Surface.standard g → E3}
    (hb : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞ b) (hinj : Injective b)
    (h0 : ∀ y, b (0, y) = y) (hfar : ∀ p, ∀ i : Fin g, toAxis i (b p) ≠ 0 ∧ δ < ‖toCore i (b p)‖)
    (a c : Fin g → ℤ) {θ : Surface.standard g → ℝ} (hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ θ) :
    ∃ (η : ℝ) (w : E3 → Circle), 0 < η ∧
      (∀ p : ℝ × Surface.standard g, |p.1| ≤ η →
        w (b p) = handleMap a c p.2 * Circle.exp (θ p.2)) ∧
      (∀ q, defect g q < 0 → (∀ i : Fin g, toCore i q ≠ 0) →
        ContMDiffAt 𝓘(ℝ, E3) (𝓡 1) ∞ w q) ∧
      ∀ i, ∀ q ∈ punctured i (δ / 2), w q = angle i q ^ a i * meridian i q ^ c i := by
  have : CompactSpace (Surface.standard g) :=
    isCompact_iff_compactSpace.1 (Surface.isCompact_standard g)
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  let v : ℝ × Surface.standard g → Circle := fun p => handleMap a c (b p) / handleMap a c p.2
  have hval : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, E3) ∞
      (fun p : ℝ × Surface.standard g => (p.2 : E3)) :=
    (Surface.contMDiff_standard_val g).comp contMDiff_snd
  have hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 1) ∞ v := fun p =>
    (contMDiffAt_handleMap_comp a c (hb.contMDiff p) (fun i => (hfar p i).1) fun i hi => by
      have := (hfar p i).2
      rw [hi, norm_zero] at this
      exact hδ.1.not_gt this).div
    (contMDiffAt_handleMap_comp a c (hval p) (fun i => toAxis_ne_zero_of_mem i p.2.2)
      fun i => toCore_ne_zero_of_mem i p.2.2)
  obtain ⟨U, W, hU, -, hUS, hW, hsub⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (0 : ℝ))) (isCompact_univ (X := Surface.standard g))
    (n := {p | ((v p : Circle) : ℂ) ∈ Complex.slitPlane})
    (Complex.isOpen_slitPlane.preimage (continuous_subtype_val.comp hv.continuous)) (by
      rintro ⟨t, y⟩ ⟨ht, -⟩
      obtain rfl : t = 0 := ht
      show ((v (0, y) : Circle) : ℂ) ∈ Complex.slitPlane
      simp [v, h0])
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU 0 (hUS rfl)
  have hslit : ∀ p : ℝ × Surface.standard g, |p.1| < r →
      ((v p : Circle) : ℂ) ∈ Complex.slitPlane := fun p hp =>
    hsub ⟨hrU (by rwa [Metric.mem_ball, Real.dist_eq, sub_zero]), hW (mem_univ p.2)⟩
  let χ : ContDiffBump (0 : ℝ) := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let χ' : ContDiffBump (0 : ℂ) := ⟨δ / 2, 3 * δ / 4, by linarith [hδ.1], by linarith [hδ.1]⟩
  let ψ : ℝ × Surface.standard g → ℝ := fun p => χ p.1 * (θ p.2 - ((v p : Circle) : ℂ).arg)
  let Ψ : E3 → ℝ := Function.extend b ψ 0
  let Λ : E3 → ℝ := fun q => ∑ i, χ' (toCore i q) * crossArg a c i q
  have hψ : ∀ p : ℝ × Surface.standard g, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ ψ p := by
    intro p
    rcases lt_or_ge |p.1| r with hp | hp
    · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
          (fun q => ((v q : Circle) : ℂ).arg) p :=
        (Complex.contDiffAt_arg (hslit p hp)).contMDiffAt.comp p
          ((contMDiff_coe_sphere (n := 1) (E := ℂ)).contMDiffAt.comp p (hv p))
      exact ((χ.contDiff (n := (⊤ : ℕ∞))).contMDiff.contMDiffAt.comp p contMDiffAt_fst).mul
        ((hθ.contMDiffAt.comp p contMDiffAt_snd).sub h1)
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      have : ∀ᶠ q : ℝ × Surface.standard g in 𝓝 p, r / 2 < |q.1| :=
        (isOpen_lt continuous_const continuous_fst.abs).mem_nhds
          (show r / 2 < |p.1| by linarith)
      filter_upwards [this] with q hq
      rw [show ψ q = χ q.1 * (θ q.2 - ((v q : Circle) : ℂ).arg) from rfl,
        χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hq.le), zero_mul]
  have hΨb : ∀ p, Ψ (b p) = ψ p := fun p => hinj.extend_apply _ _ _
  have hΨ : ContMDiff 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ Ψ := by
    intro q
    by_cases hq : q ∈ range b
    · obtain ⟨p, rfl⟩ := hq
      have hs : ContMDiffAt 𝓘(ℝ, E3) 𝓘(ℝ, ℝ) ∞ (ψ ∘ (hb p).localInverse) (b p) :=
        ContMDiffAt.comp (b p) (g := ψ)
          (by rw [(hb p).localInverse_left_inv (hb p).localInverse_mem_target]; exact hψ p)
          (hb p).localInverse_contMDiffAt
      refine hs.congr_of_eventuallyEq ?_
      filter_upwards [(hb p).localInverse.open_source.mem_nhds (hb p).localInverse_mem_source]
        with y hy
      rw [Function.comp_apply, ← hΨb, (hb p).localInverse_right_inv hy]
    · have hK : IsCompact (b '' (Icc (-(r / 2)) (r / 2) ×ˢ (univ : Set (Surface.standard g)))) :=
        (isCompact_Icc.prod isCompact_univ).image hb.contMDiff.continuous
      refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds
        (fun h => hq (image_subset_range _ _ h))] with y hy
      by_cases hy' : y ∈ range b
      · obtain ⟨p, rfl⟩ := hy'
        have hp : r / 2 < |p.1| := by
          by_contra hle
          exact hy ⟨p, ⟨abs_le.1 (not_lt.1 hle), mem_univ _⟩, rfl⟩
        rw [hΨb, show ψ p = χ p.1 * (θ p.2 - ((v p : Circle) : ℂ).arg) from rfl,
          χ.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact hp.le), zero_mul]
      · exact Function.extend_apply' _ _ _ hy'
  have hΛ : ∀ q, (∀ i : Fin g, toAxis i q ≠ 0) → ContDiffAt ℝ ∞ Λ q := by
    intro q hax
    refine ContDiffAt.sum fun i _ => ?_
    rcases lt_or_ge ‖toCore i q‖ δ with hi | hi
    · exact ((χ'.contDiff (n := (⊤ : ℕ∞))).contDiffAt.comp q (contDiffAt_toCore i (hax i))).mul
        (contDiffAt_crossArg a c (hi.le.trans (hδ.2 i).1))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const (continuous_toCore i).norm).mem_nhds
        (show 3 * δ / 4 < ‖toCore i q‖ by linarith [hδ.1])] with y hy
      rw [χ'.zero_of_le_dist (by rw [dist_zero_right]; exact hy.le), zero_mul]
  refine ⟨r / 4, fun q => handleMap a c q * Circle.exp (Ψ q - Λ q), by positivity,
    fun p hp => ?_, fun q hq hco => ?_, fun i q hq => ?_⟩
  · have hz : Λ (b p) = 0 := Finset.sum_eq_zero fun i _ => by
      rw [χ'.zero_of_le_dist (by
        show 3 * δ / 4 ≤ _
        rw [dist_zero_right]
        linarith [(hfar p i).2, hδ.1]), zero_mul]
    have hone : χ p.1 = 1 :=
      χ.one_of_mem_closedBall (by rwa [Metric.mem_closedBall, Real.dist_eq, sub_zero])
    show handleMap a c (b p) * Circle.exp (Ψ (b p) - Λ (b p)) = _
    rw [hz, sub_zero, hΨb, show ψ p = χ p.1 * (θ p.2 - ((v p : Circle) : ℂ).arg) from rfl,
      hone, one_mul, Circle.exp_sub, Circle.exp_arg]
    simp only [v, div_eq_mul_inv, mul_inv_rev, inv_inv]
    rw [mul_comm (Circle.exp _), ← mul_assoc, mul_comm (handleMap a c (b p)),
      inv_mul_cancel_right]
  · have hax : ∀ i : Fin g, toAxis i q ≠ 0 := fun i => toAxis_ne_zero_of_defect_nonpos i hq.le
    exact (contMDiffAt_handleMap a c hax hco).mul
      (contMDiff_circleExp.contMDiffAt.comp q ((hΨ q).sub (hΛ q hax).contMDiffAt))
  · have hzΨ : Ψ q = 0 := by
      refine Function.extend_apply' _ _ _ ?_
      rintro ⟨p, rfl⟩
      linarith [(hfar p i).2, hq.2, hδ.1]
    have hle : ‖toCore i q‖ ≤ δ := by linarith [hq.2, hδ.1]
    have hΛ' : Λ q = crossArg a c i q := by
      show ∑ j, χ' (toCore j q) * crossArg a c j q = _
      rw [Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h),
        χ'.one_of_mem_closedBall (by rw [mem_closedBall_zero_iff]; exact hq.2.le), one_mul]
      have := hδ.lt_norm_toCore (Ne.symm hji) hle
      rw [χ'.zero_of_le_dist (by
        show 3 * δ / 4 ≤ _
        rw [dist_zero_right]
        linarith [hδ.1]), zero_mul]
    show handleMap a c q * Circle.exp (Ψ q - Λ q) = _
    rw [handleMap_eq_mul_exp a c (hle.trans (hδ.2 i).1), hzΨ, hΛ', mul_assoc, ← Circle.exp_add]
    simp

end FurtherProofs.RationalSurgery.Knot.CassonGordon.Filling
