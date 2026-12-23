/-
Frames of space over a solid torus, with given values near its boundary.
-/
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Longitude
import Canon.Lemmas.Topology.SqrtSection
import Mathlib.Analysis.Complex.Tietze
import Mathlib.Geometry.Manifold.SmoothApprox
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Frames over a solid torus

A family of frames of space on the complement of an open solid torus extends over the solid torus as
soon as the frames along the boundary of one meridian disc lift to a loop of spinors.  The lift goes
on around the solid torus; when it comes back with the other sign, the frames are turned once about
the first axis.  The spinors on the boundary extend without zeros, since smooth maps of space to the
pairs of complex numbers miss values near zero, and the frames that have a given spinor form a
convex set.

## Main results

* `FurtherProofs.SurgeryFrame.exists_extension_ne_zero`: maps without zeros on a compact set
  extend without zeros when the target has the larger dimension.
* `FurtherProofs.SurgeryFrame.exists_solidTorus_extension`: frames over a solid torus.
-/

open Set Function Metric Module PoleDegree FloerAnalysis.SpinClass ComplexConjugate
open scoped Real

attribute [local instance 10000] NormedAddCommGroup.toSeminormedAddCommGroup
  SeminormedAddCommGroup.toAddCommGroup AddCommGroup.toAddCommMonoid
  SeminormedAddCommGroup.toPseudoMetricSpace SeminormedAddCommGroup.toIsTopologicalAddGroup
  NormedSpace.toModule DivisionSemiring.toSemiring Field.toDivisionRing NormedField.toField
  NontriviallyNormedField.toNormedField NormedShortcuts.continuousAdd
attribute [local instance 5000] NormedShortcuts.prod

noncomputable section

namespace FurtherProofs.SurgeryFrame

/-! ### Maps without zeros -/

/-- Maps without zeros from a compact subset of a space to a space of larger dimension extend
without zeros. -/
theorem exists_extension_ne_zero {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : finrank ℝ E < finrank ℝ F) {D : Set E} (hD : IsCompact D) {g : E → F}
    (hg : ContinuousOn g D) (h0 : ∀ p ∈ D, g p ≠ 0) :
    ∃ G : E → F, Continuous G ∧ (∀ p, G p ≠ 0) ∧ EqOn G g D := by
  have := TietzeExtension.of_tvs ℝ (E := F)
  obtain ⟨f, hf⟩ := ContinuousMap.exists_restrict_eq hD.isClosed ⟨_, hg.domRestrict⟩
  have hfD : ∀ p ∈ D, f p = g p := fun p hp => DFunLike.congr_fun hf ⟨p, hp⟩
  obtain ⟨δ, hδ, hδD⟩ := hD.exists_forall_le' f.continuous.norm.continuousOn (a := 0)
    fun p hp => norm_pos_iff.2 (hfD p hp ▸ h0 p hp)
  obtain ⟨Q, hQ, hQf, -⟩ := f.continuous.exists_contDiff_approx ⊤
    (continuous_const (y := δ / 4)) fun _ => by positivity
  obtain ⟨c, hc, hcδ⟩ := ((hQ.of_le (by simp)).dense_compl_range_of_finrank_lt_finrank
    hEF).exists_dist_lt 0 (by positivity : 0 < δ / 4)
  have h : ∀ p, ‖Q p - c - f p‖ < δ / 2 := fun p => by
    have h1 := hQf p
    rw [dist_eq_norm] at h1
    rw [dist_zero_left] at hcδ
    rw [sub_right_comm]
    linarith [norm_sub_le (Q p - f p) c]
  refine ⟨fun p => f p + min 1 (max 0 (2 - 2 * ‖f p‖ / δ)) • (Q p - c - f p),
    f.continuous.add ((by fun_prop : Continuous fun p => min 1 (max 0 (2 - 2 * ‖f p‖ / δ))).smul
      ((hQ.continuous.sub continuous_const).sub f.continuous)), fun p e => ?_, fun p hp => ?_⟩
  · dsimp only at e
    rcases le_or_gt (2 * ‖f p‖ / δ) 1 with hp | hp
    · rw [min_eq_left (le_max_of_le_right (by linarith)), one_smul, add_sub_cancel] at e
      exact hc ⟨p, sub_eq_zero.1 e⟩
    · rw [lt_div_iff₀ hδ] at hp
      have h1 := norm_smul_le (min 1 (max 0 (2 - 2 * ‖f p‖ / δ))) (Q p - c - f p)
      rw [← norm_neg, ← eq_neg_of_add_eq_zero_left e, Real.norm_of_nonneg (by positivity)] at h1
      nlinarith [h p, min_le_left 1 (max 0 (2 - 2 * ‖f p‖ / δ)), norm_nonneg (Q p - c - f p)]
  · have h1 : 2 - 2 * ‖f p‖ / δ ≤ 0 := by
      rw [sub_nonpos, le_div_iff₀ hδ]
      linarith [hδD p hp]
    dsimp only
    rw [max_eq_left h1, min_eq_right zero_le_one, zero_smul, add_zero, hfD p hp]

/-- Functions on a compact set that are constant on the fibres of a map are functions of its
values. -/
private theorem exists_descent {X Y Z : Type*} [TopologicalSpace X] [Nonempty X]
    [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z] {K : Set X} (hK : IsCompact K) {T : X → Y}
    (hT : ContinuousOn T K) {f : X → Z} (hf : ContinuousOn f K)
    (h : ∀ x ∈ K, ∀ y ∈ K, T x = T y → f x = f y) :
    ∃ F : Y → Z, ContinuousOn F (T '' K) ∧ ∀ x ∈ K, F (T x) = f x := by
  have e : ∀ x ∈ K, f (invFunOn T K (T x)) = f x := fun x hx =>
    h _ (invFunOn_mem ⟨x, hx, rfl⟩) x hx (invFunOn_eq ⟨x, hx, rfl⟩)
  exact ⟨f ∘ invFunOn T K, SqrtSection.continuousOn_image_of_comp hK hT (hf.congr e), e⟩

/-! ### Triangular maps -/

/-- Triangular maps with positive entries on the diagonal, the last one up to the sign of `σ`. -/
private structure IsTriangular (σ : ℝ) (P : (ℝ × ℂ) →L[ℝ] ℝ × ℂ) : Prop where
  fst_pos : 0 < (P (1, 0)).1
  snd_eq : (P (1, 0)).2 = 0
  re_pos : 0 < (P (0, 1)).2.re
  im_eq : (P (0, 1)).2.im = 0
  im_pos : 0 < σ * (P (0, Complex.I)).2.im

/-- Triangular maps are injective. -/
private theorem IsTriangular.injective {σ : ℝ} {P : (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (h : IsTriangular σ P) :
    Injective P := by
  refine (injective_iff_map_eq_zero P).2 fun p hp => ?_
  have e : P p = p.1 • P (1, 0) + p.2.re • P (0, 1) + p.2.im • P (0, Complex.I) := by
    rw [← map_smul, ← map_smul, ← map_smul, ← map_add, ← map_add]
    congr 1
    refine Prod.ext (by simp) (Complex.ext ?_ ?_) <;> simp
  rw [hp] at e
  have h1 := congrArg (fun q => q.2.im) e
  have h2 := congrArg (fun q => q.2.re) e
  have h3 := congrArg Prod.fst e
  have h0 : (P (0, Complex.I)).2.im ≠ 0 := right_ne_zero_of_mul h.im_pos.ne'
  simp [h.snd_eq, h.im_eq, h0] at h1
  simp [h.snd_eq, h1, h.re_pos.ne'] at h2
  simp [h1, h2, h.fst_pos.ne'] at h3
  exact Prod.ext h3 (Complex.ext h2 h1)

/-- Sums of triangular maps with non-negative factors are triangular. -/
private theorem IsTriangular.add {σ : ℝ} {P P' : (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (h : IsTriangular σ P)
    (h' : IsTriangular σ P') {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) :
    IsTriangular σ (a • P + b • P') := by
  have key : ∀ {x y : ℝ}, 0 < x → 0 < y → 0 < a * x + b * y := fun hx hy =>
    add_pos_of_pos_of_nonneg (mul_pos ha hx) (mul_nonneg hb hy.le)
  refine ⟨key h.fst_pos h'.fst_pos, by simp [h.snd_eq, h'.snd_eq],
    by simpa using key h.re_pos h'.re_pos, by simp [h.im_eq, h'.im_eq], ?_⟩
  simpa [mul_add, mul_left_comm] using key h.im_pos h'.im_pos

/-- Sums of maps that are triangular in the frame of one spinor are injective. -/
private theorem IsTriangular.injective_add {σ : ℝ} {P A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ} {s : ℂ × ℂ}
    (hs : s ≠ 0) (hP : IsTriangular σ P)
    (hA : IsTriangular σ ((EulerVect.spinorRotation (conj s.1, -s.2)).comp A)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) : Injective (a • (EulerVect.spinorRotation s).comp P + b • A) := by
  refine Injective.of_comp (f := EulerVect.spinorRotation (conj s.1, -s.2)) ?_
  convert (hP.add hA (mul_pos ha (pow_pos (EulerVect.normSq_add_pos hs) 2)) hb).injective using 1
  funext q
  simp [EulerVect.spinorRotation_conj, mul_smul]

/-- The first two vectors of a frame are independent. -/
private theorem independent {A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hA : Injective A) :
    A (1, 0) ≠ 0 ∧ ∀ a : ℝ, A (0, 1) ≠ a • A (1, 0) :=
  ⟨fun e => by simpa using hA (e.trans (map_zero A).symm), fun a e => by
    rw [← map_smul] at e
    simpa using hA e⟩

/-- The third vector of a frame has a normal coordinate that is not real. -/
private theorem IsFrameSpinor.im_ne_zero {A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hA : Injective A) {s : ℂ × ℂ}
    (h : IsFrameSpinor (A (1, 0)) (A (0, 1)) s) : (normal s (A (0, Complex.I))).im ≠ 0 := by
  intro h0
  obtain ⟨P, hP⟩ : ∃ P : (ℝ × ℂ) →L[ℝ] ℝ × ℂ, ∀ q, normal s (A q) = (P q).2 :=
    ⟨(EulerVect.spinorRotation (conj s.1, -s.2)).comp A, fun _ => rfl⟩
  have h1 := h.2.1
  have h2 := h.2.2
  rw [hP] at h0 h1 h2
  have e : normal s (A (-(P (0, Complex.I)).2.re • (0, 1) +
      (P (0, 1)).2.re • (0, Complex.I))) = 0 := by
    rw [hP, map_add, map_smul, map_smul]
    exact Complex.ext (by simp; ring) (by simp [h0, h2])
  refine normal_ne_zero (independent hA).1 h.1 h.ne_zero (fun q hq => h1.ne' ?_) e
  rw [← map_smul] at hq
  simpa using congrArg (fun p => p.2.im) (hA hq)

/-- In the frame of its spinor an injective map is triangular. -/
private theorem IsFrameSpinor.isTriangular {A : (ℝ × ℂ) →L[ℝ] ℝ × ℂ} (hA : Injective A) {s : ℂ × ℂ}
    (h : IsFrameSpinor (A (1, 0)) (A (0, 1)) s) {σ : ℝ}
    (hσ : 0 < σ * (normal s (A (0, Complex.I))).im) :
    IsTriangular σ ((EulerVect.spinorRotation (conj s.1, -s.2)).comp A) := by
  have hN := EulerVect.normSq_add_pos h.ne_zero
  have e : EulerVect.spinorRotation (conj s.1, -s.2) (A (1, 0)) =
      (len (A (1, 0)) * (Complex.normSq s.1 + Complex.normSq s.2)) • ((1, 0) : ℝ × ℂ) := by
    refine smul_right_injective _ hN.ne' ?_
    dsimp only
    rw [← map_smul, ← EulerVect.spinorRotation_north h.1, map_smul, EulerVect.spinorRotation_conj,
      smul_smul, smul_smul]
    congr 1
    ring
  refine ⟨?_, ?_, h.2.1, h.2.2, hσ⟩
  · rw [ContinuousLinearMap.comp_apply, e]
    simpa using mul_pos (len_pos (independent hA).1) hN
  · rw [ContinuousLinearMap.comp_apply, e]
    simp

/-- A continuous function without zeros has one sign on a connected set. -/
private theorem mul_pos_of_isPreconnected {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsPreconnected K) {g : X → ℝ} (hg : ContinuousOn g K) (h0 : ∀ x ∈ K, g x ≠ 0) {x y : X}
    (hx : x ∈ K) (hy : y ∈ K) : 0 < g x * g y := by
  by_contra! h
  obtain ⟨z, hz, e⟩ := (hK.image g hg).ordConnected.uIcc_subset (mem_image_of_mem g hx)
    (mem_image_of_mem g hy) (mem_uIcc.2 ((mul_nonpos_iff.1 h).symm.imp_right And.symm))
  exact h0 z hz e

/-! ### The extension -/

/-- A function on the unit interval with equal values at its ends is a function of the direction. -/
private theorem eq_of_exp_eq {Z : Type*} {f : ℝ → Z} (hf : f 1 = f 0) {a b t u : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1)
    (h : Complex.exp (a + 2 * π * t * Complex.I) = Complex.exp (b + 2 * π * u * Complex.I)) :
    a = b ∧ f t = f u := by
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 h
  refine ⟨by simpa using congrArg Complex.re hn, ?_⟩
  have h1 : 2 * π * t = 2 * π * u + n * (2 * π) := by simpa using congrArg Complex.im hn
  have h2 : t = u + n := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  rcases lt_trichotomy n 0 with h | rfl | h
  · have h3 : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
    rw [show t = 0 by linarith [ht.1, hu.2], show u = 1 by linarith [ht.1, hu.2], hf]
  · simp [h2]
  · have h3 : (1 : ℝ) ≤ n := by exact_mod_cast h
    rw [show t = 1 by linarith [ht.2, hu.1], show u = 0 by linarith [ht.2, hu.1], hf]

/-- A family of frames with a family of spinors along the boundary of a solid torus extends. -/
private theorem exists_extension_of_lift {r : ℝ} (hr : 0 < r) {A : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ}
    (hA : ContinuousOn A {p | r ≤ ‖p.2‖}) (hper : ∀ t z, r ≤ ‖z‖ → A (t + 1, z) = A (t, z))
    (hinj : ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → Injective (A p)) {R : ℝ × ℂ → ℂ × ℂ}
    (hR : ContinuousOn R (Icc 0 1 ×ˢ sphere 0 r))
    (hR1 : ∀ w ∈ sphere (0 : ℂ) r, R (1, w) = R (0, w))
    (hRA : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r,
      IsFrameSpinor (A p (1, 0)) (A p (0, 1)) (R p)) :
    ∃ C : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ, Continuous C ∧ (∀ t z, C (t + 1, z) = C (t, z)) ∧
      (∀ p, Injective (C p)) ∧ ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → C p = A p := by
  have hK : IsCompact (Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r) :=
    isCompact_Icc.prod (isCompact_sphere _ _)
  have hle : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r, r ≤ ‖p.2‖ := fun p hp =>
    (mem_sphere_zero_iff_norm.1 hp.2).ge
  -- the torus in space
  obtain ⟨T, hT⟩ : ∃ T : ℝ × ℂ → ℝ × ℂ,
      T = fun p => (p.2.im, Complex.exp (p.2.re + 2 * π * p.1 * Complex.I)) := ⟨_, rfl⟩
  have hTc : Continuous T := by rw [hT]; fun_prop
  have hTp : ∀ t z, T (t + 1, z) = T (t, z) := fun t z => by
    simp only [hT, Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, add_mul, ← add_assoc]
    rw [Complex.exp_periodic]
  obtain ⟨F, hF, hFR⟩ := exists_descent hK hTc.continuousOn hR (by
    rintro ⟨t, w⟩ ⟨ht, hw⟩ ⟨u, z⟩ ⟨hu, -⟩ e
    simp only [hT, Prod.mk.injEq] at e
    obtain ⟨h1, h2⟩ := eq_of_exp_eq (f := fun t => R (t, w)) (hR1 w hw) ht hu e.2
    exact h2.trans (by rw [Complex.ext h1 e.1]))
  obtain ⟨G, hG, hG0, hGF⟩ := exists_extension_ne_zero
    (by simp [finrank_prod, Complex.finrank_real_complex]) (hK.image hTc) hF (by
      rintro _ ⟨p, hp, rfl⟩
      exact hFR p hp ▸ (hRA p hp).ne_zero)
  -- the signs
  have hg : ContinuousOn (fun p => (normal (R p) (A p (0, Complex.I))).im)
      (Icc 0 1 ×ˢ sphere 0 r) :=
    Complex.continuous_im.comp_continuousOn (continuous_normal.comp_continuousOn
      (f := fun p => (R p, A p (0, Complex.I)))
      (hR.prodMk ((hA.mono hle).clm_apply continuousOn_const)))
  have hp₀ : ((0 : ℝ), (r : ℂ)) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r :=
    ⟨left_mem_Icc.2 zero_le_one, by simp [hr.le]⟩
  obtain ⟨σ, hσ⟩ : ∃ σ : ℝ, ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r,
      0 < σ * (normal (R p) (A p (0, Complex.I))).im :=
    ⟨_, fun p hp => mul_pos_of_isPreconnected (isPreconnected_Icc.prod
      (isPreconnected_sphere (by simp [Complex.rank_real_complex]) _ _)) hg
      (fun p hp => (hRA p hp).im_ne_zero (hinj p (hle p hp))) hp₀ hp⟩
  have hfr : ∀ t, ∀ w ∈ sphere (0 : ℂ) r,
      IsTriangular σ ((EulerVect.spinorRotation (conj (G (T (t, w))).1, -(G (T (t, w))).2)).comp
        (A (t, w))) := fun t w hw => by
    obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ico₀ (f := fun t => (A (t, w), T (t, w)))
      (fun t => Prod.ext (hper t w (mem_sphere_zero_iff_norm.1 hw).ge) (hTp t w)) one_pos t
    have hm : (u, w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r := ⟨Ico_subset_Icc_self hu, hw⟩
    rw [Prod.mk.injEq] at e
    rw [e.1, e.2, hGF (mem_image_of_mem T hm), hFR _ hm]
    exact (hRA _ hm).isTriangular (hinj _ (hle _ hm)) (hσ _ hm)
  -- the collar
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ → ℂ, ω = fun z => max 1 (r / max ‖z‖ (r / 2)) • z := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℂ → ℝ, c = fun z => min 1 (2 * ‖z‖ / r - 1) := ⟨_, rfl⟩
  have hωc : Continuous ω := by
    rw [hω]
    exact (continuous_const.max (continuous_const.div (continuous_norm.max continuous_const)
      fun z => (lt_max_of_lt_right (half_pos hr)).ne')).smul continuous_id
  have hcc : Continuous c := by rw [hc]; fun_prop
  have hω1 : ∀ z, r / 2 ≤ ‖z‖ → ‖ω z‖ = max ‖z‖ r := fun z hz => by
    have h0 : 0 < ‖z‖ := (half_pos hr).trans_le hz
    simp only [hω]
    rw [norm_smul, Real.norm_of_nonneg (by positivity), max_eq_left hz, max_mul_of_nonneg _ _ h0.le,
      one_mul, div_mul_cancel₀ _ h0.ne']
  have hω2 : ∀ z, r ≤ ‖z‖ → ω z = z ∧ c z = 1 := fun z hz => by
    have h0 : 0 < ‖z‖ := hr.trans_le hz
    constructor
    · simp only [hω]
      rw [max_eq_left (by linarith : r / 2 ≤ ‖z‖), max_eq_left ((div_le_one h0).2 hz), one_smul]
    · simp only [hc]
      have : 1 ≤ ‖z‖ / r := (one_le_div hr).2 hz
      exact min_eq_left (by rw [mul_div_assoc]; linarith)
  obtain ⟨P, hP⟩ : ∃ P, IsTriangular σ P := ⟨_, hfr 0 r hp₀.2⟩
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ,
      Q = fun p => (EulerVect.spinorRotation (G (T (p.1, ω p.2)))).comp P := ⟨_, rfl⟩
  have hQc : Continuous Q := by
    rw [hQ]
    exact (continuousOn_univ.1 (EulerVect.continuousOn_spinorRotation
      (hG.comp (hTc.comp (by fun_prop))).continuousOn)).clm_comp continuous_const
  refine ⟨fun p => if ‖p.2‖ ≤ r / 2 then Q p else (1 - c p.2) • Q p + c p.2 • A (p.1, ω p.2),
    continuous_if_le (by fun_prop) continuous_const hQc.continuousOn ?_ fun p hp => ?_,
    fun t z => ?_, fun p => ?_, fun p hp => ?_⟩
  · have h1 : ContinuousOn (fun p : ℝ × ℂ => A (p.1, ω p.2)) {p | r / 2 ≤ ‖p.2‖} :=
      hA.comp (by fun_prop) fun p hp => (le_max_right _ _).trans_eq (hω1 p.2 hp).symm
    exact (((continuous_const.sub (hcc.comp continuous_snd)).smul hQc).continuousOn).add
      ((hcc.comp continuous_snd).continuousOn.smul h1)
  · have h1 : c p.2 = 0 := by
      simp only [hc, hp]
      rw [mul_div_cancel₀ _ two_ne_zero, div_self hr.ne', sub_self, min_eq_right zero_le_one]
    exact ContinuousLinearMap.ext fun q => by simp [h1]
  · have h1 : Q (t + 1, z) = Q (t, z) := by simp only [hQ, hTp]
    dsimp only
    split_ifs with h
    · exact h1
    · rw [h1, hper t _ ((le_max_right _ _).trans_eq (hω1 z (not_le.1 h).le).symm)]
  · dsimp only
    split_ifs with h
    · rw [hQ]
      exact (EulerVect.injective_spinorRotation (hG0 _)).comp hP.injective
    rcases le_or_gt r ‖p.2‖ with h1 | h1
    · simpa [hω2 p.2 h1] using hinj p h1
    have h2 := hfr p.1 (ω p.2) (mem_sphere_zero_iff_norm.2
      ((hω1 p.2 (not_le.1 h).le).trans (max_eq_right h1.le)))
    have h3 : 2 * ‖p.2‖ / r - 1 < 1 := by
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hr]
      linarith
    have h4 : 0 < 2 * ‖p.2‖ / r - 1 := by
      rw [sub_pos, lt_div_iff₀ hr]
      linarith
    have h5 : c p.2 = 2 * ‖p.2‖ / r - 1 := by
      simp only [hc]
      exact min_eq_right h3.le
    rw [← h5] at h3 h4
    rw [hQ]
    exact hP.injective_add (hG0 _) h2 (sub_pos.2 h3) h4.le
  · dsimp only
    rw [if_neg (by linarith), (hω2 p.2 hp).1, (hω2 p.2 hp).2]
    exact ContinuousLinearMap.ext fun q => by simp

/-- The turns depend continuously on the complex number. -/
theorem continuous_turn : Continuous turn := by
  refine continuous_clm_apply.2 fun v => ?_
  simp only [turn_apply]
  fun_prop

/-- **Frames over a solid torus.**  A family of frames outside an open solid torus whose loop along
the boundary of one meridian disc lifts to a loop of spinors extends over the solid torus. -/
theorem exists_solidTorus_extension {r : ℝ} (hr : 0 < r) {B : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ}
    (hB : ContinuousOn B {p | r ≤ ‖p.2‖}) (hper : ∀ t z, r ≤ ‖z‖ → B (t + 1, z) = B (t, z))
    (hinj : ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → Injective (B p)) {t₀ : ℝ} {s : ℝ → ℂ × ℂ}
    (hs : ContinuousOn s (Icc 0 1)) (hs1 : s 1 = s 0)
    (hsB : ∀ u ∈ Icc (0 : ℝ) 1,
      IsFrameSpinor (B (t₀, r * Complex.exp (2 * π * u * Complex.I)) (1, 0))
        (B (t₀, r * Complex.exp (2 * π * u * Complex.I)) (0, 1)) (s u)) :
    ∃ C : ℝ × ℂ → (ℝ × ℂ) →L[ℝ] ℝ × ℂ, Continuous C ∧ (∀ t z, C (t + 1, z) = C (t, z)) ∧
      (∀ p, Injective (C p)) ∧ ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → C p = B p := by
  have hS : IsCompact (sphere (0 : ℂ) r) := isCompact_sphere _ _
  have hle : ∀ w ∈ sphere (0 : ℂ) r, r ≤ ‖w‖ := fun w hw => (mem_sphere_zero_iff_norm.1 hw).ge
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  -- the spinors along the meridian are a function on the circle
  obtain ⟨q, hq, hqs⟩ := exists_descent isCompact_Icc
    (T := fun u : ℝ => (r : ℂ) * Complex.exp (2 * π * u * Complex.I)) (by fun_prop) hs
    fun t ht u hu e => (eq_of_exp_eq hs1 (a := 0) (b := 0) ht hu
      (by simpa using mul_left_cancel₀ hr0 e)).2
  have hsurj : ∀ w ∈ sphere (0 : ℂ) r, ∃ u ∈ Icc (0 : ℝ) 1,
      (r : ℂ) * Complex.exp (2 * π * u * Complex.I) = w := fun w hw => by
    obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ico₀
      (f := fun u : ℝ => (r : ℂ) * Complex.exp (2 * π * u * Complex.I)) (fun u => by
        simp only [Complex.ofReal_add, Complex.ofReal_one, mul_add, mul_one, add_mul]
        rw [Complex.exp_periodic]) one_pos (Complex.arg w / (2 * π))
    refine ⟨u, Ico_subset_Icc_self hu, e.symm.trans ?_⟩
    have h1 := Complex.norm_mul_exp_arg_mul_I w
    rw [mem_sphere_zero_iff_norm.1 hw] at h1
    refine Eq.trans ?_ h1
    congr 3
    push_cast
    field_simp
  have hqB : ∀ w ∈ sphere (0 : ℂ) r, IsFrameSpinor (B (t₀, w) (1, 0)) (B (t₀, w) (0, 1)) (q w) :=
    fun w hw => by
      obtain ⟨u, hu, rfl⟩ := hsurj w hw
      exact hqs u hu ▸ hsB u hu
  -- lifts around the solid torus, with the normal coordinate one
  have hBc : ContinuousOn (fun p : ℝ × ℂ => B (t₀ + p.1, p.2)) (Icc 0 1 ×ˢ sphere 0 r) :=
    hB.comp (by fun_prop) fun p hp => hle _ hp.2
  obtain ⟨R, hR, hRB, hRn⟩ : ∃ R : ℝ × ℂ → ℂ × ℂ, ContinuousOn R (Icc 0 1 ×ˢ sphere 0 r) ∧
      (∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r,
        IsFrameSpinor (B (t₀ + p.1, p.2) (1, 0)) (B (t₀ + p.1, p.2) (0, 1)) (R p)) ∧
      ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r, normal (R p) (B (t₀ + p.1, p.2) (0, 1)) = 1 := by
    obtain ⟨R, hR, hRB, -⟩ := exists_frameSpinor hS (v := fun p => B (t₀ + p.1, p.2) (1, 0))
      (Y := fun p => B (t₀ + p.1, p.2) (0, 1)) (hBc.clm_apply continuousOn_const)
      (hBc.clm_apply continuousOn_const) (fun p hp => independent (hinj _ (hle _ hp.2)))
      (hq.mono hsurj) (by simpa using hqB)
    obtain ⟨m, hm⟩ : ∃ m : ℝ × ℂ → ℝ,
        m = fun p => (√(normal (R p) (B (t₀ + p.1, p.2) (0, 1))).re)⁻¹ := ⟨_, rfl⟩
    have hm0 : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r,
        0 < √(normal (R p) (B (t₀ + p.1, p.2) (0, 1))).re := fun p hp =>
      Real.sqrt_pos.2 (hRB p hp).2.1
    have hmc : ContinuousOn m (Icc 0 1 ×ˢ sphere 0 r) := by
      rw [hm]
      exact (Complex.continuous_re.comp_continuousOn (continuous_normal.comp_continuousOn
        (f := fun p => (R p, B (t₀ + p.1, p.2) (0, 1)))
        (hR.prodMk (hBc.clm_apply continuousOn_const)))).sqrt.inv₀ fun p hp => (hm0 p hp).ne'
    refine ⟨fun p => (m p * (R p).1, m p * (R p).2),
      ((Complex.continuous_ofReal.comp_continuousOn hmc).mul hR.fst).prodMk
        ((Complex.continuous_ofReal.comp_continuousOn hmc).mul hR.snd),
      fun p hp => (hRB p hp).real_mul ?_, fun p hp => ?_⟩
    · rw [hm]
      exact inv_ne_zero (hm0 p hp).ne'
    · have h1 : normal (R p) (B (t₀ + p.1, p.2) (0, 1)) =
          ((normal (R p) (B (t₀ + p.1, p.2) (0, 1))).re : ℂ) := Complex.ext rfl (hRB p hp).2.2
      rw [normal_mul, h1, hm, ← Complex.ofReal_pow, ← Complex.ofReal_mul, inv_pow,
        Real.sq_sqrt (hRB p hp).2.1.le, inv_mul_cancel₀ (hRB p hp).2.1.ne', Complex.ofReal_one]
  -- the turn that closes them
  obtain ⟨μ, hμ, hμ1, hμp, hμ0, hRμ⟩ : ∃ μ : ℝ → ℂ, Continuous μ ∧ (∀ t, ‖μ t‖ = 1) ∧
      (∀ t, μ (t + 1) ^ 2 = μ t ^ 2) ∧ μ 0 = 1 ∧
      ∀ w ∈ sphere (0 : ℂ) r, R (1, w) = (μ 1 * (R (0, w)).1, μ 1 * (R (0, w)).2) := by
    have h0 : ∀ w ∈ sphere (0 : ℂ) r, ((0 : ℝ), w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r :=
      fun w hw => ⟨left_mem_Icc.2 zero_le_one, hw⟩
    have h1 : ∀ w ∈ sphere (0 : ℂ) r, ((1 : ℝ), w) ∈ Icc (0 : ℝ) 1 ×ˢ sphere (0 : ℂ) r :=
      fun w hw => ⟨right_mem_Icc.2 zero_le_one, hw⟩
    have hB1 : ∀ w ∈ sphere (0 : ℂ) r, B (t₀ + 1, w) = B (t₀ + 0, w) := fun w hw => by
      rw [hper t₀ w (hle w hw), add_zero]
    obtain ⟨c, hc⟩ : ∃ c : ℂ → ℂ, c = fun w => EulerVect.spinorFactor (R (0, w)) (R (1, w)) :=
      ⟨_, rfl⟩
    have hcR : ∀ w ∈ sphere (0 : ℂ) r, R (1, w) = (c w * (R (0, w)).1, c w * (R (0, w)).2) :=
      fun w hw => by
        rw [hc]
        exact EulerVect.eq_spinorFactor (independent (hinj _ (hle w hw))).1 (hRB _ (h0 w hw)).1
          (hRB _ (h0 w hw)).ne_zero (hB1 w hw ▸ (hRB _ (h1 w hw)).1)
    have hcc : ContinuousOn c (sphere 0 r) := by
      rw [hc]
      exact EulerVect.continuousOn_spinorFactor (hR.comp (by fun_prop) h0)
        (hR.comp (by fun_prop) h1) fun w hw => (hRB _ (h0 w hw)).ne_zero
    have hc2 : EqOn (c ^ 2) 1 (sphere 0 r) := fun w hw => by
      have h2 := hRn _ (h1 w hw)
      rwa [hcR w hw, normal_mul, hB1 w hw, hRn _ (h0 w hw), mul_one] at h2
    rcases (isPreconnected_sphere (by simp [Complex.rank_real_complex])
      (0 : ℂ) r).eq_one_or_eq_neg_one_of_sq_eq hcc hc2 with h | h
    · exact ⟨fun _ => 1, continuous_const, by simp, by simp, rfl, fun w hw => by
        rw [hcR w hw, h hw]
        rfl⟩
    · refine ⟨fun t => Complex.exp ((π * t : ℝ) * Complex.I), by fun_prop,
        fun t => Complex.norm_exp_ofReal_mul_I _, fun t => ?_, by simp, fun w hw => by
          rw [hcR w hw, h hw]
          simp⟩
      simp [mul_add, add_mul, Complex.exp_add]
  have hμμ : ∀ t, conj (μ t) * μ t = 1 := fun t => by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hμ1]
    simp
  have hμ2 : μ 1 * μ 1 = 1 := by simpa [hμ0, pow_two] using hμp 0
  have h0 : ∀ t, μ t ≠ 0 := fun t h => by simpa [h] using hμ1 t
  have hA : ContinuousOn (fun p : ℝ × ℂ => (turn (μ p.1 ^ 2)).comp (B (t₀ + p.1, p.2)))
      {p | r ≤ ‖p.2‖} :=
    (continuous_turn.comp (by fun_prop)).continuousOn.clm_comp
      (hB.comp (by fun_prop) fun p hp => hp)
  obtain ⟨C, hC, hCp, hCi, hCA⟩ := exists_extension_of_lift hr hA
    (fun t z hz => by simp only [← add_assoc, hper _ z hz, hμp])
    (fun p hp => (injective_turn (pow_ne_zero 2 (h0 _))).comp (hinj _ hp))
    (R := fun p => (conj (μ p.1) * (R p).1, μ p.1 * (R p).2))
    (((Complex.continuous_conj.comp (hμ.comp continuous_fst)).continuousOn.mul hR.fst).prodMk
      ((hμ.comp continuous_fst).continuousOn.mul hR.snd))
    (fun w hw => by simp only [hRμ w hw, hμ0, map_one, one_mul, ← mul_assoc, hμμ, hμ2])
    fun p hp => (hRB p hp).turn (h0 p.1)
  refine ⟨fun p => (turn (conj (μ (p.1 - t₀) ^ 2))).comp (C (p.1 - t₀, p.2)),
    (continuous_turn.comp (Complex.continuous_conj.comp (by fun_prop))).clm_comp
      (hC.comp (by fun_prop)), fun t z => ?_, fun p => ?_, fun p hp => ?_⟩
  · simp only [add_sub_right_comm, hCp, hμp]
  · exact (injective_turn ((map_ne_zero _).2 (pow_ne_zero 2 (h0 _)))).comp (hCi _)
  · refine ContinuousLinearMap.ext fun v => ?_
    dsimp only
    rw [hCA (p.1 - t₀, p.2) hp]
    simp [turn_apply, hμ1, ← mul_assoc, ← mul_pow, hμμ]

end FurtherProofs.SurgeryFrame
