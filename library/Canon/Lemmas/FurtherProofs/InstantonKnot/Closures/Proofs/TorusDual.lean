/-
Smooth maps dual to a torus with a topological collar.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.GaugeAnalysis.Closure.EuclideanGluing
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Staircase
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.CircleMaps
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Canon.Topology.ThreeManifold.SmoothUniqueness.Proofs

/-!
# Smooth maps dual to a torus

A torus with a topological collar in a smooth 3-manifold is dual to a map to the circle that turns
once across the collar.  The map is homotopic to a smooth one, over whose value `1` lies one regular
torus: the collar is made smooth near its middle by a homeomorphism with compact support.

## Main results

* `InstantonKnot.exists_isLocalDiffeomorphAt_comp`: open embeddings are made smooth on compact sets.
* `InstantonKnot.exists_smooth_torusDual`: the smooth map.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {Z : Type} [TopologicalSpace Z] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z]
  [IsManifold (𝓡 3) ∞ Z]

/-- An open embedding of a manifold in a 3-manifold becomes a local diffeomorphism along a compact
set after a homeomorphism with compact support. -/
theorem exists_isLocalDiffeomorphAt_comp {E H A : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    (hE : Module.finrank ℝ E = 3) [TopologicalSpace A] [T2Space A] [ChartedSpace H A]
    [IsManifold I ∞ A] [BoundarylessManifold I A] {w : A → Z} (hw : IsOpenEmbedding w) {R : Set A}
    (hR : IsCompact R) :
    ∃ (D : A ≃ₜ A) (K : Set A), IsCompact K ∧ (∀ x ∉ K, D x = x) ∧
      ∀ x ∈ R, IsLocalDiffeomorphAt I (𝓡 3) ∞ (w ∘ D) x := by
  obtain ⟨A', _, _, _, ⟨e⟩⟩ := GaugeAnalysis.Closure.exists_euclideanCopy (I := I) hE A
  have := e.toHomeomorph.t2Space
  let U : TopologicalSpace.Opens Z := ⟨range w, hw.isOpen_range⟩
  let G : A' ≃ₜ U := e.toHomeomorph.symm.trans hw.isEmbedding.toHomeomorph
  obtain ⟨T, C, hC, -, hT, -, hreg, -⟩ := Manifold3.SmoothUniqueness.exists_regular_on_compact G
    isClosed_empty (empty_subset _) (hR.image e.continuous) isOpen_univ (subset_univ _)
  refine ⟨e.toHomeomorph.trans (T.trans e.toHomeomorph.symm), e.symm '' C,
    hC.image e.symm.continuous, fun x hx => ?_, fun x hx => ?_⟩
  · show e.symm (T (e x)) = x
    rw [hT _ fun h => hx ⟨_, h, e.symm_apply_apply x⟩, e.symm_apply_apply]
  · have h := (e.isLocalDiffeomorph x).comp (𝓡 3) _ (hreg (.inr (mem_image_of_mem e hx)))
    exact h.comp (𝓡 3) _ (Manifold.isLocalDiffeomorph_subtype_val U _)

/-- The smooth ramp from `0` at time `-1` to `1` at time `1`. -/
private def smoothRamp (t : ℝ) : ℝ := Real.smoothTransition ((1 + t) / 2)

private theorem contDiff_smoothRamp : ContDiff ℝ ∞ smoothRamp :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.add contDiff_id).div_const 2)

private theorem smoothRamp_eq_ramp {t : ℝ} (h : t ∉ Icc (-1 : ℝ) 1) : smoothRamp t = ramp t := by
  rcases lt_or_ge t (-1) with h1 | h1
  · rw [smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith), ramp,
      max_eq_left (min_le_of_right_le (by linarith))]
  · have h2 : 1 < t := not_le.1 fun h2 => h ⟨h1, h2⟩
    rw [smoothRamp, Real.smoothTransition.one_of_one_le (by linarith), ramp,
      min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The map from the line to the circle that turns once and takes the value `1` in the middle. -/
private def smoothTurn (t : ℝ) : ℂ := -Complex.exp ((2 * Real.pi * smoothRamp t : ℝ) * .I)

private theorem contDiff_smoothTurn : ContDiff ℝ ∞ smoothTurn :=
  (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
    (contDiff_const.mul contDiff_smoothRamp)).mul contDiff_const)).neg

private theorem smoothTurn_eq_neg_one {t : ℝ} (h : t ∉ Icc (-1 : ℝ) 1) : smoothTurn t = -1 := by
  rcases lt_or_ge t (-1) with h1 | h1
  · rw [smoothTurn, smoothRamp, Real.smoothTransition.zero_of_nonpos (by linarith)]
    simp
  · have h2 : 1 < t := not_le.1 fun h2 => h ⟨h1, h2⟩
    rw [smoothTurn, smoothRamp, Real.smoothTransition.one_of_one_le (by linarith), mul_one]
    push_cast
    rw [Complex.exp_two_pi_mul_I]

private theorem smoothTurn_eq_one_iff {t : ℝ} : smoothTurn t = 1 ↔ t = 0 := by
  have h0 := Real.smoothTransition.nonneg ((1 + t) / 2)
  have h1 := Real.smoothTransition.le_one ((1 + t) / 2)
  have h2 : smoothTurn t = 1 ↔ smoothRamp t = 1 / 2 := by
    rw [smoothTurn, neg_eq_iff_eq_neg, ← Complex.exp_pi_mul_I, Complex.exp_eq_exp_iff_exists_int]
    constructor
    · rintro ⟨n, hn⟩
      have h3 : 2 * Real.pi * smoothRamp t = Real.pi + n * (2 * Real.pi) := by
        have := mul_right_cancel₀ Complex.I_ne_zero (hn.trans (by ring :
          _ = (Real.pi + n * (2 * Real.pi) : ℂ) * .I))
        exact_mod_cast this
      have h4 : smoothRamp t = 1 / 2 + n := by
        have := Real.pi_pos
        field_simp at h3 ⊢
        linarith
      rw [smoothRamp] at h4 ⊢
      have h5 : (-1 : ℝ) < n := by linarith
      have h6 : (n : ℝ) < 1 := by linarith
      obtain rfl : n = 0 := by
        have : -1 < n := by exact_mod_cast h5
        have : n < 1 := by exact_mod_cast h6
        omega
      simpa using h4
    · intro h
      refine ⟨0, ?_⟩
      rw [h]
      push_cast
      ring
  rw [h2, smoothRamp, Real.smoothTransition_eq_half_iff]
  constructor <;> intro h <;> linarith

private theorem deriv_smoothTurn_zero : deriv smoothTurn 0 ≠ 0 := by
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) / 2) (1 / 2) 0 :=
    ((hasDerivAt_id (0 : ℝ)).const_add 1).div_const 2
  have h2 : HasDerivAt Real.smoothTransition 2 ((1 + 0) / 2 : ℝ) := by
    rw [add_zero]
    exact Real.smoothTransition_hasDerivAt_half
  have h3 : HasDerivAt smoothRamp (2 * (1 / 2)) 0 := h2.comp (0 : ℝ) h1
  have h4 := ((((h3.const_mul (2 * Real.pi)).ofReal_comp).mul_const Complex.I).cexp).neg
  rw [show deriv smoothTurn 0 = _ from h4.deriv]
  simp [Real.pi_ne_zero]

variable [T2Space Z]

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Z] [IsManifold (𝓡 3) ∞ Z] in
/-- A function on an open subset that is constant off a compact set is constant near the other
points. -/
private theorem eventually_extend_eq {A β : Type*} [TopologicalSpace A] {q : A → Z}
    (hq : IsOpenEmbedding q) {C : Set A} (hC : IsCompact C) {f : A → β} {c : β}
    (hf : ∀ p ∉ C, f p = c) {z : Z} (hz : z ∉ q '' C) :
    extend q f (fun _ => c) =ᶠ[𝓝 z] fun _ => c := by
  filter_upwards [(hC.image hq.continuous).isClosed.isOpen_compl.mem_nhds hz] with y hy
  by_cases h : y ∈ range q
  · obtain ⟨p, rfl⟩ := h
    rw [hq.injective.extend_apply, hf p fun h => hy (mem_image_of_mem q h)]
  · exact extend_apply' _ _ _ h

/-- **Smooth dual maps.**  The map dual to a torus with a topological collar is homotopic to a
smooth one, with a regular torus as fibre. -/
theorem exists_smooth_torusDual {w : (Circle × Circle) × ℝ → Z} (hw : IsOpenEmbedding w) :
    ∃ (τ : Z → ℂ) (F : C(Z, ℝ)), PropertyP.IsCircleMap τ ∧
      Surface.IsOfType {z | τ z = 1} 1 0 0 ∧
      (∀ z, τ z = 1 → mfderiv (𝓡 3) 𝓘(ℝ, ℂ) τ z ≠ 0) ∧
      (∀ p, τ (w p) = Complex.exp ((2 * Real.pi * ramp p.2 + F (w p) : ℝ) * .I)) ∧
      ∀ z ∉ range w, τ z = Complex.exp ((F z : ℝ) * .I) := by
  let I := ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)
  let R : Set ((Circle × Circle) × ℝ) := univ ×ˢ Icc (-1) 1
  have hR : IsCompact R := isCompact_univ.prod isCompact_Icc
  obtain ⟨D, K, hK, hDK, hD⟩ := exists_isLocalDiffeomorphAt_comp (I := I)
    (by simp [Module.finrank_prod]) hw hR
  have hq : IsOpenEmbedding (w ∘ D) := hw.comp D.isOpenEmbedding
  set q := w ∘ D
  have hrange : range q = range w := D.surjective.range_comp w
  -- the smooth map
  let τ : Z → ℂ := extend q (fun p => smoothTurn p.2) fun _ => -1
  have hτ : ∀ p, τ (q p) = smoothTurn p.2 := hq.injective.extend_apply _ _
  have hτ1 : ∀ z ∉ range q, τ z = -1 := fun z hz => extend_apply' _ _ _ hz
  have hτR : ∀ z ∉ q '' R, τ =ᶠ[𝓝 z] fun _ => -1 := fun z hz =>
    eventually_extend_eq hq hR (fun p hp => smoothTurn_eq_neg_one fun h => hp ⟨trivial, h⟩) hz
  have hτs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ τ := fun z => by
    by_cases hz : z ∈ q '' R
    · obtain ⟨p, hp, rfl⟩ := hz
      refine (hD p hp).contMDiffAt_comp_iff.1 ?_
      refine ((contDiff_smoothTurn.contMDiff.comp contMDiff_snd) p).congr_of_eventuallyEq
        (.of_forall hτ)
    · exact contMDiffAt_const.congr_of_eventuallyEq (hτR z hz)
  have hfib : {z | τ z = 1} = range fun p : Circle × Circle => q (p, 0) := by
    ext z
    constructor
    · intro hz
      by_contra h
      by_cases h1 : z ∈ range q
      · obtain ⟨⟨p, t⟩, rfl⟩ := h1
        obtain rfl : t = 0 := smoothTurn_eq_one_iff.1 ((hτ (p, t)).symm.trans hz)
        exact h ⟨p, rfl⟩
      · have h2 := (hτ1 z h1).symm.trans hz
        norm_num at h2
    · rintro ⟨p, rfl⟩
      exact (hτ _).trans (smoothTurn_eq_one_iff.2 rfl)
  -- the function
  let f : (Circle × Circle) × ℝ → ℝ := fun p =>
    2 * Real.pi * (smoothRamp p.2 - ramp (D p).2) + Real.pi
  have hramp : Continuous ramp := by unfold ramp; fun_prop
  have hf : Continuous f := by
    have := contDiff_smoothRamp.continuous
    fun_prop
  have hfR : ∀ p ∉ K ∪ R, f p = Real.pi := fun p hp => by
    simp only [mem_union, not_or] at hp
    simp only [f]
    rw [hDK p hp.1, smoothRamp_eq_ramp fun h => hp.2 ⟨trivial, h⟩]
    ring
  let F : Z → ℝ := extend q f fun _ => Real.pi
  have hF : ∀ p, F (q p) = f p := hq.injective.extend_apply _ _
  have hFc : Continuous F := continuous_iff_continuousAt.2 fun z => by
    by_cases hz : z ∈ q '' (K ∪ R)
    · obtain ⟨p, -, rfl⟩ := hz
      exact hq.continuousAt_iff.1 (hf.continuousAt.congr (.of_forall fun p => (hF p).symm))
    · exact continuousAt_const.congr (eventually_extend_eq hq (hK.union hR) hfR hz).symm
  rw [← hrange]
  refine ⟨τ, ⟨F, hFc⟩, ⟨hτs, fun z => ?_⟩, ?_, fun z hz hz0 => ?_, fun p => ?_, fun z hz => ?_⟩
  · by_cases hz : z ∈ range q
    · obtain ⟨p, rfl⟩ := hz
      rw [hτ, smoothTurn, norm_neg, Complex.norm_exp_ofReal_mul_I]
    · rw [hτ1 z hz, norm_neg, norm_one]
  · rw [hfib]
    exact Surface.isOfType_torus.of_homeomorph
      (hq.isEmbedding.comp (isEmbedding_prodMkLeft (0 : ℝ))).toHomeomorph
  · obtain ⟨p, rfl⟩ := hfib.le hz
    have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => (p, t)) 0 :=
      mdifferentiableAt_const.prodMk mdifferentiableAt_id
    have h2 : MDifferentiableAt I (𝓡 3) q (p, 0) :=
      (hD (p, 0) ⟨trivial, by norm_num⟩).contMDiffAt.mdifferentiableAt (by simp)
    have h3 := mfderiv_comp (0 : ℝ) (hτs.mdifferentiable (by simp) (q (p, 0))) (h2.comp (0 : ℝ) h1)
    rw [show τ ∘ q ∘ (fun t : ℝ => (p, t)) = smoothTurn from funext fun t => hτ (p, t),
      mfderiv_eq_fderiv] at h3
    exact deriv_smoothTurn_zero ((DFunLike.congr_fun h3 1).trans (DFunLike.congr_fun hz0 _))
  · obtain ⟨p, rfl⟩ := D.surjective p
    show τ (q p) = Complex.exp ((2 * Real.pi * ramp (D p).2 + F (q p) : ℝ) * .I)
    rw [hτ, hF, smoothTurn, show (2 * Real.pi * ramp (D p).2 + f p : ℝ) =
      2 * Real.pi * smoothRamp p.2 + Real.pi by simp only [f]; ring, Complex.ofReal_add, add_mul,
      Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one]
  · have h : F z = Real.pi := extend_apply' _ _ _ hz
    show τ z = Complex.exp ((F z : ℝ) * .I)
    rw [h, hτ1 z hz, Complex.exp_pi_mul_I]

end FurtherProofs.InstantonKnot
