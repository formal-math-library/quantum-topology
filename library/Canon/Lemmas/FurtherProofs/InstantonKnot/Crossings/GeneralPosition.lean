/-
Solid tori are pushed off the curve of a closed 3-manifold.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.Orientation.DiffeomorphSign
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Displacement
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.Moves

/-!
# General position of solid tori and curves

A curve in a 3-manifold misses most parallel copies of the core of a solid torus.  So a
diffeomorphism with support in a larger solid torus carries the solid torus off the curve, into a
thin neighbourhood of such a copy.

## Main results

* `InstantonKnot.exists_disc_push`: discs of the plane are pushed into small discs.
* `InstantonKnot.exists_diffeomorph_push`: diffeomorphisms of the discs of a tube.
* `InstantonKnot.dense_compl_disc`: a curve misses most parallels.
* `InstantonKnot.Marked.exists_push`: solid tori are pushed off the curve.
-/

open Set Function Metric Topology Knot
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **The unit disc is pushed into a small disc** by a diffeomorphism with support in the disc of
radius two. -/
theorem exists_disc_push {a : ℂ} (ha : ‖a‖ ≤ 1) {r : ℝ} (hr : 0 < r) :
    ∃ φ ψ : ℂ → ℂ, ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧ LeftInverse ψ φ ∧ LeftInverse φ ψ ∧
      (∀ w, 2 ≤ ‖w‖ → φ w = w) ∧ ∀ w, ‖w‖ ≤ 1 → φ w ∈ ball a r := by
  let b : ContDiffBump (0 : ℂ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  let v : ℂ → ℂ := fun w => b w • (a - w)
  have hv : ContDiff ℝ ∞ v := b.contDiff.smul (contDiff_const.sub contDiff_id)
  have hvs : HasCompactSupport v := b.hasCompactSupport.smul_right
  obtain ⟨Θ, hΘ, h0, hΘv, hadd, hfix⟩ := SmoothFlow.exists_contDiff_flow hv hvs
  obtain ⟨K, -, hK, -⟩ := SmoothFlow.exists_lipschitzWith_bound (hv.of_le (by simp)) hvs
  have hinv : ∀ t, LeftInverse (Θ (-t)) (Θ t) := fun t w => by
    rw [← hadd, neg_add_cancel, h0]
  have hsm : ∀ t, ContDiff ℝ ∞ (Θ t) := fun t => hΘ.comp (contDiff_const.prodMk contDiff_id)
  let t := |Real.log (r / 4)|
  refine ⟨Θ t, Θ (-t), hsm t, hsm _, hinv t, fun w => by simpa using hinv (-t) w, fun w hw =>
    hfix t w ?_, fun w hw => ?_⟩
  · rw [show v w = b w • (a - w) from rfl, b.zero_of_le_dist (by simpa using hw), zero_smul]
  let γ : ℝ → ℂ := fun s => a + Real.exp (-s) • (w - a)
  have hγ : ∀ s, HasDerivAt γ (a - γ s) s := fun s => by
    have h1 := (((hasDerivAt_neg s).exp).smul_const (w - a)).const_add a
    exact h1.congr_deriv (by simp only [γ, mul_neg_one, neg_smul]; ring)
  have h1 : ∀ s ∈ Ico 0 t, b (γ s) = 1 := fun s hs => by
    refine b.one_of_mem_closedBall (mem_closedBall_zero_iff.2 ?_)
    have h2 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hs.1])
    have h3 : γ s = (1 - Real.exp (-s)) • a + Real.exp (-s) • w := by
      simp only [γ, smul_sub, sub_smul, one_smul]
      ring
    calc ‖γ s‖ ≤ (1 - Real.exp (-s)) * ‖a‖ + Real.exp (-s) * ‖w‖ := by
          rw [h3]
          refine (norm_add_le _ _).trans_eq ?_
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 h2),
            Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ 3 / 2 := by nlinarith [Real.exp_pos (-s)]
  have h2 : EqOn (fun s => Θ s w) γ (Icc 0 t) := ODE_solution_unique (v := fun _ => v) (fun _ => hK)
    (fun s _ => (hΘv s w).continuousAt.continuousWithinAt)
    (fun s _ => (hΘv s w).hasDerivWithinAt) (fun s _ => (hγ s).continuousAt.continuousWithinAt)
    (fun s hs => ((hγ s).congr_deriv (by rw [show v (γ s) = b (γ s) • (a - γ s) from rfl, h1 s hs,
      one_smul])).hasDerivWithinAt) (by simp [γ, h0])
  rw [show Θ t w = γ t from h2 ⟨abs_nonneg _, le_rfl⟩, mem_ball_iff_norm]
  have h3 : Real.exp (-t) ≤ r / 4 := by
    rw [← Real.exp_log (by positivity : 0 < r / 4)]
    exact Real.exp_le_exp.2 (neg_abs_le _)
  have h4 : ‖w - a‖ ≤ 2 := (norm_sub_le _ _).trans (by linarith)
  simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  nlinarith [norm_nonneg (w - a), Real.exp_pos (-t)]

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {n : ℕ} {L : Link (𝓡 3) M n}

/-- **Diffeomorphisms of the discs of a tube.**  A diffeomorphism of the plane that is the identity
far out acts on the discs of a tube. -/
theorem exists_diffeomorph_push (T : Tube L) {φ ψ : ℂ → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hψ : ContDiff ℝ ∞ ψ) (h1 : LeftInverse ψ φ) (h2 : LeftInverse φ ψ) {R : ℝ}
    (hR : ∀ w, R ≤ ‖w‖ → φ w = w) :
    ∃ Ψ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M, (∀ i t w, Ψ (T i (t, w)) = T i (t, φ w)) ∧
      ∀ x, (∀ i t w, T i (t, w) = x → R ≤ ‖w‖) → Ψ x = x := by
  have hR' : ∀ w, R ≤ ‖w‖ → ψ w = w := fun w hw => (congrArg ψ (hR w hw)).symm.trans (h1 w)
  have key : ∀ {f g : ℂ → ℂ}, LeftInverse g f →
      LeftInverse (T.fibrePush fun _ _ => g) (T.fibrePush fun _ _ => f) := fun {f g} h x => by
    by_cases hx : ∃ i, ∃ p : ℝ × ℂ, T i p = x
    · obtain ⟨i, ⟨t, w⟩, rfl⟩ := hx
      rw [T.fibrePush_apply fun _ _ _ => rfl, T.fibrePush_apply fun _ _ _ => rfl, h]
    · rw [T.fibrePush_of_forall_ne _ fun i p hp => hx ⟨i, p, hp⟩,
        T.fibrePush_of_forall_ne _ fun i p hp => hx ⟨i, p, hp⟩]
  refine ⟨{
    toFun := T.fibrePush fun _ _ => φ
    invFun := T.fibrePush fun _ _ => ψ
    left_inv := key h1
    right_inv := key h2
    contMDiff_toFun := ContactClass.contMDiff_fibrePush T (fun _ _ _ => rfl)
      (fun _ => hφ.comp contDiff_snd) fun _ _ => hR
    contMDiff_invFun := ContactClass.contMDiff_fibrePush T (fun _ _ _ => rfl)
      (fun _ => hψ.comp contDiff_snd) fun _ _ => hR' }, fun i t w =>
    T.fibrePush_apply (φ := fun _ _ => φ) (fun _ _ _ => rfl) i t w, fun x hx => ?_⟩
  refine T.fibrePush_of_notMem (R := fun _ => R) (fun _ _ _ => rfl) (fun _ _ => hR) fun h => ?_
  obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, h⟩ := mem_iUnion.1 h
  exact (mem_ball_zero_iff.1 hw).not_ge (hx i t w h)

omit [T2Space M] in
/-- **A curve misses most parallels** of the core of a solid torus. -/
theorem dense_compl_disc {N : Type*} [TopologicalSpace N] {H : Type*} [TopologicalSpace H]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H N] [IsManifold I 1 N] [SecondCountableTopology N]
    (hE : Module.finrank ℝ E < 2) (T : Tube L) (i : Fin n) {c : N → M}
    (hc : ContMDiff I (𝓡 3) ∞ c) : Dense {w | ∃ t, T i (t, w) ∈ range c}ᶜ := by
  let q : M → ℂ := fun x => (invFun (T i) x).2
  have hq : ∀ p, q (T i p) = p.2 := fun p => (T.injective (invFun_eq ⟨p, rfl⟩)).2.1
  have hqs : ∀ p, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ q (T i p) := fun p =>
    Manifold.contMDiffAt_of_comp_eventuallyEq (by simp) (T.contMDiff_self i p)
      (T.mfderiv_self_bijective i p) contDiff_snd.contMDiff.contMDiffAt (.of_forall hq)
  have hs : IsOpen (c ⁻¹' range (T i)) :=
    (T.isOpenMap i).isOpen_range.preimage hc.continuous
  have hqc : ContMDiffOn I 𝓘(ℝ, ℂ) 1 (q ∘ c) (c ⁻¹' range (T i)) := fun x hx => by
    obtain ⟨p, hp⟩ := hx
    exact (((hp ▸ hqs p : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ q (c x)).comp x
      (hc x)).of_le (by simp)).contMDiffWithinAt
  refine (Manifold.dense_compl_image_of_contMDiffOn hs hqc (by simpa using hE)).mono
    (compl_subset_compl.2 ?_)
  rintro w ⟨t, x, hx⟩
  exact ⟨x, ⟨_, hx.symm⟩, (congrArg q hx).trans (hq _)⟩

end

/-- **Solid tori are pushed off the curve** of a closed 3-manifold, inside larger ones. -/
theorem Marked.exists_push (A : Marked) {K : Link (𝓡 3) A.Y 1} (T : Tube K) :
    ∃ Ψ : A.Y ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ A.Y, A.orientation.Preserves A.orientation Ψ ∧
      (∀ y ∉ T 0 '' {p | ‖p.2‖ ≤ 2}, Ψ y = y) ∧ Disjoint A.curve (Ψ '' solidTorus (T 0)) := by
  obtain ⟨n, c, -, -, hcurve, -⟩ := A.isTransverseCurve
  have hS : ∀ k, IsClosed {w | ∃ t, T 0 (t, w) ∈ range (c k)} := fun k => by
    have h1 : IsClosed {p : Icc (0 : ℝ) (2 * Real.pi) × ℂ | T 0 (p.1, p.2) ∈ range (c k)} :=
      (isCompact_range (c k).contMDiff.continuous).isClosed.preimage ((T.continuous 0).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd))
    convert isClosedMap_snd_of_compactSpace _ h1
    ext w
    constructor
    · rintro ⟨t, ht⟩
      obtain ⟨u, hu, htu⟩ := Periodic.exists_mem_Ico₀ (f := fun t => T 0 (t, w))
        (fun t => T.periodic 0 t w) Real.two_pi_pos t
      exact ⟨(⟨u, Ico_subset_Icc_self hu⟩, w), (show T 0 (u, w) ∈ _ from htu ▸ ht), rfl⟩
    · rintro ⟨⟨t, w⟩, ht, rfl⟩
      exact ⟨t, ht⟩
  obtain ⟨a, ha, haS⟩ := (dense_iInter_of_isOpen (fun k => (hS k).isOpen_compl) fun k =>
    dense_compl_disc (I := 𝓡 1) (by simp) T 0 (c k).contMDiff).exists_mem_open
      isOpen_ball ⟨0, mem_ball_self one_pos⟩
  obtain ⟨r, hr, hrS⟩ := Metric.isOpen_iff.1 (isOpen_iInter_of_finite fun k => (hS k).isOpen_compl)
    a ha
  obtain ⟨φ, ψ, hφ, hψ, h1, h2, hfix, hball⟩ := exists_disc_push (mem_ball_zero_iff.1 haS).le hr
  obtain ⟨Ψ, hΨ, hΨfix⟩ := exists_diffeomorph_push T hφ hψ h1 h2 hfix
  have hΨ2 : ∀ y ∉ T 0 '' {p | ‖p.2‖ ≤ 2}, Ψ y = y := fun y hy => hΨfix y fun i t w h => by
    by_contra hw
    exact hy ⟨(t, w), (not_le.1 hw).le, by rw [← h, Subsingleton.elim i 0]⟩
  refine ⟨Ψ, ?_, hΨ2, ?_⟩
  · refine (A.orientation.preserves_or_neg_of_diffeomorph A.orientation Ψ).resolve_right fun h => ?_
    have h3 : T 0 '' {p | 2 < ‖p.2‖} ∈ 𝓝 (T 0 (0, 3)) := (T.isOpenMap 0).image_mem_nhds
      ((isOpen_lt continuous_const continuous_snd.norm).mem_nhds (by norm_num))
    have h4 : id =ᶠ[𝓝 (T 0 (0, 3))] Ψ := Filter.eventuallyEq_of_mem h3 <| by
      rintro _ ⟨⟨t, w⟩, hw, rfl⟩
      rw [hΨ, hfix w (le_of_lt hw), id]
    exact ((A.orientation.preservesAt_id _).congr_of_eventuallyEq h4).not_neg (h _)
  · rw [hcurve, disjoint_iUnion_left]
    refine fun k => Set.disjoint_left.2 ?_
    rintro _ hx ⟨_, ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩, rfl⟩
    exact mem_iInter.1 (hrS (hball w (mem_closedBall_zero_iff.1 hw))) k ⟨t, hΨ 0 t w ▸ hx⟩

end FurtherProofs.InstantonKnot
