/-
The derivative of the value of a cylinder datum in the connection.
-/
import Canon.Lemmas.GaugeAnalysis.WebCompactForm
import Canon.Lemmas.GaugeAnalysis.WebConnection
import Canon.Lemmas.GaugeAnalysis.WebFrameVariation
import Canon.Lemmas.GaugeAnalysis.WebLoopPairing
import Canon.Lemmas.GaugeAnalysis.WebLoopWeight
import Canon.Lemmas.GaugeAnalysis.WebValueFamily

/-!
# The derivative of the value

Along a line `B + s b` of connections the holonomy `R` of a loop moves by `-R ∫ star u β u`, for
`β` the velocity value of `b` and `u` the transport of `B`.  So the value of a cylinder datum
moves by the integrals along the loops of the pairings of `b` with the weights carried by
transport.

## Main definitions

* `GaugeAnalysis.carriedWeight`: a weight carried by transport.

## Main results

* `GaugeAnalysis.hasDerivAt_value`: the derivative of the value.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision MeasureTheory

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

/-- A weight carried to a time by transport. -/
def carriedWeight {ι α : Type*} (u : ι → α → End3) (W : End3) (i : ι) (x : α) : End3 :=
  u i x * W * star (u i x)

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

omit [IsManifold I ∞ M] in
/-- A one-form has skew values on velocities. -/
theorem star_formPotential {b : FrameOneForm A} (hb : P.IsOneForm b) (i : A.Index) (x v : Coord n) :
    star (formPotential b i x v) = -formPotential b i x v := by
  simp only [formPotential_apply]
  refine (star_sum (R := End3) _ _).trans ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun μ _ => by rw [star_smul, star_trivial, hb.2.2.1, smul_neg]

omit [IsManifold I ∞ M] in
/-- A smooth curve has a lift to a frame over each of its points. -/
theorem FrameSystem.exists_curveLift {ι : Type*} {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [StarRing 𝔸] (F : FrameSystem n I M ι 𝔸) {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c) {t : ℝ}
    {i : ι} {x : Coord n} (hx : x ∈ F.dom i) (hix : F.chart i x = c t) :
    ∃ δ : ℝ → Coord n, ContDiffAt ℝ 1 δ t ∧
      ∀ᶠ r in 𝓝 t, δ r ∈ F.dom i ∧ F.chart i (δ r) = c r := by
  obtain ⟨V, τ, -, hxV, hVd, himo, hτ, hτs⟩ := F.exists_inverse i x hx
  refine ⟨fun r => τ (c r), (contMDiffAt_iff_contDiffAt.1 ((hτs.contMDiffAt
    (himo.mem_nhds ⟨x, hxV, hix⟩)).comp t (hc t))).of_le (by simp), ?_⟩
  filter_upwards [(himo.preimage hc.continuous).mem_nhds ⟨x, hxV, hix⟩] with r ⟨z, hz, hzr⟩
  rw [← hzr, hτ z hz]
  exact ⟨hVd hz, rfl⟩

omit [IsManifold I ∞ M] in
/-- A line of connections. -/
theorem isConnection_line {B b : FrameOneForm A} (hB : P.IsConnection B) (hb : P.IsOneForm b)
    (s : ℝ) : P.IsConnection (B + s • b) :=
  isConnection_add hB (isOneForm_smul s hb)

variable (D : CylinderDatum A U w) (L : SpinLift P (U \ (S ∪ w))) {B b : FrameOneForm A}

/-- **The derivative of the value along a line of connections.** -/
theorem hasDerivAt_value (hB : P.IsConnection B) (hb : P.IsOneForm b)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ ≤ 1) {p : A.Index × Set (Coord n)} {x₀ : Coord n}
    (hx₀ : A.IsRegularPoint p.1 x₀)
    (hp : (∃ k, D.marked k = true) → p ∈ L.pieces ∧ x₀ ∈ p.2)
    (hc : ∀ k, A.chart p.1 x₀ = D.q k 0 y) {u : Fin D.l → ℝ → A.Index → Coord n → End3}
    (hu : ∀ k, (rotationFrames P).IsTransport (formPotential B) (fun t => D.q k t y) 0
      (2 * Real.pi) (u k))
    (hu1 : ∀ k, u k 0 p.1 x₀ = 1) {g : Fin D.l → ℍ[ℝ]}
    (hg : ∀ k, (D.marked k = true → IsSpinHolonomy L B (fun t => D.q k t y) p x₀ (g k)) ∧
      (D.marked k = false → g k = 1)) :
    HasDerivAt (fun s : ℝ => D.value L (B + s • b) y)
      (∑ k, ∫ t in (0 : ℝ)..2 * Real.pi, loopPairing (fun t => D.q k t y)
        (carriedWeight (u k t)
          (loopWeight D k (g, fun k => u k (2 * Real.pi) p.1 x₀))) b t) 0 := by
  classical
  have h2π : (0 : ℝ) ≤ 2 * Real.pi := Real.two_pi_pos.le
  have hBs : ∀ s : ℝ, P.IsConnection (B + s • b) := isConnection_line hB hb
  have hcov : ∀ k, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ i, ∃ x ∈ (rotationFrames P).dom i,
      (rotationFrames P).chart i x = D.q k t y := fun k t _ =>
    exists_isRegularPoint A (D.regular_q k t y hy)
  -- the transports of the line
  choose us hus hus1 using fun (k : Fin D.l) (s : ℝ) =>
    FrameSystem.exists_transport (F := rotationFrames P) (isPotential_formPotential (hBs s))
      (contMDiff_loop D k y) h2π (hcov k) hx₀ (hc k)
  have hus0 : ∀ k, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∀ i x, A.IsRegularPoint i x →
      A.chart i x = D.q k t y → us k 0 t i x = u k t i x := fun k t ht i x hx hix => by
    have h0 : (rotationFrames P).IsTransport (formPotential B) (fun t => D.q k t y) 0
        (2 * Real.pi) (us k 0) := by simpa using hus k 0
    rw [h0.eq_mul (hu k) (isPotential_formPotential hB) (contMDiff_loop D k y) (hcov k)
      (t₀ := 0) (t := t) ⟨le_rfl, h2π⟩ ht hx₀ hx (hc k) hix
      (by rw [hus1, star_one, one_mul]), hus1, hu1, star_one, one_mul, mul_one]
  have hγ : ∀ s : ℝ, (rotationFrames P).IsPotential
      fun i x => formPotential B i x + s • formPotential b i x := fun s => by
    simpa only [← formPotential_add_smul] using isPotential_formPotential (hBs s)
  choose Dr hDrc hDr hdR using fun k => FrameSystem.exists_variation (F := rotationFrames P)
    (u := us k) hγ (contMDiff_loop D k y) (hcov k) h2π
    (fun s => by simpa only [← formPotential_add_smul] using hus k s) hx₀ (hc k) (hus1 k)
  have hskew : ∀ k, ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), star (Dr k t) = -Dr k t := fun k t ht => by
    obtain ⟨i, x, hx, hix⟩ := hcov k t ht
    obtain ⟨δ, hδs, hev⟩ := (rotationFrames P).exists_curveLift (contMDiff_loop D k y) hx hix
    rw [hDr k t ht i δ hδs hev]
    simp only [star_mul, star_star, star_formPotential hb, neg_mul, mul_neg, mul_assoc]
  have hdv : ∀ k, HasDerivAt (fun s => us k s (2 * Real.pi) p.1 x₀)
      (-(u k (2 * Real.pi) p.1 x₀ * ∫ t in (0 : ℝ)..2 * Real.pi, Dr k t)) 0 := fun k => by
    have := hdR k (2 * Real.pi) ⟨h2π, le_rfl⟩ p.1 x₀ hx₀ ((hc k).trans (loop_closed D k y).symm)
    rwa [hus0 k _ ⟨h2π, le_rfl⟩ _ _ hx₀ ((hc k).trans (loop_closed D k y).symm)] at this
  -- the holonomies in the lift
  have hspin : ∀ k, ∃ gs : ℝ → ℍ[ℝ], gs 0 = g k ∧
      (∀ s, (D.marked k = true →
        IsSpinHolonomy L (B + s • b) (fun t => D.q k t y) p x₀ (gs s)) ∧
          (D.marked k = false → gs s = 1)) ∧
      HasDerivAt gs (if D.marked k = true then
        -(g k * spinValue (∫ t in (0 : ℝ)..2 * Real.pi, Dr k t)) else 0) 0 := by
    intro k
    cases hk : D.marked k
    · exact ⟨fun _ => 1, ((hg k).2 hk).symm, fun s => ⟨fun h => absurd h (by simp), fun _ => rfl⟩,
        hasDerivAt_const 0 1⟩
    obtain ⟨hpL, hxp⟩ := hp ⟨k, hk⟩
    have hcov' : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), ∃ o, ∃ x ∈ (spinFrames L).dom o,
        (spinFrames L).chart o x = D.q k t y := fun t _ => by
      obtain ⟨o, ho, z, hz, hoz⟩ := L.exists_piece _ (marked_mem D hk hy t)
      exact ⟨⟨o, ho⟩, z, hz, hoz⟩
    have hcl : A.chart p.1 x₀ = D.q k (2 * Real.pi) y := (hc k).trans (loop_closed D k y).symm
    choose vs hvs hvs1 using fun s : ℝ =>
      FrameSystem.exists_transport (F := spinFrames L) (i := ⟨p, hpL⟩)
        (isPotential_spinPotential L (hBs s)) (contMDiff_loop D k y) h2π hcov' hxp (hc k)
    have hδ : ∀ s : ℝ, (spinFrames L).IsPotential
        fun o x => spinPotential L B o x + s • spinPotential L b o x := fun s => by
      simpa only [← spinPotential_add_smul] using isPotential_spinPotential L (hBs s)
    obtain ⟨Dg, hDgc, hDg, hdg⟩ := FrameSystem.exists_variation (F := spinFrames L) (u := vs) hδ
      (contMDiff_loop D k y) hcov' h2π
      (fun s => by simpa only [← spinPotential_add_smul] using hvs s) (i₀ := ⟨p, hpL⟩) hxp (hc k)
      hvs1
    have he : ∀ t ∈ Icc (0 : ℝ) (2 * Real.pi), Dg t = spinValue (Dr k t) := fun t ht => by
      obtain ⟨o, z, hz, hoz⟩ := hcov' t ht
      obtain ⟨δ, hδs, hev⟩ := (spinFrames L).exists_curveLift (contMDiff_loop D k y) hz hoz
      rw [hDg t ht o _ hδs hev, hDr k t ht o.1.1 _ hδs (hev.mono fun r hr =>
        ⟨((L.isOpen_piece o.1 o.2).2 _ hr.1).1, hr.2⟩)]
      obtain ⟨hzo, hzc⟩ := hev.self_of_nhds
      have hl := liftsRotation_transport L hB (contMDiff_loop D k y)
        (fun r _ => marked_mem D hk hy r) (by simpa using hus k 0)
        (by simpa using hvs 0) (p := ⟨p, hpL⟩) hxp (hc k) (hus1 k 0) (hvs1 0) ht hzo hzc
      rw [show star (us k 0 t o.1.1 (δ t)) *
          formPotential b o.1.1 (δ t) (deriv δ t) *
            us k 0 t o.1.1 (δ t) = star (us k 0 t o.1.1 (δ t)) *
          formPotential b o.1.1 (δ t) (deriv δ t) *
            star (star (us k 0 t o.1.1 (δ t))) by rw [star_star],
        spinValue_conj (ParallelFrame.lifts_star hl).1 (star_formPotential hb _ _ _), star_star,
        spinPotential_apply]
    have hint : ∫ t in (0 : ℝ)..2 * Real.pi, Dg t =
        spinValue (∫ t in (0 : ℝ)..2 * Real.pi, Dr k t) := by
      rw [intervalIntegral.integral_congr (g := fun t => ParallelFrame.spinCLM (Dr k t))
        fun t ht => he t (by rwa [uIcc_of_le h2π] at ht)]
      exact ParallelFrame.spinCLM.intervalIntegral_comp_comm
        ((hDrc k).intervalIntegrable_of_Icc h2π)
    have h0 : vs 0 (2 * Real.pi) ⟨p, hpL⟩ x₀ = g k :=
      FrameSystem.IsEndpoint.unique (F := spinFrames L) (α := spinPotential L B)
        (i := ⟨p, hpL⟩) ⟨_, by simpa using hvs 0, hvs1 0, rfl⟩
        ((isSpinHolonomy_iff hpL).1 ((hg k).1 hk)) (isPotential_spinPotential L hB)
        (contMDiff_loop D k y) h2π (loop_closed D k y) hcov' hxp (hc k)
    refine ⟨fun s => vs s (2 * Real.pi) ⟨p, hpL⟩ x₀, h0, fun s => ⟨fun _ =>
      (isSpinHolonomy_iff hpL).2 ⟨_, hvs s, hvs1 s, rfl⟩, fun h => absurd h (by simp)⟩, ?_⟩
    simpa [h0, hint] using hdg (2 * Real.pi) ⟨h2π, le_rfl⟩ ⟨p, hpL⟩ x₀ hxp hcl
  choose gs hgs0 hgs hgsd using hspin
  have hval : ∀ s : ℝ, D.value L (B + s • b) y =
      D.h (fun k => gs k s, fun k => us k s (2 * Real.pi) p.1 x₀) := fun s =>
    value_eq_of_isValue D L (hBs s) hy ⟨p, x₀, fun k => gs k s,
      fun k => us k s (2 * Real.pi) p.1 x₀, hx₀, hp,
      fun k => ⟨hc k, isHolonomy_iff.2 ⟨_, hus k s, hus1 k s, rfl⟩, hgs k s⟩, rfl⟩
  set P₀ : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3) := (g, fun k => u k (2 * Real.pi) p.1 x₀)
  have hP₀ : ((fun k => gs k 0), fun k => us k 0 (2 * Real.pi) p.1 x₀) = P₀ :=
    Prod.ext (funext hgs0) (funext fun k =>
      hus0 k _ ⟨h2π, le_rfl⟩ _ _ hx₀ ((hc k).trans (loop_closed D k y).symm))
  have hd := ((D.contDiff_h.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt 0
    ((hasDerivAt_pi.2 hgsd).prodMk (hasDerivAt_pi.2 hdv))
  rw [hP₀] at hd
  refine (hd.congr_of_eventuallyEq (Eventually.of_forall hval)).congr_deriv ?_
  set J : Fin D.l → End3 := fun k => ∫ t in (0 : ℝ)..2 * Real.pi, Dr k t with hJdef
  have key : ∀ k, ∫ t in (0 : ℝ)..2 * Real.pi, loopPairing (fun t => D.q k t y)
      (carriedWeight (u k t) (loopWeight D k P₀)) b t = loopFunctional D k P₀ (J k) := fun k => by
    rw [← (loopFunctional D k P₀).intervalIntegral_comp_comm
      ((hDrc k).intervalIntegrable_of_Icc h2π)]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le h2π] at ht
    obtain ⟨i, x, hx, hix⟩ := hcov k t ht
    obtain ⟨δ, hδs, hev⟩ := (rotationFrames P).exists_curveLift (contMDiff_loop D k y) hx hix
    obtain ⟨hδr, hδc⟩ := hev.self_of_nhds
    rw [loopPairing_eq hb (fun i' j x' z hx' hz hix' hjz => by
        simp only [carriedWeight]
        rw [(hu k).1 t ht i' j x' hx' z hz hix' hjz, star_mul]
        simp only [mul_assoc]
        rfl) hδs hev, carriedWeight, innerEnd_conj_swap,
      innerEnd_loopWeight D k P₀ (by
        simp only [star_mul, star_star, star_formPotential hb, neg_mul, mul_neg, mul_assoc]),
      ← hus0 k t ht i _ hδr hδc, ← hDr k t ht i δ hδs hev]
  simp only [key, loopFunctional_apply, ← map_sum]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_sum, Prod.snd_sum] <;> funext j <;>
    rw [Finset.sum_apply, Finset.sum_eq_single j
      (fun k _ hk => by simp [Pi.single_eq_of_ne hk.symm]) (by simp), Pi.single_eq_same]

end GaugeAnalysis

end
