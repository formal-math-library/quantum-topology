/-
Uniform bounds of the weight field of a cylinder datum and of its change with the connection.
-/
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameField
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameFieldAnchor
import Canon.Lemmas.GaugeAnalysis.CritFinite.TameLift

/-!
# Uniform bounds of weight fields

The transports of rotations are unitary and the holonomies are read in a compact set, so the weight
field of a cylinder datum is bounded independently of the connection.  Two connections whose
potentials differ by at most `K` on the velocities of the loops have transports, holonomies, also
those in the lift, and so weight fields that differ by a multiple of `K`.

## Main results

* `GaugeAnalysis.norm_star_mul_transport_sub_one_le`: the quotient of two transports.
* `GaugeAnalysis.exists_norm_carriedField_le`, `GaugeAnalysis.exists_norm_carriedField_sub_le`.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter InstantonWeb InstantonWeb.FlatModel FarTopology.Excision
open FarTopology.Excision.FrameHolonomy (mul_star_of_isRotation)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

attribute [local instance] starModule_quaternion_real

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {S U w : Set M} {A : BifoldAtlas n I M S}
  {P : BifoldBundle A}

/-- Transports of rotations that are one in some frame at some time are unitary. -/
theorem mem_unitary_transport {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcov : ∀ t, ∃ i x, A.IsRegularPoint i x ∧ A.chart i x = c t) {B : FrameOneForm A}
    (hB : P.IsConnection B) {a b : ℝ} {u : ℝ → A.Index → Coord n → End3}
    (hu : (rotationFrames P).IsTransport (formPotential B) c a b u) {t₀ t : ℝ}
    (h₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) {o : A.Index} {x₀ : Coord n}
    (hx₀ : A.IsRegularPoint o x₀) (hc₀ : A.chart o x₀ = c t₀) (hone : u t₀ o x₀ = 1)
    {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x) (hix : A.chart i x = c t) :
    u t i x ∈ unitary End3 := by
  have : IsArtinianRing End3 := IsArtinianRing.of_finite ℝ End3
  have h : star (u t i x) * u t i x = 1 := by
    rw [hu.star_mul_eq hu (isPotential_formPotential hB) hc
      (fun r _ => hcov r) ht h₀ hx hx₀ hix hc₀, hone,
      star_one, one_mul]
  exact Unitary.mem_iff.2 ⟨h, mul_eq_one_comm.1 h⟩

/-- **The quotient of two transports** that are one in one frame at time zero is within `K T` of
one up to time `T`, if the potentials differ by at most `K` on the velocities of lifts. -/
theorem norm_star_mul_transport_sub_one_le {c : ℝ → M} (hc : ContMDiff 𝓘(ℝ) I ∞ c)
    (hcov : ∀ t, ∃ i x, A.IsRegularPoint i x ∧ A.chart i x = c t) {B B' : FrameOneForm A}
    (hB : P.IsConnection B) (hB' : P.IsConnection B') {a b T K : ℝ} (hT : 0 ≤ T)
    (hab : Icc (-T) T ⊆ Ioo a b) {u u' : ℝ → A.Index → Coord n → End3}
    (hu : (rotationFrames P).IsTransport (formPotential B) c a b u)
    (hu' : (rotationFrames P).IsTransport (formPotential B') c a b u') {o : A.Index}
    {x₀ : Coord n} (hx₀ : A.IsRegularPoint o x₀) (hc₀ : A.chart o x₀ = c 0)
    (hone : u 0 o x₀ = 1) (hone' : u' 0 o x₀ = 1)
    (hK : ∀ t ∈ Icc (-T) T, ∃ (i : A.Index) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t ∧
      (∀ᶠ r in 𝓝 t, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = c r) ∧
      ‖formPotential B' i (δ t) (deriv δ t) - formPotential B i (δ t) (deriv δ t)‖ ≤ K)
    {t : ℝ} (ht : t ∈ Icc (-T) T) {i : A.Index} {x : Coord n} (hx : A.IsRegularPoint i x)
    (hix : A.chart i x = c t) : ‖star (u t i x) * u' t i x - 1‖ ≤ K * T := by
  have h0T : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT⟩
  have hI : Icc (-T) T ⊆ Icc a b := hab.trans Ioo_subset_Icc_self
  obtain ⟨e, -, he⟩ := FrameSystem.exists_quotient_path hc
    (fun r _ => hcov r) hu hu'
  have hder : ∀ r ∈ Icc (-T) T, ∃ d, ‖d‖ ≤ K ∧ HasDerivWithinAt e d (Icc (-T) T) r := fun r hr => by
    obtain ⟨j, δ, hδ, hl, hd⟩ := hK r hr
    obtain ⟨ε, hε, hball⟩ := Metric.nhds_basis_closedBall.eventually_iff.1
      ((hδ.eventually (by simp)).and (hl.and (isOpen_Ioo.mem_nhds (hab hr))))
    have hm : ∀ s ∈ Icc (r - ε) (r + ε), ContDiffAt ℝ 1 δ s ∧
        (A.IsRegularPoint j (δ s) ∧ A.chart j (δ s) = c s) ∧ s ∈ Ioo a b := fun s hs =>
      hball (by rwa [Real.closedBall_eq_Icc])
    have ha := (hm _ (left_mem_Icc.2 (by linarith))).2.2.1.le
    have hb := (hm _ (right_mem_Icc.2 (by linarith))).2.2.2.le
    have h1 := (hu.2 _ _ j δ ha hb (fun s hs => (hm s hs).1.contDiffWithinAt)
      fun s hs => (hm s hs).2.1).2 r ⟨by linarith, by linarith⟩
    have h2 := (hu'.2 _ _ j δ ha hb (fun s hs => (hm s hs).1.contDiffWithinAt)
      fun s hs => (hm s hs).2.1).2 r ⟨by linarith, by linarith⟩
    obtain ⟨hrx, hrc⟩ := hl.self_of_nhds
    have hU := mem_unitary_transport hc hcov hB hu (hI h0T) (hI hr) hx₀ hc₀ hone hrx hrc
    have hU' := mem_unitary_transport hc hcov hB' hu' (hI h0T) (hI hr) hx₀ hc₀ hone' hrx hrc
    refine ⟨star (u r j (δ r)) * ((formPotential B j (δ r) (deriv δ r) -
      formPotential B' j (δ r) (deriv δ r)) * u' r j (δ r)), ?_, HasDerivAt.hasDerivWithinAt
        (((h1.star.mul h2).congr_deriv ?_).congr_of_eventuallyEq (eventually_of_mem
          (Icc_mem_nhds (by linarith) (by linarith) : Icc (r - ε) (r + ε) ∈ 𝓝 r) fun s hs =>
            he s (Ioo_subset_Icc_self (hm s hs).2.2) j _ (hm s hs).2.1.1 (hm s hs).2.1.2))⟩
    · rw [CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hU),
        CStarRing.norm_mul_mem_unitary _ hU', norm_sub_rev]
      exact hd
    · rw [star_mul, star_neg, (isPotential_formPotential hB).2.1 j _ hrx]
      noncomm_ring
  choose! d hd hdd using hder
  have hb := (convex_Icc (-T) T).norm_image_sub_le_of_norm_hasDerivWithin_le hdd hd h0T ht
  rw [he 0 (hI h0T) o x₀ hx₀ hc₀, hone, hone', star_one, one_mul, he t (hI ht) i x hx hix,
    sub_zero, Real.norm_eq_abs] at hb
  exact hb.trans (mul_le_mul_of_nonneg_left (abs_le.2 ht)
    ((norm_nonneg _).trans (hd 0 h0T)))

variable {D : CylinderDatum A U w} {L : SpinLift P (U \ (S ∪ w))} {B : FrameOneForm A}

/-- **The field in one base frame**: holonomies there and transports normalised there. -/
theorem exists_loopData (hB : P.IsConnection B) (hl : 0 < D.l)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : ‖y‖ < 1) {T : ℝ} (hT : 2 * Real.pi ≤ T)
    {o : A.Index × Set (Coord n)} {x₀ : Coord n} (hx₀ : A.IsRegularPoint o.1 x₀)
    (ho : (∃ j, D.marked j = true) → o ∈ L.pieces ∧ x₀ ∈ o.2)
    (hc₀ : ∀ j, A.chart o.1 x₀ = D.q j 0 y) :
    ∃ (p : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3))
      (u : Fin D.l → ℝ → A.Index → Coord n → End3),
      ‖p‖ ≤ 1 ∧
      (∀ j, (D.marked j = true → IsSpinHolonomy L B (fun r => D.q j r y) o x₀ (p.1 j)) ∧
        (D.marked j = false → p.1 j = 1)) ∧
      (∀ j, (rotationFrames P).IsTransport (formPotential B) (fun r => D.q j r y) (-(T + 1))
        (T + 1) (u j) ∧ u j 0 o.1 x₀ = 1 ∧ u j (2 * Real.pi) o.1 x₀ = p.2 j) ∧
      ∀ k, ∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ i x, A.IsRegularPoint i x →
        A.chart i x = D.q k t y →
          carriedField D L B k (t, y) i x = carriedWeight (u k t) (loopWeight D k p) i x := by
  classical
  have h2π := Real.two_pi_pos
  obtain ⟨h, ha, hb⟩ := exists_holonomyFamily_Icc (D := D) (L := L) (Z := ℝ) (Bf := fun _ => B)
    (fun _ => hB) (fun i μ => (hB.1 i μ).comp contDiffOn_snd fun r hr => hr.2) 0 hy hl
    (a₁ := -(T + 1)) (b₁ := T + 1) (by linarith) (by linarith)
  have hz := h.mem_dom
  have h0 : (0 : ℝ) ∈ Icc (-(T + 1)) (T + 1) := ⟨by linarith, by linarith⟩
  have htr : ∀ j, (rotationFrames P).IsTransport (formPotential B) (fun r => D.q j r y) (-(T + 1))
      (T + 1) (h.transport j ((0 : ℝ), y)) := fun j => ha ▸ hb ▸ ((h.isFamily j).1 _ hz).1
  set u : Fin D.l → ℝ → A.Index → Coord n → End3 := fun j t i x =>
    h.transport j ((0 : ℝ), y) t i x * star (h.transport j ((0 : ℝ), y) 0 o.1 x₀)
  have hu : ∀ j, (rotationFrames P).IsTransport (formPotential B) (fun r => D.q j r y) (-(T + 1))
      (T + 1) (u j) := fun j => (htr j).mul_const _
  have hu1 : ∀ j, u j 0 o.1 x₀ = 1 := fun j => by
    have hT' := P.isRotation h.piece.1 o.1 (h.base y) x₀ (h.regular_base _ hz) hx₀
      ((h.chart_base _ hz j).trans (hc₀ j).symm)
    simp only [u]
    rw [(htr j).1 0 h0 h.piece.1 o.1 _ (h.regular_base _ hz) _ hx₀ (h.chart_base _ hz j) (hc₀ j),
      h.transport_base j _ hz, mul_one]
    exact mul_star_of_isRotation hT'
  have hg : ∀ j, ∃ g, ‖g‖ ≤ 1 ∧
      (D.marked j = true → IsSpinHolonomy L B (fun r => D.q j r y) o x₀ g) ∧
      (D.marked j = false → g = 1) := fun j => by
    cases hm : D.marked j
    · exact ⟨1, norm_one.le, fun h => absurd h (by simp), fun _ => rfl⟩
    · obtain ⟨g, hg⟩ :=
        exists_isSpinHolonomy D L hB hm hy.le (ho ⟨j, hm⟩).1 (ho ⟨j, hm⟩).2 (hc₀ j)
      have hu' := (hu j).mono (a' := 0) (b' := 2 * Real.pi) (by linarith) (by linarith)
      obtain ⟨-, -, -, -, hn, -⟩ := exists_spin_path D L hm hy.le hB hB (ho ⟨j, hm⟩).1
        (ho ⟨j, hm⟩).2 (hc₀ j) hg hg hu' hu' (hu1 j) (hu1 j)
      exact ⟨g, hn.le, fun _ => hg, fun h => absurd h (by simp)⟩
  choose g hgn hg using hg
  set R : Fin D.l → End3 := fun j => u j (2 * Real.pi) o.1 x₀ with hR
  have hRn : ∀ j, ‖R j‖ ≤ 1 := fun j => by
    have hU : R j ∈ unitary End3 := mem_unitary_transport (contMDiff_loop D j y)
      (fun r => exists_isRegularPoint A (D.regular_q j r y hy.le)) hB (hu j) h0
      ⟨by linarith, by linarith⟩ hx₀ (hc₀ j) (hu1 j) hx₀
      ((hc₀ j).trans (loop_closed D j y).symm)
    rw [← mul_one (R j), CStarRing.norm_mem_unitary_mul _ hU, norm_one]
  refine ⟨(g, R), u, ?_, hg, fun j => ⟨hu j, hu1 j, rfl⟩, fun k t ht i x hx hix => ?_⟩
  · exact max_le ((pi_norm_le_iff_of_nonneg zero_le_one).2 hgn)
      ((pi_norm_le_iff_of_nonneg zero_le_one).2 hRn)
  rw [carriedField_eq_weight h k (z := 0) rfl hB (p := (t, y)) hz (by rwa [ha, hb]) hx hix]
  exact (h.weight_eq_carriedWeight k (z := 0) hB hz h0 (by rwa [ha, hb]) ht hx₀ ho hc₀
    (p := (g, R)) hg (fun j => isHolonomy_iff.2
      ⟨_, (hu j).mono (by linarith) (by linarith), hu1 j, rfl⟩) (hu k) (hu1 k) hx hix).symm

variable (D)

/-- **The field is bounded, uniformly in the connection.** -/
theorem exists_norm_carriedField_le :
    ∃ C, ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (S ∪ w))) (B : FrameOneForm A),
      P.IsConnection B → ∀ k (p : ℝ × EuclideanSpace ℝ (Fin 2)), ‖p.2‖ < 1 →
        ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q k p.1 p.2 →
          ‖carriedField D L B k p i x‖ ≤ C := by
  choose C hC using fun k => (isCompact_closedBall
    (0 : (Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) 1).exists_bound_of_continuousOn
      (contDiff_loopWeight D k).continuous.continuousOn
  refine ⟨∑ k, |C k|, fun P L B hB k p hp i x hx hix => ?_⟩
  obtain ⟨t, y⟩ := p
  obtain ⟨o, x₀, hx₀, ho, hc₀⟩ := exists_baseFrame D L hp.le k
  set T := max (2 * Real.pi) |t|
  obtain ⟨pr, u, hpr, -, hu, hf⟩ :=
    exists_loopData hB k.pos hp (le_max_left _ |t|) hx₀ ho hc₀
  have hT : |t| ≤ T := le_max_right _ _
  have htT : t ∈ Icc (-(T + 1)) (T + 1) := abs_le.1 (hT.trans (le_add_of_nonneg_right zero_le_one))
  have h0 : (0 : ℝ) ∈ Icc (-(T + 1)) (T + 1) := by
    constructor <;> linarith [abs_nonneg t]
  have hU := mem_unitary_transport (contMDiff_loop D k y)
    (fun r => exists_isRegularPoint A (D.regular_q k r y hp.le)) hB (hu k).1 h0 htT hx₀ (hc₀ k)
    (hu k).2.1 hx hix
  rw [hf k t htT i x hx hix, carriedWeight, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hU),
    CStarRing.norm_mem_unitary_mul _ hU]
  exact ((hC k pr (mem_closedBall_zero_iff.2 hpr)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun k => |C k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ k))

/-- **The field is Lipschitz in the connection**: where the potentials differ by at most `K` on the
velocities of the loops up to time `T`, the fields differ by a multiple of `K`. -/
theorem exists_norm_carriedField_sub_le {T : ℝ} (hT : 2 * Real.pi ≤ T) :
    ∃ C, 0 ≤ C ∧ ∀ (P : BifoldBundle A) (L : SpinLift P (U \ (S ∪ w))) (B B' : FrameOneForm A),
      P.IsConnection B → P.IsConnection B' → ∀ (y : EuclideanSpace ℝ (Fin 2)), ‖y‖ < 1 → ∀ K : ℝ,
        (∀ j, ∀ t ∈ Icc (-T) T, ∃ (i : A.Index) (δ : ℝ → Coord n), ContDiffAt ℝ 1 δ t ∧
          (∀ᶠ r in 𝓝 t, A.IsRegularPoint i (δ r) ∧ A.chart i (δ r) = D.q j r y) ∧
          ‖formPotential B' i (δ t) (deriv δ t) - formPotential B i (δ t) (deriv δ t)‖ ≤ K) →
        ∀ k, ∀ t ∈ Icc (-T) T, ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q k t y →
          ‖carriedField D L B' k (t, y) i x - carriedField D L B k (t, y) i x‖ ≤ C * K := by
  have hT0 : 0 ≤ T := Real.two_pi_pos.le.trans hT
  obtain ⟨Cs, hCs⟩ := exists_norm_sub_one_le_of_path
  set V : Set ((Fin D.l → ℍ[ℝ]) × (Fin D.l → End3)) := Metric.closedBall 0 1
  have hV : IsCompact V := isCompact_closedBall _ _
  choose C hC using fun k => hV.exists_bound_of_continuousOn
    (contDiff_loopWeight D k).continuous.continuousOn
  choose Lp hLp using fun k => ((contDiff_loopWeight D k).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).contDiffOn.exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) hV
  refine ⟨(∑ k, (2 * |C k| + (Lp k : ℝ) * (|Cs| + 1))) * T, by positivity,
    fun P L B B' hB hB' y hy K hK k t ht i x hx hix => ?_⟩
  obtain ⟨o, x₀, hx₀, ho, hc₀⟩ := exists_baseFrame D L hy.le k
  obtain ⟨pr, u, hpr, hg, hu, hf⟩ := exists_loopData hB k.pos hy hT hx₀ ho hc₀
  obtain ⟨pr', u', hpr', hg', hu', hf'⟩ := exists_loopData hB' k.pos hy hT hx₀ ho hc₀
  have hab : Icc (-T) T ⊆ Ioo (-(T + 1)) (T + 1) := Icc_subset_Ioo (by linarith) (by linarith)
  have hI : Icc (-T) T ⊆ Icc (-(T + 1)) (T + 1) := hab.trans Ioo_subset_Icc_self
  have h0 : (0 : ℝ) ∈ Icc (-T) T := ⟨by linarith, hT0⟩
  have h2π : 2 * Real.pi ∈ Icc (-T) T := ⟨by linarith [Real.two_pi_pos], hT⟩
  have hcov : ∀ j r, ∃ i x, A.IsRegularPoint i x ∧ A.chart i x = D.q j r y := fun j r =>
    exists_isRegularPoint A (D.regular_q j r y hy.le)
  have hU : ∀ j, ∀ r ∈ Icc (-T) T, ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q j r y →
      u j r i x ∈ unitary End3 ∧ u' j r i x ∈ unitary End3 := fun j r hr i x hx hix =>
    ⟨mem_unitary_transport (contMDiff_loop D j y) (hcov j) hB (hu j).1 (hI h0) (hI hr) hx₀
      (hc₀ j) (hu j).2.1 hx hix, mem_unitary_transport (contMDiff_loop D j y) (hcov j) hB'
      (hu' j).1 (hI h0) (hI hr) hx₀ (hc₀ j) (hu' j).2.1 hx hix⟩
  have hq : ∀ j, ∀ r ∈ Icc (-T) T, ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q j r y →
      ‖star (u j r i x) * u' j r i x - 1‖ ≤ K * T := fun j r hr i x hx hix =>
    norm_star_mul_transport_sub_one_le (contMDiff_loop D j y) (hcov j) hB hB' hT0 hab (hu j).1
      (hu' j).1 hx₀ (hc₀ j) (hu j).2.1 (hu' j).2.1 (hK j) hr hx hix
  have hKT : 0 ≤ K * T := (norm_nonneg _).trans (hq k t ht i x hx hix)
  have hdu : ∀ j, ∀ r ∈ Icc (-T) T, ∀ i x, A.IsRegularPoint i x → A.chart i x = D.q j r y →
      ‖u' j r i x - u j r i x‖ ≤ K * T := fun j r hr i x hx hix => by
    have h1 := (hU j r hr i x hx hix).1
    rw [show u' j r i x - u j r i x = u j r i x * (star (u j r i x) * u' j r i x - 1) by
      rw [mul_sub, mul_one, ← mul_assoc, (Unitary.mem_iff.1 h1).2, one_mul],
      CStarRing.norm_mem_unitary_mul _ h1]
    exact hq j r hr i x hx hix
  have hcl : ∀ j, A.chart o.1 x₀ = D.q j (2 * Real.pi) y := fun j =>
    (hc₀ j).trans (loop_closed D j y).symm
  -- the holonomies in the lift
  have hdg : ∀ j, ‖pr'.1 j - pr.1 j‖ ≤ (|Cs| + 1) * (K * T) := fun j => by
    cases hm : D.marked j
    · simp only [(hg j).2 hm, (hg' j).2 hm, sub_self, norm_zero]
      positivity
    · obtain ⟨e, hec, he0, he1, hn, he⟩ := exists_spin_path D L hm hy.le hB hB'
        (ho ⟨j, hm⟩).1 (ho ⟨j, hm⟩).2 (hc₀ j) ((hg j).1 hm) ((hg' j).1 hm)
        ((hu j).1.mono (by linarith) (by linarith)) ((hu' j).1.mono (by linarith) (by linarith))
        (hu j).2.1 (hu' j).2.1
      have : Nonempty A.Index := ⟨o.1⟩
      choose! ι₀ z hzr hzc hzl using he
      have hm' : Icc 0 (2 * Real.pi) ⊆ Icc (-T) T := Icc_subset_Icc (by linarith) hT
      have hb := hCs.2 _ isPreconnected_Icc e (fun r => star (u j r (ι₀ r) (z r)) *
          u' j r (ι₀ r) (z r)) hec (fun r hr => hzl r hr) 0
        ⟨le_rfl, Real.two_pi_pos.le⟩ he0 (K * T)
        (fun r hr => hq j r (hm' hr) _ _ (hzr r hr) (hzc r hr)) (2 * Real.pi)
        ⟨Real.two_pi_pos.le, le_rfl⟩
      have e1 : pr'.1 j - pr.1 j = pr.1 j * (star (pr.1 j) * pr'.1 j - 1) := by
        rw [mul_sub, mul_one, ← mul_assoc, (ParallelFrame.unit_mul_star hn).1, one_mul]
      rw [e1, ← he1, norm_mul, hn, one_mul]
      exact hb.trans (mul_le_mul_of_nonneg_right ((le_abs_self _).trans (by linarith)) hKT)
  have hdp : ‖pr' - pr‖ ≤ (|Cs| + 1) * (K * T) :=
    max_le ((pi_norm_le_iff_of_nonneg (by positivity)).2 hdg)
      ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun j => by
        show ‖pr'.2 j - pr.2 j‖ ≤ _
        rw [← (hu j).2.2, ← (hu' j).2.2]
        exact (hdu j _ h2π _ _ hx₀ (hcl j)).trans
          (le_mul_of_one_le_left hKT (by linarith [abs_nonneg Cs])))
  have hW : ∀ p ∈ V, ‖loopWeight D k p‖ ≤ |C k| := fun p hp =>
    (hC k p hp).trans (le_abs_self _)
  have hm : pr ∈ V ∧ pr' ∈ V :=
    ⟨mem_closedBall_zero_iff.2 hpr, mem_closedBall_zero_iff.2 hpr'⟩
  obtain ⟨hu1, hu1'⟩ := hU k t ht i x hx hix
  set a := u k t i x
  set a' := u' k t i x
  set W := loopWeight D k pr
  set W' := loopWeight D k pr'
  rw [hf k t (hI ht) i x hx hix, hf' k t (hI ht) i x hx hix, carriedWeight, carriedWeight]
  calc ‖a' * W' * star a' - a * W * star a‖
      = ‖(a' - a) * W' * star a' + (a * (W' - W) * star a' + a * W * star (a' - a))‖ := by
        rw [star_sub]; congr 1; noncomm_ring
    _ ≤ K * T * |C k| + ((Lp k : ℝ) * ((|Cs| + 1) * (K * T)) + |C k| * (K * T)) := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
        · rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu1')]
          exact (norm_mul_le _ _).trans (mul_le_mul (hdu k t ht i x hx hix) (hW _ hm.2)
            (norm_nonneg _) hKT)
        · rw [CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu1'),
            CStarRing.norm_mem_unitary_mul _ hu1]
          exact ((lipschitzOnWith_iff_norm_sub_le.1 (hLp k)) hm.2 hm.1).trans
            (mul_le_mul_of_nonneg_left hdp (Lp k).2)
        · rw [mul_assoc, CStarRing.norm_mem_unitary_mul _ hu1]
          exact (norm_mul_le _ _).trans (mul_le_mul (hW _ hm.1)
            (by rw [norm_star]; exact hdu k t ht i x hx hix) (norm_nonneg _) (abs_nonneg _))
    _ = (2 * |C k| + (Lp k : ℝ) * (|Cs| + 1)) * (K * T) := by ring
    _ ≤ (∑ k, (2 * |C k| + (Lp k : ℝ) * (|Cs| + 1))) * (K * T) :=
        mul_le_mul_of_nonneg_right (Finset.single_le_sum
          (f := fun k => 2 * |C k| + (Lp k : ℝ) * (|Cs| + 1))
          (fun _ _ => by positivity) (Finset.mem_univ k)) hKT
    _ = _ := by ring

end GaugeAnalysis

end
