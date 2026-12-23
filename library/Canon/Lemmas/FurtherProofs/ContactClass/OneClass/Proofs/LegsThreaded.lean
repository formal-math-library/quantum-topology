/-
Loops with clear legs are isotopic to loops that are threaded through the open book.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.InitialKnot
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.RoseNodes
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.RoseIsotopy
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ThreadedRose
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RoseArcs
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RoseJunctions
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.RoseLegs

/-!
# Loops with clear legs are threaded

Loops at a point of a page with clear legs are joined to a rose, which is parked and then threaded
by a displacement of the binding.  All this is an isotopy that rests near the point and carries the
directions in which the pages turn to a forward field.  It also rests near a closed set `G` in the
page, such as further loops, that the legs miss.  The root and the crossings of the threaded loops
stay away from a closed set that the legs near the point miss.

## Main results

* `FurtherProofs.ContactClass.IsLoopLegs.exists_isThreadedLoops`: the threaded loops.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- **Far from the nodes** the phase is the one between the nodes. -/
theorem IsNodes.phase_eq_of_forall_lt {t Θ W : ℝ → ℝ} {Z : Set ℝ} {m : ℕ} {b ρ : ℤ → ℝ}
    (hN : IsNodes t Z m b ρ Θ W) {z ϱ : ℝ} (hϱ : 0 < ϱ)
    (hz : ∀ x, |x - z| < ϱ → ∀ k, 5 * ρ k < |x - b k|) :
    ∃ k, z ∈ Ioo (b k) (b (k + 1)) ∧ ∀ x, |x - z| < ϱ → Θ x = Θ (b k + ρ k) := by
  obtain ⟨h1, h2⟩ := hN.mem_Ico z
  set k := nodeIndex b ρ z
  have hk := hN.radius_pos k
  have hk' := hN.radius_pos (k + 1)
  have h3 : b k + 5 * ρ k < z := by
    rcases lt_abs.1 (hz z (by simpa using hϱ) k) with h | h <;> linarith
  refine ⟨k, ⟨by linarith, by linarith⟩, fun x hx => hN.phase_eq_of_mem (k := k) ⟨?_, ?_⟩
    ⟨by linarith, by linarith [hN.lt k]⟩⟩
  · by_contra hcon
    have h4 := hz (b k + 5 * ρ k) (by
      rw [abs_sub_comm, abs_lt]
      constructor <;> linarith [(abs_lt.1 hx).1]) k
    rw [add_sub_cancel_left, abs_of_pos (by linarith)] at h4
    exact lt_irrefl _ h4
  · by_contra hcon
    have h4 := hz (b (k + 1) - 5 * ρ (k + 1)) (by
      rw [abs_lt]
      constructor <;> linarith [(abs_lt.1 hx).2]) (k + 1)
    rw [sub_sub_cancel_left, abs_neg, abs_of_pos (by linarith)] at h4
    exact lt_irrefl _ h4

/-- Points of the closed tubes near a closed set are not in a disjoint closed set. -/
theorem exists_pos_forall_mem_notMem {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] {n : ℕ}
    {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L) {C E : Set M} (hC : IsClosed C) (hE : IsClosed E)
    (hCE : Disjoint C E) : ∃ η > 0, ∀ i (y : ℝ) (w w' : ℂ), ‖w‖ ≤ 1 → ‖w' - w‖ < η →
      T i (y, w) ∈ C → T i (y, w') ∉ E := by
  have h1 : ∀ᶠ v in 𝓝 (0 : ℂ), ∀ i, ∀ p ∈ Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall (0 : ℂ) 1 ∩
      T i ⁻¹' C, T i (p.1, p.2 + v) ∉ E := by
    refine eventually_all.2 fun i => ((isCompact_Icc.prod (isCompact_closedBall _ _)).inter_right
      (hC.preimage (T.continuous i))).eventually_forall_of_forall_eventually fun p hp => ?_
    have h2 : Continuous fun x : ℂ × ℝ × ℂ => T i (x.2.1, x.2.2 + x.1) := (T.continuous i).comp
      ((continuous_fst.comp continuous_snd).prodMk
        ((continuous_snd.comp continuous_snd).add continuous_fst))
    refine (h2.continuousAt (x := (0, p))).eventually (hE.isOpen_compl.mem_nhds ?_)
    simpa using disjoint_left.1 hCE hp.2
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨η, hη, fun i y w w' hw hw' hC => ?_⟩
  obtain ⟨x, hx, k, rfl⟩ := exists_mem_Ico_add y
  have h3 : ∀ w : ℂ, T i (x + k * (2 * Real.pi), w) = T i (x, w) := fun w =>
    T.apply_eq_iff.2 ⟨rfl, rfl, k, by ring⟩
  rw [h3] at hC ⊢
  have h4 := h2 (by rwa [dist_zero_right]) i (x, w)
    ⟨⟨Ico_subset_Icc_self hx, mem_closedBall_zero_iff.2 hw⟩, hC⟩
  rwa [add_sub_cancel] at h4

/-- Fingers that are parked deep enough. -/
theorem exists_parking_depth {r s₀ η : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hη : 0 < η) :
    ∃ K > 0, s₀ < 7 * K ∧ r * Real.exp (s₀ - 15 * K) < Real.exp (-(10 * K)) ∧
      16 * Real.exp (-(10 * K)) < r * Real.exp (-(8 * K)) ∧ Real.exp (-(10 * K)) < η := by
  have h1 := Real.tendsto_exp_neg_atTop_nhds_zero.comp
    (tendsto_id.const_mul_atTop (show (0 : ℝ) < 10 by norm_num))
  have h2 := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (zero_lt_two' ℝ))
  obtain ⟨K, h3, h4, h5, h6⟩ := ((h1.eventually_lt_const hη).and ((h2.eventually_gt_atTop
    (16 / r)).and ((eventually_gt_atTop 0).and (eventually_gt_atTop s₀)))).exists
  refine ⟨K, h5, by linarith, ?_, ?_, h3⟩
  · exact (mul_le_of_le_one_left (Real.exp_pos _).le hr').trans_lt
      (Real.exp_lt_exp.2 (by linarith))
  · rw [comp_apply, id, div_lt_iff₀' hr] at h4
    rw [show -(8 * K) = 2 * K + -(10 * K) by ring, Real.exp_add, ← mul_assoc]
    exact mul_lt_mul_of_pos_right h4 (Real.exp_pos _)

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M → M} {j : P → M}
  {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
  {V : (x : M) → TangentSpace (𝓡 3) x} {Φ : ℝ → M → M} {S : Set M} {N : ℕ} {l : ℕ → ℝ}
  {δ r c s₀ : ℝ} {w : M} {κ : Type} {q : κ → ℝ → M} {t : κ → ℝ → ℝ}

/-- **Loops over a page are threaded** by an isotopy that rests near a closed set in the page. -/
theorem IsLoopLegs.exists_isThreadedLoops [T2Space M] [CompactSpace M] [Finite κ] [Nonempty κ]
    (hq : IsLoopLegs π T V Φ w q t N l δ r s₀) (h : IsBookPage o π T H j B lam φ)
    (hΦ : IsLegFlow π T j B lam φ V Φ S r c) (hδ : 0 < δ)
    (hqs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (q k))
    (hqπ : ∀ k u, q k u ∉ (⋃ i, range (L i)) ∧ π (q k u) = -1)
    (hts : ∀ k, ContDiff ℝ ∞ (t k)) (ht : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, |t k u| < 1 / 4)
    (hflat : ∀ k, ∀ᶠ u : ℝ in 𝓝 0, t k u = 0 ∧ t k (1 - u) = 0)
    (hlev : ∀ k, ∃ i ≤ N, ∃ u ∈ Ioo (0 : ℝ) 1, t k u = l i) {C E U : Set M} (hC : IsClosed C)
    (hE : IsClosed E) (hEL : (E ∩ ⋃ i, range (L i)).Finite) (hCE : Disjoint C E)
    (hUC : ∀ x ∈ U, ∀ s, 0 ≤ s → Φ s x ∈ C)
    (hU : ∀ k, ∃ x ∈ Ioo (0 : ℝ) 1, ∃ x' ∈ Ioo x 1, (∀ u ∈ Icc 0 x ∪ Icc x' 1, q k u ∈ U) ∧
      ∀ i < N, (0 : ℝ) ∈ Icc (l i - δ) (l (i + 1) + δ) →
        t k x ∉ Icc (l i - δ) (l (i + 1) + δ) ∧ t k x' ∉ Icc (l i - δ) (l (i + 1) + δ))
    {v : (x : M) → TangentSpace (𝓡 3) x} (hv : ∀ x, IsMIntegralCurve (fun s => H s x) v) {G : Set M}
    (hG : IsClosed G) (hGπ : ∀ y ∈ G, π y = -1) (hGT : ∀ i p, T i p ∈ G → r < ‖p.2‖)
    (hGL : ∀ i < N, (0 : ℝ) ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
      t k u ∈ Icc (l i - δ) (l (i + 1) + δ) → ∀ s, 0 ≤ s → (s ≠ 0 → ∃ m ≤ N, |t k u - l m| ≤ δ) →
        Φ s (q k u) ∈ G → u = 0 ∨ u = 1) :
    ∃ (Ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (a b : κ → ℝ) (θ : M → ℝ) (Z : Finset ℤ) (g : ℤ → ℝ → M)
      (τ : ℤ → ℝ) (X : (x : M) → TangentSpace (𝓡 3) x),
      Manifold.IsCompactlySupportedIsotopy (𝓡 3) Ψ ∧ (∀ᶠ y in 𝓝ˢ G, ∀ s, Ψ s y = y) ∧
      (∀ s, Ψ s w = w) ∧
      IsThreadedLoops (⋃ i, range (L i)) π v w (fun k u => Ψ 1 (H (t k u) (q k u))) a b θ Z g τ ∧
      IsForward o (⋃ i, range (L i)) π (⋃ k, (fun u => Ψ 1 (H (t k u) (q k u))) '' Icc 0 1) θ X ∧
      (∀ x ∉ T.closedTube, X x = v x) ∧
      (∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
        mfderiv (𝓡 3) (𝓡 3) (Ψ 1) (H (t k u) (q k u)) (v (H (t k u) (q k u))) =
          (show Space3 from X (Ψ 1 (H (t k u) (q k u))))) ∧
      (∀ k, ∀ u ∈ Icc 0 (a k) ∪ Icc (b k) 1, Ψ 1 (H (t k u) (q k u)) ∉ E) ∧
      ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, Ψ 1 (H (t k u) (q k u)) ∈ (⋃ i, range (L i)) →
        Ψ 1 (H (t k u) (q k u)) ∉ E := by
  have hpi := Real.two_pi_pos
  -- the loops are joined to a rose
  obtain ⟨m₀, ⟨f₀⟩⟩ := Finite.exists_equiv_fin κ
  have : NeZero m₀ := ⟨by
    rintro rfl
    exact (f₀ (Classical.arbitrary κ)).elim0⟩
  have hm₀ : (0 : ℝ) < m₀ := Nat.cast_pos.2 (NeZero.pos m₀)
  let a : ZMod m₀ ≃ κ := (ZMod.finEquiv m₀).symm.toEquiv.trans f₀.symm
  obtain ⟨σ, hσ, hσ'⟩ : ∃ σ : ℝ, (0 < σ ∧ σ ≤ 1 / 2) ∧
      ∀ k, ∀ u ∈ Ico 0 σ, t k u = 0 ∧ t k (1 - u) = 0 := by
    obtain ⟨σ, hσ, h1⟩ := Metric.eventually_nhds_iff.1 (eventually_all.2 hflat)
    refine ⟨min σ (1 / 2), ⟨by positivity, min_le_right _ _⟩, fun k u hu => h1 ?_ k⟩
    rw [dist_zero_right, Real.norm_of_nonneg hu.1]
    exact hu.2.trans_le (min_le_left _ _)
  have hr₀ : 0 < σ / 4 := by linarith
  have hr₀' : σ / 4 ≤ 1 / 2 := by linarith
  have hL := hq.isLegSystem_rose a hr₀ hr₀'
  set Q := rose (σ / 4) fun i => q (a i) with hQ
  set τ := rose (σ / 4) fun i => t (a i) with hτ
  -- near the junctions it lies in the page
  have hflat' : ∀ (i : ℤ) (x : ℝ), |x - 2 * Real.pi * i / m₀| < 2 * Real.pi / m₀ * σ → τ x = 0 :=
    fun i x hx => rose_eq_of_abs_sub_lt hr₀ hσ.2 hr₀' (fun i => hσ' (a i)) (k := i) (by
      have h1 : m₀ * x / (2 * Real.pi) - i = (x - 2 * Real.pi * i / m₀) / (2 * Real.pi / m₀) := by
        field_simp
      rwa [h1, abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi / m₀),
        div_lt_iff₀' (by positivity)])
  set ϱ := 2 * Real.pi / m₀ * σ with hϱ
  have hϱ0 : 0 < ϱ := mul_pos (by positivity) hσ.1
  have hlev' : ∀ i : ℤ, ∃ u ∈ Ioo (2 * Real.pi * i / m₀) (2 * Real.pi * (i + 1) / m₀),
      ∃ k ≤ N, τ u = l k := fun i => by
    obtain ⟨k, hk, u, hu, hku⟩ := hlev (a i)
    obtain ⟨y, hy, rfl⟩ := exists_restTime_eq hr₀ hr₀' (Ioo_subset_Icc_self hu)
    have hy0 : 0 < y := hy.1.lt_of_ne fun h0 => hu.1.ne' (by
      rw [← h0, restTime_eq_zero hr₀ hr₀' (half_pos hr₀).le])
    have hy1 : y < 1 := hy.2.lt_of_ne fun h0 => hu.2.ne (by
      rw [h0, restTime_eq_one hr₀ hr₀' (by linarith)])
    refine ⟨2 * Real.pi * (i + y) / m₀, ⟨by gcongr; linarith, by gcongr⟩, k, hk,
      (rose_apply hr₀ hr₀' (fun i => (hq.height_ends (a i)).1) (fun i => (hq.height_ends (a i)).2)
        i hy).trans hku⟩
  -- the nodes and the feet
  obtain ⟨m, b, ρ, Θ, hN, hslab, hfeet, hzoneE, harc, hnode, hΘ⟩ := exists_isNodes_rose
    hL.contDiff_height hL.height_add hδ hL.lt hL.height_mem hL.deriv_ne_zero (d := m₀)
    (fun i => hflat' i _ (by rwa [sub_self, abs_zero])) hq.lt_abs hlev' (f := legFoot T Φ Q s₀)
    (fun i hi u hu => hL.continuousAt_legFoot hΦ hi hu)
    (fun u => congrArg (fun x => T.fibrePush (fun _ _ _ => 0) (Φ s₀ x)) (hL.periodic u))
    (fun i hi u u' hu hu' => hL.eq_of_legFoot_eq hΦ hi hu hu') hEL
  obtain ⟨ι, G, R, ψ, hF⟩ := exists_isFeet hL hδ hN fun k k' u u' hu hu' i e w w' h1 h2 =>
    hfeet k k' u u' hu hu' (by rw [legFoot_eq h1, legFoot_eq h2])
  obtain ⟨Ξ, hΞ⟩ := hL.exists_one_lt
  obtain ⟨η, hη, hηE⟩ := exists_pos_forall_mem_notMem T hC hE hCE
  obtain ⟨K, hK0, hK1, hK2, hK3, hK4⟩ :=
    exists_parking_depth (s₀ := s₀) hΦ.radius_pos hΦ.radius_le hη
  set ε := Real.exp (-(10 * K)) with hε
  have hε0 : 0 < ε := Real.exp_pos _
  -- the displacement of the binding and the bent field
  obtain ⟨f, β, hf, hfi, hf0, hf1, hfT⟩ :=
    exists_displacement_isotopy T hF.contDiff_phase hF.phase_add hε0
  obtain ⟨v', hv', hHv, hvT, hbent⟩ := exists_bentField h
  obtain rfl : v' = v := funext fun x => by
    have h1 := congrArg (fun A : ℝ →L[ℝ] Space3 => A 1)
      ((hHv x 0).mfderiv.symm.trans (hv x 0).mfderiv)
    have h2 : ∀ {y : M}, y = x →
        (1 : ℝ) • (show Space3 from v' y) = (1 : ℝ) • (show Space3 from v y) → v' x = v x := by
      rintro _ rfl h
      rwa [one_smul, one_smul] at h
    exact h2 (h.turn_zero x) h1
  obtain ⟨χ, hχ, hχ0, hχε, hχε', hχψ⟩ := exists_bump hF.contDiff_phase hF.phase_add hε0
  have hε2 : ε ≤ 1 / 2 := by
    have h1 := mul_le_mul hΦ.radius_le (Real.exp_le_one_iff.2 (by linarith : -(8 * K) ≤ 0))
      (Real.exp_pos _).le zero_le_one
    linarith
  obtain ⟨X, hX, hXT, hXv⟩ := hbent χ hχ fun w hw => hχε' w (hε2.trans hw)
  -- near the junctions nothing moves
  have hoff : ∀ (i : ℤ) (x : ℝ), |x - 2 * Real.pi * i / m₀| < ϱ → ∀ k, 5 * ρ k < |x - b k| :=
    fun i x hx k => by
    by_contra hcon
    obtain ⟨j, hj, h1⟩ := hN.mem k x (not_lt.1 hcon)
    rw [hflat' i x hx, zero_sub, abs_neg] at h1
    exact (hq.lt_abs j hj).not_ge h1
  have ht' : ∀ u, |τ u| < 1 / 4 := fun u => ht _ _ (restTime_mem hr₀ hr₀' _)
  obtain ⟨Ψ, hΨ, hΨG, hΨw, hΨΓ⟩ := hL.exists_isotopy h hΦ ht' hN hslab hF hf hfi hf0 hf1 hfT hK0 hK1
    hK2 hK3 hΞ hHv hX hXT hXv hχ0 hχε hχε' hχψ (Z := range fun i : ℤ => 2 * Real.pi * i / m₀) hϱ0
    ⟨0, by simp⟩ ⟨m₀, by simp [hm₀.ne']⟩ (fun x hx => by
      obtain ⟨i, hi⟩ := exists_abs_sub_le_of_mem_restSet hx
      refine ⟨_, ⟨i, rfl⟩, ?_⟩
      have h1 : x - 2 * Real.pi * i / m₀ =
          2 * Real.pi / m₀ * (m₀ * x / (2 * Real.pi) - i) := by
        field_simp
      have h2 : 0 < 2 * Real.pi / m₀ := by positivity
      rw [h1, abs_mul, abs_of_pos h2]
      nlinarith) (by
      rintro _ ⟨i, rfl⟩ x hx
      obtain ⟨k, hk, h1⟩ := hN.phase_eq_of_forall_lt hϱ0 (hoff i)
      exact ⟨hflat' i x hx, (h1 x hx).trans ((hΘ k).2 ⟨i, hk⟩), hoff i x hx⟩) hG hGπ hGT
    fun i hi h0 x hx s hs hs' h1 => (restTime_eq_zero_or_one_iff hr₀ hr₀').1
      (hGL i hi h0 _ _ (restTime_mem hr₀ hr₀' _) hx s hs hs' h1)
  -- the rose of the moved loops is fingered
  have hpt : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, ∃ x ∈ Icc 0 (2 * Real.pi), Q x = q k u ∧ τ x = t k u :=
    fun k u hu => by
    obtain ⟨x, hx, h1⟩ := exists_rose_eq hr₀ hr₀' (a.symm k) hu
    have h2 := h1 (F := fun i => q (a i)) (fun i => hq.apply_zero (a i)) fun i => hq.apply_one (a i)
    have h3 := h1 (F := fun i => t (a i)) (fun i => (hq.height_ends (a i)).1)
      fun i => (hq.height_ends (a i)).2
    rw [a.apply_symm_apply] at h2 h3
    exact ⟨x, hx, h2, h3⟩
  let γ : κ → ℝ → M := fun k u => Ψ 1 (H (t k u) (q k u))
  have hγ : ∀ x, rose (σ / 4) (fun i => γ (a i)) x =
      f 1 (parkedCurve H Φ Q τ Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)) := fun x => by
    obtain ⟨y, hy, k, rfl⟩ := exists_mem_Ico_add x
    have h1 : Periodic (rose (σ / 4) fun i => γ (a i)) (2 * Real.pi) := rose_add
    have h2 : Periodic (fun x => f 1 (parkedCurve H Φ Q τ Θ (fun _ => 0) b ρ K Ξ 1 (x, 0)))
        (2 * Real.pi) := fun x =>
      congrArg (f 1) (parkedCurve_add hL.periodic hL.height_add hN 1 x 0)
    exact (h1.int_mul k y).trans ((hΨΓ y (Ico_subset_Icc_self hy)).1.trans (h2.int_mul k y).symm)
  obtain ⟨p₀, p₁, hfin, hp⟩ := exists_isFingered h hΦ hL hN hF hf1 hK0 hK1 hK2 hK3 hγ
  have hQw : Q 0 = w := rose_eq_of_mem_restSet hr₀ hr₀' (fun i => hq.apply_zero (a i))
    (fun i => hq.apply_one (a i)) (Or.inl (by simpa using (half_pos hr₀).le))
  rw [hQw] at hΨw
  have hγs : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (γ k) := fun k =>
    (Ψ 1).contMDiff.comp (h.contMDiff_turn.comp ((hts k).contMDiff.prodMk (hqs k)))
  have hγ' : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (γ k) u ≠ 0 := fun k u hu h0 => by
    have h1 : HasFDerivAt (fun u : ℝ => (t k u, (0 : ℝ), u)) _ u :=
      ((hts k).differentiable (by simp) u).hasFDerivAt.prodMk
        ((hasFDerivAt_const (0 : ℝ) u).prodMk (hasFDerivAt_id u))
    have h2 := (HasMFDerivAt.comp u ((hΦ.contMDiff_legMap h (hqs k)).mdifferentiableAt
      (by simp)).hasMFDerivAt h1.hasMFDerivAt).mfderiv
    have h3 : legMap H Φ (q k) ∘ (fun u => (t k u, 0, u)) = (Ψ 1).symm ∘ γ k := funext fun u => by
      simp [legMap, hΦ.zero, γ]
    rw [h3, mfderiv_comp u ((Ψ 1).symm.contMDiff.mdifferentiable (by simp) _)
      ((hγs k).mdifferentiable (by simp) u), h0] at h2
    have h4 := congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) h2
    obtain ⟨-, h5⟩ := hΦ.eq_zero_of_mfderiv_eq_zero h (hqs k) (hqπ k) (h4.symm.trans (map_zero
      (show Space3 →L[ℝ] Space3 from mfderiv (𝓡 3) (𝓡 3) (Ψ 1).symm (γ k u))))
    have h6 : (1 : ℝ) • (show Space3 from mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (q k) u (1 : ℝ)) +
        (0 : ℝ) • (show Space3 from V (q k u)) = 0 := h5
    rw [one_smul, zero_smul, add_zero] at h6
    exact hq.mfderiv_ne_zero k u hu (ContinuousLinearMap.ext_ring h6)
  have hinj : ∀ k l, ∀ u ∈ Ioo (0 : ℝ) 1, ∀ u' ∈ Icc (0 : ℝ) 1, γ k u = γ l u' → k = l ∧ u = u' :=
    fun k l u hu u' hu' h1 => by
    obtain ⟨z, -, h2, h3⟩ := hpt k u (Ioo_subset_Icc_self hu)
    obtain ⟨z', -, h2', h3'⟩ := hpt l u' hu'
    have h4 : legMap H Φ Q (τ z, 0, z) = legMap H Φ Q (τ z', 0, z') := by
      rw [legMap, legMap, hΦ.zero, hΦ.zero, h2, h3, h2', h3']
      exact (Ψ 1).injective h1
    obtain ⟨h5, h6⟩ := hΦ.flow_eq_of_legMap_eq h hL.page (ht' z) (ht' z') h4
    dsimp only at h5 h6
    obtain ⟨i, hi, h7, h8⟩ :=
      hslab z z' z z' (Or.inl rfl) (Or.inl rfl) 0 (by simp) (by simpa using h5)
    rw [h3] at h7
    rw [h3'] at h8
    rw [h2, h2'] at h6
    obtain ⟨-, h9 | ⟨h9, -⟩⟩ := hq.clear i hi k l u (Ioo_subset_Icc_self hu) u' hu' _ h7 h8
      (sub_self (0 : ℝ)).ge (fun h => absurd (sub_self 0) h) h6
    · exact h9
    · exact absurd h9 (not_or.2 ⟨hu.1.ne', hu.2.ne⟩)
  have hγ0 : ∀ k, γ k 0 = w := fun k => by
    simp [γ, (hq.height_ends k).1, hq.apply_zero, h.turn_zero, hΨw]
  have hγ1 : ∀ k, γ k 1 = w := fun k => by
    simp [γ, (hq.height_ends k).2, hq.apply_one, h.turn_zero, hΨw]
  have hjunction : ∀ (i : ℤ) k, 5 * ρ k < |2 * Real.pi * i / m₀ - b k| := fun i =>
    hoff i _ (by rwa [sub_self, abs_zero])
  have hw : w ∉ (⋃ i, range (L i)) ∧ π w = -1 := hQw ▸ hL.page 0
  obtain ⟨a', b', θ, Z, g, hthr, hroot, hfor⟩ := hfin.exists_isThreadedLoops h.isOpenBook
    h.preservesOrientation h.angle_tube hv' hvT hγs hγ' hγ0 hγ1 hinj hw a hr₀ hr₀' (fun i => by
      obtain ⟨k, hk⟩ := hnode i
      refine ⟨k, ?_, by linarith [(hp k).1.2, hk.2, hN.radius_pos k]⟩
      have h1 := hjunction i k
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hk.1)] at h1
      linarith [(hp k).1.1, hN.radius_pos k]) fun k hk => by
      obtain ⟨i, hi⟩ := (hΘ k).1 hk
      have h1 := hjunction i k
      have h2 := hjunction i (k + 1)
      rw [abs_of_pos (sub_pos.2 hi.1)] at h1
      rw [abs_sub_comm, abs_of_pos (sub_pos.2 hi.2)] at h2
      exact ⟨i, by linarith [(hp k).2.2, hN.radius_pos k],
        by linarith [(hp (k + 1)).1.1, hN.radius_pos (k + 1)]⟩
  -- they stay away from the closed set
  obtain ⟨hoff1, hoff2⟩ := hL.displaced_notMem (Ξ := Ξ) h hΦ hN hf1 hK0 hK1 hK3 (E := E)
    (fun k u hu hE => hzoneE k u hu ⟨hE, by
      obtain ⟨i, hi, hu⟩ := hN.mem k u hu
      obtain ⟨k, x, R, -, -, h1⟩ := hL.exists_eq hi hu
      rw [legFoot_eq h1, T.core k x]
      exact mem_iUnion.2 ⟨k, mem_range_self x⟩⟩) hCE
    fun i y w w' hw hw' => hηE i y w w' hw (hw'.trans_lt hK4)
  refine ⟨Ψ, a', b', θ, Z, g, _, X, hΨ, hΨG, hΨw, hthr,
    hfor hX hXT hXv (hχε 0 (by simpa using hε0)) hχψ, hXv,
    fun k u hu => ?_, fun k u hu => ?_, fun k u hu hB => ?_⟩
  · obtain ⟨x, hx, h1, h2⟩ := hpt k u hu
    rw [← h1, ← h2]
    exact (hΨΓ x hx).2.trans (congrArg (fun y => (show Space3 from X y)) (hΨΓ x hx).1.symm)
  · obtain ⟨i, hi, z, hz, h1⟩ := hroot k u hu
    obtain ⟨i₀, hi₀⟩ := (hΘ i).1 hi
    obtain ⟨s, hs, h2⟩ := harc i
    have h3 : 2 * Real.pi * i₀ / m₀ ∈ Icc (b i - 5 * ρ i) (b (i + 1) + 5 * ρ (i + 1)) :=
      ⟨by linarith [hi₀.1, hN.radius_pos i], by linarith [hi₀.2, hN.radius_pos (i + 1)]⟩
    have h4 := h2 _ h3
    rw [hflat' i₀ _ (by rwa [sub_self, abs_zero])] at h4
    have h5 := hoff2 i hi (fun u hu => hUC _ (rose_mem_of_forall_mem hr₀ hr₀'
      (F := fun i => q (a i)) (t := fun i => t (a i))
      (fun i => ⟨hq.apply_zero _, (hq.height_ends _).1⟩)
      (fun i => ⟨hq.apply_one _, (hq.height_ends _).2⟩) (fun i => by
        obtain ⟨x, hx, x', hx', h5, h6⟩ := hU (a i)
        exact ⟨x, hx, x', hx', h5, (h6 s hs h4).1, (h6 s hs h4).2⟩) h3 h2 hu)) z
      ⟨by linarith [(hp i).2.1, hz.1], by linarith [(hp (i + 1)).1.2, hz.2]⟩
    rw [← hγ z, h1] at h5
    exact h5
  · obtain ⟨x, hx, h1, h2⟩ := hpt k u hu
    rw [← h1, ← h2, (hΨΓ x hx).1] at hB ⊢
    exact hoff1 x hB

end FurtherProofs.ContactClass
