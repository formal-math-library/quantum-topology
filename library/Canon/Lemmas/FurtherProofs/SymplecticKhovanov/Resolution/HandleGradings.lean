/-
Gradings of handles over resolutions.
-/
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Edges
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Ends
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.HandlePhases

/-!
# Gradings of handles

A handle over a resolution has a grading that restricts to a given one over the origins of the
planes if this is at the poles nearly that of the resolution, up to a constant.  Then the same is
true for
the gradings of the ends.

## Main results

* `SymplecticKhovanov.eventually_exists_isTraceGrading_handleSet`: the gradings.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function KhovanovStudies.SymplecticKhovanov Matrix
open Module Polynomial FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff Matrix.Norms.Frobenius Topology

noncomputable section

namespace SymplecticKhovanov

/-- The curve over the poles near the origin and far out. -/
theorem IsHandle.exists_polePlane {η : ℝ} {H : Handle} (h : IsHandle η H) :
    (∀ b, H.polePlane b 0 = 0 ∧ H.poleAngle b 0 = 1 / 4) ∧ ∃ R > 0, ∀ s, R ≤ s → ∀ b : Bool,
      H.polePlane b s = (if b then ((2 * s : ℝ) : ℂ) else (2 * s : ℝ) * Complex.I) ∧
        H.poleAngle b s = if b then 0 else 1 / 2 := by
  constructor
  · obtain ⟨ρ, hρ, h1⟩ := h.exists_inner
    have h2 : H.spread =ᶠ[𝓝 0] fun _ => 0 := by
      filter_upwards [Metric.closedBall_mem_nhds 0 hρ] with s hs
      exact (h1 s (by simpa using hs)).1
    intro b
    rw [Handle.polePlane, Handle.poleAngle, h2.deriv_eq, h2.self_of_nhds]
    simp
  · obtain ⟨R, hR, h1⟩ := h.exists_outer
    refine ⟨R + 1, by linarith, fun s hs b => ?_⟩
    have h2 : H.spread =ᶠ[𝓝 s] fun s => s := by
      filter_upwards [lt_mem_nhds (show R < s by linarith)] with t ht
      exact (h1 t (ht.le.trans (le_abs_self t))).1
    rw [Handle.polePlane, Handle.poleAngle, h2.deriv_eq, h2.self_of_nhds, deriv_id'']
    constructor
    · cases b
      · simp only [Bool.false_eq_true, if_false, one_mul]
        push_cast
        linear_combination (s : ℂ) * Complex.I_sq
      · simp only [if_true]
        push_cast
        linear_combination -(s : ℂ) * Complex.I_sq
    · have h3 := Real.pi_pos.ne'
      cases b
      · simp only [Bool.false_eq_true, if_false, one_mul, Real.arctan_one]
        field_simp
        norm_num
      · simp only [if_true, mul_one, Real.arctan_neg, Real.arctan_one]
        field_simp
        norm_num

variable {n N : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)} (hn : 1 ≤ n) (hc : Injective c)
  (hk : c k = 0)
include hn hc hk

/-- The gradings of a handle at the poles, up to a whole number for each axis. -/
theorem eventually_exists_int_grading {V : Set (PlaneSpace (Slice n) N)}
    {θ : PlaneSpace (Slice n) N → ℝ}
    (h : IsGradedLagrangian (overPlanes (fibre n c) N) (planeVolume N (fibreVolume n)) V θ)
    (hb : Bornology.IsBounded (WithLp.fst '' V)) [PathConnectedSpace V] {α : ℝ}
    (hα : Circle.exp (2 * Real.pi * α) = productPhase n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {H}, IsHandle η H → ∀ {ε : Bool} {c' : Fin (2 * (n + 1)) → ℂ},
      Injective c' → ∀ {W : Set (PlaneSpace (Slice (n + 1)) (N + 1))},
      W = handleSet ε η H (strandProjection c k) (strandChart c k) V →
      W ⊆ overPlanes (fibre (n + 1) c') (N + 1) →
      HigherBord.IsSubmanifold (2 * (n + 1) + (N + 1)) W →
      ∀ {θ₀}, IsGrading (planeVolume (N + 1) (fibreVolume (n + 1))) W θ₀ → ∀ b : Bool, ∃ m : ℤ,
        ∀ p ∈ V, ∀ s, |θ₀ (snocPoint (arcPole c k (-η ^ 2) (if b == ε then η else -η) p.fst, p.snd,
          H.polePlane b s)) - (θ p + α + H.poleAngle b s) - m| ≤ δ := by
  obtain ⟨hV, hVm, -, -, hθ⟩ := h
  filter_upwards [eventually_phase_handleSet hn hc hk hV hVm hb hδ]
    with η H' H hH ε c' hc' W hW hWY hWm θ₀ hθ₀ b
  obtain ⟨w, hw⟩ : ∃ w : PlaneSpace (Slice n) N × ℝ → PlaneSpace (Slice (n + 1)) (N + 1), w =
    fun x => snocPoint (arcPole c k (-η ^ 2) (if b == ε then η else -η) x.1.fst, x.1.snd,
      H.polePlane b x.2) := ⟨_, rfl⟩
  have h1 := fun p hp s => H' hH hc' hW hWY p hp b s (congrFun hw (p, s))
  -- the difference is near a whole number
  have h2 : ∀ x : V × ℝ, ∃ m : ℤ,
      |θ₀ (w (x.1, x.2)) - (θ x.1 + α + H.poleAngle b x.2) - m| ≤ δ := fun ⟨⟨p, hp⟩, s⟩ => by
    obtain ⟨hwW, h2⟩ := h1 p hp s
    obtain ⟨τ, hτ, h3⟩ := h2 (finrank_tangent_of_isSubmanifold hWm hwW) (hθ.2 p hp)
    have h4 := phase_unique (hθ₀.2 _ hwW) h3
    rw [← hα, ← Circle.exp_add, ← Circle.exp_add] at h4
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
    refine ⟨m, ?_⟩
    rwa [show θ₀ (w (p, s)) - (θ p + α + H.poleAngle b s) - m = τ from
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)]
  have h3 : Continuous (arcPole c k (-η ^ 2) (if b == ε then η else -η)) := by
    rw [funext (arcPole_sideArc (b == ε) η)]
    have h3 : Continuous (strandProjection c k) := contDiff_strandProjection.continuous
    exact contDiff_strandChart.continuous.comp (by fun_prop)
  have h4 : Continuous (H.polePlane b) := by
    have h4 := hH.contDiff_spread.continuous
    unfold Handle.polePlane
    fun_prop
  have h5 : Continuous (H.poleAngle b) := by
    have h5 := hH.contDiff_spread.continuous_deriv (by simp)
    unfold Handle.poleAngle
    exact continuous_const.add ((Real.continuous_arctan.comp (continuous_const.mul h5)).div_const _)
  have h6 : Continuous w := by
    rw [hw]
    exact snocPoint.continuous.comp (by fun_prop)
  have h7 : Continuous fun x : V × ℝ => θ₀ (w (x.1, x.2)) := by
    have h7 := continuousOn_iff_continuous_domRestrict.1 hθ₀.1
    exact h7.comp (f := fun x : V × ℝ => ⟨w (x.1, x.2), (h1 x.1 x.1.2 x.2).1⟩)
      ((h6.comp (by fun_prop)).subtype_mk _)
  have h8 : Continuous fun x : V × ℝ => θ x.1 :=
    (continuousOn_iff_continuous_domRestrict.1 hθ.1).comp continuous_fst
  obtain ⟨m, hm⟩ := exists_int_forall_abs_le (h7.sub ((h8.add continuous_const).add
    (h5.comp continuous_snd))) hδ' h2
  refine ⟨m, fun p hp s => ?_⟩
  have h9 := hm (⟨p, hp⟩, s)
  rwa [hw] at h9

/-- **The gradings of handles.**  The part over the origins of the planes has the given grading. -/
theorem eventually_exists_isTraceGrading_handleSet {K : Set (Slice n)} {a : Slice n → ℝ}
    {L : (Fin N → Bool) → Set (Slice n)} {b : (Fin N → Bool) → Slice n → ℝ}
    {V : Set (PlaneSpace (Slice n) N)} {θ : PlaneSpace (Slice n) N → ℝ} {r : ℝ}
    (h : IsResolution (fibre n c) (fibreVolume n) K a L b V θ r) (hK : K.Nonempty) {α : ℝ}
    (hα : Circle.exp (2 * Real.pi * α) = productPhase n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 4) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {H}, IsHandle η H → ∀ {ε : Bool} {c' : Fin (2 * (n + 1)) → ℂ},
      Injective c' → ∀ {W : Set (PlaneSpace (Slice (n + 1)) (N + 1))},
      W = handleSet ε η H (strandProjection c k) (strandChart c k) V →
      W ⊆ overPlanes (fibre (n + 1) c') (N + 1) → ∀ {Φ : Slice (n + 1) → ℝ},
      IsPotentialFamily (fibreEquation (n + 1)) (fun _ : ℝ => c') (Icc 0 1) 1 (fun _ => Φ) →
      ∀ {N₁ : ℝ}, 0 < N₁ → IsExactFor (fun q => Φ q.fst + N₁ * (‖q.snd‖ ^ 2 / 4)) W →
      ∀ {K' L' r'}, IsTrace (2 * (n + 1)) K' L' W r' → HigherBord.IsSubmanifold (2 * (n + 1)) K' →
      IsPreconnected K' → (∀ S, HigherBord.IsSubmanifold (2 * (n + 1)) (L' S)) →
      ∀ {a'}, IsGrading (fibreVolume (n + 1)) K' a' → (∀ Q ∈ K, ∀ x : ℝ, x = η ∨ x = -η →
        |a' (arcPole c k (-η ^ 2) x Q) - (a Q + α)| ≤ δ) →
      ∃ r' θ' b', IsTrace (2 * (n + 1)) K' L' W r' ∧
        IsGrading (planeVolume (N + 1) (fibreVolume (n + 1))) W θ' ∧
        IsTraceGrading K' a' L' b' θ' r' ∧ ∀ S, IsGrading (fibreVolume (n + 1)) (L' S) (b' S) ∧
          ∀ Q ∈ L fun l => S l.castSucc,
            |b' S (arcPole c k (-η ^ 2) (if S (Fin.last N) == ε then η else -η) Q) -
              (b (fun l => S l.castSucc) Q + α)| ≤ δ := by
  have := h.simplyConnected
  filter_upwards [eventually_exists_int_grading hn hc hk h.isGradedLagrangian h.isBounded hα hδ
    (by linarith)] with η hη H hH ε c' hc' W hW hWY Φ hΦ N₁ hN₁ he K' L' r' hT hK' hK'c hL' a' ha'
      haa
  obtain ⟨θ₀, hθ₀⟩ := hT.exists_isGrading (by omega) hc' hWY hΦ hN₁ he
  choose m hm using hη hH hc' hW hWY hT.isSubmanifold hθ₀
  obtain ⟨h0, R, hR, h1⟩ := hH.exists_polePlane
  -- the gradings over the origins
  have h2 (b : Bool) (Q) (hQ : Q ∈ K) : |θ₀ (planePoint (arcPole c k (-η ^ 2)
      (if b == ε then η else -η) Q) 0) - (N + 1 : ℕ) / 4 - (a Q + α) - m b| ≤ δ := by
    have h2 := hm b _ ((h.mem_zero_iff Q).2 hQ) 0
    rw [(h0 b).1, (h0 b).2] at h2
    have h3 : snocPoint (arcPole c k (-η ^ 2) (if b == ε then η else -η) (planePoint Q 0 :
        PlaneSpace (Slice n) N).fst, (planePoint Q 0 : PlaneSpace (Slice n) N).snd, 0) =
          planePoint (arcPole c k (-η ^ 2) (if b == ε then η else -η) Q) 0 :=
      snocPoint_eq_planePoint_iff.2 ⟨rfl, fun _ => rfl, rfl⟩
    rw [h3] at h2
    refine (congrArg abs ?_).trans_le h2
    rw [h.grading_zero Q hQ]
    push_cast
    ring
  have h3 (b : Bool) (Q) (hQ : Q ∈ K) : arcPole c k (-η ^ 2) (if b == ε then η else -η) Q ∈ K' := by
    have h3 := hH.snocPoint_mem_handleSet (ε := ε) (Ψ := strandChart c k) (fun p hp =>
      strandProjection_spec hn hc hk (h.isGradedLagrangian.1 hp)) ((h.mem_zero_iff Q).2 hQ) b 0
    rw [← hW, (h0 b).1] at h3
    refine (hT.mem_zero_iff _).1 ?_
    rw [arcPole_sideArc]
    refine (congrArg (· ∈ W) ?_).mp h3
    exact snocPoint_eq_planePoint_iff.2 ⟨rfl, fun _ => rfl, rfl⟩
  have h4 (b : Bool) (Q) (hQ : Q ∈ K) : |a' (arcPole c k (-η ^ 2) (if b == ε then η else -η) Q) -
      (a Q + α)| ≤ δ := by
    have h4 := haa Q hQ (if b == ε then η else -η) (by split_ifs <;> simp)
    rwa [apply_ite Complex.ofReal, Complex.ofReal_neg] at h4
  have h5 := isGrading_add_intCast hθ₀ (-m false)
  obtain ⟨Q₀, hQ₀⟩ := hK
  have h6 : EqOn a' _ K' := eqOn_of_isGrading ha' (hT.isGrading_zero h5 hK') hK'c (h3 false Q₀ hQ₀)
    (by
      have e1 := abs_le.1 (h2 false Q₀ hQ₀)
      have e2 := abs_le.1 (h4 false Q₀ hQ₀)
      rw [abs_lt]
      push_cast at e1 e2 ⊢
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2])
  have h7 (b : Bool) : m b = m false := by
    have e1 := abs_le.1 (h2 b Q₀ hQ₀)
    have e2 := abs_le.1 (h4 b Q₀ hQ₀)
    rw [h6 (h3 b Q₀ hQ₀)] at e2
    push_cast at e1 e2
    have e3 : |((m b - m false : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [abs_lt]
      constructor <;> linarith [e1.1, e1.2, e2.1, e2.2]
    rw [← Int.cast_abs] at e3
    exact sub_eq_zero.1 (Int.abs_lt_one_iff.1 (by exact_mod_cast e3))
  -- far out
  have h8 : r ≤ max (max r r') (2 * R) := (le_max_left r r').trans (le_max_left _ _)
  have h9 : r' ≤ max (max r r') (2 * R) := (le_max_right r r').trans (le_max_left _ _)
  have h10 : 2 * R ≤ max (max r r') (2 * R) := le_max_right _ _
  generalize max (max r r') (2 * R) = ρ at h8 h9 h10
  have hT' := hT.mono h9
  have h' := h.mono h8
  refine ⟨ρ, _, _, hT', h5, ⟨h6, fun _ _ _ => rfl⟩, fun S => ⟨hT'.isGrading_corner h5 (hL' S),
    fun Q hQ => ?_⟩⟩
  have h11 := hm (S (Fin.last N)) _ ((h'.mem_corner_iff _ Q).2 hQ) (ρ / 2)
  rw [show (planePoint Q (corner ρ fun l => S l.castSucc) : PlaneSpace (Slice n) N).fst = Q
    from rfl] at h11
  obtain ⟨e1, e2⟩ := h1 (ρ / 2) (by linarith) (S (Fin.last N))
  rw [snocPoint_eq_planePoint_iff (ζ := corner ρ S) |>.2 ⟨rfl, fun _ => rfl, by
    rw [e1, mul_div_cancel₀ ρ two_ne_zero]
    rfl⟩, e2, h7] at h11
  refine (congrArg abs ?_).trans_le h11
  rw [h'.grading_corner _ Q hQ, Fin.sum_univ_castSucc]
  push_cast
  ring

end SymplecticKhovanov
