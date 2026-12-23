/-
Gradings of bundles of spheres over segments over resolutions.
-/
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.FloerShift
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.BundleTangents
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.CollisionPhase
import Canon.Lemmas.FurtherProofs.SeidelSmith.Stabilisation.LinkGradings
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.ArcPole
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.PlanesPhase
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.PoleVolume
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.SideSpheres
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.Steps
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.StrandCharts
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Resolution.TraceGradings

/-!
# Gradings of bundles over segments

Three points `-η`, `0`, `η` are close together.  The bundle of spheres over a segment between two of
them over a resolution has a grading that at the poles is nearly that of the resolution, up to a
constant.

## Main results

* `SymplecticKhovanov.exists_int_forall_abs_le`: continuous functions near the integers.
* `SymplecticKhovanov.exists_curve_sideMatrix`: the vertical tangent vectors at the poles.
* `SymplecticKhovanov.eventually_phase_arcPlanes`: the squared phases at the poles.
* `SymplecticKhovanov.eventually_exists_isTraceGrading_arcPlanes`: the gradings.
-/

open EmbeddedKahler FurtherTheory.SymplecticKhovanov Function KhovanovStudies.SymplecticKhovanov Matrix
open Module Polynomial FurtherProofs.SeidelSmith SeidelSmith Set
open scoped ContDiff Matrix.Norms.Frobenius Topology

noncomputable section

namespace SymplecticKhovanov

/-- **The vertical tangent vectors** of the spheres over a segment at their poles. -/
theorem exists_curve_sideMatrix {ε : Bool} {η : ℝ} (hη : 0 < η) {P : Matrix (Fin 2) (Fin 2) ℂ}
    (htr : P.trace = 1) (hdet : P.det = 0) {b : Matrix (Fin 2) (Fin 2) ℂ}
    (hb : P * b * (1 - P) = b) : ∃ m : ℝ → Matrix (Fin 2) (Fin 2) ℂ,
      m 0 = (if ε then -η else η) • (1 - P) ∧
      (∀ t, m t ∈ arcMatrices P (-η ^ 2) 0 (sideArc ε η)) ∧
      HasDerivAt m (b + (if ε then 1 else -1 : ℝ) • blockAdjoint P b) 0 := by
  have h1 : Differentiable ℝ fun u : ℝ => η / 2 * (1 + u) := by fun_prop
  have hq := (sideBlock_pos hη 1).ne'
  obtain ⟨γ, h2, h3, h4⟩ := exists_curve_crossMatrix htr hdet (σ := 1) (.inl rfl) hb
    (a := fun u => -((if ε then 1 else -1) * (η / 2 * (1 + u) : ℝ)))
    (e := fun u => ((η / 2 * (1 + u)) ^ 2 - η ^ 2 : ℝ))
    (q := fun u => (if ε then 1 else Complex.I) * sideBlock η u)
    ((Complex.ofRealCLM.differentiable.comp h1).const_mul _).neg
    (Complex.ofRealCLM.differentiable.comp ((h1.pow 2).sub_const _))
    ((Complex.ofRealCLM.differentiable.comp ((contDiff_sideBlock hη).differentiable
      (by simp))).const_mul _) (mul_ne_zero (by cases ε <;> simp) (Complex.ofReal_ne_zero.2 hq))
  refine ⟨fun t => sideMatrix ε η P (γ t), ?_, fun t => (image_sideMatrix hη htr hdet).subset
    ⟨γ t, mem_sphere_zero_iff_norm.2 (h3 t), rfl⟩, h4.congr_deriv ?_⟩
  · beta_reduce
    rw [h2, sideMatrix, crossMatrix_poleVector htr hdet,
      splitEntry_pole htr hdet (splitPauli_poleVector htr hdet 1), one_add_one_eq_two,
      div_mul_cancel₀ η two_ne_zero, sub_self, Complex.ofReal_zero, zero_smul, add_zero]
    cases ε <;> simp
  · have hq' := Complex.ofReal_ne_zero.2 hq
    congr 1
    cases ε <;> simp [hq']

/-- **Continuous functions near the integers** are near one integer. -/
theorem exists_int_forall_abs_le {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {f : X → ℝ}
    (hf : Continuous f) {δ : ℝ} (hδ : δ < 1 / 2) (h : ∀ x, ∃ m : ℤ, |f x - m| ≤ δ) :
    ∃ m : ℤ, ∀ x, |f x - m| ≤ δ := by
  obtain ⟨x₀⟩ := PathConnectedSpace.nonempty (X := X)
  obtain ⟨m, hm⟩ := h x₀
  refine ⟨m, fun x => ?_⟩
  let γ := PathConnectedSpace.somePath x₀ x
  have h1 := abs_le_of_near_int (g := fun r => f (γ.extend r) - m)
    ((hf.comp γ.continuous_extend).sub continuous_const).continuousOn hδ
    (by rwa [γ.extend_zero]) (fun r _ => ?_) 1 (by simp)
  · rwa [γ.extend_one] at h1
  · obtain ⟨l, hl⟩ := h (γ.extend r)
    exact ⟨l - m, by rwa [Int.cast_sub, sub_sub_sub_cancel_right]⟩

variable {n N : ℕ} {c : Fin (2 * n) → ℂ} {k : Fin (2 * n)}

/-- The poles of the spheres over a segment that are not over zero. -/
theorem arcPole_sideArc (ε : Bool) (η : ℝ) (Q : Slice n) :
    arcPole c k (-η ^ 2) (if ε then η else -η) Q =
      strandChart c k (Q, (if ε then -η else η) • (1 - strandProjection c k Q)) := by
  rw [arcPole]
  cases ε <;> simp

variable (hn : 1 ≤ n) (hc : Injective c) (hk : c k = 0)
include hn hc hk

/-- The poles lie in one fibre. -/
theorem mapsTo_pole_fibre {a : ℝ} {c' : Fin (2 * (n + 1)) → ℂ} {Q₀ : Slice n} (hQ₀ : Q₀ ∈ fibre n c)
    (h : strandChart c k (Q₀, a • (1 - strandProjection c k Q₀)) ∈ fibre (n + 1) c') :
    MapsTo (fun Q => strandChart c k (Q, a • (1 - strandProjection c k Q))) (fibre n c)
      (fibre (n + 1) c') := by
  obtain ⟨μ, hμ⟩ : ∃ μ : Fin (2 * (n + 1)) → ℂ, ∏ l, (X - C (μ l)) =
      (X ^ 3 + C (-(a : ℂ) ^ 2) * X - C 0) * ∏ l ∈ Finset.univ.erase k, (X - C (c l)) := by
    have h1 : (∏ l ∈ Finset.univ.erase k, (X - C (c l))).Monic :=
      monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _
    have h2 : (∏ l ∈ Finset.univ.erase k, (X - C (c l))).natDegree = 2 * n - 1 := by simp
    rw [show (X ^ 3 + C (-(a : ℂ) ^ 2) * X - C 0 : ℂ[X]) = (⟨1, 0, -a ^ 2, 0⟩ : Cubic ℂ).toPoly by
      simp [Cubic.toPoly]]
    refine exists_prod_X_sub_C_eq ((Cubic.monic_of_a_eq_one rfl).mul h1) ?_
    rw [(Cubic.monic_of_a_eq_one rfl).natDegree_mul h1, h2,
      Cubic.natDegree_of_a_ne_zero (one_ne_zero : (1 : ℂ) ≠ 0)]
    omega
  have h1 : ∀ Q ∈ fibre n c,
      strandChart c k (Q, a • (1 - strandProjection c k Q)) ∈ fibre (n + 1) μ := fun Q hQ => by
    obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk hQ
    have hP := mul_self_of_trace_eq_one htr hdet
    refine strandChart_mem_fibre hn hc hk hQ ?_ ?_ hμ
    · rw [Matrix.mul_smul, mul_one_sub_self hP, smul_zero, Matrix.trace_zero, Matrix.mul_smul,
        one_sub_mul_one_sub hP, Matrix.trace_smul, Matrix.trace_sub, htr, Matrix.trace_one,
        Fintype.card_fin, Complex.real_smul]
      push_cast
      ring
    · have h3 := det_smul_add_smul_add htr hdet (a : ℂ) 0 0
      simpa using h3
  intro Q hQ
  have h2 := (mem_fibre_iff_fibreEquation (by omega) _ _).1 (h1 _ hQ₀)
  have h3 := (mem_fibre_iff_fibreEquation (by omega) _ _).1 (h1 _ hQ)
  have h4 := (mem_fibre_iff_fibreEquation (by omega) _ _).1 h
  refine (mem_fibre_iff_fibreEquation (by omega) _ _).2 ?_
  rw [fibreEquation, sub_eq_zero] at h2 h3 h4 ⊢
  exact h3.trans (h2.symm.trans h4)

/-- **The squared phases at the poles.** -/
theorem eventually_phase_arcPlanes {V : Set (PlaneSpace (Slice n) N)}
    (hV : V ⊆ overPlanes (fibre n c) N) (hb : Bornology.IsBounded (WithLp.fst '' V)) {δ : ℝ}
    (hδ : 0 < δ) : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {ε : Bool} {c' : Fin (2 * (n + 1)) → ℂ}, Injective c' →
      ∀ {W : Set (PlaneSpace (Slice (n + 1)) N)}, W = arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V →
      W ⊆ overPlanes (fibre (n + 1) c') N → ∀ p ∈ V, ∀ {w},
      w = planePoint (arcPole c k (-η ^ 2) (if ε then η else -η) p.fst) p.snd →
      w ∈ W ∧ (finrank ℝ (tangent W w) = 2 * (n + 1) + N → ∀ {u : Circle},
        HasSquaredPhase (planeVolume N (fibreVolume n) p) (tangent V p) u → ∃ τ : ℝ, |τ| ≤ δ ∧
          HasSquaredPhase (planeVolume N (fibreVolume (n + 1)) w) (tangent W w)
            (productPhase n * u * Circle.exp (2 * Real.pi * τ))) := by
  have hcl : closure (WithLp.fst '' V) ⊆ fibre n c :=
    (isRegularFibre_fibre hn hc).isClosed.closure_subset_iff.2 (image_subset_iff.2 hV)
  obtain ⟨ρ, hρ, H⟩ := exists_forall_of_eventually (G := fun x : Slice n × ℝ => (x.2, x.1))
    hb.isCompact_closure (by fun_prop)
    fun Q hQ => eventually_volume_strandChart hn hc hk (hcl hQ) hδ
  filter_upwards [Ioo_mem_nhdsGT hρ] with η hη ε c' hc' W hW hWY p hp w hw
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = if ε then -η else η := ⟨_, rfl⟩
  have ha' : |a| = η := by cases ε <;> simp [ha, abs_of_pos hη.1]
  let s : Slice n → Slice (n + 1) := fun Q => strandChart c k (Q, a • (1 - strandProjection c k Q))
  -- the points over the poles
  have h1 : ∀ q ∈ V, planePoint (s q.fst) q.snd ∈ W := fun q hq => by
    obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk (hV hq)
    obtain ⟨m, hm, hm', -⟩ := exists_curve_sideMatrix (ε := ε) hη.1 htr hdet (b := 0) (by simp)
    rw [← ha] at hm
    exact hW.ge ⟨q, hq, m 0, hm' 0, by rw [hm]⟩
  rw [arcPole_sideArc, ← ha] at hw
  replace hw : w = planePoint (s p.fst) p.snd := hw
  subst hw
  refine ⟨h1 p hp, fun hd u hu => ?_⟩
  have hQ : p.fst ∈ fibre n c := hV hp
  have hWY' : ∀ {y ζ}, planePoint y ζ ∈ W → y ∈ fibre (n + 1) c' := by
    generalize fibre (n + 1) c' = Y at hWY
    exact fun h => hWY h
  have hy := hWY' (h1 p hp)
  obtain ⟨htr, hdet⟩ := strandProjection_spec hn hc hk hQ
  obtain ⟨h2, h3⟩ := mem_tangent_fibre_iff (by omega) hc' hy
  have h4 := (mem_tangent_fibre_iff hn hc hQ).2
  -- the vertical tangent vectors
  obtain ⟨m, hm, t, ht, hmt⟩ := exists_pole_frame htr hdet (r := if ε then 1 else -1)
    (by cases ε <;> simp)
  have h5 (i : Fin 2) : fderiv ℂ (strandChart c k) (p.fst, a • (1 - strandProjection c k p.fst))
      (0, m i) ∈ tangent {y | planePoint y p.snd ∈ W} (s p.fst) := by
    obtain ⟨b, hb, hmb⟩ := hm i
    obtain ⟨g, hg0, hgm, hg⟩ := exists_curve_sideMatrix hη.1 htr hdet hb
    have h6 := fderiv_mem_tangent_of_hasDerivAt (Q := p.fst) (K := {y | planePoint y p.snd ∈ W})
      (contDiff_strandChart.differentiable (by simp) _) hg
      fun t => hW.ge ⟨p, hp, g t, hgm t, rfl⟩
    rwa [hg0, ← ha, ← hmb] at h6
  have hT : tangent {y | planePoint y p.snd ∈ W} (s p.fst) ≤ tangent (fibre (n + 1) c') (s p.fst) :=
    Submodule.span_mono (tangentConeAt_mono fun y hy => hWY' hy)
  obtain ⟨κ, hκ0, ⟨τ, hτ, hκτ⟩, hκ⟩ := H p.fst (subset_closure ⟨p, hp, rfl⟩) a
    (by rw [Real.norm_eq_abs, ha']; exact hη.2) (abs_pos.1 (ha' ▸ hη.1)) hQ rfl rfl rfl h2 rfl ht
    hmt fun i => (h3 _).1 (hT (h5 i))
  -- the horizontal tangent vectors
  have h6 : DifferentiableAt ℂ (fun Q => a • (1 - strandProjection c k Q)) p.fst :=
    ((contDiff_strandProjection.differentiable (by simp) _).const_sub 1).const_smul a
  have h7 : HasFDerivAt s _ p.fst := HasFDerivAt.comp p.fst
    (contDiff_strandChart.differentiable (by simp) _).hasFDerivAt
    ((hasFDerivAt_id (𝕜 := ℂ) p.fst).prodMk h6.hasFDerivAt)
  have h8 := h7.differentiableAt.hasFDerivAt.restrictScalars ℝ
  have h9 (v : Fin (2 * n) → Slice n)
      (hv : ∀ i, v i ∈ LinearMap.ker (fderiv ℂ (adjointQuotient n) p.fst).toLinearMap) :
      fibreVolume (n + 1) (s p.fst) (Fin.append (n := 2) (fun i => fderiv ℂ s p.fst (v i)) fun i =>
        fderiv ℂ (strandChart c k) (p.fst, a • (1 - strandProjection c k p.fst)) (0, m i)) =
          κ * fibreVolume n p.fst v := by
    rw [h7.fderiv]
    refine hκ v (fun i => fderiv ℂ (fun Q => a • (1 - strandProjection c k Q)) p.fst (v i)) hv
      fun i => (h3 _).1 ?_
    have h9 := fderiv_mem_tangent h8.differentiableAt (mapsTo_pole_fibre hn hc hk hQ hy)
      ((h4 _).2 (hv i))
    rw [h8.fderiv, h7.fderiv] at h9
    exact h9
  have h10 := exists_phase_map (η := fibreVolume (n + 1)) (η₀ := fibreVolume n) (u := u) hV h1
    h7.differentiableAt (finrank_ker_fderiv_adjointQuotient (mem_tangent_fibre_iff hn hc hQ).1)
    (fun v hv => (h4 v).1 hv) h5 hκ0 h9
  obtain ⟨z, hz, hz'⟩ := h10 hu rfl hd
  rw [hκτ, mul_right_comm, ← Circle.coe_mul, ← Circle.coe_mul] at hz'
  exact ⟨τ, hτ, Circle.ext hz' ▸ hz⟩

/-- **The gradings of bundles over segments.** -/
theorem eventually_exists_isTraceGrading_arcPlanes {K : Set (Slice n)} {a : Slice n → ℝ}
    {L : (Fin N → Bool) → Set (Slice n)} {b : (Fin N → Bool) → Slice n → ℝ}
    {V : Set (PlaneSpace (Slice n) N)} {θ : PlaneSpace (Slice n) N → ℝ} {r : ℝ}
    (h : IsResolution (fibre n c) (fibreVolume n) K a L b V θ r) {α : ℝ}
    (hα : Circle.exp (2 * Real.pi * α) = productPhase n) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < 1 / 2) :
    ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ {ε : Bool} {c' : Fin (2 * (n + 1)) → ℂ}, Injective c' →
      ∀ {W : Set (PlaneSpace (Slice (n + 1)) N)}, W = arcPlanes c k (-η ^ 2) 0 (sideArc ε η) V →
      W ⊆ overPlanes (fibre (n + 1) c') N → ∀ {Φ : Slice (n + 1) → ℝ},
      IsPotentialFamily (fibreEquation (n + 1)) (fun _ : ℝ => c') (Icc 0 1) 1 (fun _ => Φ) →
      ∀ {N₁ : ℝ}, 0 < N₁ → IsExactFor (fun q => Φ q.fst + N₁ * (‖q.snd‖ ^ 2 / 4)) W →
      ∀ {K' L'}, IsTrace (2 * (n + 1)) K' L' W r → HigherBord.IsSubmanifold (2 * (n + 1)) K' →
      (∀ S, HigherBord.IsSubmanifold (2 * (n + 1)) (L' S)) →
      ∃ θ' a' b', IsGrading (planeVolume N (fibreVolume (n + 1))) W θ' ∧
        IsTraceGrading K' a' L' b' θ' r ∧ (IsGrading (fibreVolume (n + 1)) K' a' ∧
          ∀ Q ∈ K, |a' (arcPole c k (-η ^ 2) (if ε then η else -η) Q) - (a Q + α)| ≤ δ) ∧
        ∀ S, IsGrading (fibreVolume (n + 1)) (L' S) (b' S) ∧
          ∀ Q ∈ L S, |b' S (arcPole c k (-η ^ 2) (if ε then η else -η) Q) - (b S Q + α)| ≤ δ := by
  obtain ⟨hVY, -, -, -, hθ⟩ := h.isGradedLagrangian
  have := h.simplyConnected
  filter_upwards [eventually_phase_arcPlanes hn hc hk hVY h.isBounded hδ]
    with η hη ε c' hc' W hW hWY Φ hΦ N₁ hN₁ he K' L' hT hK' hL'
  obtain ⟨θ₀, hθ₀⟩ := hT.exists_isGrading (by omega) hc' hWY hΦ hN₁ he
  let w : PlaneSpace (Slice n) N → PlaneSpace (Slice (n + 1)) N := fun p =>
    planePoint (arcPole c k (-η ^ 2) (if ε then η else -η) p.fst) p.snd
  have h1 : ∀ p ∈ V, w p ∈ W := fun p hp => (hη hc' hW hWY p hp rfl).1
  -- the difference is near an integer
  have h2 : ∀ p : V, ∃ m : ℤ, |θ₀ (w p) - (θ p + α) - m| ≤ δ := fun ⟨p, hp⟩ => by
    obtain ⟨τ, hτ, h3⟩ := (hη hc' hW hWY p hp rfl).2
      (finrank_tangent_of_isSubmanifold hT.isSubmanifold (h1 p hp)) (hθ.2 p hp)
    have h4 := phase_unique (hθ₀.2 _ (h1 p hp)) h3
    rw [← hα, ← Circle.exp_add, ← Circle.exp_add] at h4
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h4
    refine ⟨m, ?_⟩
    rwa [show θ₀ (w p) - (θ p + α) - m = τ from
      mul_left_cancel₀ Real.two_pi_pos.ne' (by linear_combination hm)]
  have h3 : Continuous (arcPole c k (-η ^ 2) (if ε then η else -η)) := by
    rw [funext (arcPole_sideArc ε η)]
    have h3 : Continuous (strandProjection c k) := contDiff_strandProjection.continuous
    exact contDiff_strandChart.continuous.comp (by fun_prop)
  have h4 : Continuous w := by
    unfold w planePoint
    fun_prop
  obtain ⟨m, hm⟩ := exists_int_forall_abs_le (f := fun p : V => θ₀ (w p) - (θ p + α))
    (continuousOn_iff_continuous_domRestrict.1
      ((hθ₀.1.comp h4.continuousOn h1).sub (hθ.1.add continuousOn_const))) hδ' h2
  have h5 := isGrading_add_intCast hθ₀ (-m)
  refine ⟨_, _, _, h5, ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩,
    ⟨hT.isGrading_zero h5 hK', fun Q hQ => ?_⟩,
    fun S => ⟨hT.isGrading_corner h5 (hL' S), fun Q hQ => ?_⟩⟩
  · refine (congrArg abs ?_).trans_le (hm ⟨_, (h.mem_zero_iff Q).2 hQ⟩)
    change θ₀ (w (planePoint Q 0)) + _ - _ - _ = _
    rw [h.grading_zero Q hQ, Int.cast_neg]
    ring
  · refine (congrArg abs ?_).trans_le (hm ⟨_, (h.mem_corner_iff S Q).2 hQ⟩)
    change θ₀ (w (planePoint Q (corner r S))) + _ - _ - _ = _
    rw [h.grading_corner S Q hQ, Int.cast_neg]
    ring

end SymplecticKhovanov
