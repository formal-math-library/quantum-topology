/-
Twisted connections which nearly solve the equation of critical points are near critical points.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.EndClass
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.UniformDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedDecay
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.TwistedGauge

/-!
# Twisted connections near critical points

Twisted connections which are bounded with all derivatives in any gauges, and whose vector fields
tend to zero, converge along a subsequence in twisted gauges to a twisted critical point.  So if
each twisted critical point is one of a given family, up to twisted gauge transformations, then such
connections are near this family.

## Main results

* `FurtherProofs.PropertyP.exists_subseq_tendsto_critical`: the limit.
* `FurtherProofs.PropertyP.exists_near_critical`: nearness to the given critical points.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Filter Manifold MeasureTheory Module FarTopology.InstantonClosed
open InstantonFloer.Closed (Form OrientedFrame PerturbationFamily vectorField)

noncomputable section

namespace FurtherProofs.PropertyP

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} [MeasurableSpace M] [BorelSpace M]
  [CompactSpace M] [T2Space M] [ConnectedSpace M] {e : OrientedFrame o} {P : PerturbationFamily e}
  {π : P.Element} {G : Type*} [Group G] [MulAction G M] [Finite G] {q : G → ℍ[ℝ]}

/-- **Limits of twisted connections.**  Twisted connections which are bounded with all derivatives
in any gauges, and whose vector fields tend to zero, converge along a subsequence in twisted gauges
to a twisted critical point. -/
theorem exists_subseq_tendsto_critical (ht : IsTwist e.toFun q) {X : ℕ → Form M}
    (hX : ∀ n, IsConnection (𝓡 3) q (X n)) {B : List (Fin 3) → ℝ}
    (hB : ∀ n, ∃ h ∈ InstantonFloer.Closed.gaugeGroup M,
      ∀ w i y, ‖e.iteratedDeriv w (gaugeTransform e.toFun h (X n) i) y‖ ≤ B w)
    (hv : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i y, ‖vectorField P π (X n) i y‖ ≤ ε) :
    ∃ (φ : ℕ → ℕ) (u : ℕ → M → ℍ[ℝ]) (β : Form M), StrictMono φ ∧
      (∀ n, u n ∈ gaugeGroup (𝓡 3) q) ∧ IsConnection (𝓡 3) q β ∧ vectorField P π β = 0 ∧
        ∀ i k, Tendsto (fun n => jetNorm e.toFun k
          (gaugeTransform e.toFun (u n) (X (φ n)) i - β i)) atTop (𝓝 0) := by
  choose h hh hB using hB
  have hE : finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  obtain ⟨φ, u, hφ, hu, hbd⟩ := exists_subseq_twistedGauge ht e.isFrame hE hX
    (fun n => (hh n).1) (fun n => (hh n).2) fun i => ⟨fun n =>
      (InstantonFloer.Closed.isConnection_gaugeTransform e (hh n) (hX n).closed i).1, fun k => by
        obtain ⟨K, -, hK⟩ := exists_jetNorm_iteratedDeriv_le e B k []
        exact ⟨K, fun n => hK _
          (InstantonFloer.Closed.isConnection_gaugeTransform e (hh n) (hX n).closed i).1
            fun w x => hB n w i x⟩⟩
  obtain ⟨ψ, β, hψ, hβ, hlim⟩ := exists_subseq_tendsto e.isFrame hbd
  set Y : ℕ → Form M := fun n => gaugeTransform e.toFun (u (ψ n)) (X (φ (ψ n)))
  have hY : ∀ n, IsConnection (𝓡 3) q (Y n) := fun n =>
    (hX _).gaugeTransform ht e.isFrame (hu _)
  -- convergence of the values and of the first derivatives
  obtain ⟨K, hK0, hK⟩ := exists_norm_le_jetNorm (V := ℍ[ℝ]) e.isFrame hE
  have hsub : ∀ n i, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Y n i - β i) := fun n i =>
    (hY n i).1.sub (hβ i)
  have hz : ∀ i k, Tendsto (fun n => K * jetNorm e.toFun k (Y n i - β i)) atTop (𝓝 0) :=
    fun i k => by simpa only [mul_zero] using (hlim i k).const_mul K
  have hsup : ∀ ε > 0, ∀ᶠ n in atTop, ∀ i y, ‖Y n i y - β i y‖ ≤ ε := fun ε hε => by
    filter_upwards [eventually_all.2 fun i => (hz i 2).eventually (ge_mem_nhds hε)] with n hn i y
    exact (hK _ (hsub n i) y).trans (hn i)
  have hpt : ∀ i y, Tendsto (fun n => Y n i y) atTop (𝓝 (β i y)) := fun i y =>
    tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _)
      (fun n => hK _ (hsub n i) y) (hz i 2)
  have hd : ∀ y i j, Tendsto (fun n => e.deriv i (Y n j) y) atTop (𝓝 (e.deriv i (β j) y)) :=
    fun y i j => tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _)
      (fun n => by
        have h1 := iteratedDeriv_sub_apply e [i] (hY n j).1 (hβ j) (x := y)
        rw [show e.deriv i (Y n j) y - e.deriv i (β j) y = _ from h1.symm]
        exact (hK _ (e.contMDiff_iteratedDeriv [i] (hsub n j)) y).trans
          (mul_le_mul_of_nonneg_left (jetNorm_frameDeriv_le 2 _ i) hK0)) (hz j 3)
  have hβq : IsConnection (𝓡 3) q β := fun i => ⟨hβ i, fun y => ?_, fun g y => ?_⟩
  · refine ⟨φ ∘ ψ, u ∘ ψ, β, hφ.comp hψ, fun n => hu _, hβq, funext fun i => funext fun y => ?_,
      hlim⟩
    refine tendsto_nhds_unique (tendsto_vectorField (fun n => (hY n).closed) hβq.closed y (hd y)
      hsup i) (Metric.tendsto_nhds.2 fun ε hε => ?_)
    filter_upwards [(hφ.comp hψ).tendsto_atTop.eventually (hv (ε / 2) (half_pos hε))] with n hn
    rw [Pi.zero_apply, Pi.zero_apply, dist_zero_right]
    refine lt_of_le_of_lt (le_of_eq_of_le ?_ (hn i y)) (half_lt_self hε)
    exact norm_vectorField_gaugeTransform P π (hX _).closed (mem_closed_gaugeGroup (hu _)) i y
  · exact tendsto_nhds_unique ((Quaternion.continuous_re.tendsto _).comp (hpt i y))
      (tendsto_const_nhds.congr fun n => ((hY n i).2.1 y).symm)
  · exact tendsto_nhds_unique (hpt i (g • y)) ((((hpt i y).const_mul (q g)).mul_const _).congr
      fun n => ((hY n i).2.2 g y).symm)

omit [Finite G] in
/-- Gauge transformations are bounded on differences, in each order. -/
theorem exists_jetNorm_conj_le {u : M → ℍ[ℝ]} (hu : u ∈ gaugeGroup (𝓡 3) q) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f →
      jetNorm e.toFun k (fun x => (u x)⁻¹ * f x * u x) ≤ C * jetNorm e.toFun (k + 2) f := by
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_bilin_le e.isFrame finrank_euclideanSpace_fin
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (k + 2) (by omega)
  have hu' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => (u x)⁻¹ :=
    ((IsJetBounded.const (α := Unit) hu.1).inv e.isFrame fun _ => hu.2.1).contMDiff ()
  set a := jetNorm e.toFun (k + 2) fun x => (u x)⁻¹
  set b := jetNorm e.toFun (k + 2) u
  have ha : 0 ≤ a := jetNorm_nonneg _ _
  have hb : 0 ≤ b := jetNorm_nonneg _ _
  refine ⟨C * (C * a * b), by positivity,
    fun f hf => (jetNorm_mono (Nat.le_add_right k 2) _).trans ?_⟩
  have h1 := hC _ hu' f hf
  have h2 := hC _ (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hu' hf) u hu.1
  refine h2.trans ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hb) hC0).trans_eq ?_)
  ring

/-- **Nearness to the critical points.**  Let each twisted critical point be one of the `x j`, up to
twisted gauge transformations.  Then a twisted connection which is bounded with all derivatives in
some gauge, and has a small vector field, is near one of them in a twisted gauge. -/
theorem exists_near_critical (ht : IsTwist e.toFun q) {κ : Type*} {x : κ → Form M}
    (hx : ∀ A, IsConnection (𝓡 3) q A → vectorField P π A = 0 →
      ∃ j, ∃ u ∈ gaugeGroup (𝓡 3) q, gaugeTransform e.toFun u A = x j)
    (B : List (Fin 3) → ℝ) (k : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ ε > 0, ∀ X, IsConnection (𝓡 3) q X → (∃ h ∈ InstantonFloer.Closed.gaugeGroup M,
      ∀ w i y, ‖e.iteratedDeriv w (gaugeTransform e.toFun h X i) y‖ ≤ B w) →
      (∀ i y, ‖vectorField P π X i y‖ ≤ ε) → ∃ j, ∃ u ∈ gaugeGroup (𝓡 3) q,
        ∀ i, jetNorm e.toFun k (gaugeTransform e.toFun u X i - x j i) ≤ ρ := by
  by_contra! hne
  choose X hX hB hv hfar using fun n : ℕ => hne _ (Nat.one_div_pos_of_nat (n := n))
  obtain ⟨φ, u, β, hφ, hu, hβ, hβ0, hlim⟩ := exists_subseq_tendsto_critical ht hX hB
    fun ε hε => ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
      (eventually_le_nhds hε)).mono fun n hn i x => (hv n i x).trans hn
  obtain ⟨j, w, hw, hwj⟩ := hx β hβ hβ0
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_conj_le (e := e) hw k
  have h1 : ∀ᶠ n in atTop, ∀ i, C * jetNorm e.toFun (k + 2)
      (gaugeTransform e.toFun (u n) (X (φ n)) i - β i) < ρ := eventually_all.2 fun i => by
    have h2 := (hlim i (k + 2)).const_mul C
    rw [mul_zero] at h2
    exact h2.eventually (gt_mem_nhds hρ)
  obtain ⟨n, hn⟩ := h1.exists
  obtain ⟨i, hi⟩ := hfar (φ n) j _ (mul_mem (hu n) hw)
  refine (hi.trans_le (le_of_eq_of_le ?_ (hC (gaugeTransform e.toFun (u n) (X (φ n)) i - β i)
    ((((hX _).gaugeTransform ht e.isFrame (hu n)) i).1.sub (hβ i).1)))).not_gt (hn i)
  congr 1
  rw [← hwj, gaugeTransform_mul ((hu n).1.mdifferentiable (by simp))
    (hw.1.mdifferentiable (by simp)) (ne_zero_of_mem_gaugeGroup (hu n))]
  funext y
  simp only [Pi.sub_apply, gaugeTransform, mul_sub, sub_mul]
  abel

end FurtherProofs.PropertyP
