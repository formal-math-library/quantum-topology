/-
The action of the group of a vertex on the fibre of a bifold bundle.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.Stabiliser
import Canon.Lemmas.InstantonFloer.Webs.VertexModel

/-!
# The standard action of `V₄` at a vertex

At the centre of a chart whose group changes the signs of two of the three coordinates, the three
non-trivial elements of the group act on the fibre by commuting half turns about three orthogonal
lines: only the action of the stabilisers of order two on the edges is asked of a bifold bundle,
and this passes to the vertex.

## Main results

* `GaugeAnalysis.BifoldConnection.exists_conj_diagonal`: three rotations of square one other than one,
  the third the product of the first two, are diagonal in one positive orthonormal frame.
* `GaugeAnalysis.BifoldConnection.exists_frame_vertex`: at a vertex the action of the group is
  conjugate to the action by diagonal signs.
-/

open scoped Manifold ContDiff Topology Matrix
open Set Filter InstantonWeb InstantonWeb.VertexModel

noncomputable section

namespace GaugeAnalysis.BifoldConnection

/-- A symmetric rotation of square one other than one has trace `-1`. -/
theorem trace_eq_neg_one {m : Matrix (Fin 3) (Fin 3) ℝ} (hs : mᵀ = m) (hd : m.det = 1)
    (h2 : m * m = 1) (h1 : m ≠ 1) : m.trace = -1 := by
  have hadj : m.adjugate = m := by
    calc m.adjugate = m.adjugate * (m * m) := by rw [h2, mul_one]
      _ = m := by rw [← mul_assoc, Matrix.adjugate_mul, hd, one_smul, one_mul]
  have h01 : m 1 0 = m 0 1 := congrFun (congrFun hs 0) 1
  have h02 : m 2 0 = m 0 2 := congrFun (congrFun hs 0) 2
  have h12 : m 2 1 = m 1 2 := congrFun (congrFun hs 1) 2
  have a0 := congrFun (congrFun hadj 0) 0
  have a1 := congrFun (congrFun hadj 1) 1
  have a2 := congrFun (congrFun hadj 2) 2
  have s0 := congrFun (congrFun h2 0) 0
  have s1 := congrFun (congrFun h2 1) 1
  have s2 := congrFun (congrFun h2 2) 2
  simp [Matrix.adjugate_fin_three, h01, h02, h12] at a0 a1 a2
  simp [Matrix.mul_apply, Fin.sum_univ_three, h01, h02, h12] at s0 s1 s2
  clear hadj hd h2
  have key : (m 0 0 + m 1 1 + m 2 2 + 1) * (m 0 0 + m 1 1 + m 2 2 - 3) = 0 := by
    linear_combination s0 + s1 + s2 + 2 * a0 + 2 * a1 + 2 * a2
  rw [Matrix.trace_fin_three]
  rcases mul_eq_zero.1 key with h | h
  · linarith
  · refine absurd ?_ h1
    clear key a0 a1 a2
    have e0 : m 0 0 = 1 := by
      nlinarith [sq_nonneg (m 0 1), sq_nonneg (m 0 2), sq_nonneg (m 1 2), sq_nonneg (m 0 0 - 1),
        sq_nonneg (m 1 1 - 1), sq_nonneg (m 2 2 - 1)]
    have e1 : m 1 1 = 1 := by
      nlinarith [sq_nonneg (m 0 1), sq_nonneg (m 0 2), sq_nonneg (m 1 2), sq_nonneg (m 1 1 - 1),
        sq_nonneg (m 2 2 - 1)]
    have e2 : m 2 2 = 1 := by linarith
    have f01 : m 0 1 = 0 := by nlinarith [sq_nonneg (m 0 2)]
    have f02 : m 0 2 = 0 := by nlinarith [sq_nonneg (m 0 1)]
    have f12 : m 1 2 = 0 := by nlinarith [sq_nonneg (m 0 2)]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [*]

/-- Symmetric rotations of square one other than one, the product of any two of which is the
third, become diagonal in one positive orthonormal frame. -/
theorem exists_conj_diagonal (g : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) (hs : ∀ k, (g k)ᵀ = g k)
    (hd : ∀ k, (g k).det = 1) (h2 : ∀ k, g k * g k = 1) (h1 : ∀ k, g k ≠ 1)
    (hmul : g 0 * g 1 = g 2) :
    ∃ q : Matrix (Fin 3) (Fin 3) ℝ, qᵀ * q = 1 ∧ q.det = 1 ∧
      ∀ k, g k * q = q * Matrix.diagonal fun j => ((halfTurnAt k j : ℤ) : ℝ) := by
  have h10 : g 1 * g 0 = g 2 := by
    have := congrArg Matrix.transpose hmul
    rwa [Matrix.transpose_mul, hs, hs, hs] at this
  have h02 : g 0 * g 2 = g 1 := by rw [← hmul, ← mul_assoc, h2, one_mul]
  have h20 : g 2 * g 0 = g 1 := by rw [← h10, mul_assoc, h2, mul_one]
  have h12 : g 1 * g 2 = g 0 := by rw [← h10, ← mul_assoc, h2, one_mul]
  have h21 : g 2 * g 1 = g 0 := by rw [← hmul, mul_assoc, h2, mul_one]
  have heig : ∀ k l m, k ≠ l → g k * g l = g m → g l * g k = g m →
      ∃ v : Fin 3 → ℝ, v ⬝ᵥ v = 1 ∧ g k *ᵥ v = v ∧ g l *ᵥ v = -v ∧ g m *ᵥ v = -v := by
    intro k l m hkl hklm hlkm
    have hN : (1 + g k) * (1 - g l) ≠ 0 := fun h => by
      have ht := congrArg Matrix.trace h
      rw [add_mul, one_mul, mul_sub, mul_one, hklm] at ht
      simp [Matrix.trace_add, Matrix.trace_sub, trace_eq_neg_one (hs _) (hd _) (h2 _) (h1 _)] at ht
      norm_num at ht
    obtain ⟨j, hj⟩ : ∃ j, (fun i => ((1 + g k) * (1 - g l)) i j) ≠ 0 := by
      by_contra! h
      exact hN (by ext a b; exact congrFun (h b) a)
    set w : Fin 3 → ℝ := fun i => ((1 + g k) * (1 - g l)) i j with hw
    have hkw : g k *ᵥ w = w := by
      have e : g k * ((1 + g k) * (1 - g l)) = (1 + g k) * (1 - g l) := by
        rw [← mul_assoc, mul_add, mul_one, h2, add_comm]
      funext i
      exact congrFun (congrFun e i) j
    have hlw : g l *ᵥ w = -w := by
      have e : g l * ((1 + g k) * (1 - g l)) = -((1 + g k) * (1 - g l)) := by
        have c : g l * g k = g k * g l := hlkm.trans hklm.symm
        calc g l * ((1 + g k) * (1 - g l))
            = g l + (g l * g k) - g l * g l - (g l * g k) * g l := by noncomm_ring
          _ = g l + g k * g l - 1 - g k * 1 := by rw [c, mul_assoc, h2]
          _ = _ := by noncomm_ring
      funext i
      exact congrFun (congrFun e i) j
    have hpos : 0 < w ⬝ᵥ w := by
      simpa using Matrix.dotProduct_star_self_pos_iff.2 hj
    refine ⟨(Real.sqrt (w ⬝ᵥ w))⁻¹ • w, ?_, ?_, ?_, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_smul, ← mul_inv, Real.mul_self_sqrt hpos.le,
        smul_eq_mul, inv_mul_cancel₀ hpos.ne']
    · rw [Matrix.mulVec_smul, hkw]
    · rw [Matrix.mulVec_smul, hlw, smul_neg]
    · rw [← hklm, ← Matrix.mulVec_mulVec, Matrix.mulVec_smul, hlw, Matrix.mulVec_smul,
        Matrix.mulVec_neg, hkw, smul_neg]
  obtain ⟨v₀, n₀, a₀, b₀, c₀⟩ := heig 0 1 2 (by decide) hmul h10
  obtain ⟨v₁, n₁, a₁, b₁, c₁⟩ := heig 1 2 0 (by decide) h12 h21
  obtain ⟨v₂, n₂, a₂, b₂, c₂⟩ := heig 2 0 1 (by decide) h20 h02
  let v : Fin 3 → Fin 3 → ℝ := ![v₀, v₁, v₂]
  have hv : ∀ k j, g k *ᵥ v j = ((halfTurnAt k j : ℤ) : ℝ) • v j := by
    intro k j
    fin_cases k <;> fin_cases j <;> simp [v, halfTurnAt, a₀, b₀, c₀, a₁, b₁, c₁, a₂, b₂, c₂]
  have horth : ∀ j k, v j ⬝ᵥ v k = if j = k then 1 else 0 := by
    intro j k
    rcases eq_or_ne j k with rfl | hjk
    · rw [if_pos rfl]
      fin_cases j <;> simp [v, n₀, n₁, n₂]
    · rw [if_neg hjk]
      have e : (g j *ᵥ v j) ⬝ᵥ v k = v j ⬝ᵥ (g j *ᵥ v k) := by
        rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hs]
      rw [hv, hv] at e
      simp [halfTurnAt, Ne.symm hjk] at e
      linarith
  set q₀ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => v j i with hq₀
  have hqq : q₀ᵀ * q₀ = 1 := by
    ext a b
    simpa [q₀, Matrix.mul_apply, dotProduct, Matrix.one_apply] using horth a b
  have hdd : q₀.det * q₀.det = 1 := by simpa using congrArg Matrix.det hqq
  let d : Fin 3 → ℝ := ![q₀.det, 1, 1]
  have hdiag : Matrix.diagonal d * Matrix.diagonal d = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun a => by fin_cases a <;> simp [d, hdd])
  refine ⟨q₀ * Matrix.diagonal d, ?_, ?_, fun k => ?_⟩
  · rw [Matrix.transpose_mul, Matrix.diagonal_transpose, mul_assoc, ← mul_assoc q₀ᵀ, hqq, one_mul,
      hdiag]
  · simp [Matrix.det_diagonal, Fin.prod_univ_three, d, hdd]
  · have e : g k * q₀ = q₀ * Matrix.diagonal fun j => ((halfTurnAt k j : ℤ) : ℝ) := by
      ext a b
      rw [Matrix.mul_diagonal, mul_comm]
      simpa [q₀, Matrix.mulVec, dotProduct, Matrix.mul_apply] using congrFun (hv k b) a
    rw [← mul_assoc, e, mul_assoc, mul_assoc, (Matrix.commute_diagonal _ d).eq]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S : Set M} {A : BifoldAtlas 3 I M S}

/-- At the centre of a vertex chart the group acts on the fibre, up to one rotation of the frames,
by the diagonal signs: the standard action of `V₄`. -/
theorem exists_frame_vertex (P : BifoldBundle A) {i : A.Index} (hax : A.axes i = Finset.univ)
    (h0 : (0 : Coord 3) ∈ A.domain i) :
    ∃ Q : End3, IsRotation Q ∧ ∀ s ∈ signGroup (A.axes i), ∀ h : Coord 3 → End3,
      ContinuousOn h (A.domain i) →
        (∀ r, A.IsRegularPoint i r → h r = P.transition i i r (signAct s r)) →
          h 0 * Q = Q * Matrix.toEuclideanCLM (𝕜 := ℝ)
            (Matrix.diagonal fun j => ((s j : ℤ) : ℝ)) := by
  have hfix : ∀ s, signAct s (0 : Coord 3) = 0 := fun s => by ext k; simp [signAct]
  have hmem : ∀ k, halfTurnAt k ∈ signGroup (A.axes i) := hax ▸ halfTurnAt_mem
  have hcases : ∀ s ∈ signGroup (A.axes i), s = 1 ∨ ∃ k, s = halfTurnAt k :=
    hax ▸ fun s hs => mem_signGroup_cases hs
  have hext : ∀ k, ∃ h : Coord 3 → End3, ContinuousOn h (A.domain i) ∧
      ∀ r, A.IsRegularPoint i r → h r = P.transition i i r (signAct (halfTurnAt k) r) := fun k =>
    let ⟨h, hh, hr⟩ := P.exists_extension i i _ _ (isLift_signAct _ (hmem k))
    ⟨h, hh.continuousOn, fun r hr' => hr r hr'.1 hr'.2⟩
  choose f hf hfr using hext
  have hspec := fun k => stabiliserRotation_spec (hmem k) h0 (hfix _) (hf k) (hfr k)
  have hne : ∀ k, f k 0 ≠ 1 := by
    intro k e
    have hline : ContinuousAt (fun t : ℝ => EuclideanSpace.single k t) 0 :=
      ((PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ : Fin 3 => ℝ) k)).continuousAt
    have hzero : EuclideanSpace.single k (0 : ℝ) = 0 := PiLp.ext fun l => by simp
    have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), EuclideanSpace.single k t ∈ A.domain i ∧
        ‖f k (EuclideanSpace.single k t) - 1‖ < 2 := by
      have hd : ∀ᶠ t in 𝓝 (0 : ℝ), EuclideanSpace.single k t ∈ A.domain i :=
        hline.preimage_mem_nhds (by rw [hzero]; exact (A.isOpen_domain i).mem_nhds h0)
      have hc : ContinuousAt (fun t : ℝ => ‖f k (EuclideanSpace.single k t) - 1‖) 0 :=
        ((((hf k).continuousAt ((A.isOpen_domain i).mem_nhds h0)).comp_of_eq hline
          hzero).sub continuousAt_const).norm
      exact (hd.and (hc.eventually_lt continuousAt_const (by simp [hzero, e]))).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨t, ⟨ht, hlt⟩, ht0 : (0 : ℝ) < t⟩ := (hnear.and self_mem_nhdsWithin).exists
    set y : Coord 3 := EuclideanSpace.single k t with hy
    have hy' : signAct (halfTurnAt k) y = y := by
      ext l
      by_cases hl : l = k <;> simp [signAct, y, halfTurnAt, hl]
    have hst : ∀ s ∈ signGroup (A.axes i), signAct s y = y → s = 1 ∨ s = halfTurnAt k := by
      intro s hs he
      rcases hcases s hs with h | ⟨l, rfl⟩
      · exact Or.inl h
      · refine Or.inr ?_
        by_contra hlk
        have := congrArg (fun z : Coord 3 => z k) he
        simp [signAct, y, halfTurnAt, show k ≠ l from fun h => hlk (by rw [h])] at this
        linarith
    obtain ⟨-, hsq, hn1⟩ := stabiliserRotation_spec (hmem k) ht hy' (hf k) (hfr k)
    have hn := hn1 (fun h => by simpa [halfTurnAt] using congrFun h (k + 1)) hst
    have e2 : (f k y - 1) * (f k y - 1) = -((2 : ℕ) • (f k y - 1)) := by
      rw [sub_mul, mul_sub, mul_one, one_mul, hsq, two_nsmul]; abel
    have := norm_mul_le (f k y - 1) (f k y - 1)
    rw [e2, norm_neg, RCLike.norm_nsmul (K := ℝ)] at this
    have hp : 0 < ‖f k y - 1‖ := norm_pos_iff.2 (sub_ne_zero.2 hn)
    norm_num at this
    nlinarith
  have hmul : f 0 0 * f 1 0 = f 2 0 := by
    have hreg : ∀ k r, A.IsRegularPoint i r → A.IsRegularPoint i (signAct (halfTurnAt k) r) :=
      fun k r hr => ⟨(isLift_signAct _ (hmem k)).2.2.1 hr.1, fun t ht he => hr.2 t ht (by
        ext l
        have := congrArg (fun y : Coord 3 => y l) he
        rcases Int.units_eq_one_or (halfTurnAt k l) with e | e <;> simpa [signAct, e] using this)⟩
    have hchart : ∀ k r, A.IsRegularPoint i r →
        A.chart i r = A.chart i (signAct (halfTurnAt k) r) :=
      fun k r hr => ((isLift_signAct _ (hmem k)).2.2.2.2 r hr.1).symm
    have key : EqOn (fun r => f 0 (signAct (halfTurnAt 1) r) * f 1 r) (f 2) (A.domain i) := by
      refine eqOn_domain (((hf 0).comp (continuous_signAct _).continuousOn
        (isLift_signAct _ (hmem 1)).2.2.1).mul (hf 1)) (hf 2) fun r hr => ?_
      have hu := hreg 1 r hr
      have he : signAct (halfTurnAt 0) (signAct (halfTurnAt 1) r) = signAct (halfTurnAt 2) r := by
        ext l
        fin_cases l <;> simp [signAct, halfTurnAt]
      rw [hfr 0 _ hu, hfr 1 r hr, hfr 2 r hr, he,
        P.transition_comp i i i r _ _ hr hu (hreg 2 r hr) (hchart 1 r hr)
          ((hchart 1 r hr).symm.trans (hchart 2 r hr))]
    simpa [hfix] using key h0
  set e := Matrix.toEuclideanCLM (n := Fin 3) (𝕜 := ℝ)
  have hdet : ∀ m, (e m).det = m.det := fun m => by
    rw [ContinuousLinearMap.det, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin,
      Matrix.toEuclideanLin, Matrix.toLpLin_eq_toLin, LinearMap.det_toLin]
  set g : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ := fun k => e.symm (f k 0) with hg
  have heg : ∀ k, e (g k) = f k 0 := fun k => e.apply_symm_apply _
  have hs : ∀ k, (g k)ᵀ = g k := fun k => by
    obtain ⟨hrot, hsq, -⟩ := hspec k
    have h' : star (f k 0) = f k 0 := by
      calc star (f k 0) = star (f k 0) * (f k 0 * f k 0) := by rw [hsq, mul_one]
        _ = f k 0 := by rw [← mul_assoc, hrot.1, one_mul]
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, ← Matrix.star_eq_conjTranspose]
    exact EquivLike.injective e (by rw [map_star, heg, h'])
  obtain ⟨q, hqq, hqd, hq⟩ := exists_conj_diagonal g hs
    (fun k => by rw [← hdet, heg, (hspec k).1.2])
    (fun k => EquivLike.injective e (by rw [map_mul, heg, (hspec k).2.1, map_one]))
    (fun k h => hne k (by rw [← heg, h, map_one]))
    (EquivLike.injective e (by rw [map_mul, heg, heg, heg, hmul]))
  refine ⟨e q, ⟨?_, by rw [hdet, hqd]⟩, fun s hs h hc hr => ?_⟩
  · rw [← map_star, ← map_mul, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, hqq, map_one]
  rcases hcases s hs with rfl | ⟨k, rfl⟩
  · have : h 0 = 1 := eqOn_domain hc continuousOn_const (fun r hr' => by
      rw [hr r hr', show signAct 1 r = r from by ext l; simp [signAct]]
      exact P.transition_self i r hr') h0
    simp [this]
  · rw [eqOn_domain hc (hf k) (fun r hr' => by rw [hr r hr', hfr k r hr']) h0, ← heg,
      ← map_mul, hq, map_mul]

end GaugeAnalysis.BifoldConnection

end
