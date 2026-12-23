import Canon.Lemmas.FloerAnalysis.SpinPairing.SlabAngle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerAnalysis.SpinPairing.SlabClutch

/-!
# The degree from the slabs

A map to the circle that near the level below it is constant off slabs over bands, in which it
turns `a i` times across, pairs with a field as the sum of `o i a i` times the turns of the factor
between a lift over the handlebody and one over the part reached from above
(`FurtherProofs.DInvariant.FloerAnalysis.SpinPairing.degree_eq_sum_slab`).
-/

open scoped Manifold ContDiff Topology Real

open Set Filter Function Manifold Matrix Module MeasureTheory PoleDegree EulerVect ComplexConjugate
  SeibergWitten HeegaardFloer FurtherProofs.DInvariant.HeegaardFloer FloerAnalysis.SpinClass
  FloerAnalysis.SpinClass.LowerFlow

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.SpinPairing

open _root_.FloerAnalysis.SpinPairing

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace R3 M]
  [IsManifold (𝓡 3) ∞ M] {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) R3 ∞ e univ} {g : ℕ} {w : ∀ q : M, TangentSpace (𝓡 3) q}
  {F : LowerFlow w g} (B : F.Bands (frameMap he))

omit [CompactSpace M] in
/-- A bump of another band vanishes on the strip. -/
theorem bump_eq_zero_of_ne {i j : Fin g} {a : ℤ} {φ Fi Q : M → ℝ} (hw : IsWindow B j a φ Fi Q)
    (hj : j ≠ i) {z : R3} (hz : z ∈ slabStrip B i) : φ (slabPoint B i z) = 0 :=
  by_contra fun h => by
    obtain ⟨z', hz', e'⟩ := hw.mem_box _ h
    have hs := mem_slabStrip_of_box (B := B) (i := j) (hz' 0)
    have h3 := congrArg F.exit e'
    rw [exit_slabPoint hz, exit_slabPoint hs] at h3
    exact Set.disjoint_left.1 (B.disjoint hj)
      (⟨(z' 0, z' 2), ⟨abs_le.1 hs.le, mem_univ _⟩, rfl⟩ : B.param j (z' 0, z' 2) ∈ B.band j)
      (h3 ▸ ⟨(z 0, z 2), ⟨abs_le.1 hz.le, mem_univ _⟩, rfl⟩)

/-- A unit vector has length one. -/
theorem len_unit {v : ℝ × ℂ} (hv : v ≠ 0) : len (unit v) = 1 := by
  have hl := len_pos hv
  have hsq := len_sq v
  rw [len, Real.sqrt_eq_one]
  simp only [unit, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_inv, mul_pow, inv_pow, sq_abs, ← mul_add, ← hsq]
  exact inv_mul_cancel₀ (by positivity)

/-- **The integral over a window.** -/
theorem integral_window [MeasurableSpace M] [BorelSpace M] (o : Manifold.Orientation (𝓡 3) M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {i : Fin g} {a : ℤ} {φ Fi Q P : M → ℝ} (hw : IsWindow B i a φ Fi Q)
    (hP : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ P)
    (hPcr : ∀ q ∈ F.crossing, P q = Real.smoothTransition (F.time q - 1)) :
    ∫ x, φ x * (Matrix.of fun j k => frameDeriv e k (![Fi, P, Q] j) x).det ∂frameVolume e =
      -(B.o i : ℝ) * a := by
  have hε := B.ε_pos i
  have hπ := Real.pi_pos
  have hco : ∀ z ∈ coordBox ![B.ε i / 8, 7 / 12, π / 4] ![7 * B.ε i / 8, 17 / 6, 7 * π / 4],
      z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) ∧ z 1 ∈ Icc (7 / 12) (17 / 6) ∧
        z 2 ∈ Icc (π / 4) (7 * π / 4) := fun z hz => ⟨hz 0, hz 1, hz 2⟩
  have h := integral_det_box o he ho hw.smooth_bump hw.smooth_jump hP hw.smooth_step (g := slabPoint B i)
    (a := ![B.ε i / 8, 7 / 12, π / 4]) (b := ![7 * B.ε i / 8, 17 / 6, 7 * π / 4])
    (fun k => by fin_cases k <;> simp <;> linarith)
    (fun z hz => contMDiffAt_slabPoint (mem_slabStrip_of_box (hco z hz).1))
    (fun z hz z' hz' h => by
      obtain ⟨e0, e1, k, e2⟩ := eq_of_slabPoint (mem_slabStrip_of_box (hco z hz).1)
        (mem_slabStrip_of_box (hco z' hz').1) h
      have hk : |(k : ℝ)| * (2 * π) < 1 * (2 * π) := by
        rw [← abs_of_pos Real.two_pi_pos, ← abs_mul, one_mul, abs_of_pos Real.two_pi_pos, abs_lt]
        exact ⟨by linarith [(hco z hz).2.2.2, (hco z' hz').2.2.1],
          by linarith [(hco z hz).2.2.1, (hco z' hz').2.2.2]⟩
      have hk0 : k = 0 := Int.abs_lt_one_iff.1
        (by exact_mod_cast lt_of_mul_lt_mul_right hk Real.two_pi_pos.le)
      ext j
      fin_cases j
      exacts [e0, e1, by simpa [hk0] using e2.symm])
    hw.mem_box (σ := -(B.o i : ℝ))
    (fun z hz => by
      rw [det_frame_eq_triple]
      exact slab_triple (continuous_frameMap he) (injective_frameMap he) (mem_slabStrip_of_box (hco z hz).1))
    (by rcases B.o_eq i with e' | e' <;> simp [e'])
    (p := fun t => Real.smoothTransition (t - 1)) (q := turnStep)
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const)) contDiff_turnStep
    (fun z hz => by
      filter_upwards [(isOpen_slabStrip B i).mem_nhds (mem_slabStrip_of_box (hco z hz).1)] with y hy
      rw [Function.comp_apply, hPcr _ (slabPoint_mem_crossing hy), time_slabPoint hy])
    (fun z hz => hw.step_eq z (hco z hz).1 (hco z hz).2.1
      ⟨by linarith [(hco z hz).2.2.1], by linarith [(hco z hz).2.2.2]⟩)
    (fun z hz hne => by
      simp only [mul_ne_zero_iff] at hne
      obtain ⟨⟨hF, hp⟩, hq⟩ := hne
      refine hw.eq_one z ⟨?_, ?_⟩ ⟨?_, ?_⟩ ⟨?_, ?_⟩ <;> by_contra hlt <;> rw [not_le] at hlt
      iterate 2
        refine hF ?_
        rw [(hw.jump_eq z hz).fderiv_eq]
        obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ᶠ x in 𝓝 (z 0), slabStep (B.ε i) x = c := by
          first
          | exact ⟨0, eventually_of_mem (Iio_mem_nhds hlt) fun x hx =>
              slabStep_eq_zero hε (by have hx' : x < B.ε i / 5 := hx; linarith)⟩
          | exact ⟨1, eventually_of_mem (Ioi_mem_nhds hlt) fun x hx =>
              slabStep_eq_one hε (by have hx' : 3 * B.ε i / 5 < x := hx; linarith)⟩
        rw [Filter.EventuallyEq.fderiv_eq (f₁ := fun y : R3 => (a : ℝ) * slabStep (B.ε i) (y 0))
          (f := fun _ => (a : ℝ) * c) (((by fun_prop : Continuous fun z : R3 => z 0).continuousAt.eventually
            hc).mono fun y hy => by simp only [hy])]
        simp
      iterate 2
        refine hp ?_
        obtain ⟨c, hc⟩ : ∃ c : ℝ, (fun t : ℝ => Real.smoothTransition (t - 1)) =ᶠ[𝓝 (z 1)]
            fun _ => c := by
          first
          | exact ⟨0, eventually_of_mem (Iio_mem_nhds hlt) fun x hx =>
              Real.smoothTransition.zero_of_nonpos (by have hx' : x < 2 / 3 := hx; linarith)⟩
          | exact ⟨1, eventually_of_mem (Ioi_mem_nhds hlt) fun x hx =>
              Real.smoothTransition.one_of_one_le (by have hx' : 11 / 4 < x := hx; linarith)⟩
        rw [hc.deriv_eq, deriv_const]
      iterate 2
        refine hq ?_
        obtain ⟨c, hc⟩ : ∃ c : ℝ, turnStep =ᶠ[𝓝 (z 2)] fun _ => c := by
          first
          | exact ⟨0, eventually_of_mem (Iio_mem_nhds hlt) fun x hx => turnStep_eq_zero (le_of_lt hx)⟩
          | exact ⟨1, eventually_of_mem (Ioi_mem_nhds hlt) fun x hx => turnStep_eq_one (le_of_lt hx)⟩
        rw [hc.deriv_eq, deriv_const])
    (f₀ := 0) (f₁ := a)
    (fun z hz h0 => by
      have := (hw.jump_eq z hz).self_of_nhds
      simp only [Function.comp_apply] at this
      rw [this, slabStep_eq_zero hε (by rw [h0]; simp; linarith), mul_zero])
    (fun z hz h0 => by
      have := (hw.jump_eq z hz).self_of_nhds
      simp only [Function.comp_apply] at this
      rw [this, slabStep_eq_one hε (by rw [h0]; simp; linarith), mul_one])
  rw [h]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons]
  rw [turnStep_eq_one (by linarith), turnStep_eq_zero (by linarith),
    Real.smoothTransition.one_of_one_le (by norm_num),
    Real.smoothTransition.zero_of_nonpos (by norm_num)]
  ring

omit [CompactSpace M] in
/-- **Off the slabs.**  Between the times the dual map is locally constant off the slabs. -/
theorem angularForm_eq_zero_off {θ : M → ℂ} {a : Fin g → ℤ} {T : ℝ} (hT : 3 ≤ T)
    (hθslab : ∀ q ∈ F.crossing, F.time q ∈ Icc (1 / 2) T → θ q = slabValue B a (F.exit q))
    {q : M} (h52' : ¬F.f (F.Θ (5 / 2) q) ≤ F.c) (h34' : ¬F.c ≤ F.f (F.Θ (3 / 4) q))
    (hband : q ∉ ⋃ i, slabPoint B i '' {z : R3 | ∀ k, z k ∈
      Icc ((![B.ε i / 4, 3 / 4, 0] : Fin 3 → ℝ) k) ((![B.ε i / 2, 5 / 2, 2 * π] : Fin 3 → ℝ) k)})
    (l : Fin 3) : angularForm (𝓡 3) θ q (fun _ => e l q) = 0 := by
  have h52 := not_le.1 h52'
  have h34 := not_le.1 h34'
  have hc : q ∈ F.crossing := by_contra fun hc => by
    by_cases hb : q ∈ F.below
    · exact h52.asymm (lt_flow_of_notMem_crossing F hb hc _)
    · exact h34.asymm (gt_flow_of_notMem_crossing F hb hc _)
  have hlo : 3 / 4 < F.time q := (lt_time_iff F hc _).1.2 h34
  have hhi : F.time q < 5 / 2 := (lt_time_iff F hc _).2.2 h52
  set C : Set M := ⋃ i, B.param i '' (Icc (B.ε i / 4) (B.ε i / 2) ×ˢ Icc 0 (2 * π))
  have hC : IsClosed C := isClosed_iUnion_of_finite fun i =>
    ((isCompact_Icc.prod isCompact_Icc).image_of_continuousOn ((B.continuousOn_param i).mono
      (prod_mono (Icc_subset_Icc (by linarith [B.ε_pos i]) (by linarith [B.ε_pos i]))
        (subset_univ _)))).isClosed
  have hex : F.exit q ∉ C := fun h => by
    obtain ⟨i, ⟨δ, t⟩, ⟨hδ, ht⟩, e'⟩ := mem_iUnion.1 h
    refine hband (mem_iUnion.2 ⟨i, !₂[δ, F.time q, t], fun k => ?_, ?_⟩)
    · fin_cases k
      exacts [hδ, ⟨hlo.le, hhi.le⟩, ht]
    · show F.Θ (-F.time q) (B.param i (δ, t)) = q
      rw [e', LowerFlow.exit, F.flow_neg]
  have hev : ∀ᶠ y in 𝓝 q, y ∈ F.crossing ∧ F.time y ∈ Icc (1 / 2) T ∧ F.exit y ∉ C := by
    filter_upwards [F.isOpen_crossing.mem_nhds hc,
      (F.continuousAt_time hc).eventually_mem (Ioo_mem_nhds (show (1 / 2 : ℝ) < F.time q by
        linarith) (show F.time q < T by linarith)),
      (F.continuousAt_exit hc).eventually_mem (hC.isOpen_compl.mem_nhds hex)] with y a b c
    exact ⟨a, Ioo_subset_Icc_self b, c⟩
  have hconst : θ =ᶠ[𝓝 q] fun _ => (1 : ℂ) := by
    filter_upwards [hev] with y hy
    rw [hθslab y hy.1 hy.2.1]
    by_cases hb : ∃ i, F.exit y ∈ B.band i
    · obtain ⟨i, hi⟩ := hb
      obtain ⟨p, hp, hp2, e'⟩ := B.exists_param_Ico i hi 0
      have hp1 : p.1 ∉ Icc (B.ε i / 4) (B.ε i / 2) := fun h =>
        hy.2.2 (mem_iUnion.2 ⟨i, p, ⟨h, hp2.1, by linarith [hp2.2]⟩, e'⟩)
      rw [← e', slabValue_param B a i hp]
      rw [mem_Icc, not_and_or, not_le, not_le] at hp1
      rcases hp1 with h | h
      · rw [slabStep_eq_zero (B.ε_pos i) h.le]
        simp
      · rw [slabStep_eq_one (B.ε_pos i) h.le, Circle.coe_exp, mul_one]
        push_cast
        rw [show 2 * (π : ℂ) * (a i) * Complex.I = (a i) * (2 * π * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I]
    · rw [slabValue_of_notMem B a fun i hi => hb ⟨i, hi⟩]
  rw [Manifold.angularForm_apply_frame, frameDeriv, hconst.mfderiv_eq, mfderiv_const]
  show (2 * π)⁻¹ * (conj (θ q) * (0 : ℂ)).im = 0
  simp

omit [CompactSpace M] in
/-- **In a window** the form of the dual map is the differential of the jump. -/
theorem angularForm_window {θ : M → ℂ} {a : Fin g → ℤ} {T : ℝ} (hT : 3 ≤ T)
    (hθslab : ∀ q ∈ F.crossing, F.time q ∈ Icc (1 / 2) T → θ q = slabValue B a (F.exit q))
    {i : Fin g} {φ Fi Q : M → ℝ} (hw : IsWindow B i (a i) φ Fi Q) {x : M} (hφx : φ x ≠ 0)
    (k : Fin 3) : angularForm (𝓡 3) θ x (fun _ => e k x) = frameDeriv e k Fi x := by
  obtain ⟨z, hz, rfl⟩ := hw.mem_box x hφx
  have hzs := mem_slabStrip_of_box (hz 0)
  have h1 := hz 1
  simp at h1
  have hθev : θ =ᶠ[𝓝 (slabPoint B i z)]
      fun y => Complex.exp (2 * π * Fi y * Complex.I) := by
    obtain ⟨Φ, hzΦ, hΦ⟩ := isLocalDiffeomorphAt_slabPoint hzs
    have hgz : slabPoint B i z = Φ z := hΦ hzΦ
    have hnh : Φ.target ∈ 𝓝 (slabPoint B i z) := hgz ▸ Φ.open_target.mem_nhds (Φ.map_source hzΦ)
    have hleft : Φ.symm (slabPoint B i z) = z := by rw [hgz]; exact Φ.left_inv hzΦ
    have hs : ContinuousAt Φ.symm (slabPoint B i z) :=
      (Φ.symm.contMDiffOn.contMDiffAt hnh).continuousAt
    have hev : ∀ᶠ y in 𝓝 z, y ∈ slabStrip B i ∧ y 1 ∈ Icc (1 / 2) T ∧
        (Fi ∘ slabPoint B i) y = (a i : ℝ) * slabStep (B.ε i) (y 0) :=
      Filter.Eventually.and ((isOpen_slabStrip B i).mem_nhds hzs)
        ((((by fun_prop : Continuous fun z : R3 => z 1).continuousAt.eventually_mem
          (Ioo_mem_nhds (show (1 / 2 : ℝ) < z 1 by linarith [h1.1])
            (show z 1 < T by linarith [h1.2]))).mono fun y hy => Ioo_subset_Icc_self hy).and
          (hw.jump_eq z hz))
    filter_upwards [hnh, hs.eventually (p := fun y => y ∈ slabStrip B i ∧ y 1 ∈ Icc (1 / 2) T ∧
      (Fi ∘ slabPoint B i) y = (a i : ℝ) * slabStep (B.ε i) (y 0)) (by rw [hleft]; exact hev)]
      with y hy ⟨hys, hy1, hyF⟩
    have hey : slabPoint B i (Φ.symm y) = y := (hΦ (Φ.map_target hy)).trans (Φ.right_inv hy)
    rw [← hey, hθslab _ (slabPoint_mem_crossing hys) (by rw [time_slabPoint hys]; exact hy1),
      exit_slabPoint hys, slabValue_param B a i ⟨abs_le.1 hys.le, mem_univ _⟩,
      show Fi (slabPoint B i (Φ.symm y)) = _ from hyF, Circle.coe_exp]
    push_cast
    ring_nf
  have hang : ∀ k, angularForm (𝓡 3) θ (slabPoint B i z) (fun _ => e k (slabPoint B i z)) =
      frameDeriv e k (Fi) (slabPoint B i z) := fun k => by
    rw [Manifold.angularForm_apply_frame, frameDeriv, hθev.mfderiv_eq, hθev.self_of_nhds]
    exact Manifold.angularForm_exp_apply (𝓡 3) ((hw.smooth_jump _).mdifferentiableAt (by simp))
      fun _ => e k (slabPoint B i z)
  exact hang k

/-- **The degree from the slabs.** -/
theorem degree_eq_sum_slab (o : Manifold.Orientation (𝓡 3) M)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : M → ℂ} (hθ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ) (hθ1 : ∀ x, ‖θ x‖ = 1) {a : Fin g → ℤ}
    {T : ℝ} (hT : 3 ≤ T)
    (hθslab : ∀ q ∈ F.crossing, F.time q ∈ Icc (1 / 2) T → θ q = slabValue B a (F.exit q))
    {u : (x : M) → TangentSpace (𝓡 3) x}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, R3)) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) M))) (hu0 : ∀ x, u x ≠ 0)
    {n₀ : M → ℝ × ℂ} (hn₀ : ∀ x, n₀ x ≠ 0)
    (hd : ∀ x, dist (unit (n₀ x)) (unit (frameMap he x (u x))) < 1 / 2)
    {s₁ s₂ : M → ℂ × ℂ} (hs₁ : ContinuousOn s₁ F.below)
    (hs₁p : ∀ q ∈ F.below, IsSpinor (n₀ q) (s₁ q) ∧ s₁ q ≠ 0)
    (hs₂ : ContinuousOn s₂ {q | F.c ≤ F.f (F.Θ T q)})
    (hs₂p : ∀ q, F.c ≤ F.f (F.Θ T q) → IsSpinor (n₀ q) (s₂ q) ∧ s₂ q ≠ 0) {m : Fin g → ℤ}
    (hm : ∀ i, Winds (fun θ => spinorFactor (s₂ (B.param i (B.ε i, θ)))
      (s₁ (B.param i (B.ε i, θ)))) (m i)) :
    IsTuraevClass.degree o he θ u = ∑ i, (B.o i : ℝ) * a i * m i := by
  classical
  let : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  have h0 : ∀ x, frameMap he x (u x) ≠ 0 := fun x e' =>
    hu0 x (injective_frameMap he x (e'.trans (map_zero _).symm))
  obtain ⟨U₁, U₂, t₁, t₂, hU₁, hU₂, hKU₁, hKU₂, ht₁, ht₂, ht₁p, ht₂p, hang⟩ :=
    exists_adjusted_lifts B hT (contMDiff_frameMap_field hu) h0 hn₀ hd hs₁ hs₁p hs₂ hs₂p hm
  have hdir : ∀ x, direction he u x = coordVec (unit (frameMap he x (u x))) := fun x =>
    direction_eq_coordVec he u x
  have hu1 : ∀ x, direction he u x ⬝ᵥ direction he u x = 1 := fun x => by
    rw [hdir, coordVec_dot_self, len_unit (h0 x), one_pow]
  obtain ⟨P, hP, hPcr, hP1, hP0⟩ := exists_depth_step F
    (p := fun t => Real.smoothTransition (t - 1)) (t₁ := 1) (t₂ := 2)
    (Real.smoothTransition.contDiff.comp (contDiff_id.sub contDiff_const))
    (fun t ht => Real.smoothTransition.zero_of_nonpos (by linarith))
    fun t ht => Real.smoothTransition.one_of_one_le (by linarith)
  choose φ Fi Q hw using fun i => exists_window B i (a i)
  -- the sets
  set W : Set M := ⋃ i, slabPoint B i ''
    {z : R3 | z 0 ∈ Ioo (B.ε i / 5) (3 * B.ε i / 5) ∧ z 1 ∈ Ioo (2 / 3 : ℝ) (11 / 4)}
  have hmono : ∀ (q : M) {s t : ℝ}, s ≤ t → F.f (F.Θ s q) ≤ F.f (F.Θ t q) := fun q s t hst => by
    by_cases hw : w q = 0
    · rw [F.flow_of_zero hw, F.flow_of_zero hw]
    · exact (F.strictMono_flow hw).monotone hst
  set K : Set M := {q | F.f (F.Θ (5 / 2) q) ≤ F.c} ∪ {q | F.c ≤ F.f (F.Θ (3 / 4) q)} ∪
    ⋃ i, slabPoint B i '' {z : R3 | ∀ k, z k ∈
      Icc ((![B.ε i / 4, 3 / 4, 0] : Fin 3 → ℝ) k) ((![B.ε i / 2, 5 / 2, 2 * π] : Fin 3 → ℝ) k)}
  set κ : Fin 3 → M → ℝ := fun k x => ∑ i, -(4 * π * m i) * (φ i x *
    (frameDeriv e (k + 1) P x * frameDeriv e (k + 2) (Q i) x -
      frameDeriv e (k + 2) P x * frameDeriv e (k + 1) (Q i) x))
  have hfd : ∀ {f : M → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f → ∀ k,
      ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (frameDeriv e k f) := fun hf k => contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn he k) hf
  have hκ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (κ k) := fun k => contMDiff_finsetSum fun i _ =>
    contMDiff_const.mul ((hw i).smooth_bump.mul (((hfd hP _).mul (hfd (hw i).smooth_step _)).sub
      ((hfd hP _).mul (hfd (hw i).smooth_step _))))
  have hslabU : ∀ i (z : R3), z 0 ∈ Icc (B.ε i / 8) (7 * B.ε i / 8) →
      z 1 ∈ Icc (7 / 12) (17 / 6) → slabPoint B i z ∈ U₁ ∩ U₂ := fun i z h0 h1 => by
    have := slab_mem_both B (T := T) (mem_slabStrip_of_box h0).le
      (show z 1 ∈ Icc 0 T from ⟨by linarith [h1.1], by linarith [h1.2]⟩) (z 2)
    exact ⟨hKU₁ this.1, hKU₂ this.2⟩
  have hflow : ∀ t, Continuous fun q => F.f (F.Θ t q) := fun t =>
    F.f_smooth.continuous.comp (F.continuous_flow_at t)
  set V₁ : Set M := {q | F.f (F.Θ 2 q) < F.c}
  set V₂ : Set M := {q | F.c < F.f (F.Θ 1 q)}
  have hbasic := degree_eq_integral_of_clutch o he ho hθ hθ1 hu hu0 hu1
    (b₁ := fun x => spinorNormal (t₁ x)) (b₂ := fun x => spinorNormal (t₂ x)) hU₁ hU₂
    (fun x hx => (contDiffAt_spinorNormal (ht₁p x hx).2).comp_contMDiffAt (ht₁ x))
    (fun x hx => spinorNormal_dot_self (ht₁p x hx).2)
    (fun x hx => by rw [hdir]; exact unit_dot_spinorNormal (h0 x) (ht₁p x hx).1 (ht₁p x hx).2)
    (fun x hx => (contDiffAt_spinorNormal (ht₂p x hx).2).comp_contMDiffAt (ht₂ x))
    (fun x hx => spinorNormal_dot_self (ht₂p x hx).2)
    (fun x hx => by rw [hdir]; exact unit_dot_spinorNormal (h0 x) (ht₂p x hx).1 (ht₂p x hx).2)
    (V₁ := V₁) (V₂ := V₂) (W := W) (K := K) (isOpen_lt (hflow 2) continuous_const)
    (isOpen_lt continuous_const (hflow 1))
    (isOpen_iUnion fun i => isOpen_image_slabPoint
      ((isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 0)).inter
        (isOpen_Ioo.preimage (by fun_prop : Continuous fun z : R3 => z 1)))
      fun z hz => mem_slabStrip_of_box ⟨by linarith [hz.1.1, B.ε_pos i], by linarith [hz.1.2, B.ε_pos i]⟩)
    (fun q hq => hKU₁ (show F.f q ≤ F.c by
      have := hmono q (show (0 : ℝ) ≤ 2 by norm_num)
      rw [F.flow_zero] at this
      exact this.trans (le_of_lt hq)))
    (fun q hq => hKU₂ ((le_of_lt hq).trans (hmono q (by linarith))))
    (by
      rintro _ hx
      obtain ⟨i, z, ⟨h0, h1⟩, rfl⟩ := mem_iUnion.1 hx
      exact hslabU i z ⟨by linarith [h0.1, B.ε_pos i], by linarith [h0.2, B.ε_pos i]⟩
        ⟨by linarith [h1.1], by linarith [h1.2]⟩)
    (((isClosed_le (hflow _) continuous_const).union (isClosed_le continuous_const (hflow _))).union
      (isClosed_iUnion_of_finite fun i => (isCompact_image_box
        (by simp; linarith [B.ε_pos i]) (by simp; linarith [B.ε_pos i])).isClosed))
    (by
      rintro q ((hq | hq) | hq)
      · refine Or.inl (Or.inl (show F.f (F.Θ 2 q) < F.c from ?_))
        by_cases hc : q ∈ F.crossing
        · exact ((lt_time_iff F hc 2).1).1 (not_le.1 fun h => by
            have := (lt_time_iff F hc (5 / 2)).2.1 (h.trans_lt (by norm_num))
            exact absurd hq (not_le.2 this))
        · exact lt_flow_of_notMem_crossing F (by_contra fun hb =>
            absurd hq (not_le.2 (gt_flow_of_notMem_crossing F hb hc _))) hc _
      · refine Or.inl (Or.inr (show F.c < F.f (F.Θ 1 q) from ?_))
        by_cases hc : q ∈ F.crossing
        · exact ((lt_time_iff F hc 1).2).1 (not_le.1 fun h => by
            have := (lt_time_iff F hc (3 / 4)).1.1 (lt_of_lt_of_le (by norm_num) h)
            exact absurd hq (not_le.2 this))
        · by_cases hb : q ∈ F.below
          · exact absurd hq (not_le.2 (lt_flow_of_notMem_crossing F hb hc _))
          · exact gt_flow_of_notMem_crossing F hb hc _
      · obtain ⟨i, z, hz, rfl⟩ := mem_iUnion.1 hq
        have h0 := hz 0
        have h1 := hz 1
        simp at h0 h1
        exact Or.inr (mem_iUnion.2 ⟨i, z, ⟨⟨by linarith [h0.1, B.ε_pos i],
          by linarith [h0.2, B.ε_pos i]⟩, ⟨by linarith [h1.1], by linarith [h1.2]⟩⟩, rfl⟩))
    (fun q hq l => by
      simp only [K, mem_union, not_or] at hq
      exact angularForm_eq_zero_off B hT hθslab hq.1.1 hq.1.2 hq.2 l)
    (ρ := P) hP (fun q hq => hP1 q hq) (fun q hq => hP0 q hq)
    (κ := κ) hκ
    (fun q hq _ k => by
      have hd : ∀ l, frameDeriv e l P q = 0 := by
        rcases hq with hq | hq
        · exact frameDeriv_eq_zero_of_eventually_const e
            (eventually_of_mem ((isOpen_lt (hflow 2) continuous_const).mem_nhds hq) hP1)
        · exact frameDeriv_eq_zero_of_eventually_const e
            (eventually_of_mem ((isOpen_lt continuous_const (hflow 1)).mem_nhds hq) hP0)
      simp [κ, hd])
    (fun x hx => by
      obtain ⟨i, z₀, ⟨h0', h1'⟩, rfl⟩ := mem_iUnion.1 hx
      set k : ℤ := -⌊z₀ 2 / (2 * π)⌋
      set z : R3 := !₂[z₀ 0, z₀ 1, z₀ 2 + k * (2 * π)] with hzdef
      have hz2 : z 2 ∈ Ico 0 (2 * π) := by
        have a1 := (le_div_iff₀ Real.two_pi_pos).1 (Int.floor_le (z₀ 2 / (2 * π)))
        have a2 := (div_lt_iff₀ Real.two_pi_pos).1 (Int.lt_floor_add_one (z₀ 2 / (2 * π)))
        simp only [hzdef, k]
        simp
        constructor <;> nlinarith
      have hzz : slabPoint B i z₀ = slabPoint B i z := by
        rw [hzdef, slabPoint_add_int]
        congr 1
        ext j
        fin_cases j <;> simp
      rw [hzz]
      have hz0 : z 0 ∈ Ioo (B.ε i / 5) (3 * B.ε i / 5) := by simpa [hzdef] using h0'
      have hz1 : z 1 ∈ Ioo (2 / 3 : ℝ) (11 / 4) := by simpa [hzdef] using h1'
      obtain ⟨t, hts, htz, hrot⟩ := exists_angle (u := u) h0 (t₁ := t₁) (t₂ := t₂) (m := m i)
        (fun z h1 h2 => ⟨ht₁p _ (hslabU i z h1 h2).1, ht₂p _ (hslabU i z h1 h2).2⟩) (hang i)
        hz0 hz1
      refine ⟨t, hts, hrot, fun l => Eq.trans ?_ (wedge_angle_eq (hw i) P hz0 hz1 hz2 htz l)⟩
      refine Finset.sum_eq_single i (fun j _ hj => ?_) fun h => absurd (Finset.mem_univ i) h
      rw [bump_eq_zero_of_ne B (hw j) hj (mem_slabStrip_of_box
        ⟨by linarith [hz0.1, B.ε_pos i], by linarith [hz0.2, B.ε_pos i]⟩)]
      ring)
  rw [hbasic]
  have hpt : ∀ x, ∑ k, angularForm (𝓡 3) θ x (fun _ => e k x) * κ k x =
      ∑ i, -(4 * π * m i) *
        (φ i x * (Matrix.of fun j k => frameDeriv e k (![Fi i, P, Q i] j) x).det) := by
    intro x
    simp only [κ, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hφx : φ i x = 0
    · simp [hφx]
    simp only [angularForm_window B hT hθslab (hw i) hφx]
    rw [Matrix.det_fin_three]
    simp only [Fin.sum_univ_three, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    ring
  simp only [hpt]
  have := isLocallyFiniteMeasure_frameVolume he
  have hint : ∀ i, Integrable (fun x => -(4 * π * m i) *
      (φ i x * (Matrix.of fun j k => frameDeriv e k (![Fi i, P, Q i] j) x).det)) (frameVolume e) := by
    intro i
    have hd : Continuous fun x => (Matrix.of fun j k => frameDeriv e k (![Fi i, P, Q i] j) x).det := by
      refine Continuous.matrix_det (continuous_matrix fun j k => ?_)
      fin_cases j
      exacts [(hfd (hw i).smooth_jump k).continuous, (hfd hP k).continuous,
        (hfd (hw i).smooth_step k).continuous]
    exact (continuous_const.mul ((hw i).smooth_bump.continuous.mul hd)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun i _ => hint i, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul, integral_window B o ho (hw i) hP hPcr]
  field_simp

end FurtherProofs.DInvariant.FloerAnalysis.SpinPairing
