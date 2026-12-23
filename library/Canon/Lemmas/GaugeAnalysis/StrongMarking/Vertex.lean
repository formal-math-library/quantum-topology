/-
Marked near a vertex of the singular set, a bifold connection has no automorphisms.
-/
import Canon.Lemmas.GaugeAnalysis.BifoldConnection.VertexAction
import Canon.Lemmas.GaugeAnalysis.Marking.SpinSection
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Reading

/-!
# Markings at a vertex are strong

The holonomy round the edges at a vertex is the Klein four-group, whose lifts to unit quaternions
commute with `1` and `-1` alone.  So an automorphism of a marked connection is one at a vertex near
which the connection is marked, and as automorphisms are parallel it is the identity on a connected
bifold.

## Main results

* `GaugeAnalysis.StrongMarking.eq_one_of_eq_one`: an automorphism which is one at a point is one.
* `GaugeAnalysis.StrongMarking.eq_one_of_vertex`: markings at a vertex are strong.
-/

noncomputable section

namespace GaugeAnalysis.StrongMarking

open scoped Manifold ContDiff Quaternion Topology RealInnerProductSpace
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel InstantonWeb.VertexModel
open GaugeAnalysis.BifoldConnection FarTopology.Excision.ParallelFrame

/-! ### Parallel automorphisms -/

/-- The trace of an endomorphism, as a linear map. -/
def traceCLM : End3 →L[ℝ] ℝ :=
  ∑ k : Fin 3, (EuclideanSpace.proj k).comp
    (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin 3)) (EuclideanSpace.single k 1))

/-- The trace as a sum of entries. -/
theorem traceCLM_apply (a : End3) : traceCLM a = ∑ k, a (EuclideanSpace.single k 1) k := by
  simp [traceCLM]

/-- The entries of a product. -/
theorem mul_single_apply (a b : End3) (k l : Fin 3) :
    (a * b) (EuclideanSpace.single k 1) l =
      ∑ m, b (EuclideanSpace.single k 1) m * a (EuclideanSpace.single m 1) l := by
  have h : b (EuclideanSpace.single k 1) =
      ∑ m, b (EuclideanSpace.single k 1) m • EuclideanSpace.single m (1 : ℝ) := by
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr (b (EuclideanSpace.single k 1))]
    simp
  show a (b (EuclideanSpace.single k 1)) l = _
  conv_lhs => rw [h]
  simp [map_sum, map_smul]

/-- The trace does not see the order of two factors. -/
theorem traceCLM_mul_comm (a b : End3) : traceCLM (a * b) = traceCLM (b * a) := by
  simp only [traceCLM_apply, mul_single_apply, Fin.sum_univ_three]
  ring

/-- A rotation of trace three is the identity. -/
theorem eq_one_of_traceCLM {T : End3} (h : star T * T = 1) : T = 1 ↔ traceCLM T = 3 := by
  constructor
  · rintro rfl
    rw [traceCLM_apply, Fin.sum_univ_three]
    simp
    norm_num
  · intro ht
    have hnorm : ∀ v, ‖T v‖ = ‖v‖ := fun v =>
      (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).2 h v
    have hd : ∀ k, ‖T (EuclideanSpace.single k 1) - EuclideanSpace.single k 1‖ ^ 2 =
        2 - 2 * T (EuclideanSpace.single k 1) k := fun k => by
      rw [norm_sub_sq_real, hnorm]
      simp [EuclideanSpace.inner_single_right]
      ring
    have hs : ∑ k, ‖T (EuclideanSpace.single k 1) - EuclideanSpace.single k 1‖ ^ 2 = 0 := by
      rw [traceCLM_apply, Fin.sum_univ_three] at ht
      simp only [hd, Fin.sum_univ_three]
      linarith
    have hz := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => sq_nonneg _).1 hs
    refine ContinuousLinearMap.ext fun v => ?_
    conv_lhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    conv_rhs => rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp only [map_sum, map_smul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have := sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff (n := 2) two_ne_zero |>.1
      (hz k (Finset.mem_univ k))))
    simp [this]

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] {S U w : Set M}

/-- The trace of an automorphism is constant on a ball of a chart. -/
theorem traceCLM_eq {A : BifoldAtlas n I M S} {c : MarkedConnection A U w} {τ : FrameZeroForm A}
    (hτ : c.IsIso c τ) {i : A.Index} {x : Coord n} {r : ℝ} (hr : ball x r ⊆ A.domain i)
    {y : Coord n} (hy : y ∈ ball x r) : traceCLM (τ i y) = traceCLM (τ i x) := by
  have hd : ∀ z ∈ ball x r, DifferentiableAt ℝ (τ i) z := fun z hz =>
    ((hτ.1.1 i).contDiffAt ((A.isOpen_domain i).mem_nhds (hr hz))).differentiableAt (by simp)
  have hzero : ∀ z ∈ ball x r, fderiv ℝ (fun z => traceCLM (τ i z)) z = 0 := fun z hz => by
    refine ContinuousLinearMap.ext fun v => ?_
    rw [← (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v, map_sum]
    refine Finset.sum_eq_zero fun μ _ => ?_
    rw [map_smul, show (fun z => traceCLM (τ i z)) = traceCLM ∘ τ i from rfl,
      fderiv_comp z traceCLM.differentiableAt (hd z hz), traceCLM.fderiv]
    have h := hτ.2.1 i z (hr hz) μ
    have hp : fderiv ℝ (τ i) z ((EuclideanSpace.basisFun (Fin n) ℝ) μ) =
        τ i z * c.form i z μ - c.form i z μ * τ i z := by
      rw [h, sub_sub_cancel]
      simp [pderiv]
    rw [ContinuousLinearMap.comp_apply, hp, map_sub, traceCLM_mul_comm, sub_self, smul_zero]
  exact (convex_ball x r).is_const_of_fderivWithin_eq_zero (𝕜 := ℝ)
    (fun z hz => (traceCLM.differentiableAt.comp z (hd z hz)).differentiableWithinAt)
    (fun z hz => by rw [fderivWithin_of_isOpen isOpen_ball hz]; exact hzero z hz) hy
    (mem_ball_self (pos_of_mem_ball hy))

/-- Whether an automorphism is one at a point does not depend on the chart. -/
theorem eq_one_iff_of_chart_eq {A : BifoldAtlas n I M S} {c : MarkedConnection A U w}
    {τ : FrameZeroForm A} (hτ : c.IsIso c τ) {i j : A.Index} {x y : Coord n} (hx : x ∈ A.domain i)
    (hy : y ∈ A.domain j) (he : A.chart i x = A.chart j y) : τ i x = 1 ↔ τ j y = 1 := by
  obtain ⟨V, ψ, hV, hxV, hVi, hψx, hψj, hψ, hch⟩ := A.exists_lift i j x hx y hy he
  obtain ⟨h, hhd, hhe⟩ := c.bundle.exists_extension i j V ψ ⟨hV, hVi, hψj, hψ, hch⟩
  have hfree : ∀ r ∈ V, IsFree (A.axes i) r → A.IsRegularPoint j (ψ r) := fun r hr hf =>
    ⟨hψj hr, by
      by_contra hn
      have := (A.chart_mem_iff j (ψ r) (hψj hr)).2 hn
      rw [hch r hr] at this
      exact (A.chart_mem_iff i r (hVi hr)).1 this hf⟩
  have hτi : ContinuousOn (τ i) V := (hτ.1.1 i).continuousOn.mono hVi
  have hτj : ContinuousOn (fun r => τ j (ψ r)) V :=
    (hτ.1.1 j).continuousOn.comp hψ.continuousOn hψj
  have key : EqOn (fun r => h r * τ i r) (fun r => τ j (ψ r) * h r) V :=
    EqOn.of_subset_closure (s := V ∩ {r | IsFree (A.axes i) r}) (fun r hr => by
      show h r * τ i r = τ j (ψ r) * h r
      rw [hhe r hr.1 hr.2]
      exact hτ.1.2.2 i j r (ψ r) ⟨hVi hr.1, hr.2⟩ (hfree r hr.1 hr.2) (hch r hr.1).symm)
      (hhd.continuousOn.mul hτi) (hτj.mul hhd.continuousOn) inter_subset_left
      ((dense_setOf_isFree (A.axes i)).open_subset_closure_inter hV)
  have hrot : IsRotation (h x) := by
    have h1 : EqOn (fun r => star (h r) * h r) (fun _ => (1 : End3)) V :=
      EqOn.of_subset_closure (s := V ∩ {r | IsFree (A.axes i) r}) (fun r hr => by
        show star (h r) * h r = 1
        rw [hhe r hr.1 hr.2]
        exact (c.bundle.isRotation i j r (ψ r) ⟨hVi hr.1, hr.2⟩ (hfree r hr.1 hr.2)
          (hch r hr.1).symm).1)
        ((((starL' ℝ : End3 ≃L[ℝ] End3).continuous.comp_continuousOn hhd.continuousOn)).mul
          hhd.continuousOn) continuousOn_const inter_subset_left
        ((dense_setOf_isFree (A.axes i)).open_subset_closure_inter hV)
    have h2 : EqOn (fun r => (h r).det) (fun _ => (1 : ℝ)) V :=
      EqOn.of_subset_closure (s := V ∩ {r | IsFree (A.axes i) r}) (fun r hr => by
        show (h r).det = 1
        rw [hhe r hr.1 hr.2]
        exact (c.bundle.isRotation i j r (ψ r) ⟨hVi hr.1, hr.2⟩ (hfree r hr.1 hr.2)
          (hch r hr.1).symm).2)
        (ContinuousLinearMap.continuous_det.comp_continuousOn hhd.continuousOn)
        continuousOn_const inter_subset_left
        ((dense_setOf_isFree (A.axes i)).open_subset_closure_inter hV)
    exact ⟨h1 hxV, h2 hxV⟩
  have e : h x * τ i x = τ j y * h x := by simpa [hψx] using key hxV
  obtain ⟨q, hq⟩ := exists_lifts hrot
  have hl := star_mul_self_of_lifts hq
  have hr := (lifts_star hq).2
  constructor
  · intro h1
    rw [h1, mul_one] at e
    calc τ j y = τ j y * (h x * star (h x)) := by rw [hr, mul_one]
      _ = 1 := by rw [← mul_assoc, ← e, hr]
  · intro h1
    rw [h1, one_mul] at e
    calc τ i x = star (h x) * h x * τ i x := by rw [hl, one_mul]
      _ = 1 := by rw [mul_assoc, e, hl]

/-- **An automorphism which is one at a point is one** on a connected bifold. -/
theorem eq_one_of_eq_one [PreconnectedSpace M] {A : BifoldAtlas n I M S}
    {c : MarkedConnection A U w} {τ : FrameZeroForm A} (hτ : c.IsIso c τ) {i : A.Index}
    {x : Coord n} (hx : x ∈ A.domain i) (h1 : τ i x = 1) {j : A.Index} {y : Coord n}
    (hy : y ∈ A.domain j) : τ j y = 1 := by
  have hopen : ∀ P : ℝ → Prop, IsOpen {m | ∃ l, ∃ z ∈ A.domain l, A.chart l z = m ∧
      P (traceCLM (τ l z))} := fun P => by
    rw [isOpen_iff_mem_nhds]
    rintro m ⟨l, z, hz, rfl, hP⟩
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.1 (A.isOpen_domain l) z hz
    refine mem_of_superset ((A.isOpen_image l _ isOpen_ball hsub).mem_nhds
      (mem_image_of_mem _ (mem_ball_self hr))) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨l, t, hsub ht, rfl, by rwa [traceCLM_eq hτ hsub ht]⟩
  have htr : ∀ l, ∀ z ∈ A.domain l, (τ l z = 1 ↔ traceCLM (τ l z) = 3) := fun l z hz =>
    eq_one_of_traceCLM (hτ.1.2.1 l z hz).1
  obtain ⟨l, z, hz, hzy, h3⟩ : A.chart j y ∈ {m | ∃ l, ∃ z ∈ A.domain l, A.chart l z = m ∧
      traceCLM (τ l z) = 3} := by
    by_contra hn
    obtain ⟨m, -, ⟨l, z, hz, rfl, h3⟩, l', z', hz', he, h3'⟩ :=
      isPreconnected_univ _ _ (hopen fun t => t = 3) (hopen fun t => t ≠ 3)
        (fun m _ => by
          obtain ⟨l, z, hz, rfl⟩ := A.exists_chart m
          by_cases h : traceCLM (τ l z) = 3
          · exact Or.inl ⟨l, z, hz, rfl, h⟩
          · exact Or.inr ⟨l, z, hz, rfl, h⟩)
        ⟨A.chart i x, trivial, i, x, hx, rfl, (htr i x hx).1 h1⟩
        ⟨A.chart j y, trivial, j, y, hy, rfl, fun h => hn ⟨j, y, hy, rfl, h⟩⟩
    exact h3' ((htr l' z' hz').1 ((eq_one_iff_of_chart_eq hτ hz hz' he.symm).1
      ((htr l z hz).2 h3)))
  exact (eq_one_iff_of_chart_eq hτ hz hy hzy).1 ((htr l z hz).2 h3)

/-! ### The half turns at a vertex -/

/-- The point `x` turned by the angle `θ` about the axis `k`. -/
def turnAt (k : Fin 3) (x : Coord 3) (θ : ℝ) : Coord 3 :=
  WithLp.toLp 2 fun l => if l = k then x k else if l = k + 1 then
    Real.cos θ * x (k + 1) - Real.sin θ * x (k + 2) else
      Real.sin θ * x (k + 1) + Real.cos θ * x (k + 2)

/-- The turned point depends continuously on the angle. -/
theorem continuous_turnAt (k : Fin 3) (x : Coord 3) : Continuous (turnAt k x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l => ?_)
  split_ifs <;> fun_prop

/-- Turned by zero a point stays. -/
theorem turnAt_zero (k : Fin 3) (x : Coord 3) : turnAt k x 0 = x :=
  coord_ext fun l => by fin_cases k <;> fin_cases l <;> simp [turnAt]

/-- Turned by `π` it is the image under the half turn. -/
theorem turnAt_pi (k : Fin 3) (x : Coord 3) : turnAt k x Real.pi = signAct (halfTurnAt k) x :=
  coord_ext fun l => by fin_cases k <;> fin_cases l <;> simp [turnAt, halfTurnAt]

/-- Turning keeps the norm. -/
theorem norm_turnAt (k : Fin 3) (x : Coord 3) (θ : ℝ) : ‖turnAt k x θ‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
  have h := Real.sin_sq_add_cos_sq θ
  fin_cases k <;> simp [turnAt]
  · linear_combination (x 1 ^ 2 + x 2 ^ 2) * h
  · linear_combination (x 0 ^ 2 + x 2 ^ 2) * h
  · linear_combination (x 0 ^ 2 + x 1 ^ 2) * h

/-- A point off the coordinate planes stays free when it is turned. -/
theorem isFree_turnAt {x : Coord 3} (hx : ∀ k, x k ≠ 0) (k : Fin 3) (θ : ℝ) :
    IsFree (Finset.univ : Finset (Fin 3)) (turnAt k x θ) := by
  have h := Real.sin_sq_add_cos_sq θ
  have key : ∀ a b : ℝ, a ≠ 0 → Real.cos θ * a - Real.sin θ * b = 0 →
      Real.sin θ * a + Real.cos θ * b = 0 → False := fun a b ha h1 h2 => ha (by
    linear_combination -a * h + Real.cos θ * h1 + Real.sin θ * h2)
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  rw [isFree_iff]
  fin_cases k <;> simp [turnAt, h0, h1, h2]
  · exact key _ _ h1
  · exact fun a b => key _ _ h2 b a
  · exact key _ _ h0

variable {A : BifoldAtlas 3 I M S} {c : MarkedConnection A U w} {τ : FrameZeroForm A}

/-- At a vertex near which a connection is marked its automorphisms are one. -/
theorem eq_one_at_vertex (hτ : c.IsIso c τ) {i : A.Index} (hax : A.axes i = Finset.univ)
    (h0 : (0 : Coord 3) ∈ A.domain i) (hU : U \ w ∈ 𝓝 (A.chart i 0)) : τ i 0 = 1 := by
  obtain ⟨u, hu⟩ := exists_isSystem hτ.2.2
  have hch : ContinuousAt (A.chart i) 0 :=
    (A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds h0)
  obtain ⟨N, ν, hN, h0N, hNd, hν, hlift⟩ := Marking.exists_continuousOn_lifts (A.isOpen_domain i)
    (hτ.1.1 i).continuousOn (hτ.1.2.1 i) h0
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (hN.mem_nhds h0N)
    (hch.preimage_mem_nhds hU))
  have hmem : ∀ k, halfTurnAt k ∈ signGroup (A.axes i) := hax ▸ halfTurnAt_mem
  have hext : ∀ k, ∃ h : Coord 3 → End3, ContinuousOn h (A.domain i) ∧
      ∀ r, A.IsRegularPoint i r → h r = c.bundle.transition i i r (signAct (halfTurnAt k) r) :=
    fun k => let ⟨h, hh, hr⟩ := c.bundle.exists_extension i i _ _ (isLift_signAct _ (hmem k))
      ⟨h, hh.continuousOn, fun r hr' => hr r hr'.1 hr'.2⟩
  choose f hf hfr using hext
  have hnorm : ∀ k (r : Coord 3), ‖signAct (halfTurnAt k) r‖ = ‖r‖ := fun k r => by
    rw [← turnAt_pi, norm_turnAt]
  -- off the coordinate planes the half turns carry the quaternions to each other
  have hturn : ∀ k (r : Coord 3), ‖r‖ < ρ → (∀ l, r l ≠ 0) →
      vecPart (ν (signAct (halfTurnAt k) r)) = f k r (vecPart (ν r)) := by
    intro k r hr hne
    have hin : ∀ θ, turnAt k r θ ∈ N ∩ A.chart i ⁻¹' (U \ w) := fun θ =>
      hball (by rwa [mem_ball_zero_iff, norm_turnAt])
    have hreg : ∀ θ, A.IsRegularPoint i (turnAt k r θ) := fun θ =>
      ⟨hNd (hin θ).1, hax ▸ isFree_turnAt hne k θ⟩
    have hR : ∀ θ, A.chart i (turnAt k r θ) ∈ U \ (S ∪ w) := fun θ =>
      ⟨(hin θ).2.1, fun h => h.elim
        (fun h => (A.chart_mem_iff i _ (hreg θ).1).1 h (hreg θ).2) (hin θ).2.2⟩
    have hsign := exists_sign_reading hτ.1 hu isPreconnected_univ
      (continuous_turnAt k r).continuousOn (fun θ _ => hreg θ) (fun θ _ => hR θ)
      (ν := fun θ => ν (turnAt k r θ))
      (hν.comp (continuous_turnAt k r).continuousOn fun θ _ => (hin θ).1)
      fun θ _ => hlift _ (hin θ).1
    have hr0 := hreg 0
    have hrπ := hreg Real.pi
    have hR0 := hR 0
    rw [turnAt_zero] at hr0 hR0
    rw [turnAt_pi] at hrπ
    have hchange := reading_change hu hr0 hrπ hR0
      ((isLift_signAct _ (hmem k)).2.2.2.2 r hr0.1).symm
    rw [← hfr k r hr0] at hchange
    rcases hsign with hs | hs
    · have e0 := hs 0 trivial
      have eπ := hs Real.pi trivial
      simp only [turnAt_zero, turnAt_pi] at e0 eπ
      rw [e0, eπ] at hchange
      rw [hchange, vecPart_turn]
    · have e0 := hs 0 trivial
      have eπ := hs Real.pi trivial
      simp only [turnAt_zero, turnAt_pi] at e0 eπ
      rw [e0, eπ, turn_neg, neg_inj] at hchange
      rw [hchange, vecPart_turn]
  -- in the limit the imaginary part is fixed by the action of the group at the vertex
  have hfix : ∀ k, f k 0 (vecPart (ν 0)) = vecPart (ν 0) := by
    intro k
    have hs0 : signAct (halfTurnAt k) (0 : Coord 3) = 0 := coord_ext fun l => by simp
    have hνc : ContinuousAt ν 0 := hν.continuousAt (hN.mem_nhds h0N)
    have hfc : ContinuousAt (f k) 0 := (hf k).continuousAt ((A.isOpen_domain i).mem_nhds h0)
    have hline : Tendsto (fun t : ℝ => t • pt 1 1 1) (𝓝[>] 0) (𝓝 (0 : Coord 3)) := by
      have : ContinuousAt (fun t : ℝ => t • pt 1 1 1) 0 := by fun_prop
      simpa [ContinuousAt] using this.tendsto.mono_left nhdsWithin_le_nhds
    have hsc : ContinuousAt (fun r : Coord 3 => vecPart (ν (signAct (halfTurnAt k) r))) 0 :=
      vecPartCLM.continuous.continuousAt.comp
        (ContinuousAt.comp (g := ν) (by rwa [hs0]) (continuous_signAct _).continuousAt)
    have hrc : ContinuousAt (fun r : Coord 3 => f k r (vecPart (ν r))) 0 :=
      hfc.clm_apply (vecPartCLM.continuous.continuousAt.comp hνc)
    have h1 := hsc.tendsto.comp hline
    have h2 := hrc.tendsto.comp hline
    have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), vecPart (ν (signAct (halfTurnAt k) (t • pt 1 1 1))) =
        f k (t • pt 1 1 1) (vecPart (ν (t • pt 1 1 1))) := by
      filter_upwards [self_mem_nhdsWithin, hline (ball_mem_nhds 0 hρ)] with t ht htρ
      exact hturn k _ (by simpa using htρ) fun l => by
        fin_cases l <;> simpa using (ne_of_gt ht)
    have := tendsto_nhds_unique (h1.congr' hev) h2
    rw [hs0] at this
    exact this.symm
  obtain ⟨Q, hQ, hQd⟩ := exists_frame_vertex c.bundle hax h0
  obtain ⟨q, hq⟩ := exists_lifts hQ
  set y := star Q (vecPart (ν 0)) with hy
  have hQy : Q y = vecPart (ν 0) :=
    congrArg (fun T : End3 => T (vecPart (ν 0))) (lifts_star hq).2
  have hdiag : ∀ k, Matrix.toEuclideanCLM (𝕜 := ℝ)
      (Matrix.diagonal fun j => ((halfTurnAt k j : ℤ) : ℝ)) y = y := fun k => by
    have hs : ∀ v, star Q (Q v) = v := fun v =>
      congrArg (fun T : End3 => T v) (star_mul_self_of_lifts hq)
    have e := congrArg (fun T : End3 => star Q (T y)) (hQd _ (hmem k) (f k) (hf k) (hfr k))
    exact (hs _).symm.trans (e.symm.trans (by
      show star Q (f k 0 (Q y)) = y
      rw [hQy, hfix, hy]))
  have hy0 : y = 0 := coord_ext fun l => by
    have hne : ∀ l : Fin 3, l ≠ l + 1 := by decide
    have e : FlatModel.ofMatrix (Matrix.diagonal fun j => ((halfTurnAt (l + 1) j : ℤ) : ℝ)) y l =
        y l := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v l) (hdiag (l + 1))
    rw [ofMatrix_apply] at e
    simp [Matrix.diagonal_apply, halfTurnAt, hne] at e
    show y l = 0
    linarith
  have hv0 : vecPart (ν 0) = 0 := by rw [← hQy, hy0, map_zero]
  have hν0 : ν 0 = ((ν 0).re : ℍ[ℝ]) := by
    have e := fun l => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v l) hv0
    ext
    · simp
    · simpa [vecPart] using e 0
    · simpa [vecPart] using e 1
    · simpa [vecPart] using e 2
  have hl := hlift 0 h0N
  have hn := hl.1
  rw [hν0, Quaternion.norm_coe, Real.norm_eq_abs] at hn
  rcases (abs_eq zero_le_one).1 hn with e | e
  · rw [hν0, e] at hl
    exact eq_of_lifts (by simpa using hl) liftsRotation_one
  · rw [hν0, e] at hl
    exact eq_of_lifts (by simpa using hl) liftsRotation_neg_one

/-- **Markings at a vertex are strong.**  On a connected bifold the identity is the only
automorphism of a connection that is marked near a vertex. -/
theorem eq_one_of_vertex [PreconnectedSpace M] (hτ : c.IsIso c τ) {i : A.Index}
    (hax : A.axes i = Finset.univ) (h0 : (0 : Coord 3) ∈ A.domain i)
    (hU : U \ w ∈ 𝓝 (A.chart i 0)) {j : A.Index} {x : Coord 3} (hx : x ∈ A.domain j) :
    τ j x = 1 :=
  eq_one_of_eq_one hτ h0 (eq_one_at_vertex hτ hax h0 hU) hx

end GaugeAnalysis.StrongMarking

end
