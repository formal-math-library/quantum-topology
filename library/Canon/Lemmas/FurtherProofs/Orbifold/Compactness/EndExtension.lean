/-
Extension of gauge transformations along cylindrical ends of orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.MovedExtension
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.End
import Canon.Lemmas.FurtherProofs.PropertyP.Compactness.Collapse

/-!
# Extending gauge transformations along a cylindrical end of an orbifold

On a cylindrical end gauge transformations which are defined near a small hole extend to the whole
complement of the hole: their values at later times are those at the time of the hole.  So if all
components of the strata of an orbifold have ends, then they extend from small holes at all points.

## Main results

* `FurtherProofs.Orbifold.MetricFrame.End.map_mem_iff`: the lines on an end lie in strata.
* `FurtherProofs.Orbifold.MetricFrame.End.extendsFrom`: extension on an end.
* `FurtherProofs.Orbifold.IsEndSystem.hasOuterExtension`: extension from small holes.
-/

open scoped ContDiff Quaternion Topology
open Set Manifold Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

/-- A smooth function of bounded times, the identity near zero and constant at negative times. -/
private theorem exists_boundedTime {ρ : ℝ} (hρ : 0 < ρ) : ∃ (r : ℝ) (κ : ℝ → ℝ), 0 < r ∧ r < ρ ∧
    ContDiff ℝ ∞ κ ∧ (∀ t, |t| < r → κ t = t) ∧ (∀ t, r ≤ |t| → r ≤ |κ t|) ∧ (∀ t, |κ t| ≤ ρ) ∧
      ∀ t, t ≤ -ρ / 2 → κ t = -ρ := by
  obtain ⟨C, r, hr, hrρ, hC, h1, h2, h3, h4⟩ := PropertyP.exists_collapse (F := PUnit.{1}) hρ
  have h5 (z : ℝ × PUnit.{1}) : ‖z‖ = |z.1| := by simp [Prod.norm_def]
  simp only [h5] at h1 h2 h3
  exact ⟨r, fun t => (C (t, 0)).1, hr, hrρ, contDiff_fst.comp (hC.comp (contDiff_prodMk_left 0)),
    fun t ht => congrArg Prod.fst (h1 _ ht), fun t => h2 (t, 0), fun t => h3 (t, 0),
    fun t ht => congrArg Prod.fst (h4 _ (.inl ht))⟩

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {V : Type*} [NormedAddCommGroup V]
  [InnerProductSpace ℝ V]

/-- Smooth sections over a cylinder are smooth after a change of the times. -/
private theorem isSmoothAt_time {F : MetricBundle T V} {f : ℝ × X → V} {θ : ℝ × X → ℝ} {p : ℝ × X}
    (hf : F.cylinder.IsSmoothAt f (θ p, p.2)) (hθ : IsSmoothFunctionAt (𝓘(ℝ, ℝ).prod I) θ p) :
    F.cylinder.IsSmoothAt (fun q => f (θ q, q.2)) p := by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I) ∞ (fun q : ℝ × Cover I X =>
      (θ (Prod.map id proj q), q.2)) (Prod.map id lift p) := ContMDiffAt.prodMk hθ contMDiffAt_snd
  refine ContMDiffAt.comp_of_eq hf h1 ?_
  exact Prod.ext (congrArg θ (Prod.ext rfl (proj_lift p.2))) rfl

end

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {n : ℕ} {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {T : MetricFrame I M (n + 1)}

/-- **The lines on an end** lie in strata. -/
theorem MetricFrame.End.map_mem_iff (e : T.End J) {U : Set M} (hU : IsClopenOnStrata I U)
    (y : e.Slice) {s t : ℝ} (hs : 0 < e.sign * s) (ht : 0 < e.sign * t) :
    e.map (s, y) ∈ U ↔ e.map (t, y) ∈ U := by
  have h1 : Convex ℝ {t : ℝ | 0 < e.sign * t} :=
    convex_halfSpace_gt (IsLinearMap.isLinearMap_smul e.sign) 0
  refine mem_iff_of_isClopenOnStratumAt (I := J) (U := e.map ⁻¹' U) h1.isPreconnected
    (fun r hr => ?_) hs ht
  obtain ⟨g, hg⟩ := e.isIdentification (r, y) ((e.mem_source_map _).2 hr)
  exact (hU _).preimage hg.toIsLift

/-- The points of an end are not isolated in their strata. -/
theorem MetricFrame.End.not_isClopenOnStrata {e : T.End J} {p : ℝ × e.Slice}
    (hp : p ∈ e.map.source) : ¬IsClopenOnStrata I {e.map p} := fun h => by
  have h1 := (e.mem_source_map p).1 hp
  have h2 : 0 < e.sign * (2 * p.1) := by linarith
  have h3 := congrArg Prod.fst (e.map.injOn ((e.mem_source_map (2 * p.1, p.2)).2 h2) hp
    ((e.map_mem_iff h p.2 h1 h2).1 rfl))
  have h4 : p.1 = 0 := by linarith [show 2 * p.1 = p.1 from h3]
  exact h1.ne' (by rw [h4, mul_zero])

variable [I.Boundaryless] [J.Boundaryless]

/-- Gauge transformations extend from small holes at all points of a cylindrical end which goes to
infinity. -/
theorem MetricFrame.End.extendsFrom {e : T.End J}
    (he : ∀ c : ℝ, 0 < c → IsClosed (e.map '' {p | c ≤ e.sign * p.1})) {F : QuaternionBundle T}
    {F' : QuaternionBundle e.frame}
    (hF : F'.cylinder.toMetricBundle.IsIdentification F.toMetricBundle e.map) {p : ℝ × e.Slice}
    (hp : p ∈ e.map.source) : F.ExtendsFrom (e.map p) := by
  classical
  obtain ⟨t₀, w₀⟩ := p
  intro N hN
  have hss (t : ℝ) : e.sign * (e.sign * t) = t := by rw [← mul_assoc, e.sign_mul_self, one_mul]
  have has (t : ℝ) : |e.sign * t| = |t| := by rw [abs_mul, e.abs_sign, one_mul]
  obtain ⟨U, O, hU, htU, hO, hwO, hUO⟩ := mem_nhds_prod_iff'.1
    (inter_mem (e.map.open_source.mem_nhds hp) (e.map.continuousAt hp hN))
  obtain ⟨ρ, hρ, hρU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds htU)
  obtain ⟨r, κ, hr, hrρ, hκ, hκr, hκr', hκρ, hκ0⟩ := exists_boundedTime hρ
  obtain ⟨Z, hZ, hZc, hZO⟩ := exists_mem_nhds_isClosed_subset (hO.mem_nhds hwO)
  obtain ⟨f, hf, hf1, hf0, hf01⟩ := exists_isSmoothFunction_one_nhds J (s := {w₀}) (t := Z)
    isClosed_singleton (singleton_subset_iff.2 (mem_interior_iff_mem_nhds.2 hZ))
  rw [nhdsSet_singleton] at hf1
  obtain ⟨O₁, hO₁, hO₁o, hwO₁⟩ := eventually_nhds_iff.1 (hf1.and (hO.mem_nhds hwO))
  -- the time at which the values are taken
  set θ : ℝ × e.Slice → ℝ := fun q =>
    t₀ + e.sign * (-ρ + f q.2 * (κ (e.sign * (q.1 - t₀)) + ρ)) with hθ
  set t₁ : ℝ := t₀ - e.sign * ρ with ht₁
  have hθρ (q : ℝ × e.Slice) : |θ q - t₀| ≤ ρ := by
    rw [hθ, add_sub_cancel_left, has, abs_le]
    have h1 := abs_le.1 (hκρ (e.sign * (q.1 - t₀)))
    constructor <;> nlinarith [(hf01 q.2).1, (hf01 q.2).2]
  have hθ1 {q : ℝ × e.Slice} (hq : f q.2 = 0 ∨ e.sign * (q.1 - t₀) ≤ -ρ / 2) : θ q = t₁ := by
    rcases hq with hq | hq
    · simp only [hθ, ht₁, hq]
      ring
    · simp only [hθ, ht₁, hκ0 _ hq]
      ring
  have hθ2 {q : ℝ × e.Slice} (hq : q.2 ∈ O₁) (h1 : |θ q - t₀| < r) : θ q = q.1 := by
    have h2 : θ q = t₀ + e.sign * κ (e.sign * (q.1 - t₀)) := by
      simp only [hθ, (hO₁ _ hq).1]
      ring
    rw [h2, add_sub_cancel_left, has] at h1
    rw [h2, hκr _ (not_le.1 fun h3 => not_lt.2 (hκr' _ h3) h1), hss]
    ring
  have hbox {t : ℝ} {w : e.Slice} (ht : |t - t₀| ≤ ρ) (hw : w ∈ O) :
      (t, w) ∈ e.map.source ∧ e.map (t, w) ∈ N := hUO ⟨hρU (by rwa [Metric.mem_closedBall]), hw⟩
  refine ⟨e.map '' (Metric.ball t₀ r ×ˢ O₁), e.map.image_mem_nhds hp (prod_mem_nhds
    (Metric.ball_mem_nhds t₀ hr) (hO₁o.mem_nhds hwO₁)), ?_, fun K hK v hv => ?_⟩
  · rintro _ ⟨q, hq, rfl⟩
    exact (hbox (le_of_lt (hq.1.trans hrρ)) (hO₁ _ hq.2).2).2
  have hout {t : ℝ} {w : e.Slice} (ht : |t - t₀| ≤ ρ) (hw : w ∈ O) (h1 : e.map (t, w) ∈ K) :
      |t - t₀| < r ∧ w ∈ O₁ := by
    obtain ⟨q, hq, hqe⟩ := hK h1
    obtain rfl : q = (t, w) := e.map.injOn
      (hbox (le_of_lt (hq.1.trans hrρ)) (hO₁ _ hq.2).2).1 (hbox ht hw).1 hqe
    exact hq
  have hθK {q : ℝ × e.Slice} (hq : q.2 ∈ O) (hqK : e.map q ∉ K) :
      (θ q, q.2) ∈ e.map.source ∧ e.map (θ q, q.2) ∈ N \ K := by
    refine ⟨(hbox (hθρ q) hq).1, (hbox (hθρ q) hq).2, fun h1 => ?_⟩
    obtain ⟨h2, h3⟩ := hout (hθρ q) hq h1
    rw [hθ2 h3 h2] at h1
    exact hqK h1
  have ht₁K {w : e.Slice} (hw : w ∈ O) : (t₁, w) ∈ e.map.source ∧ e.map (t₁, w) ∈ N \ K := by
    have h1 : |t₁ - t₀| = ρ := by
      rw [ht₁, sub_sub_cancel_left, abs_neg, has, abs_of_pos hρ]
    exact ⟨(hbox h1.le hw).1, (hbox h1.le hw).2, fun h2 => ((hout h1.le hw h2).1.trans hrρ).ne h1⟩
  have hθs : IsSmoothFunction (𝓘(ℝ, ℝ).prod J) θ := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Cover J e.Slice =>
        f (proj q.2) := ContMDiff.comp (g := f ∘ proj) hf contMDiff_snd
    have h2 : ContMDiff (𝓘(ℝ, ℝ).prod J) 𝓘(ℝ, ℝ) ∞ fun q : ℝ × Cover J e.Slice =>
        κ (e.sign * (q.1 - t₀)) :=
      hκ.contMDiff.comp (contMDiff_const.mul (contMDiff_fst.sub contMDiff_const))
    exact contMDiff_const.add (contMDiff_const.mul (contMDiff_const.add
      (h1.mul (h2.add contMDiff_const))))
  have hs {q : ℝ × e.Slice} (hq : q ∈ e.map.source) (hqK : e.map q ∈ N \ K) :
      F'.cylinder.IsSmoothAt (v ∘ e.map) q := (hF.isSmoothAt_comp_iff hq).2 (hv _ hqK).1
  have hgs {q : ℝ × e.Slice} (hq : q.2 ∈ O) :
      F'.cylinder.IsSmoothAt (fun q => (v (e.map (t₁, q.2)))⁻¹) q := by
    obtain ⟨h1, h2⟩ := ht₁K hq
    exact QuaternionBundle.isSmoothAt_inv (isSmoothAt_time (θ := fun _ => t₁) (hs h1 h2)
      contMDiffAt_const) (norm_ne_zero_iff.1 (by simp [(hv _ h2).2]))
  set V : ℝ × e.Slice → ℍ[ℝ] := fun q =>
    if q.2 ∈ O then v (e.map (θ q, q.2)) * (v (e.map (t₁, q.2)))⁻¹ else 1 with hV
  have hV1 {q : ℝ × e.Slice} (hq : f q.2 = 0 ∨ e.sign * (q.1 - t₀) ≤ -ρ / 2) : V q = 1 := by
    by_cases hqO : q.2 ∈ O
    · simp only [hV, if_pos hqO, hθ1 hq]
      exact mul_inv_cancel₀ (norm_ne_zero_iff.1 (by simp [(hv _ (ht₁K hqO).2).2]))
    · exact if_neg hqO
  have hexp {q : ℝ × e.Slice} (hq : q ∈ e.map.source) {W : M → ℍ[ℝ]} {W' : ℝ × e.Slice → ℍ[ℝ]}
      (hW : ∀ q ∈ e.map.source, W (e.map q) = W' q) (h : F'.cylinder.IsSmoothAt W' q)
      (h' : ‖W' q‖ = 1) : F.IsSmoothAt W (e.map q) ∧ ‖W (e.map q)‖ = 1 := by
    refine ⟨(hF.isSmoothAt_comp_iff hq).1 (h.congr_of_eventuallyEq ?_), by rw [hW q hq, h']⟩
    filter_upwards [e.map.open_source.mem_nhds hq] with y hy using hW y hy
  refine ⟨fun x => if x ∈ e.map.target then V (e.map.symm x) else 1,
    fun x => (v (e.map (t₁, (e.map.symm x).2)))⁻¹, fun x hx => ?_, ?_, ?_⟩
  · by_cases hxt : x ∈ e.map.target
    · obtain ⟨q, hq, rfl⟩ : ∃ q ∈ e.map.source, e.map q = x :=
        ⟨_, e.map.map_target hxt, e.map.right_inv hxt⟩
      have h0 (q : ℝ × e.Slice) (hq : q ∈ e.map.source) :
          (if e.map q ∈ e.map.target then V (e.map.symm (e.map q)) else 1) = V q := by
        rw [if_pos (e.map.map_source hq), e.map.left_inv hq]
      by_cases hqO : q.2 ∈ O
      · obtain ⟨h1, h2⟩ := hθK hqO hx
        refine hexp hq h0 ((QuaternionBundle.isSmoothAt_mul (isSmoothAt_time (hs h1 h2)
          (hθs.isSmoothFunctionAt q)) (hgs hqO)).congr_of_eventuallyEq ?_) ?_
        · filter_upwards [(hO.preimage continuous_snd).mem_nhds hqO] with y hy using if_pos hy
        · simp [hV, hqO, (hv _ h2).2, (hv _ (ht₁K hqO).2).2]
      · have h1 : V =ᶠ[𝓝 q] fun _ => 1 := by
          filter_upwards [(hZc.isOpen_compl.preimage continuous_snd).mem_nhds
            fun h => hqO (hZO h)] with y hy using hV1 (.inl (hf0 _ hy))
        exact hexp hq h0 ((QuaternionBundle.isSmooth_one.isSmoothAt q).congr_of_eventuallyEq h1)
          (by simp [h1.eq_of_nhds])
    · have h1 : 0 < e.sign * t₀ - ρ := by
        have h2 := (e.mem_source_map _).1 (ht₁K hwO).1
        rwa [ht₁, mul_sub, hss] at h2
      have h2 : (fun x => if x ∈ e.map.target then V (e.map.symm x) else 1) =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [(he _ h1).isOpen_compl.mem_nhds fun ⟨q, hq, hqx⟩ => hxt (hqx ▸
          e.map.map_source ((e.mem_source_map q).2 (h1.trans_le hq)))] with y hy
        by_cases hyt : y ∈ e.map.target
        · refine (if_pos hyt).trans (hV1 (.inr (not_lt.1 fun h3 =>
            hy ⟨_, ?_, e.map.right_inv hyt⟩)))
          show e.sign * t₀ - ρ ≤ e.sign * (e.map.symm y).1
          linarith
        · exact if_neg hyt
      exact ⟨(QuaternionBundle.isSmooth_one.isSmoothAt x).congr_of_eventuallyEq h2,
        by simp [h2.eq_of_nhds]⟩
  · rintro _ ⟨q, hq, rfl⟩
    have hqO := (hO₁ _ hq.2).2
    exact hexp (hbox (le_of_lt (hq.1.trans hrρ)) hqO).1 (fun q hq => by rw [e.map.left_inv hq])
      (hgs hqO) (by simp [(hv _ (ht₁K hqO).2).2])
  · rintro _ ⟨⟨q, hq, rfl⟩, -⟩
    have hqO : q.2 ∈ O := (hO₁ _ hq.2).2
    have hqs : q ∈ e.map.source := (hbox (le_of_lt (hq.1.trans hrρ)) hqO).1
    have h1 : θ q = q.1 := by
      have h2 : |e.sign * (q.1 - t₀)| < r := by rw [has]; exact hq.1
      simp only [hθ, (hO₁ _ hq.2).1, hκr _ h2]
      rw [one_mul, neg_add_cancel_comm_assoc, hss]
      ring
    simp only [e.map.map_source hqs, e.map.left_inv hqs, if_true, hV, if_pos hqO, h1]

variable {κ : Type*} {τ : M → ℝ} {Φ : κ → T.End J}

omit [I.Boundaryless] [J.Boundaryless] in
/-- Sets with points on an end which are open and closed in the strata have points far out. -/
theorem IsEndSystem.exists_lt_of_isClopenOnStrata (h : IsEndSystem τ Φ) {U : Set M}
    (hU : IsClopenOnStrata I U) (hne : ∃ x ∈ U, 0 < τ x) (t : ℝ) : ∃ x ∈ U, t < τ x := by
  obtain ⟨x, hx, hx0⟩ := hne
  obtain ⟨k, ⟨s, y⟩, hp, rfl⟩ := h.exists_map_eq hx0
  have h1 : (Φ k).sign * ((Φ k).sign * (max t 0 + 1)) = max t 0 + 1 := by
    rw [← mul_assoc, (Φ k).sign_mul_self, one_mul]
  have h2 : 0 < (Φ k).sign * ((Φ k).sign * (max t 0 + 1)) := by
    rw [h1]
    positivity
  refine ⟨_, ((Φ k).map_mem_iff hU y (((Φ k).mem_source_map _).1 hp) h2).1 hx, ?_⟩
  rw [h.apply_map k _ (((Φ k).mem_source_map _).2 h2), h1]
  linarith [le_max_left t 0]

variable [T2Space M]

/-- **Gauge transformations extend from small holes** at all points of an orbifold with cylindrical
ends, if all components of its strata have ends. -/
theorem IsEndSystem.hasOuterExtension (h : IsEndSystem τ Φ)
    (hτ : ∀ U : Set M, IsClopenOnStrata I U → U.Nonempty → ∃ y ∈ U, 0 < τ y)
    {F : QuaternionBundle T} {F' : ∀ k, QuaternionBundle (Φ k).frame}
    (hF : ∀ k, (F' k).cylinder.toMetricBundle.IsIdentification F.toMetricBundle (Φ k).map) (x : M) :
    F.HasOuterExtension x where
  not_isClopenOnStrata hx := by
    obtain ⟨_, rfl, hy⟩ := hτ _ hx (singleton_nonempty x)
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy
    exact MetricFrame.End.not_isClopenOnStrata hp hx
  exists_extension := by
    by_contra hx
    obtain ⟨y, hy, hy0⟩ := hτ _ F.isClopenOnStrata_extendsFrom.compl ⟨x, hx⟩
    obtain ⟨k, p, hp, rfl⟩ := h.exists_map_eq hy0
    refine hy (MetricFrame.End.extendsFrom (fun c hc => ?_) (hF k) hp)
    convert (isClosed_le (continuous_const (y := c)) h.contMDiff.continuous).sdiff
      (isOpen_biUnion fun m (_ : m ≠ k) => (Φ m).map.open_target) using 1
    ext x
    refine ⟨?_, fun ⟨hx, hxk⟩ => ?_⟩
    · rintro ⟨p, hp, rfl⟩
      have hp' := ((Φ k).mem_source_map p).2 (hc.trans_le hp)
      refine ⟨hp.trans_eq (h.apply_map k p hp').symm, fun h1 => ?_⟩
      obtain ⟨m, hm, hpm⟩ := mem_iUnion₂.1 h1
      exact disjoint_left.1 (h.disjoint hm) hpm ((Φ k).map.map_source hp')
    · obtain ⟨m, q, hq, rfl⟩ := h.exists_map_eq (hc.trans_le hx)
      obtain rfl : m = k := by
        by_contra hm
        exact hxk (mem_biUnion (show m ∈ {m | m ≠ k} from hm) ((Φ m).map.map_source hq))
      exact ⟨q, hx.trans_eq (h.apply_map m q hq), rfl⟩

end FurtherProofs.Orbifold
