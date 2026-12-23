/-
Isomorphisms of bundles extend over a point.
-/
import Canon.Lemmas.Gauge.RemovableSingularity.LineExtension
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.AlongMap
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.FormAlong
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holonomy.LoopMap

/-!
# Isomorphisms of bundles near a removable point

Let isomorphisms of two bundles of quaternion algebras be given near each point of a manifold of
dimension at least two close to a point `c`, but not at `c`.  If they keep the connections and agree
with each other on a dense set, then they are one isomorphism which extends over `c`: in gauges it
is a bounded solution of a linear differential equation with smooth coefficients.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCovered_of_removable`: closed sets over
  which such solutions extend.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_isCovered_of_ne`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Filter Manifold Module

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- **A removable point** of a bounded solution of a total differential equation. -/
private theorem exists_contDiffAt_of_hasFDerivAt {P G : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup G] [NormedSpace ℝ G]
    [FiniteDimensional ℝ G] (hP : 1 < finrank ℝ P) {Ψ : P × G → P →L[ℝ] G} {s : Set P} {c : P}
    (hs : s ∈ 𝓝 c) (hΨ : ContDiffOn ℝ ∞ Ψ (s ×ˢ univ)) {f : P → G}
    (hf : ∀ z ∈ s, z ≠ c → HasFDerivAt f (Ψ (z, f z)) z) {C : ℝ}
    (hC : ∀ z ∈ s, z ≠ c → ‖f z‖ ≤ C) :
    ∃ g, ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ g z ∧ (z ≠ c → f z = g z) := by
  have := FiniteDimensional.complete ℝ G
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 hs
  -- the point is moved to zero
  let g (z : P) : G := f (c + z)
  set U := ball (0 : P) r \ ((⊥ : Submodule ℝ P) : Set P)
  have hU {z : P} (hz : z ∈ ball (0 : P) r) : c + z ∈ closedBall c r := by
    simpa using (mem_ball_zero_iff.1 hz).le
  have hU0 {z : P} (hz : z ∈ U) : c + z ≠ c := fun h => hz.2 (by simpa using h)
  have hg {z : P} (hz : z ∈ U) : HasFDerivAt g (Ψ (c + z, g z)) z :=
    (hasFDerivAt_comp_add_left c).2 (hf _ (hrs (hU hz.1)) (hU0 hz))
  obtain ⟨B, hB⟩ := ((isCompact_closedBall c r).prod
    (isCompact_closedBall (0 : G) C)).exists_bound_of_continuousOn
      (hΨ.continuousOn.mono (prod_mono hrs (subset_univ _)))
  have hℓ (x : P) : (⊥ : Submodule ℝ P) ⊔ .span ℝ {x} ≠ ⊤ := fun h => by
    rw [bot_sup_eq] at h
    exact hP.not_ge (finrank_le_one x fun w =>
      Submodule.mem_span_singleton.1 (h ▸ Submodule.mem_top))
  have hcl : IsClosed ((⊥ : Submodule ℝ P) : Set P) := by simp
  have hb (z : P) (hz : z ∈ U) : ‖fderiv ℝ g z‖ ≤ B := by
    rw [(hg hz).fderiv]
    exact hB _ ⟨hU hz.1, mem_closedBall_zero_iff.2 (hC _ (hrs (hU hz.1)) (hU0 hz))⟩
  set G' := extendFrom U g
  have hd (z : P) (hz : z ∈ U) : DifferentiableAt ℝ g z := (hg hz).differentiableAt
  have hG {z : P} (hz : z ∈ U) : G' z = g z :=
    extendFrom_eq (subset_closure hz) (hd z hz).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G' (ball 0 r) :=
    Gauge.RemovableSingularity.continuousOn_extendFrom_of_norm_fderiv_le hℓ hcl isOpen_ball
      (convex_ball 0 r) hd hb
  have hG' {z : P} (hz : z ∈ ball (0 : P) r) : HasFDerivAt G' (Ψ (c + z, G' z)) z :=
    Gauge.RemovableSingularity.hasFDerivAt_extendFrom hℓ hcl isOpen_ball (convex_ball 0 r) hd hb
      (f' := fun z => Ψ (c + z, G' z)) (hΨ.continuousOn.comp
        ((continuous_const_add c).continuousOn.prodMk hGc) fun z hz => ⟨hrs (hU hz), trivial⟩)
          (fun z hz => by rw [(hg hz).fderiv, hG hz]) hz
  have h1 (n : ℕ) : ContDiffOn ℝ n G' (ball 0 r) := by
    induction n with
    | zero => exact contDiffOn_zero.2 hGc
    | succ n ih =>
      rw [Nat.cast_succ]
      refine (contDiffOn_succ_iff_fderiv_of_isOpen isOpen_ball).2
        ⟨fun z hz => (hG' hz).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact ((hΨ.of_le (by exact_mod_cast le_top)).comp ((contDiff_const.add
        contDiff_id).contDiffOn.prodMk ih) fun z hz => ⟨hrs (hU hz), trivial⟩).congr
          fun z hz => (hG' hz).fderiv
  refine ⟨fun z => G' (z - c), ?_⟩
  filter_upwards [ball_mem_nhds c hr] with z hz
  have h3 : z - c ∈ ball (0 : P) r := by simpa [dist_eq_norm] using hz
  refine ⟨ContDiffAt.comp z ((contDiffOn_infty.2 h1).contDiffAt (isOpen_ball.mem_nhds h3))
    (contDiffAt_id.sub contDiffAt_const), fun hzc => ?_⟩
  have h2 : z - c ∈ U := ⟨h3, by simpa [sub_eq_zero] using hzc⟩
  simp [hG h2, g]

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **A removable point** of a linear map which carries the connection `a'` to `a`. -/
private theorem exists_contDiffAt_of_fderiv_eq [FiniteDimensional ℝ P] (hP : 1 < finrank ℝ P)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (b : V →L[ℝ] V →L[ℝ] V) {s : Set P} {c : P} (hs : s ∈ 𝓝 c) {a a' : P → P →L[ℝ] V}
    (ha : ContDiffOn ℝ ∞ a s) (ha' : ContDiffOn ℝ ∞ a' s) {u : P → V →L[ℝ] V}
    (hd : ∀ z ∈ s, z ≠ c → DifferentiableAt ℝ u z)
    (hu : ∀ z ∈ s, z ≠ c → ∀ v p, fderiv ℝ u z v p = u z (b (a' z v) p) - b (a z v) (u z p))
    {C : ℝ} (hC : ∀ z ∈ s, z ≠ c → ‖u z‖ ≤ C) :
    ∃ g, ∀ᶠ z in 𝓝 c, ContDiffAt ℝ ∞ g z ∧ (z ≠ c → u z = g z) := by
  let L := ContinuousLinearMap.compL ℝ V V V
  have h1 {a : P → P →L[ℝ] V} (ha : ContDiffOn ℝ ∞ a s) :
      ContDiffOn ℝ ∞ (fun z : P × (V →L[ℝ] V) => b.comp (a z.1)) (s ×ˢ univ) :=
    contDiffOn_const.clm_comp (ha.comp contDiffOn_fst fun z hz => hz.1)
  refine exists_contDiffAt_of_hasFDerivAt hP hs
    (Ψ := fun z => (L z.2).comp (b.comp (a' z.1)) - (L.flip z.2).comp (b.comp (a z.1)))
    (((L.contDiff.comp_contDiffOn contDiffOn_snd).clm_comp (h1 ha')).sub
      ((L.flip.contDiff.comp_contDiffOn contDiffOn_snd).clm_comp (h1 ha))) (fun z hz hzc => ?_) hC
  refine (hd z hz hzc).hasFDerivAt.congr_fderiv (ContinuousLinearMap.ext fun v =>
    ContinuousLinearMap.ext fun p => ?_)
  simp [hu z hz hzc, L]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n}
  {F : QuaternionBundle T} {F' : QuaternionBundle T'}

/-- **The derivative of an isomorphism of bundles** which keeps the connections, in gauges. -/
private theorem QuaternionBundle.IsBundleMap.fderiv_readMap {j : OpenPartialHomeomorph N M}
    {W : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {B : N → Matrix (Fin n) (Fin n) ℝ}
    (h : F'.IsBundleMap F j W B 0) {k : T.Index} {l : T'.Index} {s : Set P} {q : P → N}
    {r' : P → T'.piece l} {r : P → T.piece k} (h' : IsPieceMap s q r')
    (hr : IsPieceMap s (j ∘ q) r) {z : P} (hz : z ∈ s) (hj : q z ∈ j.source) :
    DifferentiableAt ℝ (fun y => F'.readMap F.toMetricBundle j W k l (q y)) z ∧
      ∀ v p, fderiv ℝ (fun y => F'.readMap F.toMetricBundle j W k l (q y)) z v p =
        F'.readMap F.toMetricBundle j W k l (q z) ⁅F'.along r' z v, p⁆ -
          ⁅F.along r z v, F'.readMap F.toMetricBundle j W k l (q z) p⁆ := by
  set u := F'.readMap F.toMetricBundle j W k l
  have hl : q z ∈ T'.source l := h'.mem_source hz
  have hk : j (q z) ∈ T.source k := hr.mem_source hz
  have hq : ContMDiffAt 𝓘(ℝ, P) I' ∞ q z :=
    ((contMDiff_subtype_val (U := T'.piece l)).contMDiffAt.comp z
      (h'.contMDiffAt hz)).congr_of_eventuallyEq (h'.eventuallyEq hz).symm
  have hu := h.isCovered k l (q z) hj hk hl
  have hd : DifferentiableAt ℝ (fun y => u (q y)) z :=
    (hu.comp z hq).contDiffAt.differentiableAt (by simp)
  refine ⟨hd, fun v p => ?_⟩
  -- the section which is constant in the gauge of `F'`
  let ψ (x : N) : ℍ[ℝ] := (F'.turn l x).symm p
  let φ (x : M) : ℍ[ℝ] := W (j.symm x) (ψ (j.symm x))
  have hψ : F'.read l ψ = fun _ => p := funext fun x => (F'.turn l x).apply_symm_apply p
  have hφu {y : N} (hy : y ∈ j.source) : F.read k φ (j y) = u y p := by
    simp [MetricBundle.read, φ, ψ, j.left_inv hy, u, MetricBundle.readMap]
  have hψd : F'.IsDiffAt ψ (q z) := (MetricBundle.isDiffAt_iff hl).2 (hψ ▸ mdifferentiableAt_const)
  have hφd : F.IsDiffAt φ (j (q z)) := by
    refine (MetricBundle.isDiffAt_iff hk).2 ((((hu.clm_apply
      (contMDiffAt_const (c := p))).comp_of_eq (h.contMDiffOn_symm.contMDiffAt
        (j.open_target.mem_nhds (j.map_source hj))) (j.left_inv hj)).congr_of_eventuallyEq
          ?_).mdifferentiableAt (by simp))
    filter_upwards [j.open_target.mem_nhds (j.map_source hj)] with x hx
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ j.source, j y = x := ⟨j.symm x, j.map_target hx, j.right_inv hx⟩
    rw [hφu hy, Function.comp_apply, j.left_inv hy]
  have h1 := h'.fderiv_read hz hψd v
  have h2 := hr.fderiv_read hz hφd v
  have h3 : F'.gradient ψ (q z) = formMap (B (q z)) (W (q z)).symm (F.gradient φ (j (q z))) := by
    refine PiLp.ext fun i => ?_
    have h4 : ψ =ᶠ[𝓝 (q z)] fun y => (W y).symm (φ (j y)) := by
      filter_upwards [j.open_source.mem_nhds hj] with y hy
      simp [φ, j.left_inv hy]
    rw [MetricBundle.gradient_apply, MetricBundle.deriv_congr_of_eventuallyEq h4,
      h.deriv_comp i hj hφd, formMap_apply_eq]
    simp [Ring.lie_def]
  have h4 := mfderiv_comp z ((h.contMDiffAt hj).mdifferentiableAt (by simp))
    (hq.mdifferentiableAt (by simp))
  have h5 : (fun y => F.read k φ ((j ∘ q) y)) =ᶠ[𝓝 z] fun y => u (q y) p := by
    filter_upwards [hq.continuousAt.preimage_mem_nhds (j.open_source.mem_nhds hj)] with y hy
      using hφu hy
  have h6 : fderiv ℝ (fun y => u (q y) p) z v = fderiv ℝ (fun y => u (q y)) z v p := by
    rw [(hd.hasFDerivAt.clm_apply (hasFDerivAt_const p z)).fderiv]
    simp
  rw [hψ, h3, h.value_formMap hj] at h1
  rw [h5.fderiv_eq, h6, h4] at h2
  have h7 (x : ℍ[ℝ]) : u (q z) (F'.turn l (q z) ((W (q z)).symm x)) = F.turn k (j (q z)) x := by
    simp [u, MetricBundle.readMap]
  have h8 := congrArg (u (q z)) h1
  rw [h7, fderiv_fun_const, Pi.zero_apply, zero_apply, zero_add] at h8
  rw [Function.comp_apply, hφu hj] at h2
  exact eq_sub_of_add_eq (h2.trans h8.symm)

omit [FiniteDimensional ℝ E] in
/-- Maps into the domain of a gauge. -/
private theorem exists_isPieceMap {q : P → M} {s : Set P} (hs : IsOpen s)
    (hq : ContMDiffOn 𝓘(ℝ, P) I ∞ q s) {k : T.Index} (hk : MapsTo q s (T.source k)) {p : P}
    (hp : p ∈ s) : ∃ r : P → T.piece k, IsPieceMap s q r := by
  classical
  let r (z : P) : T.piece k := if hz : z ∈ s then ⟨q z, hk hz⟩ else ⟨q p, hk hp⟩
  have hr {z : P} (hz : z ∈ s) : (r z : M) = q z := congrArg Subtype.val (dif_pos hz)
  refine ⟨r, hs, fun z hz => ((ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ?_).contMDiffWithinAt, hr⟩
  refine (hq.contMDiffAt (hs.mem_nhds hz)).congr_of_eventuallyEq ?_
  filter_upwards [hs.mem_nhds hz] with y hy using hr hy

variable {T₁ : MetricFrame I M n} {F₁ : QuaternionBundle T₁} {D : Set M}

omit [FiniteDimensional ℝ E] in
/-- Isomorphisms which agree on a dense set. -/
private theorem eq_of_dense (hD : Dense D) {s s' : Set M} {hs : IsOpen s} {hs' : IsOpen s'}
    {W W' : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (h : F₁.IsCovered F.toMetricBundle (.ofSet s hs) W)
    (h' : F₁.IsCovered F.toMetricBundle (.ofSet s' hs') W') {z : M} (hz : z ∈ s) (hz' : z ∈ s')
    (hW : ∀ y ∈ s, y ∈ s' → y ∈ D → W y = W' y) : W z = W' z := by
  have hk := T.mem_source_index z
  have hl := T₁.mem_source_index z
  set k := T.index z
  set l := T₁.index z
  have h1 := tendsto_nhds_unique_of_frequently_eq (h k l z hz hk hl).continuousAt
    (h' k l z hz' hk hl).continuousAt <| by
      refine (mem_closure_iff_frequently.1 (hD z)).mp ?_
      filter_upwards [hs.mem_nhds hz, hs'.mem_nhds hz'] with y hy hy' hyD
      rw [MetricBundle.readMap, MetricBundle.readMap, hW y hy hy' hyD]
      rfl
  refine LinearIsometryEquiv.ext fun v => (F.turn k z).injective ?_
  simpa [MetricBundle.readMap] using DFunLike.congr_fun h1 (F₁.turn l z v)

/-- **Isomorphisms of bundles extend over a closed set** if they keep the connections and bounded
solutions of linear differential equations extend over the set. -/
theorem QuaternionBundle.exists_isCovered_of_removable [I.Boundaryless] {S : Set M}
    (hS : IsClosed S) (hS' : Dense Sᶜ) {c : M} (hr : ∀ {a a' : E → E →L[ℝ] ℍ[ℝ]}
      {u : E → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}, (∀ᶠ z in 𝓝 (extChartAt I c c), ContDiffAt ℝ ∞ a z ∧
        ContDiffAt ℝ ∞ a' z ∧ ((extChartAt I c).symm z ∉ S → ContDiffAt ℝ ∞ u z ∧ ‖u z‖ ≤ 1 ∧
          ∀ v p, fderiv ℝ u z v p = u z ⁅a' z v, p⁆ - ⁅a z v, u z p⁆)) →
      ∃ g : E → ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ᶠ z in 𝓝 (extChartAt I c c), ContDiffAt ℝ ∞ g z ∧
        ((extChartAt I c).symm z ∉ S → u z = g z)) (hD : Dense D) {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (h : ∀ᶠ y in 𝓝 c, y ∉ S → ∃ (s : Set M) (hs : IsOpen s) (W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (B : M → Matrix (Fin n) (Fin n) ℝ), y ∈ s ∧ F₁.IsBundleMap F (.ofSet s hs) W B 0 ∧
        ∀ z ∈ s, z ∈ D → W z = V z) :
    ∃ (s : Set M) (hs : IsOpen s) (W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), c ∈ s ∧
      F₁.IsCovered F.toMetricBundle (.ofSet s hs) W ∧ ∀ z ∈ s, z ∉ S → z ∈ D → W z = V z := by
  classical
  obtain ⟨O, hO, hOo, hcO⟩ := eventually_nhds_iff.1 h
  choose s hs W B hys hW hWV using hO
  let W₀ (y : M) : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ] := if hy : y ∈ O ∧ y ∉ S then W y hy.1 hy.2 y else .refl ℝ ℍ[ℝ]
  have hW₀ {y : M} (hy : y ∈ O) (hyc : y ∉ S) : W₀ =ᶠ[𝓝 y] W y hy hyc := by
    filter_upwards [(hs y hy hyc).mem_nhds (hys y hy hyc), hOo.mem_nhds hy,
      hS.isOpen_compl.mem_nhds hyc] with z hz hzO hzc
    refine (dif_pos ⟨hzO, hzc⟩).trans (eq_of_dense hD (hW z hzO hzc).isCovered
      (hW y hy hyc).isCovered (hys z hzO hzc) hz fun w hw hw' hwD => ?_)
    rw [hWV z hzO hzc w hw hwD, hWV y hy hyc w hw' hwD]
  have hk := T.mem_source_index c
  have hl := T₁.mem_source_index c
  set k := T.index c
  set l := T₁.index c
  -- the isomorphism in coordinates
  set q := (extChartAt I c).symm
  set z₀ := extChartAt I c c
  have hz₀ : q z₀ = c := extChartAt_to_inv c
  set t := (extChartAt I c).target ∩ q ⁻¹' (O ∩ (T.source k ∩ T₁.source l))
  have ht : IsOpen t := (continuousOn_extChartAt_symm c).isOpen_inter_preimage
    (isOpen_extChartAt_target c) (hOo.inter ((T.isOpen_source k).inter (T₁.isOpen_source l)))
  have hzt : z₀ ∈ t := ⟨mem_extChartAt_target c, by rw [mem_preimage, hz₀]; exact ⟨hcO, hk, hl⟩⟩
  have hq : ContMDiffOn 𝓘(ℝ, E) I ∞ q t := (contMDiffOn_extChartAt_symm c).mono inter_subset_left
  obtain ⟨r, hr'⟩ := exists_isPieceMap ht hq (k := k) (fun z hz => hz.2.2.1) hzt
  obtain ⟨r₁, hr₁⟩ := exists_isPieceMap (T := T₁) ht hq (k := l) (fun z hz => hz.2.2.2) hzt
  let u (y : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := F₁.readMap F.toMetricBundle (.refl M) W₀ k l y
  have hu (z : E) (hz : z ∈ t) (hzc : q z ∉ S) : ContDiffAt ℝ ∞ (fun z => u (q z)) z ∧
      ∀ v p, fderiv ℝ (fun z => u (q z)) z v p =
        u (q z) ⁅F₁.along r₁ z v, p⁆ - ⁅F.along r z v, u (q z) p⁆ := by
    have h1 := (hW (q z) hz.2.1 hzc).fderiv_readMap hr₁ hr' hz (hys (q z) hz.2.1 _)
    have h2 : u =ᶠ[𝓝 (q z)] F₁.readMap F.toMetricBundle (.ofSet _ (hs (q z) hz.2.1 hzc))
        (W (q z) hz.2.1 hzc) k l := by
      filter_upwards [hW₀ hz.2.1 hzc] with y hy
      show F₁.readMap F.toMetricBundle (.refl M) W₀ k l y = _
      rw [MetricBundle.readMap, hy]
      rfl
    have hqz := hq.contMDiffAt (ht.mem_nhds hz)
    have h3 := hqz.continuousAt.eventually h2
    have h4 := (hW (q z) hz.2.1 hzc).isCovered k l (q z) (hys (q z) hz.2.1 _) hz.2.2.1 hz.2.2.2
    rw [← h2.self_of_nhds] at h1
    exact ⟨(h4.comp z hqz).contDiffAt.congr_of_eventuallyEq h3, fun v p => by
      rw [EventuallyEq.fderiv_eq (𝕜 := ℝ) h3]
      exact h1.2 v p⟩
  obtain ⟨g, hg⟩ := hr (a := F.along r) (a' := F₁.along r₁) (u := fun z => u (q z)) <| by
    filter_upwards [ht.mem_nhds hzt] with z hz
    exact ⟨(F.contDiffOn_along ht hr'.contMDiffOn).contDiffAt (ht.mem_nhds hz),
      (F₁.contDiffOn_along ht hr₁.contMDiffOn).contDiffAt (ht.mem_nhds hz), fun hzS =>
        ⟨(hu z hz hzS).1, LinearIsometry.norm_toContinuousLinearMap_le
          (LinearIsometryEquiv.toLinearIsometry _), (hu z hz hzS).2⟩⟩
  let G (y : M) : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := g (extChartAt I c y)
  have hG : ∀ᶠ y in 𝓝 c, ContMDiffAt I 𝓘(ℝ, ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∞ G y ∧ (y ∉ S → u y = G y) := by
    filter_upwards [(continuousAt_extChartAt c).eventually hg,
      (isOpen_extChartAt_source (I := I) c).mem_nhds (mem_extChartAt_source c)] with y hy hyc
    have h1 : q (extChartAt I c y) = y := (extChartAt I c).left_inv hyc
    exact ⟨hy.1.comp_contMDiffAt (contMDiffAt_extChartAt' (by rwa [← extChartAt_source I])),
      fun hyS => by simpa only [h1] using hy.2 (by rwa [h1])⟩
  obtain ⟨O', hO', hOo', hcO'⟩ := eventually_nhds_iff.1 (hG.and
    ((((T.isOpen_source k).inter (T₁.isOpen_source l)).eventually_mem ⟨hk, hl⟩).and
      (hOo.eventually_mem hcO)))
  -- the isomorphisms of the fibres
  have h1 (y : M) (hy : y ∈ O') : ∃ e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], ∀ p, e p = G y p := by
    refine ⟨(⟨G y, fun p => ?_⟩ : ℍ[ℝ] →ₗᵢ[ℝ] ℍ[ℝ]).toLinearIsometryEquiv rfl, fun p => rfl⟩
    refine tendsto_nhds_unique_of_frequently_eq
      ((hO' y hy).1.1.continuousAt.clm_apply (continuousAt_const (y := p))).norm continuousAt_const
      (((mem_closure_iff_frequently.1 (hS' y)).and_eventually (hOo'.mem_nhds hy)).mono
        fun z hz => ?_)
    rw [← (hO' z hz.2).1.2 hz.1]
    exact LinearIsometryEquiv.norm_map _ p
  choose! e he using h1
  refine ⟨O', hOo', fun y => (F₁.turn l y).trans ((e y).trans (F.turn k y).symm), hcO',
    fun k' l' x hx hk' hl' => ?_, fun z hz hzS hzD => ?_⟩
  · have hk' : x ∈ T.source k' := hk'
    refine ((F.contMDiffAt_change hk' (hO' x hx).2.1.1).clm_comp ((hO' x hx).1.1.clm_comp
      (F₁.contMDiffAt_change (hO' x hx).2.1.2 hl'))).congr_of_eventuallyEq ?_
    filter_upwards [hOo'.mem_nhds hx] with y hy
    refine ContinuousLinearMap.ext fun p => ?_
    simp [MetricBundle.readMap, MetricBundle.change_apply, he y hy]
  · rw [← hWV z (hO' z hz).2.2 hzS z (hys z _ hzS) hzD, ← (hW₀ (hO' z hz).2.2 hzS).self_of_nhds]
    refine LinearIsometryEquiv.ext fun v => (F.turn k z).injective ?_
    have h2 := DFunLike.congr_fun ((hO' z hz).1.2 hzS) (F₁.turn l z v)
    simpa [he z hz, u, MetricBundle.readMap] using h2.symm

/-- **Isomorphisms of bundles extend over a point** if they keep the connections. -/
theorem QuaternionBundle.exists_isCovered_of_ne [I.Boundaryless] [T2Space M]
    (hE : 1 < finrank ℝ E) (hD : Dense D) {V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {c : M}
    (h : ∀ᶠ y in 𝓝[≠] c, ∃ (s : Set M) (hs : IsOpen s) (W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (B : M → Matrix (Fin n) (Fin n) ℝ), y ∈ s ∧ F₁.IsBundleMap F (.ofSet s hs) W B 0 ∧
        ∀ z ∈ s, z ∈ D → W z = V z) :
    ∃ (s : Set M) (hs : IsOpen s) (W : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), c ∈ s ∧
      F₁.IsCovered F.toMetricBundle (.ofSet s hs) W ∧ ∀ z ∈ s, z ≠ c → z ∈ D → W z = V z := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  refine exists_isCovered_of_removable isClosed_singleton ?_ (fun {a a' u} hu => ?_) hD
    (eventually_nhdsWithin_iff.1 h)
  · have : (𝓝[≠] c).NeBot := by
      refine ⟨fun h => ?_⟩
      have h1 := extChartAt_image_nhds_mem_nhds_of_boundaryless (I := I)
        (((isOpen_singleton_iff_punctured_nhds c).2 h).mem_nhds rfl)
      have := Module.punctured_nhds_neBot ℝ E (extChartAt I c c)
      rw [image_singleton, ← mem_interior_iff_mem_nhds, interior_singleton] at h1
      exact h1
    exact dense_compl_singleton c
  · have h1 {z : E} (hz : z ∈ (extChartAt I c).target) (hzc : z ≠ extChartAt I c c) :
        (extChartAt I c).symm z ∉ ({c} : Set M) := fun h => hzc <| by
      rw [← (extChartAt I c).right_inv hz]
      exact congrArg (extChartAt I c) h
    obtain ⟨s, hs, hso, hcs⟩ := _root_.eventually_nhds_iff.1
      (hu.and ((isOpen_extChartAt_target (I := I) c).eventually_mem (mem_extChartAt_target c)))
    obtain ⟨g, hg⟩ := exists_contDiffAt_of_fderiv_eq hE
      (ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip) (hso.mem_nhds hcs)
      (a := a) (a' := a') (u := u) (fun z hz => (hs z hz).1.1.contDiffWithinAt)
      (fun z hz => (hs z hz).1.2.1.contDiffWithinAt)
      (fun z hz hzc => ((hs z hz).1.2.2 (h1 (hs z hz).2 hzc)).1.differentiableAt (by simp))
      (fun z hz hzc v p => by
        rw [((hs z hz).1.2.2 (h1 (hs z hz).2 hzc)).2.2]
        simp [Ring.lie_def]) (C := 1) fun z hz hzc => ((hs z hz).1.2.2 (h1 (hs z hz).2 hzc)).2.1
    refine ⟨g, hg.mono fun z hz => ⟨hz.1, fun hzc => hz.2 fun h => hzc ?_⟩⟩
    rw [h, extChartAt_to_inv]
    rfl

end FurtherProofs.InstantonKnot
