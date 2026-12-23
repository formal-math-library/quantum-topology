/-
The branches of the saddles on the rims.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Branch
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Flow

/-!
# The branches of the saddles on the rims

One of the two orbits out of a saddle of index two on a rim goes to the sink in the same box.  The
other leaves the box at the threshold radius over the saddle.  When this orbit comes to the inside
of a disc, the branches of the saddle end at sinks.

## Main definitions

* `RimField.FlowBoxes.HasLines`: the orbits over the saddles of index two come to discs.

## Main results

* `RimField.FlowBoxes.hasBranchesToExtrema`: then the branches of the saddles end at sources and
  at sinks.
-/

noncomputable section

open Set Filter Topology Complex
open Canon Canon.MorseDynamics
open scoped Manifold ContDiff

namespace FurtherProofs.TautFoliation.RimField.FlowBoxes

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {N : ℕ}
  (B : FlowBoxes M N)

/-- The orbits of the old flow from the top of a box over the saddles of index two come to the
inside of a disc. -/
def HasLines : Prop := ∀ i, ∀ w ∈ rimZeros (B.turning i) (-1),
  ∃ j p, B.Enters (B.point i (B.radius * w, 2)) j p ∧ ‖p.1‖ < B.radius

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Of three orbits out of a saddle of index two** two are the same. -/
theorem exists_flow_eq_or [IsManifold (𝓡 3) ∞ M] [T2Space M] {X : M → Space} {φ : ℝ → M → M}
    (hφ : IsFlowOf φ X) (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) {q : M} (hq : IsLinearZero X q 2) {x y z : M}
    (hx : Tendsto (fun t => φ t x) atBot (𝓝 q)) (hy : Tendsto (fun t => φ t y) atBot (𝓝 q))
    (hz : Tendsto (fun t => φ t z) atBot (𝓝 q)) (hxq : x ≠ q) (hyq : y ≠ q) (hzq : z ≠ q)
    (hxy : ∀ T, φ T x ≠ y) : ∃ T, φ T z = x ∨ φ T z = y := by
  obtain ⟨χ, hχ⟩ := hq.exists_chart
  obtain ⟨r, hr, hsub⟩ := exists_coordBox_subset (χ.open_target.mem_nhds
    (hχ.map_center ▸ χ.map_source hχ.mem_source))
  have hline : ∀ {u : M}, u ≠ q → Tendsto (fun t => φ t u) atBot (𝓝 q) → ∃ t s, s ≠ 0 ∧
      EuclideanSpace.single 2 s ∈ coordBox r ∧ φ t u = χ.symm (EuclideanSpace.single 2 s) :=
    fun {u} hu h => by
    obtain ⟨t, hs, hb, hl⟩ := (hχ.tendsto_atBot_iff hφ hX hr hsub).1 h
    have h1 : χ (φ t u) = EuclideanSpace.single 2 (χ (φ t u) 2) := by
      ext l
      fin_cases l
      · simpa using hl 0 (by simp [morseSign])
      · simpa using hl 1 (by simp [morseSign])
      · simp
    refine ⟨t, _, fun h0 => hu ?_, h1 ▸ hb, by rw [← h1, χ.left_inv hs]⟩
    have h2 : φ t u = q := χ.injOn hs hχ.mem_source (by rw [h1, h0, hχ.map_center]; simp)
    rw [← hφ.neg_apply t u, h2, hφ.eq_self_of_field_eq_zero hX hq.field_eq_zero]
  -- points on one side of the line are on one orbit
  have hsame : ∀ {u v : M} {t t' s s' : ℝ}, φ t u = χ.symm (EuclideanSpace.single 2 s) →
      φ t' v = χ.symm (EuclideanSpace.single 2 s') → EuclideanSpace.single 2 s ∈ coordBox r →
      EuclideanSpace.single 2 s' ∈ coordBox r → 0 < s * s' → ∃ T, φ T u = v :=
    fun {u v t t' s s'} hu hv hs hs' hss => by
    have hs0 : s ≠ 0 := fun h => by simp [h] at hss
    have h1 : linFlow 2 (Real.log (s' / s)) (EuclideanSpace.single 2 s : Space) =
        EuclideanSpace.single 2 s' := by
      ext l
      rw [linFlow_apply]
      fin_cases l
      · simp
      · simp
      · simp only [Fin.reduceFinMk, PiLp.single_apply, if_true]
        rw [show morseSign 2 (2 : Fin 3) = 1 by simp [morseSign], one_mul, Real.exp_log (by
          rcases mul_pos_iff.1 hss with h | h
          exacts [div_pos h.2 h.1, div_pos_of_neg_of_neg h.2 h.1]), div_mul_cancel₀ _ hs0]
    have h2 := hχ.flow_symm hφ hX hsub hs (t := Real.log (s' / s)) (h1 ▸ hs')
    rw [h1, ← hu, ← hv, ← hφ.map_add] at h2
    refine ⟨-t' + (Real.log (s' / s) + t), ?_⟩
    rw [hφ.map_add, h2, hφ.neg_apply]
  obtain ⟨a, s, hs, hsb, ha⟩ := hline hxq hx
  obtain ⟨b, s', hs', hsb', hb⟩ := hline hyq hy
  obtain ⟨d, s'', hs'', hsb'', hd⟩ := hline hzq hz
  have h1 : s * s' < 0 := by
    by_contra! h
    obtain ⟨T, hT⟩ := hsame ha hb hsb hsb' (h.lt_of_ne' (mul_ne_zero hs hs'))
    exact hxy T hT
  rcases lt_or_gt_of_ne (mul_ne_zero hs'' hs) with h2 | h2
  · obtain ⟨T, hT⟩ := hsame hd hb hsb'' hsb' (by
      have h3 := mul_pos_of_neg_of_neg h2 h1
      rw [show s'' * s * (s * s') = s ^ 2 * (s'' * s') by ring] at h3
      exact pos_of_mul_pos_right h3 (sq_nonneg s))
    exact ⟨T, .inr hT⟩
  · obtain ⟨T, hT⟩ := hsame hd ha hsb'' hsb h2
    exact ⟨T, .inl hT⟩

variable [T2Space M] {B} {ψ : ℝ → M → M} (hψ : IsFlowOf ψ B.newField)
include hψ

/-- An orbit that comes to the inside of a disc goes to the sink. -/
theorem Enters.tendsto_sink {x : M} {i : Fin N} {p : ℂ × ℝ} (h : B.Enters x i p) (hx : x ∈ B.outer)
    (hp : ‖p.1‖ < B.radius) : Tendsto (fun t => ψ t x) atTop (𝓝 (B.point i (0, -1))) := by
  obtain ⟨hp2, hpn, s, hs, hsx, hcore⟩ := h
  have hpb : p ∈ box B.thickness := ⟨hpn, by rw [hp2]; norm_num⟩
  have hψs : ψ s x = B.point i p := by
    rw [← hsx]
    refine B.flow_eq hψ hs hcore (B.eventually_notMem_core ?_) (B.eventually_notMem_core ?_)
    · exact hx.imp id fun h => by
        obtain ⟨j, q, hq, hqx⟩ := mem_iUnion.1 h
        exact mem_iUnion.2 ⟨j, q, ⟨.inl hq.1, hq.2⟩, hqx⟩
    · exact .inr (mem_iUnion.2 ⟨i, p, ⟨.inr hp2, hpn⟩, hsx.symm⟩)
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning i).contDiff
  have h1 := B.tendsto_point hψ i (γ := fun τ => Θ τ p) (fun τ => hΘ τ p) (by rwa [hΘ0])
    (B.isThreshold.tendsto_sink (B.isTurning i) (fun τ => hΘ τ p) (a := 0) (by rwa [hΘ0])
      (by rwa [hΘ0]))
  rw [hΘ0, ← hψs] at h1
  exact tendsto_of_flow hψ h1

/-- The orbit out of a saddle of index two inside its box. -/
theorem exists_inner {i : Fin N} {w : ℂ} (hw : ‖w‖ = 1) (h0 : B.turning i w = 0) :
    ∃ γ : ℝ → ℂ × ℝ, (∀ t, ψ t (B.point i (γ 0)) = B.point i (γ t)) ∧
      (∀ t, γ t ∈ box B.thickness ∧ (γ t).2 ≤ 0) ∧ Tendsto γ atBot (𝓝 (w, 0)) ∧
        Tendsto γ atTop (𝓝 (0, -1)) := by
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.isTurning i).contDiff
  set γ : ℝ → ℂ × ℝ := fun τ => Θ τ (2⁻¹ * w, -2⁻¹)
  have hγ : ∀ τ, HasDerivAt γ (spaceField B.thickness (2 / B.halfHeight) (B.turning i) (γ τ)) τ :=
    fun τ => hΘ τ _
  have hγ0 : γ 0 = (2⁻¹ * w, -2⁻¹) := hΘ0 _
  obtain ⟨hbot, htop⟩ := tendsto_inner B.thickness_pos B.speed_pos (B.isTurning i) hw h0 hγ hγ0
  have hlow : ∀ t, γ t ∈ box B.thickness ∧ (γ t).2 ≤ 0 := fun t => by
    rcases le_total t 0 with ht | ht
    · have h1 := Real.sigmoid_pos t
      have h2 := Real.sigmoid_lt_one t
      rw [eq_of_inner B.thickness_pos (B.isTurning i) hw h0 hγ hγ0 ht]
      refine ⟨⟨?_, by simp only; linarith, by simp only; linarith⟩, by simp only; linarith⟩
      simp only [normSq_eq_norm_sq, norm_mul, Complex.norm_real, hw, mul_one, Real.norm_eq_abs,
        sq_abs]
      nlinarith [B.thickness_pos]
    · have h0b : γ 0 ∈ box B.thickness := by
        rw [hγ0]
        refine ⟨?_, by norm_num, by norm_num⟩
        simp only [normSq_eq_norm_sq, norm_mul, hw]
        norm_num
        linarith [B.thickness_pos]
      refine ⟨mem_box_of_tendsto B.thickness_pos B.thickness_le_one B.speed_pos
        (B.isTurning i).contDiff hγ htop h0b ht, ?_⟩
      exact (stay (fun τ => hasDerivAt_plane (hγ τ)) B.thickness_pos (fun τ => normSq_nonneg _)
        (a := 0) (by rw [hγ0]; norm_num [toPlane]) (by
          rw [hγ0]
          norm_num [level, toPlane, normSq_eq_norm_sq, hw]) ht).1
  refine ⟨γ, fun t => ?_, hlow, hbot, htop⟩
  rcases le_total t 0 with ht | ht
  · have h1 := B.flow_point hψ i hγ ht fun τ _ => (hlow τ).1
    rw [← h1, ← hψ.map_add]
    simp [hψ.map_zero]
  · have h1 := B.flow_point hψ i hγ ht fun τ _ => (hlow τ).1
    rwa [sub_zero] at h1

/-- The orbit out of a saddle of index two that leaves its box. -/
theorem tendsto_outer {i : Fin N} {w : ℂ} (hw : ‖w‖ = 1) (h0 : B.turning i w = 0) :
    Tendsto (fun t => ψ t (B.point i (B.radius * w, 2))) atBot (𝓝 (B.point i (w, 0))) := by
  have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
  obtain ⟨Θ, -, hΘ0, hΘ, -⟩ := exists_flow B.thickness_pos (2 / B.halfHeight)
    (B.reverse.isTurning i).contDiff
  set γ : ℝ → ℂ × ℝ := fun τ => Θ τ (B.radius * w, -2)
  have hγ0 : γ 0 = (B.radius * w, -2) := hΘ0 _
  have h1 := B.isThreshold.tendsto_of_turning_eq_zero B.thickness_pos B.speed_pos
    (B.reverse.isTurning i) hw (neg_eq_zero.2 h0) (fun τ => hΘ τ _) hγ0
  have h2 := B.reverse.tendsto_point (hn ▸ hψ.reverse) i (γ := γ) (fun τ => hΘ τ _) (by
    rw [hγ0]
    refine ⟨?_, by norm_num⟩
    rw [normSq_eq_norm_sq, norm_mul, hw, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
    exact B.isThreshold.sq_lt.le) h1
  rw [hγ0, B.point_reverse, B.point_reverse] at h2
  simp only [neg_neg, neg_zero] at h2
  exact (h2.comp tendsto_neg_atBot_atTop).congr fun t => by simp

/-- **The branches of a saddle of index two**: an orbit out of it stays in the lower half of its box
and goes to the sink, or it is the one that leaves the box. -/
theorem flow_eq_or {i : Fin N} {w : ℂ} (hw : w ∈ rimZeros (B.turning i) (-1)) {x : M}
    (hx : x ≠ B.point i (w, 0)) (h : Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (w, 0)))) :
    ((∀ t, ∃ p ∈ box B.thickness, p.2 ≤ 0 ∧ ψ t x = B.point i p) ∧
      Tendsto (fun t => ψ t x) atTop (𝓝 (B.point i (0, -1)))) ∨
        ∃ T, ψ T x = B.point i (B.radius * w, 2) := by
  have h0 := eq_zero_of_mem_rimZeros hw
  have hqb : ((B.radius : ℂ) * w, (2 : ℝ)) ∈ box B.thickness := by
    refine ⟨?_, by norm_num⟩
    rw [normSq_eq_norm_sq, norm_mul, hw.1, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
    exact B.isThreshold.sq_lt.le
  obtain ⟨γ, hγ, hlow, hbot, htop⟩ := exists_inner hψ hw.1 h0
  have hcont : ∀ {l : Filter ℝ} {z : ℂ × ℝ}, z ∈ box B.thickness → Tendsto γ l (𝓝 z) →
      Tendsto (fun t => ψ t (B.point i (γ 0))) l (𝓝 (B.point i z)) := fun {l z} hz h => by
    simp only [hγ]
    exact (B.continuousAt_point i hz).tendsto.comp h
  have hnot : ∀ T, ψ T (B.point i (γ 0)) ≠ B.point i (B.radius * w, 2) := fun T hT => by
    rw [hγ] at hT
    have h1 : γ T = ((B.radius : ℂ) * w, 2) := by
      rw [← B.coord_point i (hlow T).1, hT, B.coord_point i hqb]
    have h2 := (hlow T).2
    rw [h1] at h2
    norm_num at h2
  have hq := B.isLinearZero (k := 2) (mem_iUnion.2 ⟨i, w, hw, rfl⟩)
  have hlim := hcont (B.mem_box_axis (by norm_num)) htop
  have hne : B.point i (γ 0) ≠ B.point i (w, 0) := fun h1 => by
    rw [h1] at hlim
    simp only [hψ.eq_self_of_field_eq_zero B.contMDiff_newField hq.field_eq_zero] at hlim
    have h2 : ((0 : ℂ), (-1 : ℝ)) = (w, 0) := by
      rw [← B.coord_point i (B.mem_box_axis (by norm_num)),
        tendsto_nhds_unique hlim tendsto_const_nhds, B.coord_point i (B.mem_box_rim hw.1)]
    simpa using congrArg Prod.snd h2
  have hne' : B.point i (B.radius * w, 2) ≠ B.point i (w, 0) := fun h1 => by
    have h2 : ((B.radius : ℂ) * w, (2 : ℝ)) = (w, 0) := by
      rw [← B.coord_point i hqb, h1, B.coord_point i (B.mem_box_rim hw.1)]
    simpa using congrArg Prod.snd h2
  obtain ⟨T, hT | hT⟩ := exists_flow_eq_or hψ B.contMDiff_newField hq
    (hcont (B.mem_box_rim hw.1) hbot) (tendsto_outer hψ hw.1 h0) h hne hne' hx hnot
  · refine .inl ⟨fun t => ⟨γ (t - T), (hlow _).1, (hlow _).2, ?_⟩,
      tendsto_of_flow hψ (s := T) (hT ▸ hlim)⟩
    rw [← hγ, ← hT, ← hψ.map_add, sub_add_cancel]
  · exact .inr ⟨T, hT⟩

/-- The branches of a saddle of index two go to sinks. -/
theorem exists_tendsto_sink (hl : B.HasLines) {i : Fin N} {w : ℂ}
    (hw : w ∈ rimZeros (B.turning i) (-1)) {x : M} (hx : x ≠ B.point i (w, 0))
    (h : Tendsto (fun t => ψ t x) atBot (𝓝 (B.point i (w, 0)))) :
    ∃ k, Tendsto (fun t => ψ t x) atTop (𝓝 (B.point k (0, -1))) := by
  rcases flow_eq_or hψ hw hx h with ⟨-, h1⟩ | ⟨T, hT⟩
  · exact ⟨i, h1⟩
  · obtain ⟨j, p, hj, hp⟩ := hl i w hw
    refine ⟨j, tendsto_of_flow hψ (s := T) (hT ▸ hj.tendsto_sink hψ (.inr (mem_iUnion.2
      ⟨i, _, ⟨rfl, ?_⟩, rfl⟩)) hp)⟩
    rw [normSq_eq_norm_sq, norm_mul, hw.1, Complex.norm_real, Real.norm_eq_abs, mul_one, sq_abs]
    exact B.isThreshold.sq_lt.le

omit hψ

/-- **The branches of the saddles end at sources and at sinks**, if the orbits over the saddles come
to discs. -/
theorem hasBranchesToExtrema {M : ClosedOrientedManifold 3} {B : FlowBoxes M.carrier N}
    (h : B.Settles) (h' : B.reverse.Settles) (hl : B.HasLines) (hl' : B.reverse.HasLines) :
    (toLinearZeroFlow h h').HasBranchesToExtrema := by
  have hφ : IsFlowOf (toLinearZeroFlow h h').flow B.newField := (toLinearZeroFlow h h').isFlow
  refine ⟨fun x q hq hx hlim => ?_, fun x q hq hx hlim => ?_⟩
  · have hn : B.reverse.newField = fun y => -B.newField y := funext B.newField_reverse
    obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 ((B.finite_zerosOf 1).mem_toFinset.1 hq)
    have hw' : w ∈ rimZeros (B.reverse.turning i) (-1) := by
      rw [show B.reverse.turning i = fun z => -B.turning i z from rfl, rimZeros_neg, neg_neg]
      exact hw
    have hp : B.reverse.point i (w, 0) = B.point i (w, 0) := by rw [B.point_reverse, neg_zero]
    obtain ⟨k, hk⟩ := exists_tendsto_sink (B := B.reverse) (hn ▸ hφ.reverse) hl' hw'
      (by rwa [hp]) (by rw [hp]; exact hlim.comp tendsto_neg_atBot_atTop)
    rw [B.point_reverse] at hk
    simp only [neg_neg] at hk
    exact ⟨_, (B.finite_zerosOf 0).mem_toFinset.2 ⟨k, rfl⟩,
      (hk.comp tendsto_neg_atBot_atTop).congr fun t => by simp⟩
  · obtain ⟨i, w, hw, rfl⟩ := mem_iUnion.1 ((B.finite_zerosOf 2).mem_toFinset.1 hq)
    obtain ⟨k, hk⟩ := exists_tendsto_sink hφ hl hw hx hlim
    exact ⟨_, (B.finite_zerosOf 3).mem_toFinset.2 ⟨k, rfl⟩, hk⟩

end FurtherProofs.TautFoliation.RimField.FlowBoxes

end
