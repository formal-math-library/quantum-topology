/-
A two-sided spanning surface that avoids a compact set the solid angle lifts on.
-/
import Canon.Lemmas.Knot.HalfSolvable.Slice.TubeCutoff
import Canon.Lemmas.Knot.SpanExistence
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Spanning surfaces avoiding a compact set

Let `T` be a tube around a knot `K` of `ℝ³` whose parallel does not link `K`, and `C` a compact set
off the tube of radius `2` on which the solid angle of `K` has a continuous real lift.  Then `K`
has a two-sided spanning surface that misses `C` and meets a small tube in the half ribbon
`{T (t, y i) : 0 ≤ y}`.

The construction is that of `Knot.exists_isOrientedSpan`, with two changes.  The circle-valued map
is made constant near `C` by subtracting a cut-off multiple of the lift, before the regular value
is chosen, away from that constant.  After that a cut-off multiple of a constant is subtracted
inside the tube, where the map is twice the angle and has no critical point, so that the level
lies along the imaginary axis of the disc coordinate.

## Main results

* `AddCircle.contDiffOn_of_coe_eq`: continuous lifts of a smooth circle-valued map are smooth.
* `Knot.Tube.exists_isOrientedSpan_avoiding`: the surface.
-/

open scoped Manifold ContDiff Topology
open Set Filter AddCircle

namespace AddCircle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}

/-- A continuous real lift of a smooth circle-valued map on an open set is smooth. -/
theorem contDiffOn_of_coe_eq {ψ : E → AddCircle p} {Ω U : Set E} (hψ : HasSmoothLiftsOn ψ Ω)
    (hU : IsOpen U) (hUΩ : U ⊆ Ω) {L : E → ℝ} (hL : ContinuousOn L U)
    (h : ∀ x ∈ U, (L x : AddCircle p) = ψ x) : ContDiffOn ℝ ∞ L U := by
  intro x hx
  obtain ⟨N, hN, hxN, g, hg, hgψ⟩ := hψ x (hUΩ hx)
  have hgs : ContDiffAt ℝ ∞ g x := hg.contDiffAt (hN.mem_nhds hxN)
  have hcoe : ∀ᶠ y in 𝓝 x, (L y : AddCircle p) = g y := by
    filter_upwards [hU.mem_nhds hx, hN.mem_nhds hxN] with y hyU hyN
    rw [h y hyU, hgψ y hyN]
  have hev := eventually_sub_eq_of_coe_eq (p := p) (hL.continuousAt (hU.mem_nhds hx))
    hgs.continuousAt hcoe
  refine ((hgs.add (contDiffAt_const (c := L x - g x))).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [hev] with y hy
  linarith

end AddCircle

namespace Knot

/-- A smooth circle-valued map minus the class of a smooth real function is smooth. -/
theorem hasSmoothLiftsOn_sub_coe {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {p : ℝ}
    {ψ : E → AddCircle p} {Ω : Set E} (hψ : HasSmoothLiftsOn ψ Ω) {f : E → ℝ}
    (hf : ∀ x ∈ Ω, ContDiffAt ℝ ∞ f x) (hΩ : IsOpen Ω) :
    HasSmoothLiftsOn (fun x => ψ x - (f x : AddCircle p)) Ω := by
  intro x hx
  obtain ⟨N, hN, hxN, g, hg, hgψ⟩ := hψ x hx
  refine ⟨N ∩ Ω, hN.inter hΩ, ⟨hxN, hx⟩, fun y => g y - f y,
    (hg.mono inter_subset_left).sub fun y hy => (hf y hy.2).contDiffWithinAt, fun y hy => ?_⟩
  show ((g y - f y : ℝ) : AddCircle p) = ψ y - (f y : AddCircle p)
  rw [AddCircle.coe_sub, hgψ y hy.1]

namespace Tube

variable {K : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}

/-- The tube off its core lies in the complement of the knot. -/
theorem apply_mem_compl_carrier (T : Tube K) (t : ℝ) {w : ℂ} (hw : w ≠ 0) :
    T 0 (t, w) ∈ K.carrierᶜ := by
  intro hK
  simp only [Link.carrier, mem_iUnion, mem_range] at hK
  obtain ⟨a, s, h⟩ := hK
  exact T.apply_mem_compl_range 0 t hw ⟨s, by rw [← h, Subsingleton.elim a 0]⟩

/-- Twisting the levels of an angle map by a radial cut-off keeps the differential of every local
lift non-zero on the tube. -/
theorem fderiv_lift_sub_radialCutoff_ne_zero (T : Tube K) {σ : ℤ} (hσ : σ = 1 ∨ σ = -1)
    {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)} {r a k : ℝ} (ha : 0 < a)
    (hT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ r →
      ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)))
    {t : ℝ} {w : ℂ} (hw : w ≠ 0) (hwr : ‖w‖ < r) {N : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} (hN : IsOpen N) (hy : T 0 (t, w) ∈ N)
    (hg : ContDiffOn ℝ ∞ g N)
    (hgψ : ∀ y ∈ N, (g y : AddCircle (4 * Real.pi)) =
      ψ y - ((k * (1 - T.radialCutoff a y) : ℝ) : AddCircle (4 * Real.pi))) :
    fderiv ℝ g (T 0 (t, w)) ≠ 0 := by
  intro h0
  set x := T 0 (t, w) with hx
  set f : EuclideanSpace ℝ (Fin 3) → ℝ := fun y => g y + k * (1 - T.radialCutoff a y) with hf
  have hgx : DifferentiableAt ℝ g x :=
    (hg.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hfN : ContDiffOn ℝ ∞ f N :=
    hg.add (contDiffOn_const.mul (contDiffOn_const.sub (T.contDiff_radialCutoff ha).contDiffOn))
  have hfx : DifferentiableAt ℝ f x :=
    (hfN.contDiffAt (hN.mem_nhds hy)).differentiableAt (by simp)
  have hfψ : ∀ y ∈ N, (f y : AddCircle (4 * Real.pi)) = ψ y := fun y hy => by
    show ((g y + k * (1 - T.radialCutoff a y) : ℝ) : AddCircle (4 * Real.pi)) = ψ y
    rw [AddCircle.coe_add, hgψ y hy, sub_add_cancel]
  -- the circle of the tube through the point
  set γ : ℝ → ℝ × ℂ := fun s => (t, Complex.exp (s * Complex.I) * w) with hγ
  have hγ0 : γ 0 = (t, w) := by simp [hγ]
  have hγd : HasDerivAt γ (0, Complex.I * w) 0 := by
    refine (hasDerivAt_const (0 : ℝ) t).prodMk ?_
    have h1 : HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I)) Complex.I 0 := by
      have h2 : HasDerivAt (fun z : ℂ => Complex.exp (z * Complex.I)) Complex.I ((0 : ℝ) : ℂ) := by
        simpa using ((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const Complex.I).cexp
      exact h2.comp_ofReal
    exact h1.mul_const w
  have hTd : HasFDerivAt (T 0) (fderiv ℝ (T 0) (t, w)) (γ 0) := by
    rw [hγ0]
    exact (((T.contDiff_apply 0).differentiable (by simp)) (t, w)).hasFDerivAt
  have hcd : HasDerivAt (fun s => T 0 (γ s)) (fderiv ℝ (T 0) (t, w) (0, Complex.I * w)) 0 :=
    hTd.comp_hasDerivAt 0 hγd
  set v := fderiv ℝ (T 0) (t, w) (0, Complex.I * w) with hv
  have hgd : HasDerivAt (fun s => g (T 0 (γ s))) (fderiv ℝ g x v) 0 := by
    have h1 : HasFDerivAt g (fderiv ℝ g x) (T 0 (γ 0)) := by
      rw [hγ0]
      exact hgx.hasFDerivAt
    exact h1.comp_hasDerivAt (f := fun s => T 0 (γ s)) 0 hcd
  have hfd : HasDerivAt (fun s => f (T 0 (γ s))) (fderiv ℝ f x v) 0 := by
    have h1 : HasFDerivAt f (fderiv ℝ f x) (T 0 (γ 0)) := by
      rw [hγ0]
      exact hfx.hasFDerivAt
    exact h1.comp_hasDerivAt (f := fun s => T 0 (γ s)) 0 hcd
  have hconst : ∀ s, f (T 0 (γ s)) = g (T 0 (γ s)) + k * (1 - T.radialCutoff a x) := by
    intro s
    show g (T 0 (γ s)) + k * (1 - T.radialCutoff a (T 0 (γ s))) = _
    rw [hx, hγ, T.radialCutoff_apply ha, T.radialCutoff_apply ha, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  have heq : fderiv ℝ f x v = fderiv ℝ g x v := by
    refine hfd.unique ?_
    rw [funext hconst]
    exact hgd.add_const _
  have hval : fderiv ℝ f x v = 2 * σ := by
    rw [hx, T.fderiv_lift_of_angleMap hT hw hwr hN hy hfN hfψ, hv, T.fderiv_discCoordE_apply]
    simp [hw]
  rw [heq, h0] at hval
  rcases hσ with rfl | rfl <;> simp at hval

/-- A cut-off lift: if `C` is a compact subset of the open set `Ω` on which the smooth
circle-valued map `ψ` has a continuous real lift, then `ψ` can be changed by the class of a smooth
real function supported in a compact subset of `Ω` so as to vanish near `C`. -/
theorem exists_contDiff_sub_eq_zero_of_lift {ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi)}
    {Ω C : Set (EuclideanSpace ℝ (Fin 3))} (hψ : HasSmoothLiftsOn ψ Ω) (hΩ : IsOpen Ω)
    (hC : IsCompact C) (hCΩ : C ⊆ Ω) {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : Continuous Φ)
    (hΦC : ∀ x ∈ C, (Φ x : AddCircle (4 * Real.pi)) = ψ x) :
    ∃ f : EuclideanSpace ℝ (Fin 3) → ℝ, ∃ B : Set (EuclideanSpace ℝ (Fin 3)),
      ContDiff ℝ ∞ f ∧ IsCompact B ∧ B ⊆ Ω ∧ (∀ x, x ∉ B → f x = 0) ∧
      ∀ x ∈ C, ψ x - (f x : AddCircle (4 * Real.pi)) = 0 := by
  have : Fact (0 < 4 * Real.pi) := ⟨by positivity⟩
  set e := AddCircle.openPartialHomeomorphCoe (4 * Real.pi) (-(2 * Real.pi)) with he
  set D : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi) := fun x => ψ x - (Φ x : ℝ) with hD
  have hDc : ContinuousOn D Ω := fun x hx =>
    ((hψ.continuousAt hx).sub
      ((AddCircle.continuous_mk' _).comp hΦ).continuousAt).continuousWithinAt
  set U : Set (EuclideanSpace ℝ (Fin 3)) := Ω ∩ D ⁻¹' e.target with hU
  have hUo : IsOpen U := hDc.isOpen_inter_preimage hΩ e.open_target
  set L : EuclideanSpace ℝ (Fin 3) → ℝ := fun x => Φ x + e.symm (D x) with hL
  have hLψ : ∀ x ∈ U, (L x : AddCircle (4 * Real.pi)) = ψ x := by
    intro x hx
    have h1 : ((e.symm (D x) : ℝ) : AddCircle (4 * Real.pi)) = D x := e.right_inv hx.2
    show ((Φ x + e.symm (D x) : ℝ) : AddCircle (4 * Real.pi)) = ψ x
    rw [AddCircle.coe_add, h1]
    exact add_sub_cancel _ _
  have hLc : ContinuousOn L U :=
    hΦ.continuousOn.add
      (e.continuousOn_symm.comp (hDc.mono inter_subset_left) fun x hx => hx.2)
  have hLs : ContDiffOn ℝ ∞ L U := contDiffOn_of_coe_eq hψ hUo inter_subset_left hLc hLψ
  have hCU : C ⊆ U := by
    intro x hx
    refine ⟨hCΩ hx, ?_⟩
    show D x ∈ e.target
    have hD0 : D x = ((0 : ℝ) : AddCircle (4 * Real.pi)) := by
      rw [hD]
      simp [hΦC x hx]
    rw [hD0]
    exact e.map_source (x := (0 : ℝ)) ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  obtain ⟨B, hB, hCB, hBU⟩ := exists_compact_between hC hUo hCU
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := ⊤) (𝓡 3)
    (M := EuclideanSpace ℝ (Fin 3)) isOpen_interior.isClosed_compl hC.isClosed
    (disjoint_left.2 fun x hx hxC => hx (hCB hxC))
  have hχs : ContDiff ℝ ∞ χ := contMDiff_iff_contDiff.1 χ.contMDiff
  have hχout : ∀ x, x ∉ B → χ x = 0 := fun x hx =>
    Eventually.self_of_nhdsSet hχ0 x fun h => hx (interior_subset h)
  refine ⟨fun x => χ x * L x, B, ?_, hB, hBU.trans inter_subset_left,
    fun x hx => by simp [hχout x hx], fun x hx => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ U
    · exact hχs.contDiffAt.mul (hLs.contDiffAt (hUo.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hB.isClosed.isOpen_compl.mem_nhds fun h => hx (hBU h)] with y hy
      simp [hχout y hy]
  · show ψ x - ((χ x * L x : ℝ) : AddCircle (4 * Real.pi)) = 0
    rw [Eventually.self_of_nhdsSet hχ1 x hx, one_mul, hLψ x (hCU hx), sub_self]

/-- **A spanning surface avoiding a compact set.**  If the parallel of the tube `T` does not link
the knot and the solid angle of the knot has a continuous real lift on a compact set `C` off the
tube of radius `2`, then some two-sided spanning surface of the knot misses `C` and meets a small
tube in the half ribbon along the imaginary axis of the disc coordinate. -/
theorem exists_isOrientedSpan_avoiding (T : Tube K)
    (hT : linkingIntegral (K 0) (fun t => T 0 (t, 1)) = 0)
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : IsCompact C)
    (hCT : Disjoint C (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2)))
    {Φ : EuclideanSpace ℝ (Fin 3) → ℝ} (hΦ : Continuous Φ)
    (hΦC : ∀ x ∈ C, (Φ x : AddCircle (4 * Real.pi)) = solidAngleAt (K 0) x) :
    ∃ (S : Set (EuclideanSpace ℝ (Fin 3))) (ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      (r : ℝ), 0 < r ∧ r ≤ 1 ∧ IsOrientedSpan K S ν ∧ Disjoint S C ∧
      ∀ (t : ℝ) (w : ℂ), ‖w‖ < r → (T 0 (t, w) ∈ S ↔ w.re = 0 ∧ 0 ≤ w.im) := by
  have hKr : K.carrier = range (K 0) := by
    ext x
    simp only [Link.carrier, mem_iUnion, mem_range]
    exact ⟨fun ⟨a, t, h⟩ => ⟨t, by rw [← h, Subsingleton.elim a 0]⟩, fun ⟨t, h⟩ => ⟨0, t, h⟩⟩
  have hCur : ContDiff ℝ ∞ (K 0) := contMDiff_iff_contDiff.1 (K.contMDiff 0)
  have hKcl : IsClosed K.carrier := K.isClosed_carrier
  have hmemK : ∀ t : ℝ, K 0 t ∈ K.carrier := fun t => mem_iUnion.2 ⟨0, mem_range_self t⟩
  have hTK : ∀ (t : ℝ) (w : ℂ), T 0 (t, w) ∈ K.carrier ↔ w = 0 := fun t w =>
    ⟨fun h => by_contra fun hw => T.apply_mem_compl_carrier t hw h,
      fun h => by rw [h, T.core]; exact hmemK t⟩
  have hKball : ∀ ρ : ℝ, 0 ≤ ρ → K.carrier ⊆ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) ρ) := by
    intro ρ hρ x hx
    rw [hKr] at hx
    obtain ⟨t, rfl⟩ := hx
    exact ⟨(t, 0), ⟨mem_univ _, Metric.mem_closedBall_self hρ⟩, T.core 0 t⟩
  have hball : ∀ ρ : ℝ, IsCompact (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) ρ)) := fun ρ =>
    T.isCompact_image_prod 0 (isCompact_closedBall _ _)
  -- the solid angle and the angle of the tube
  have hpunct : T 0 '' (univ ×ˢ {w : ℂ | w ≠ 0}) ⊆ K.carrierᶜ := by
    rintro _ ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩
    exact T.apply_mem_compl_carrier t hw
  have h1 : HasSmoothLiftsOn (solidAngleAt (K 0)) K.carrierᶜ := by
    rw [hKr]
    exact hasSmoothLiftsOn_solidAngleAt hCur (K.periodic 0)
  obtain ⟨σ, hσ, u, hu, hΩu⟩ := T.exists_continuousOn_solidAngleAt_eq_arg_add hT
  have hu' := T.contDiffOn_of_eq_arg_add (h1.mono hpunct) hu hΩu
  obtain ⟨ψ₁, hψ₁, hψ₁T, hψ₁far⟩ := T.exists_angleMap_of_eq_arg_add h1 hu' hΩu
  -- make the map vanish near `C`
  have hout : IsOpen (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2))ᶜ := (hball 2).isClosed.isOpen_compl
  have hsub2 : (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2))ᶜ ⊆ K.carrierᶜ :=
    compl_subset_compl.2 (hKball 2 (by norm_num))
  have hCout : C ⊆ (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2))ᶜ := fun x hx =>
    disjoint_left.1 hCT hx
  obtain ⟨f, B, hf, hB, hBout, hf0, hfC⟩ := exists_contDiff_sub_eq_zero_of_lift
    (hψ₁.mono hsub2) hout hC hCout hΦ (fun x hx => by rw [hψ₁far x (hCout hx), hΦC x hx])
  set ψ₂ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi) :=
    fun x => ψ₁ x - (f x : AddCircle (4 * Real.pi)) with hψ₂def
  have hψ₂ : HasSmoothLiftsOn ψ₂ K.carrierᶜ :=
    hasSmoothLiftsOn_sub_coe hψ₁ (fun x _ => hf.contDiffAt) hKcl.isOpen_compl
  have hψ₂T : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
      ψ₂ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)) := by
    intro t w hw hw1
    have hxB : T 0 (t, w) ∉ B := fun h => hBout h
      ⟨(t, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 (hw1.trans one_le_two)⟩, rfl⟩
    rw [hψ₂def]
    simp only [hf0 _ hxB, AddCircle.coe_zero, sub_zero, hψ₁T t w hw hw1]
  -- far away the map is close to zero
  obtain ⟨R₀, hR₀⟩ := exists_forall_solidAngleAt_eq_coe_of_le_norm
    (hCur.of_le (by simp)) (K.periodic 0) one_pos
  obtain ⟨R₁, hR₁⟩ := ((hball 2).union hB).isBounded.subset_closedBall 0
  have hfar : ∀ x : EuclideanSpace ℝ (Fin 3), max R₀ (R₁ + 1) ≤ ‖x‖ →
      x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2) ∧
        ∃ s : ℝ, |s| < 1 ∧ (s : AddCircle (4 * Real.pi)) = ψ₂ x := by
    intro x hx
    have hnot : x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) 2) ∪ B := by
      intro hmem
      have := hR₁ hmem
      rw [mem_closedBall_zero_iff] at this
      linarith [le_trans (le_max_right R₀ (R₁ + 1)) hx]
    rw [mem_union, not_or] at hnot
    obtain ⟨s, hs, hsx⟩ := hR₀ x (le_trans (le_max_left _ _) hx)
    refine ⟨hnot.1, s, hs, ?_⟩
    rw [hψ₂def]
    simp only [hf0 _ hnot.2, AddCircle.coe_zero, sub_zero, hψ₁far x hnot.1, hsx]
  -- a regular value away from zero
  have hIopen : IsOpen ((↑) '' Ioo (1 : ℝ) (4 * Real.pi - 1) : Set (AddCircle (4 * Real.pi))) :=
    QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have hIne : ((↑) '' Ioo (1 : ℝ) (4 * Real.pi - 1) : Set (AddCircle (4 * Real.pi))).Nonempty :=
    ⟨_, ⟨2, ⟨by norm_num, by linarith [Real.pi_gt_three]⟩, rfl⟩⟩
  obtain ⟨_, ⟨c₀, hc₀, rfl⟩, hc⟩ := exists_mem_isRegularValueOn hψ₂ hIopen hIne
  have hsmall : ∀ s : ℝ, |s| < 1 → (s : AddCircle (4 * Real.pi)) ≠ (c₀ : AddCircle (4 * Real.pi)) := by
    intro s hs heq
    have hs' := abs_lt.1 hs
    have hcs : s = c₀ - 4 * Real.pi ∨ s = c₀ := by
      rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff] at heq
      obtain ⟨m, hm⟩ := heq
      rw [zsmul_eq_mul] at hm
      have h1 : (-2 : ℝ) < m := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
        nlinarith [hc₀.1, hc₀.2, Real.pi_gt_three]
      have h2 : (m : ℝ) < 1 := by
        by_contra hcon
        have := mul_le_mul_of_nonneg_right (not_lt.1 hcon) (by positivity : (0 : ℝ) ≤ 4 * Real.pi)
        nlinarith [hc₀.1, hc₀.2, Real.pi_gt_three]
      have h1' : (-2 : ℤ) < m := by exact_mod_cast h1
      have h2' : m < (1 : ℤ) := by exact_mod_cast h2
      obtain rfl | rfl : m = -1 ∨ m = 0 := by omega
      · left; push_cast at hm; linarith
      · right; push_cast at hm; linarith
    rcases hcs with h | h <;> linarith [hc₀.1, hc₀.2]
  -- turn the level onto the imaginary axis inside the tube
  set k : ℝ := c₀ - σ * Real.pi with hk
  have ha : (0 : ℝ) < 1 / 2 := by norm_num
  set ψ : EuclideanSpace ℝ (Fin 3) → AddCircle (4 * Real.pi) :=
    fun x => ψ₂ x - ((k * (1 - T.radialCutoff (1 / 2) x) : ℝ) : AddCircle (4 * Real.pi)) with hψdef
  have hψ : HasSmoothLiftsOn ψ K.carrierᶜ :=
    hasSmoothLiftsOn_sub_coe hψ₂ (fun x _ => contDiffAt_const.mul
      (contDiffAt_const.sub (T.contDiff_radialCutoff ha).contDiffAt)) hKcl.isOpen_compl
  have hψT : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 / 4 →
      ψ (T 0 (t, w)) = ((2 * σ * Complex.arg w : ℝ) : AddCircle (4 * Real.pi)) := by
    intro t w hw hwr
    rw [hψdef]
    simp only [T.radialCutoff_eq_one ha t (hwr.trans (by norm_num)), sub_self, mul_zero,
      AddCircle.coe_zero, sub_zero]
    exact hψ₂T t w hw (hwr.trans (by norm_num))
  have hψout : ∀ x, x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)) →
      ψ x = ψ₂ x - (k : AddCircle (4 * Real.pi)) := by
    intro x hx
    rw [hψdef]
    simp only [T.radialCutoff_eq_zero hx, sub_zero, mul_one]
  set c : AddCircle (4 * Real.pi) := ((σ * Real.pi : ℝ) : AddCircle (4 * Real.pi)) with hcdef
  have hcsub : c = (c₀ : AddCircle (4 * Real.pi)) - (k : AddCircle (4 * Real.pi)) := by
    rw [← AddCircle.coe_sub, hk, sub_sub_cancel]
  have hregc : IsRegularValueOn ψ K.carrierᶜ c := by
    intro x hxK hxc N g hN hxN hg hgψ
    by_cases hx : x ∈ T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) 1)
    · obtain ⟨⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := hx
      exact T.fderiv_lift_sub_radialCutoff_ne_zero hσ ha hψ₂T
        (fun h => hxK ((hTK t w).2 h)) (mem_ball_zero_iff.1 hw) hN hxN hg hgψ
    · have hx' : x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)) := fun h =>
        hx (image_mono (prod_mono Subset.rfl
          (Metric.closedBall_subset_ball (by norm_num))) h)
      have hN' : IsOpen (N ∩ (T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)))ᶜ) :=
        hN.inter (hball _).isClosed.isOpen_compl
      have hval : ψ₂ x = (c₀ : AddCircle (4 * Real.pi)) :=
        sub_left_injective ((hψout x hx').symm.trans (hxc.trans hcsub))
      have h2 := hc x hxK hval _ (fun y => g y + k) hN' ⟨hxN, hx'⟩
        ((hg.mono inter_subset_left).add contDiffOn_const) fun y hy => by
          rw [AddCircle.coe_add, hgψ y hy.1, hψout y hy.2, sub_add_cancel]
      rwa [fderiv_add_const] at h2
  -- the level set with the knot
  set G : Set (EuclideanSpace ℝ (Fin 3)) := K.carrier ∪ {x | ψ x = c} with hG
  have hlarge : ∀ x, max R₀ (R₁ + 1) ≤ ‖x‖ → ψ x ≠ c := by
    intro x hx hxc
    obtain ⟨hx2, s, hs, hsx⟩ := hfar x hx
    have hx' : x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)) := fun h =>
      hx2 (image_mono (prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (by norm_num))) h)
    exact hsmall s hs (hsx.trans (sub_left_injective ((hψout x hx').symm.trans (hxc.trans hcsub))))
  have hGc : IsCompact G := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_union_levelSet_of_hasSmoothLiftsOn hKcl hψ _) ?_
    refine ((hball 2).isBounded.subset (hKball 2 (by norm_num))).union ?_
    refine (Metric.isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 3)))
      (r := max R₀ (R₁ + 1))).subset fun x hx => ?_
    rw [mem_ball_zero_iff]
    exact lt_of_not_ge fun hle => hlarge x hle hx
  have hint : ∀ p ∈ G \ K.carrier, IsSurfaceAt G p := fun p hp =>
    isSurfaceAt_levelSet_of_isRegularValueOn hKcl hψ hregc hp
  have hedge : ∀ p ∈ K.carrier, IsSurfaceWithEdgeAt G K.carrier p := fun p hp =>
    T.isSurfaceWithEdgeAt_of_angleMap hσ (by norm_num) hψT _ hp
  obtain ⟨ν, hν, hν1, hνo⟩ := T.exists_normal_of_angleMap hσ (by norm_num) hψ hψT hregc
  refine ⟨connectedComponentIn G (K 0 0), ν, 1 / 4, by norm_num, by norm_num,
    IsOrientedSpan.of_connectedComponentIn hGc hint hedge hν hν1 hνo, ?_, ?_⟩
  · refine disjoint_left.2 fun x hxS hxC => ?_
    have hx2 := hCout hxC
    have hx' : x ∉ T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (1 / 2)) := fun h =>
      hx2 (image_mono (prod_mono Subset.rfl (Metric.closedBall_subset_closedBall (by norm_num))) h)
    rcases connectedComponentIn_subset _ _ hxS with hK | hxc
    · exact hsub2 hx2 hK
    · have h0 : ψ₂ x = ((0 : ℝ) : AddCircle (4 * Real.pi)) := by
        rw [AddCircle.coe_zero]
        exact hfC x hxC
      exact hsmall 0 (by simp)
        (h0.symm.trans (sub_left_injective ((hψout x hx').symm.trans (hxc.trans hcsub))))
  · -- the ribbon
    have he : Complex.exp (-(σ * (σ * Real.pi) / 2 : ℝ) * Complex.I) = -Complex.I := by
      have hs : (σ : ℝ) * (σ * Real.pi) = Real.pi := by
        rcases hσ with rfl | rfl <;> simp
      rw [hs, Complex.exp_mul_I]
      simp
    have hmemG : ∀ (t : ℝ) (w : ℂ), ‖w‖ ≤ 1 / 4 → (T 0 (t, w) ∈ G ↔ w.re = 0 ∧ 0 ≤ w.im) := by
      intro t w hw
      rcases eq_or_ne w 0 with rfl | hw0
      · simp [hG, T.core, hmemK]
      · rw [hG, mem_union, hTK, mem_ofPred_eq, hψT t w hw0 hw, hcdef,
          coe_two_mul_arg_eq_iff hσ hw0, he]
        simp [hw0]
    have hKS : K.carrier ⊆ connectedComponentIn G (K 0 0) :=
      carrier_subset_connectedComponentIn subset_union_left
    intro t w hw
    refine ⟨fun h => (hmemG t w hw.le).1 (connectedComponentIn_subset _ _ h), fun h => ?_⟩
    have hseg : IsPreconnected (T 0 '' ({t} ×ˢ segment ℝ (0 : ℂ) w)) :=
      (isPreconnected_singleton.prod (convex_segment _ _).isPreconnected).image _
        (T.continuous 0).continuousOn
    have hsubG : T 0 '' ({t} ×ˢ segment ℝ (0 : ℂ) w) ⊆ G := by
      rintro _ ⟨⟨t', w'⟩, ⟨ht', hw'⟩, rfl⟩
      rw [mem_singleton_iff] at ht'
      subst ht'
      rw [segment_eq_image'] at hw'
      obtain ⟨θ, hθ, rfl⟩ := hw'
      refine (hmemG t' _ ?_).2 ⟨by simp [h.1], by simp; exact mul_nonneg hθ.1 h.2⟩
      simp only [sub_zero, zero_add]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hw.le
    have hK0 : T 0 (t, 0) ∈ connectedComponentIn G (K 0 0) := by
      rw [T.core]
      exact hKS (hmemK t)
    rw [connectedComponentIn_eq hK0]
    exact hseg.subset_connectedComponentIn
      ⟨(t, 0), ⟨rfl, left_mem_segment ℝ _ _⟩, rfl⟩ hsubG
      ⟨(t, w), ⟨rfl, right_mem_segment ℝ _ _⟩, rfl⟩

end Tube

end Knot
