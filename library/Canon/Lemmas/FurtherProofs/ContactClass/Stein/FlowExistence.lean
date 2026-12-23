/-
Existence of Lefschetz flows.
-/
import Canon.Lemmas.Manifold.ComplexModel
import Canon.Lemmas.Manifold.SmoothFlow
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FieldGluing
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.ModelFields

/-!
# Existence of Lefschetz flows

A Lefschetz function `F` on a Stein domain with a product structure near the zero fibre has a
Lefschetz flow.  Its vector field is glued from the field that stretches the discs, from the fields
of saddles at the critical points and from local fields along which `F` is stretched.

## Main definitions

* `FurtherProofs.ContactClass.FlowModels Z C`: places where the flow is given by a formula.
* `FurtherProofs.ContactClass.IsRadialVector D x v`: the vector `v` is a value of the field.

## Main result

* `FurtherProofs.ContactClass.nonempty_lefschetzFlow`: Lefschetz flows exist.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Filter Metric Manifold3

noncomputable section

namespace FurtherProofs.ContactClass

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V] {ρ : V → ℝ} {c : ℝ} {F : V → ℂ}
  {C : Finset V}

/-- The places where a Lefschetz flow is given by a formula: the points of small modulus, which lie
on the discs of the product structure `Z`, and disjoint balls about the critical points `C`. -/
structure FlowModels (Z : ZeroFibreTube ρ c F) (C : Finset V) where
  /-- The chart at a critical point. -/
  chart : V → OpenPartialHomeomorph V (ℂ × ℂ)
  /-- The modulus up to which the flow stretches the discs. -/
  depth : ℝ
  /-- The radius of the balls. -/
  radius : ℝ
  /-- The modulus is positive. -/
  depth_pos : 0 < depth
  /-- The radius is positive. -/
  radius_pos : 0 < radius
  /-- The points of small modulus lie on discs. -/
  mem_domain : ∀ x, ρ x ≤ c → ‖F x‖ ≤ depth → x ∈ Z.domain
  /-- The charts at the critical points are complex charts. -/
  chart_mem : ∀ p ∈ C, chart p ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V
  /-- The charts are centred at the critical points. -/
  mem_source : ∀ p ∈ C, p ∈ (chart p).source ∧ chart p p = 0
  /-- In the charts the function is the exponential of the product of the coordinates. -/
  apply_eq_exp : ∀ p ∈ C, ∀ x ∈ (chart p).source,
    F x = F p * Complex.exp ((chart p x).1 * (chart p x).2)
  /-- The charts contain the balls. -/
  closedBall_subset : ∀ p ∈ C, closedBall 0 radius ⊆ (chart p).target
  /-- The balls lie in the interior of the domain, and their points have no small modulus. -/
  level_lt : ∀ p ∈ C, ∀ x ∈ (chart p).symm '' closedBall 0 radius, ρ x < c ∧ depth < ‖F x‖
  /-- The balls are disjoint. -/
  disjoint : (C : Set V).PairwiseDisjoint fun p => (chart p).symm '' closedBall 0 radius

/-- There are such places. -/
theorem nonempty_flowModels [T2Space V] (hW : IsCompact {x | ρ x ≤ c}) (hρ : Continuous ρ)
    (hF : IsLefschetzFunction ρ c F C) (Z : ZeroFibreTube ρ c F) : Nonempty (FlowModels Z C) := by
  have hFc := hF.contMDiff.continuous
  have hφ : ∀ p, ∃ φ : OpenPartialHomeomorph V (ℂ × ℂ), p ∈ C →
      φ ∈ IsManifold.maximalAtlas 𝓘(ℂ, ℂ × ℂ) ω V ∧ (p ∈ φ.source ∧ φ p = 0) ∧
        ∀ x ∈ φ.source, F x = F p * Complex.exp ((φ x).1 * (φ x).2) := fun p => by
    by_cases hp : p ∈ C
    · obtain ⟨φ, h1, h2, h3, h4, -⟩ := hF.exists_chart p hp
      exact ⟨φ, fun _ => ⟨h1, ⟨h2, h3⟩, h4⟩⟩
    · exact ⟨chartAt _ p, fun h => (hp h).elim⟩
  choose φ hφ using hφ
  obtain ⟨d, hd, hdF⟩ := ((hW.diff Z.isOpen_domain).union
    C.finite_toSet.isCompact).exists_forall_le' hFc.norm.continuousOn (a := 0) (by
      rintro x (hx | hx)
      · exact norm_pos_iff.2 fun h => hx.2 (Z.mem_domain x h hx.1)
      · exact norm_pos_iff.2 (Complex.slitPlane_ne_zero (hF.mem_slitPlane x hx)))
  obtain ⟨U, hU, hUd⟩ := C.finite_toSet.t2_separation
  have hev : ∀ p ∈ C, ∀ᶠ r in 𝓝 (0 : ℝ), closedBall 0 r ⊆
      (φ p).target ∩ (φ p).symm ⁻¹' (U p ∩ {x | ρ x < c ∧ d / 2 < ‖F x‖}) := by
    intro p hp
    obtain ⟨-, ⟨hps, hp0⟩, -⟩ := hφ p hp
    have h0 : (0 : ℂ × ℂ) ∈ (φ p).target := hp0 ▸ (φ p).map_source hps
    refine eventually_closedBall_subset (inter_mem ((φ p).open_target.mem_nhds h0)
      (((φ p).symm.continuousAt h0).preimage_mem_nhds ?_))
    rw [← hp0, (φ p).left_inv hps]
    exact inter_mem ((hU p).2.mem_nhds (hU p).1) (((isOpen_lt hρ continuous_const).inter
      (isOpen_lt continuous_const hFc.norm)).mem_nhds ⟨hF.lt p hp,
        (half_lt_self hd).trans_le (hdF p (Or.inr hp))⟩)
  obtain ⟨r, hr, hr0⟩ := ((((eventually_all_finset C).2 hev).filter_mono
    nhdsWithin_le_nhds).and self_mem_nhdsWithin : ∀ᶠ r in 𝓝[>] (0 : ℝ), _).exists
  exact ⟨{
    chart := φ
    depth := d / 2
    radius := r
    depth_pos := half_pos hd
    radius_pos := hr0
    mem_domain := fun x hx hxd => by
      by_contra h
      exact (hdF x (Or.inl ⟨hx, h⟩)).not_gt (hxd.trans_lt (half_lt_self hd))
    chart_mem := fun p hp => (hφ p hp).1
    mem_source := fun p hp => (hφ p hp).2.1
    apply_eq_exp := fun p hp => (hφ p hp).2.2
    closedBall_subset := fun p hp q hq => (hr p hp hq).1
    level_lt := fun p hp => forall_mem_image.2 fun q hq => (hr p hp hq).2.2
    disjoint := fun p hp q hq hpq => (hUd hp hq hpq).mono
      (image_subset_iff.2 fun x hx => (hr p hp hx).2.1)
      (image_subset_iff.2 fun x hx => (hr q hq hx).2.1) }⟩

/-- The vector `v` at `x` is a possible value of the field of a Lefschetz flow: the field is given
at the places `D`, and along it `F` is stretched and `ρ` grows at the boundary. -/
structure IsRadialVector {Z : ZeroFibreTube ρ c F} (D : FlowModels Z C) (x : V)
    (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x) : Prop where
  /-- At the points of small modulus the field stretches the discs. -/
  tube : ‖F x‖ ≤ D.depth → x ∈ Z.domain ∧ v = Z.field x
  /-- On the balls about the critical points the field is that of a saddle. -/
  saddle : ∀ p ∈ C, x ∈ (D.chart p).symm '' closedBall 0 D.radius → v = saddleField (D.chart p) x
  /-- The function is stretched along the field. -/
  rate : ∃ g : ℝ, 0 ≤ g ∧ (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x v : ℂ) = g • F x ∧
    (g = 0 → x ∈ C ∨ F x = 0)
  /-- The field points outward, off the zero fibre. -/
  outward : ρ x = c → F x ≠ 0 → 0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x v)

variable {Z : ZeroFibreTube ρ c F} (D : FlowModels Z C)

/-- The possible values form a convex set. -/
theorem convex_isRadialVector (x : V) : Convex ℝ {v | IsRadialVector D x v} := by
  intro v hv w hw a b ha hb hab
  refine ⟨fun h => ⟨(hv.tube h).1, ?_⟩, fun p hp hx => ?_, ?_, fun h1 h2 => ?_⟩
  · rw [(hv.tube h).2, (hw.tube h).2, ← add_smul, hab, one_smul]
  · rw [hv.saddle p hp hx, hw.saddle p hp hx, ← add_smul, hab, one_smul]
  · obtain ⟨g, hg, hgv, hg0⟩ := hv.rate
    obtain ⟨k, hk, hkw, hk0⟩ := hw.rate
    refine ⟨a * g + b * k, by positivity, ?_, fun h => ?_⟩
    · rw [map_add, map_smul, map_smul, hgv, hkw]
      exact (by module : a • g • F x + b • k • F x = (a * g + b * k) • F x)
    · rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity), mul_eq_zero, mul_eq_zero] at h
      rcases h.1 with h1 | h1
      · exact hk0 (h.2.resolve_left (by linarith))
      · exact hg0 h1
  · rw [map_add, map_smul, map_smul]
    exact convex_Ioi (0 : ℝ) (hv.outward h1 h2) (hw.outward h1 h2) ha hb hab

/-- Near the domain the function grows along a field of such vectors at a continuous rate. -/
theorem exists_rate [IsManifold 𝓘(ℝ, ℂ × ℂ) ∞ V] (hF : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) ∞ F)
    {X : (x : V) → TangentSpace 𝓘(ℝ, ℂ × ℂ) x}
    (hX : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
      fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) V)) :
    ∃ g : V → ℝ, Continuous g ∧ ∀ x, IsRadialVector D x (X x) →
      (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x (X x) : ℂ) = g x • F x ∧ 0 ≤ g x ∧
        (g x = 0 → x ∈ C ∨ F x = 0) := by
  have hN : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ fun x => ‖F x‖ ^ 2 :=
    (contDiff_norm_sq ℝ).contMDiff.comp hF
  have hNc := hN.continuous
  let N' : V → ℝ := fun x => mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fun x => ‖F x‖ ^ 2) x (X x)
  have hN' : Continuous N' := continuousOn_univ.1
    (Manifold.contMDiffOn_mfderiv_apply_field hN hX.contMDiffOn).continuousOn
  have hd := D.depth_pos
  refine ⟨fun x => 1 + (N' x / 2 - ‖F x‖ ^ 2) / max (‖F x‖ ^ 2) (D.depth ^ 2),
    continuous_const.add (((hN'.div_const 2).sub hNc).div (hNc.max continuous_const)
      fun x => (lt_max_of_lt_right (by positivity)).ne'), fun x hx => ?_⟩
  obtain ⟨k, hk, hkF, hk0⟩ := hx.rate
  have hN'x : N' x = 2 * (k * ‖F x‖ ^ 2) := by
    have h1 := (hasStrictFDerivAt_norm_sq (F x)).hasFDerivAt.hasMFDerivAt.comp x
      (hF.mdifferentiable (by simp) x).hasMFDerivAt
    have h2 : (2 • innerSL ℝ (F x) : ℂ →L[ℝ] ℝ) (k • F x) = 2 * (k * ‖F x‖ ^ 2) := by
      rw [smul_apply, innerSL_apply_apply, real_inner_smul_right, real_inner_self_eq_norm_sq,
        nsmul_eq_mul, Nat.cast_ofNat]
    exact (DFunLike.congr_fun h1.mfderiv (X x)).trans
      ((congrArg (2 • innerSL ℝ (F x) : ℂ →L[ℝ] ℝ) hkF).trans h2)
  by_cases h0 : F x = 0
  · exact ⟨by rw [hkF, h0, smul_zero, smul_zero], by simp [hN'x, h0], fun _ => Or.inr h0⟩
  suffices h : 1 + (N' x / 2 - ‖F x‖ ^ 2) / max (‖F x‖ ^ 2) (D.depth ^ 2) = k by
    simp only [h]
    exact ⟨hkF, hk, hk0⟩
  rw [hN'x]
  have hn := norm_pos_iff.2 h0
  rcases le_or_gt ‖F x‖ D.depth with h | h
  · obtain ⟨hxZ, hX⟩ := hx.tube h
    rw [hX] at hkF
    have h1 : k = 1 := smul_left_injective ℝ h0
      ((hkF.symm.trans (Z.mfderiv_field hF hxZ)).trans (one_smul ℝ _).symm)
    simp [h1]
  · rw [max_eq_left (by gcongr)]
    field_simp
    exact add_sub_cancel _ _

variable [T2Space V] [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V]

/-- Near each point of the domain there is a field of such vectors. -/
theorem exists_local_isRadialVector (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (hF : IsLefschetzFunction ρ c F C) {x₀ : V} (hx₀ : ρ x₀ ≤ c) :
    ∃ U ∈ 𝓝 x₀, ∃ s : (x : V) → TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
      ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
        (fun x => (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) V)) U ∧
        ∀ y ∈ U, IsRadialVector D y (s y) := by
  classical
  have hfar : ∀ E ⊆ C, (∀ p ∈ E, x₀ ∉ (D.chart p).symm '' closedBall 0 D.radius) →
      ∀ᶠ y in 𝓝 x₀, ∀ p ∈ E, y ∉ (D.chart p).symm '' closedBall 0 D.radius := fun E hE h =>
    (eventually_all_finset E).2 fun p hp =>
      ((isCompact_closedBall 0 D.radius).image_of_continuousOn ((D.chart p).continuousOn_symm.mono
        (D.closedBall_subset p (hE hp)))).isClosed.isOpen_compl.mem_nhds (h p hp)
  rcases le_or_gt ‖F x₀‖ D.depth with h0 | h0
  · have h1 := hfar C subset_rfl fun p hp h => (D.level_lt p hp x₀ h).2.not_ge h0
    exact ⟨_, inter_mem (Z.isOpen_domain.mem_nhds (D.mem_domain x₀ hx₀ h0)) h1, Z.field,
      (Z.contMDiffOn_field hF.contMDiff).mono inter_subset_left, fun y hy =>
        ⟨fun _ => ⟨hy.1, rfl⟩, fun p hp h => (hy.2 p hp h).elim, ⟨1, zero_le_one,
          (Z.mfderiv_field hF.contMDiff hy.1).trans (one_smul ℝ _).symm, by simp⟩,
            fun h1 h2 => Z.mfderiv_field_pos hρ hy.1 h1 h2⟩⟩
  have h0' : ∀ᶠ y in 𝓝 x₀, D.depth < ‖F y‖ :=
    hF.contMDiff.continuous.norm.continuousAt.eventually (lt_mem_nhds h0)
  by_cases h1 : ∃ p ∈ C, x₀ ∈ (D.chart p).symm '' closedBall 0 D.radius
  · obtain ⟨p, hp, hx⟩ := h1
    obtain ⟨hps, hp0⟩ := D.mem_source p hp
    have hxs : x₀ ∈ (D.chart p).source := by
      obtain ⟨q, hq, rfl⟩ := hx
      exact (D.chart p).map_target (D.closedBall_subset p hp hq)
    have h2 := hfar (C.erase p) (C.erase_subset p) fun q hq h => disjoint_left.1
      (D.disjoint hp (C.mem_of_mem_erase hq) (Finset.ne_of_mem_erase hq).symm) hx h
    have h3 := hρ.continuous.continuousAt.eventually (gt_mem_nhds (D.level_lt p hp x₀ hx).1)
    refine ⟨_, inter_mem ((D.chart p).open_source.mem_nhds hxs) (h0'.and (h2.and h3)),
      saddleField (D.chart p), (contMDiffOn_saddleField (D.chart_mem p hp)).mono inter_subset_left,
      fun y ⟨hys, hyd, hyC, hyc⟩ => ⟨fun h => (hyd.not_ge h).elim, fun q hq hyq => ?_,
        ⟨_, by positivity, mfderiv_saddleField (D.chart_mem p hp) hF.contMDiff
          (D.apply_eq_exp p hp) hys, fun h => Or.inl ?_⟩, fun h => (hyc.ne h).elim⟩⟩
    · rcases eq_or_ne q p with rfl | hqp
      · rfl
      · exact (hyC q (Finset.mem_erase.2 ⟨hqp, hq⟩) hyq).elim
    · rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at h
      have h4 : D.chart p y = 0 := Prod.ext (by simpa using h.1) (by simpa using h.2)
      rwa [(D.chart p).injOn hys hps (h4.trans hp0.symm)]
  · push Not at h1
    have hxC : x₀ ∉ C := fun h => h1 x₀ h ⟨0, mem_closedBall_self D.radius_pos.le, by
      rw [← (D.mem_source x₀ h).2, (D.chart x₀).left_inv (D.mem_source x₀ h).1]⟩
    have hs := hF.surjective x₀ hxC hx₀
    obtain ⟨v, hv, hvρ⟩ : ∃ v : TangentSpace 𝓘(ℝ, ℂ × ℂ) x₀,
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) F x₀ v : ℂ) = F x₀ ∧
          (ρ x₀ = c → 0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x₀ v)) := by
      by_cases h : ρ x₀ = c
      · exact (hF.outward x₀ h).imp fun v hv => ⟨hv.1, fun _ => hv.2⟩
      · exact (hs (F x₀)).imp fun v hv => ⟨hv, fun h' => (h h').elim⟩
    obtain ⟨U, hU, s, hsU, rfl, hsF⟩ := exists_local_field_stretching hF.contMDiff hs hv
    have h2 : ∀ᶠ y in 𝓝 x₀, ρ y = c →
        0 < (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ y (s y)) := by
      by_cases h : ρ x₀ = c
      · exact (((Manifold.contMDiffOn_mfderiv_apply_field hρ hsU).continuousOn.continuousAt
          hU).eventually (lt_mem_nhds (hvρ h))).mono fun y hy _ => hy
      · exact (hρ.continuous.continuousAt.eventually_ne h).mono fun y hy h' => (hy h').elim
    exact ⟨_, inter_mem hU (h0'.and ((hfar C subset_rfl h1).and h2)), s,
      hsU.mono inter_subset_left, fun y ⟨hyU, hyd, hyC, hyc⟩ => ⟨fun h => (hyd.not_ge h).elim,
        fun p hp h => (hyC p hp h).elim,
        ⟨1, zero_le_one, (hsF y hyU).trans (one_smul ℝ _).symm, by simp⟩, fun h _ => hyc h⟩⟩

/-- There is a field with compact support whose values near the domain are such vectors. -/
theorem exists_field (hW : IsCompact {x | ρ x ≤ c}) (hρ : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ ρ)
    (hF : IsLefschetzFunction ρ c F C) : ∃ X : (x : V) → TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
      ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
        (fun x => (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) V)) ∧
      (∃ K, IsCompact K ∧ ∀ x ∉ K, X x = 0) ∧
      ∀ᶠ x in 𝓝ˢ {x | ρ x ≤ c}, IsRadialVector D x (X x) := by
  have : LocallyCompactSpace V := ChartedSpace.locallyCompactSpace (ℂ × ℂ) V
  let O : Set V := {x | ∃ U ∈ 𝓝 x, ∃ s : (x : V) → TangentSpace 𝓘(ℝ, ℂ × ℂ) x,
    ContMDiffOn 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ × ℂ).tangent ∞
      (fun x => (⟨x, s x⟩ : TangentBundle 𝓘(ℝ, ℂ × ℂ) V)) U ∧ ∀ y ∈ U, IsRadialVector D y (s y)}
  have hO : IsOpen O := isOpen_iff_mem_nhds.2 fun x ⟨U, hU, s, hs⟩ =>
    (eventually_mem_nhds_iff.2 hU).mono fun y hy => ⟨U, hy, s, hs⟩
  obtain ⟨K, hK, hWK, hKO⟩ :=
    exists_compact_between hW hO fun x hx => exists_local_isRadialVector D hρ hF hx
  obtain ⟨X, hX, hX0, hXK⟩ := exists_field_of_isCompact hK (fun x _ => convex_isRadialVector D x)
    fun x hx =>
      have ⟨U, hU, s, hs, h⟩ := hKO hx
      ⟨U, hU, s, hs, fun y hy => h y hy.1⟩
  exact ⟨X, hX, hX0, eventually_of_mem (subset_interior_iff_mem_nhdsSet.1 hWK) hXK⟩

/-- Two points of an open interval lie in a bounded open interval inside it. -/
private theorem exists_Ioo_subset {A : Set ℝ} (hA : IsOpen A) (hAc : A.OrdConnected) {s t : ℝ}
    (hs : s ∈ A) (ht : t ∈ A) : ∃ a b, s ∈ Ioo a b ∧ t ∈ Ioo a b ∧ Ioo a b ⊆ A := by
  have hmin : min s t ∈ A := by rcases min_choice s t with h | h <;> rwa [h]
  have hmax : max s t ∈ A := by rcases max_choice s t with h | h <;> rwa [h]
  obtain ⟨a, ha, haA⟩ := (hA.eventually_mem hmin).exists_lt
  obtain ⟨b, hb, hbA⟩ := (hA.eventually_mem hmax).exists_gt
  rw [lt_min_iff] at ha
  rw [max_lt_iff] at hb
  exact ⟨a, b, ⟨ha.1, hb.1⟩, ⟨ha.2, hb.2⟩, Ioo_subset_Icc_self.trans (hAc.out haA hbA)⟩

/-- **Lefschetz flows exist.** -/
theorem nonempty_lefschetzFlow (hρ : IsSteinFillable.IsSteinDomain ρ c)
    (hF : IsLefschetzFunction ρ c F C) (Z : ZeroFibreTube ρ c F) :
    Nonempty (LefschetzFlow ρ c F C) := by
  obtain ⟨hρs, hW, -, -⟩ := hρ
  obtain ⟨D⟩ := nonempty_flowModels hW hρs.continuous hF Z
  obtain ⟨X, hX, ⟨K, hK, hXK⟩, hXD⟩ := exists_field D hW hρs hF
  have hXW : ∀ x, ρ x ≤ c → IsRadialVector D x (X x) := hXD.self_of_nhdsSet
  obtain ⟨g, hg, hgX⟩ := exists_rate D hF.contMDiff hX
  obtain ⟨Θ, hΘ, hΘ0, hΘc, hΘadd, -, -, hΘu⟩ := Manifold.exists_contMDiff_flow hX hK
    (fun x _ => BoundarylessManifold.isInteriorPoint) hXK
  have hder : ∀ {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : V → G},
      ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, G) ∞ f → ∀ x, HasDerivAt (fun t => f (Θ t x))
        (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, G) f x (X x) : G) 0 := fun hf x => by
    have h := hasDerivAt_of_hasMFDerivAt hf (hΘc x 0)
    beta_reduce at h
    rwa [hΘ0] at h
  have hΘu' : ∀ {A : Set ℝ} {γ : ℝ → V} {t : ℝ}, IsOpen A → A.OrdConnected → 0 ∈ A → t ∈ A →
      (∀ s ∈ A, HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ × ℂ) γ s ((1 : ℝ →L[ℝ] ℝ).smulRight (X (γ s)))) →
        Θ t (γ 0) = γ t := fun hA hAc h0 ht hγ => by
    obtain ⟨a, b, h0', ht', hab⟩ := exists_Ioo_subset hA hAc h0 ht
    exact (hΘu _ a b h0' (fun s hs => (hγ s (hab hs)).hasMFDerivWithinAt) _ ht').symm
  have hball : ∀ x y : ℂ, ‖x‖ < D.radius / 2 → ‖y‖ < D.radius / 2 →
      (x + Complex.I * y, conj x + Complex.I * conj y) ∈ closedBall (0 : ℂ × ℂ) D.radius := by
    intro x y hx hy
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor <;> refine (norm_add_le _ _).trans ?_ <;> simp <;> linarith
  refine ⟨{
    tube := Z
    toFun := Θ
    depth := D.depth
    chart := D.chart
    size := D.radius / 2
    isRadialFlow := ⟨hΘ, hΘ0, hΘadd, fun x hx h t => ?_, fun y hy hFy => ?_, g, hg, ?_⟩
    depth_pos := D.depth_pos
    mem_domain := fun x hx h => D.mem_domain x hx h.le
    apply_eq_tube := fun x hx hxd t ht => ?_
    size_pos := half_pos D.radius_pos
    chart_mem := D.chart_mem
    mem_source := D.mem_source
    apply_eq_exp := D.apply_eq_exp
    mem_target := fun p hp x y hx hy => D.closedBall_subset p hp (hball x y hx hy)
    level_saddlePoint_lt := fun p hp x y hx hy =>
      (D.level_lt p hp _ (mem_image_of_mem _ (hball x y hx hy))).1
    apply_saddlePoint := fun p hp x y t hx hy hxt hyt => ?_ }⟩
  · have hX0 : X x = 0 := by
      rcases h with h | h
      · obtain ⟨hps, hp0⟩ := D.mem_source x h
        rw [(hXW x hx).saddle x h ⟨0, mem_closedBall_self D.radius_pos.le, by
          rw [← hp0, (D.chart x).left_inv hps]⟩, saddleField_eq_zero hp0]
      · rw [((hXW x hx).tube (by simpa [h] using D.depth_pos.le)).2, Z.field_eq_zero h]
    exact hΘu' isOpen_univ ordConnected_univ trivial trivial fun s _ => isMIntegralCurve_const hX0 s
  · rw [(hder hρs y).deriv]
    exact (hXW y hy.le).outward hy hFy
  · filter_upwards [hXD] with x hx
    obtain ⟨h1, h2⟩ := hgX x hx
    exact ⟨(hder hF.contMDiff x).congr_deriv (h1.trans Complex.real_smul), h2⟩
  · have hxZ := D.mem_domain x hx hxd.le
    let η : ℝ → V := fun s => Z (Z.centre x, Real.exp s * F x)
    have hη0 : η 0 = x := by simpa [η] using Z.toFun_centre x hxZ
    have hη : Continuous η := Z.contMDiff_toFun.continuous.comp (by fun_prop)
    have hn : Continuous fun s : ℝ => ‖(Real.exp s * F x : ℂ)‖ := by fun_prop
    let P : ℝ → Prop := fun s => ‖Real.exp s * F x‖ < Z.radius ∧ ‖Real.exp s * F x‖ < D.depth ∧
      IsRadialVector D (η s) (X (η s))
    have hP0 : ∀ᶠ s in 𝓝 0, P s := (Z.eventually_norm_lt hxZ).and
      ((hn.continuousAt.eventually (gt_mem_nhds (by simpa using hxd))).and
        (hη.continuousAt.eventually (hη0 ▸ mem_nhdsSet_iff_forall.1 hXD x hx)))
    obtain ⟨ε, hε, hball⟩ := eventually_nhds_iff_ball.1 hP0
    have hP : ∀ s < ε, P s := fun s hs => by
      rcases lt_or_ge (-ε) s with h | h
      · exact hball s (by rw [Real.ball_eq_Ioo]; exact
          ⟨sub_lt_iff_lt_add.2 (neg_lt_iff_pos_add.1 h), lt_add_of_nonneg_of_lt
          (by norm_num) hs⟩)
      · have h1 : ‖(Real.exp s * F x : ℂ)‖ ≤ ‖F x‖ := by
          rw [norm_exp_mul]
          exact mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2
              (h.trans (neg_nonpos.2 hε.le)))
        exact ⟨h1.trans_lt (Z.norm_lt x hxZ), h1.trans_lt hxd, hXW _ (Z.level_le hxZ hx h1)⟩
    have key := hΘu' (γ := η) isOpen_Iio ordConnected_Iio hε (ht.trans_lt hε) fun s hs => by
      obtain ⟨h1, h2, h3⟩ := hP s hs
      rw [(h3.tube ((Z.apply_toFun _ (Z.centre_mem x hxZ) (Z.apply_centre x hxZ) _ h1).symm ▸
        h2.le)).2]
      exact Z.hasMFDerivAt_field hxZ h1
    rwa [hη0] at key
  · let γ : ℝ → ℂ × ℂ := fun s => (Real.exp s * x + Complex.I * (Real.exp (-s) * y),
      conj (Real.exp s * x) + Complex.I * conj (Real.exp (-s) * y))
    have h0 : γ 0 = (x + Complex.I * y, conj x + Complex.I * conj y) := by simp [γ]
    let A : Set ℝ := {s | Real.exp s * ‖x‖ < D.radius / 2 ∧ Real.exp (-s) * ‖y‖ < D.radius / 2}
    have hA : IsOpen A := IsOpen.and (isOpen_lt (by fun_prop) continuous_const)
      (isOpen_lt (by fun_prop) continuous_const)
    have hAc : A.OrdConnected := ⟨fun a ha b hb s hs =>
      ⟨(mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) (norm_nonneg x)).trans_lt hb.1,
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hs.1)) (norm_nonneg y)).trans_lt
          ha.2⟩⟩
    have key := hΘu' (γ := (D.chart p).symm ∘ γ) hA hAc ⟨by simpa using hx, by simpa using hy⟩
      ⟨hxt, hyt⟩ fun s hs => by
        have hγ : γ s ∈ closedBall 0 D.radius :=
          hball _ _ ((norm_exp_mul s x).trans_lt hs.1) ((norm_exp_mul (-s) y).trans_lt hs.2)
        have hmem := mem_image_of_mem (D.chart p).symm hγ
        rw [Function.comp_apply, (hXW _ (D.level_lt p hp _ hmem).1.le).saddle p hp hmem]
        exact hasMFDerivAt_saddleField (D.chart_mem p hp) (D.closedBall_subset p hp hγ)
          (hasDerivAt_saddle x y s)
    rwa [Function.comp_apply, h0] at key

end FurtherProofs.ContactClass
