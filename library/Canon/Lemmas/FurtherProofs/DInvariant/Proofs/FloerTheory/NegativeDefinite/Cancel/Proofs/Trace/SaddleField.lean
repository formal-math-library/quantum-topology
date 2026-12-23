import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Flow

/-!
# The flow of a trace on its interior

The field of a trace, slowed by a profile of the height which is the height near the incoming end,
one minus it near the outgoing one and one at the critical level, is complete on the interior.
Its orbits raise the height and come from the incoming end or from the critical point, and go to
the outgoing end or to the critical point.

## Main definitions

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.saddleSpeed`: the profile.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsSaddleField`: the interior with
  this flow.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsTraceFlow.exists_isSaddleField`: it
  exists.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.IsSaddleField.tendsto_atBot`,
  `tendsto_atTop`: the limits. -/

open scoped Manifold ContDiff Topology

open Set Function Filter Topology Manifold

open Canon (coreCircle differential IsPseudoGradient IsFlowOf)

open FurtherProofs.DInvariant.HandleCalculus (endCoord)

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

/-- The profile of the speed: the height below `1 / 8`, one minus it above `7 / 8`, and one
between `1 / 4` and `3 / 4`. -/
def saddleSpeed (t : ℝ) : ℝ :=
  1 + Real.smoothTransition (2 - 8 * t) * (t - 1) - Real.smoothTransition (8 * t - 6) * t

/-- The profile is smooth. -/
theorem contDiff_saddleSpeed : ContDiff ℝ ∞ saddleSpeed :=
  (contDiff_const.add ((Real.smoothTransition.contDiff.comp
    (contDiff_const.sub (contDiff_const.mul contDiff_id))).mul
      (contDiff_id.sub contDiff_const))).sub
    ((Real.smoothTransition.contDiff.comp
      ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul contDiff_id)

/-- Near zero it is the height. -/
theorem saddleSpeed_low {t : ℝ} (ht : t ≤ 1 / 8) : saddleSpeed t = t := by
  rw [saddleSpeed, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

/-- Near one it is one minus the height. -/
theorem saddleSpeed_high {t : ℝ} (ht : 7 / 8 ≤ t) : saddleSpeed t = 1 - t := by
  rw [saddleSpeed, Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * t) (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith)]
  ring

/-- In the middle it is one. -/
theorem saddleSpeed_middle {t : ℝ} (ht : t ∈ Icc (1 / 4 : ℝ) (3 / 4)) : saddleSpeed t = 1 := by
  rw [saddleSpeed, Real.smoothTransition.zero_of_nonpos (by linarith [ht.1]),
    Real.smoothTransition.zero_of_nonpos (by linarith [ht.2])]
  ring

/-- Strictly between the ends it is positive. -/
theorem saddleSpeed_pos {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < saddleSpeed t := by
  rw [saddleSpeed]
  rcases le_or_gt t (1 / 2) with h | h
  · rw [Real.smoothTransition.zero_of_nonpos (x := 8 * t - 6) (by linarith)]
    nlinarith [Real.smoothTransition.le_one (2 - 8 * t), Real.smoothTransition.nonneg (2 - 8 * t),
      ht.1]
  · rw [Real.smoothTransition.zero_of_nonpos (x := 2 - 8 * t) (by linarith)]
    nlinarith [Real.smoothTransition.le_one (8 * t - 6), Real.smoothTransition.nonneg (8 * t - 6),
      ht.2]

variable {N N' : BordismB.ClosedOrientedManifold 3}

/-- The map `ι` is the interior of `V` and `φ` the flow of `Z`, slowed by the profile of the
height `F`, read through it. -/
structure IsSaddleField (V : BordismB N N') (F : V.carrier → ℝ)
    (Z : V.carrier → EuclideanSpace ℝ (Fin 4)) {U : Type} [TopologicalSpace U]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] (ι : U → V.carrier)
    (oU : Manifold.Orientation (𝓡 4) U) (X : U → EuclideanSpace ℝ (Fin 4))
    (φ : ℝ → U → U) : Prop where
  /-- The interior lies openly. -/
  isLocalDiffeomorph_incl : IsLocalDiffeomorph (𝓡 4) (𝓡∂ 4) ∞ ι
  /-- It is embedded. -/
  isOpenEmbedding_incl : IsOpenEmbedding ι
  /-- It is the whole interior. -/
  range_incl : range ι = (𝓡∂ 4).interior V.carrier
  /-- It has the orientation of `V`. -/
  preserves_incl : oU.Preserves V.orientation ι
  /-- The field is smooth. -/
  contMDiff_field : ContMDiff (𝓡 4) (𝓡 4).tangent ∞
    fun u => (⟨u, X u⟩ : TangentBundle (𝓡 4) U)
  /-- It is the slowed field. -/
  differential_field : ∀ u,
    differential (𝓡 4) (𝓡∂ 4) ι u (X u) = saddleSpeed (F (ι u)) • Z (ι u)
  /-- The flow is its flow. -/
  isFlow : IsFlowOf φ X

variable {τ : Circle × ℂ → N.carrier} {ψ : N.carrier → N'.carrier} {V : BordismB N N'}
  {F : BordismB.AdaptedMorseFunction V} {δ : ℝ} {Z : V.carrier → EuclideanSpace ℝ (Fin 4)}
  {L : ℝ × N.carrier → V.carrier} {e : ℂ × ℂ → V.carrier} {r : ℝ}
  (h : IsTraceFlow τ ψ V F δ Z L e r)

/-- Interior points have height strictly between the ends. -/
theorem apply_mem_Ioo_of_isInteriorPoint {x : V.carrier} (hx : (𝓡∂ 4).IsInteriorPoint x) :
    F.toFun x ∈ Ioo (0 : ℝ) 1 := by
  have hb : x ∉ (𝓡∂ 4).boundary V.carrier := fun hb =>
    ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint _).1 hx hb
  change x ∉ (𝓡∂ (3 + 1)).boundary V.carrier at hb
  rw [V.boundary_eq] at hb
  refine ⟨(F.mem_Icc x).1.lt_of_ne' fun h0 => hb (.inl ?_),
    (F.mem_Icc x).2.lt_of_ne fun h1 => hb (.inr ?_)⟩
  · exact F.preimage_zero.le h0
  · exact F.preimage_one.le h1

include h

/-- A point of low height is in the incoming collar. -/
theorem IsTraceFlow.exists_inCollar {x : V.carrier} (hx : F.toFun x < δ) :
    ∃ p : EuclideanHalfSpace 1 × N.carrier, p.1.1 0 < δ ∧ V.inCollar p = x := by
  by_contra hno
  by_cases hc : x ∈ V.collarNhd δ
  · rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · exact hno ⟨p, hp, rfl⟩
    · rw [h.height.outCollar p hp] at hx
      linarith [show p.1.1 0 < δ from hp, h.height.le_eighth]
  · exact hx.not_ge (h.height.mem_Icc x hc).1

/-- A point of great height is in the outgoing collar. -/
theorem IsTraceFlow.exists_outCollar {x : V.carrier} (hx : 1 - δ < F.toFun x) :
    ∃ p : EuclideanHalfSpace 1 × N'.carrier, p.1.1 0 < δ ∧ V.outCollar p = x := by
  by_contra hno
  by_cases hc : x ∈ V.collarNhd δ
  · rcases hc with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · rw [h.height.inCollar p hp] at hx
      linarith [show p.1.1 0 < δ from hp, h.height.le_eighth]
    · exact hno ⟨p, hp, rfl⟩
  · exact hx.not_ge (h.height.mem_Icc x hc).2

/-- The centre is at height one half. -/
theorem IsTraceFlow.height_center : F.toFun (e 0) = 1 / 2 := by
  rw [h.height_coord 0 (Metric.mem_ball_self h.radius_pos)]
  simp

/-- The field vanishes at the centre. -/
theorem IsTraceFlow.field_center : Z (e 0) = 0 := by
  rw [h.field_coord 0 (Metric.mem_ball_self h.radius_pos)]
  simp only [Prod.fst_zero, Prod.snd_zero, neg_zero, Prod.mk_zero_zero]
  exact map_zero _

/-- Near the incoming end the height rises at rate one along the field. -/
theorem IsTraceFlow.rate_inCollar {p : EuclideanHalfSpace 1 × N.carrier} (hp : p.1.1 0 < δ) :
    differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun (V.inCollar p) (Z (V.inCollar p)) = (1 : ℝ) := by
  have hev : F.toFun ∘ V.inCollar =ᶠ[𝓝 p] fun q => halfLineCoord q.1 := by
    filter_upwards [((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt
      (x := p)).eventually (eventually_lt_nhds hp)] with q hq
    exact h.height.inCollar q hq
  have hc := hasMFDerivAt_unique
    (((hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p)).congr_of_eventuallyEq hev)
    ((F.contMDiff_toFun.mdifferentiableAt (x := V.inCollar p) (by simp)).hasMFDerivAt.comp p
      ((V.isLocalDiffeomorph_inCollar p).mdifferentiableAt (by simp)).hasMFDerivAt)
  rw [h.field_inCollar p hp]
  refine (DFunLike.congr_fun hc ((EuclideanSpace.single 0 1, 0) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))).symm.trans ?_
  show (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1
  simp

/-- Near the outgoing end it rises at rate one, too. -/
theorem IsTraceFlow.rate_outCollar {p : EuclideanHalfSpace 1 × N'.carrier} (hp : p.1.1 0 < δ) :
    differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun (V.outCollar p) (Z (V.outCollar p)) = (1 : ℝ) := by
  have hev : F.toFun ∘ V.outCollar =ᶠ[𝓝 p] fun q => 1 - halfLineCoord q.1 := by
    filter_upwards [((Manifold.continuous_halfLineCoord.comp continuous_fst).continuousAt
      (x := p)).eventually (eventually_lt_nhds hp)] with q hq
    exact h.height.outCollar q hq
  have hd := (hasMFDerivAt_const (I := (𝓡∂ 1).prod (𝓡 3)) (1 : ℝ) p).sub
    ((hasMFDerivAt_halfLineCoord p.1).comp p (hasMFDerivAt_fst p))
  have hc := hasMFDerivAt_unique (hd.congr_of_eventuallyEq hev)
    ((F.contMDiff_toFun.mdifferentiableAt (x := V.outCollar p) (by simp)).hasMFDerivAt.comp p
      ((V.isLocalDiffeomorph_outCollar p).mdifferentiableAt (by simp)).hasMFDerivAt)
  rw [h.field_outCollar p hp]
  refine ((differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun (V.outCollar p)).map_neg _).trans ?_
  refine (congrArg Neg.neg (DFunLike.congr_fun hc ((EuclideanSpace.single 0 1, 0) :
    EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 3))).symm).trans ?_
  show -((0 : ℝ) - (EuclideanSpace.single (0 : Fin 1) (1 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0) = 1
  simp

/-- **The flow on the interior.** -/
theorem IsTraceFlow.exists_isSaddleField :
    ∃ (U : Type) (_ : TopologicalSpace U) (_ : T2Space U) (_ : SigmaCompactSpace U)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 4)) U) (_ : IsManifold (𝓡 4) ∞ U)
      (ι : U → V.carrier) (oU : Manifold.Orientation (𝓡 4) U)
      (X : U → EuclideanSpace ℝ (Fin 4)) (φ : ℝ → U → U),
      IsSaddleField V F.toFun Z ι oU X φ := by
  obtain ⟨U, _, _, _, _, _, ι, hι, he, hr⟩ := V.exists_interior
  set oU := V.orientation.comap ι (hι.contMDiff.of_le (by simp)) fun u =>
    ((hι u).mfderivToContinuousLinearEquiv (by simp)).bijective
  have hoU : oU.Preserves V.orientation ι := Manifold.Orientation.preserves_comap _ _ _ _
  set Y : V.carrier → EuclideanSpace ℝ (Fin 4) := fun x => saddleSpeed (F.toFun x) • Z x
  have hY : ContMDiff (𝓡∂ 4) (𝓡∂ 4).tangent ∞
      fun x => (⟨x, Y x⟩ : TangentBundle (𝓡∂ 4) V.carrier) :=
    (contDiff_saddleSpeed.contMDiff.comp F.contMDiff_toFun).smul_section h.contMDiff_field
  have hinv : ∀ u, (mfderiv (𝓡 4) (𝓡∂ 4) ι u).IsInvertible := fun u =>
    ⟨(hι u).mfderivToContinuousLinearEquiv (by simp), rfl⟩
  set X : U → EuclideanSpace ℝ (Fin 4) := fun u =>
    VectorField.mpullback (𝓡 4) (𝓡∂ 4) ι Y u
  have hXs : ContMDiff (𝓡 4) (𝓡 4).tangent ∞ fun u => (⟨u, X u⟩ : TangentBundle (𝓡 4) U) :=
    fun u => by
      have hh := ContMDiffWithinAt.mpullback_vectorField_preimage
        ((hY (ι u)).contMDiffWithinAt (s := univ)) (hι.contMDiff u) (hinv u) (by simp)
      rw [preimage_univ] at hh
      exact hh
  have hXι : ∀ u, differential (𝓡 4) (𝓡∂ 4) ι u (X u) = Y (ι u) := fun u =>
    (hinv u).self_apply_inverse _
  have hmem : ∀ u, F.toFun (ι u) ∈ Ioo (0 : ℝ) 1 := fun u =>
    apply_mem_Ioo_of_isInteriorPoint (hr.le (mem_range_self u))
  set g : U → ℝ := fun u => endCoord (F.toFun (ι u))
  have hg : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ g := fun u =>
    ((HandleCalculus.contDiffOn_endCoord.contDiffAt (isOpen_Ioo.mem_nhds (hmem u))).contMDiffAt).comp
      u ((F.contMDiff_toFun.comp hι.contMDiff) u)
  -- the height is proper on the interior
  have hprop : Tendsto (fun u => |g u|) (cocompact U) atTop := tendsto_atTop.2 fun c => by
    set K : Set V.carrier := F.toFun ⁻¹'
      Icc (Real.exp (-|c|) / (1 + Real.exp (-|c|))) (Real.exp |c| / (1 + Real.exp |c|))
    have hK : IsCompact K := (isClosed_Icc.preimage F.contMDiff_toFun.continuous).isCompact
    have hKr : K ⊆ range ι := fun x hx => by
      rw [hr]
      refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint x).2 fun hb => ?_
      have hb' : x ∈ (𝓡∂ (3 + 1)).boundary V.carrier := hb
      rw [V.boundary_eq] at hb'
      rcases hb' with hb' | hb'
      · have h0 : F.toFun x = 0 := F.preimage_zero.ge hb'
        exact absurd (h0 ▸ hx.1) (not_le.2 (div_pos (Real.exp_pos _) (by positivity)))
      · have h1 : F.toFun x = 1 := F.preimage_one.ge hb'
        exact absurd (h1 ▸ hx.2) (not_le.2 ((div_lt_one (by positivity)).2 (lt_one_add _)))
    filter_upwards [(he.isInducing.isCompact_preimage' hK hKr).compl_mem_cocompact] with u hu
    by_contra hlt
    rw [not_le] at hlt
    obtain ⟨h1, h2⟩ := abs_lt.1 (hlt.trans_le (le_abs_self c))
    obtain ⟨ht0, ht1⟩ := hmem u
    have he1 : Real.exp (g u) = F.toFun (ι u) / (1 - F.toFun (ι u)) := by
      show Real.exp (Real.log _ - Real.log _) = _
      rw [Real.exp_sub, Real.exp_log ht0, Real.exp_log (sub_pos.2 ht1)]
    refine hu ⟨?_, ?_⟩
    · have h3 := Real.exp_le_exp.2 h1.le
      rw [he1, le_div_iff₀ (sub_pos.2 ht1)] at h3
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    · have h3 := Real.exp_le_exp.2 h2.le
      rw [he1, div_le_iff₀ (sub_pos.2 ht1)] at h3
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  -- it changes at bounded rate
  have hrate : Continuous fun x => differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun x (Z x) := by
    have h1 : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ).tangent ∞
        (tangentMap (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun ∘
          fun x => (⟨x, Z x⟩ : TangentBundle (𝓡∂ 4) V.carrier)) :=
      (F.contMDiff_toFun.contMDiff_tangentMap (m := ∞) le_rfl).comp h.contMDiff_field
    exact ((contMDiff_snd_tangentBundle_modelSpace ℝ 𝓘(ℝ, ℝ)).comp h1).continuous
  obtain ⟨B, hB⟩ : ∃ B, ∀ x, |saddleSpeed (F.toFun x) *
      differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun x (Z x)| ≤ B := by
    obtain ⟨B, hB⟩ := (isCompact_range (((contDiff_saddleSpeed.continuous.comp
      F.contMDiff_toFun.continuous).mul hrate).abs)).bddAbove
    exact ⟨B, fun x => hB ⟨x, rfl⟩⟩
  have hgd : ∀ u, differential (𝓡 4) 𝓘(ℝ, ℝ) g u (X u) =
      (1 / (F.toFun (ι u)) + 1 / (1 - F.toFun (ι u))) * (saddleSpeed (F.toFun (ι u)) *
        differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun (ι u) (Z (ι u))) := fun u => by
    obtain ⟨ht0, ht1⟩ := hmem u
    have hd : HasDerivAt endCoord (1 / F.toFun (ι u) + 1 / (1 - F.toFun (ι u)))
        (F.toFun (ι u)) := by
      have h1 := (Real.hasDerivAt_log ht0.ne').sub
        (((hasDerivAt_id' (F.toFun (ι u))).const_sub 1).log (sub_pos.2 ht1).ne')
      exact h1.congr_deriv (by ring)
    have h1 := (hd.hasFDerivAt.hasMFDerivAt.comp u
      ((F.contMDiff_toFun.mdifferentiableAt (x := ι u) (by simp)).hasMFDerivAt.comp u
        ((hι u).mdifferentiableAt (by simp)).hasMFDerivAt)).mfderiv
    refine (DFunLike.congr_fun h1 (X u)).trans ?_
    show differential (𝓡∂ 4) 𝓘(ℝ, ℝ) F.toFun (ι u) (differential (𝓡 4) (𝓡∂ 4) ι u (X u)) •
      (1 / F.toFun (ι u) + 1 / (1 - F.toFun (ι u))) = _
    rw [hXι, map_smul, smul_eq_mul, smul_eq_mul]
    ring
  have hδ := h.height.pos
  have hδ8 := h.height.le_eighth
  obtain ⟨φ, hφ⟩ := HandleCalculus.exists_isFlowOf_of_abs_differential_le hg hprop hXs
    (L := max 2 (2 / δ * B)) fun u => by
      rw [hgd]
      obtain ⟨ht0, ht1⟩ := hmem u
      by_cases hlow : F.toFun (ι u) < δ
      · obtain ⟨p, hp, hpx⟩ := h.exists_inCollar hlow
        rw [← hpx, h.rate_inCollar hp, hpx, mul_one, saddleSpeed_low (by linarith), add_mul,
          one_div_mul_cancel ht0.ne', abs_of_pos (by positivity)]
        refine le_max_of_le_left ?_
        have : F.toFun (ι u) / (1 - F.toFun (ι u)) ≤ 1 :=
          (div_le_one (sub_pos.2 ht1)).2 (by linarith)
        rw [one_div_mul_eq_div]
        linarith
      by_cases hhigh : 1 - δ < F.toFun (ι u)
      · obtain ⟨p, hp, hpx⟩ := h.exists_outCollar hhigh
        rw [← hpx, h.rate_outCollar hp, hpx, mul_one, saddleSpeed_high (by linarith), add_mul,
          one_div_mul_cancel (sub_pos.2 ht1).ne', abs_of_pos (by positivity)]
        refine le_max_of_le_left ?_
        have : (1 - F.toFun (ι u)) / F.toFun (ι u) ≤ 1 := (div_le_one ht0).2 (by linarith)
        rw [one_div_mul_eq_div]
        linarith
      refine le_max_of_le_right ?_
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 1 / F.toFun (ι u) +
        1 / (1 - F.toFun (ι u)))]
      refine mul_le_mul ?_ (hB _) (abs_nonneg _) (by positivity)
      have h1 := one_div_le_one_div_of_le hδ (not_lt.1 hlow)
      have h2 := one_div_le_one_div_of_le hδ (by linarith : δ ≤ 1 - F.toFun (ι u))
      rw [show 2 / δ = 1 / δ + 1 / δ by ring]
      linarith
  exact ⟨U, _, inferInstance, inferInstance, _, inferInstance, ι, oU, X, φ,
    ⟨hι, he, hr, hoU, hXs, hXι, hφ⟩⟩

omit h in
/-- An increasing orbit which stays in a compact set tends to the only point at which it rests. -/
theorem tendsto_of_strictMono {U : Type} [TopologicalSpace U] {φ : ℝ → U → U} {f : U → ℝ}
    (hf : Continuous f) (hadd : ∀ s t x, φ (s + t) x = φ s (φ t x))
    (hcont : ∀ t, Continuous (φ t)) {c : U} (hstep : ∀ z, z ≠ c → f (φ (-1) z) < f z) {x : U}
    (hmono : Monotone fun t => f (φ t x)) {K : Set U} (hK : IsCompact K)
    (hmem : ∀ t ≤ 0, φ t x ∈ K) : Tendsto (fun t => φ t x) atBot (𝓝 c) := by
  have hbdd : BddBelow (range fun t => f (φ t x)) := by
    obtain ⟨b, hb⟩ := (hK.image hf).bddBelow
    exact ⟨b, forall_mem_range.2 fun t => (le_total t 0).elim
      (fun ht => hb (mem_image_of_mem f (hmem t ht)))
      fun ht => (hb (mem_image_of_mem f (hmem 0 le_rfl))).trans (hmono ht)⟩
  have hl := tendsto_atBot_ciInf hmono hbdd
  refine hK.tendsto_nhds_of_unique_mapClusterPt
    (eventually_atBot.2 ⟨0, hmem⟩) fun z _ hz => by_contra fun hne => ?_
  have h1 : f z = ⨅ t, f (φ t x) :=
    eq_of_nhds_neBot ((hz.continuousAt_comp hf.continuousAt).clusterPt.mono hl)
  have h2 : f (φ (-1) z) = ⨅ t, f (φ t x) := by
    refine eq_of_nhds_neBot
      ((hz.continuousAt_comp (hf.comp (hcont (-1))).continuousAt).clusterPt.mono ?_)
    exact ((hl.comp (tendsto_atBot_add_const_left _ (-1) tendsto_id)).congr fun t => by
      simp [hadd])
  exact (hstep z hne).ne (h2.trans h1.symm)

variable {U : Type} [TopologicalSpace U] [T2Space U]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) U] [IsManifold (𝓡 4) ∞ U] {ι : U → V.carrier}
  {oU : Manifold.Orientation (𝓡 4) U} {X : U → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → U → U}

omit h [T2Space U] in
/-- The height on the interior is smooth. -/
theorem IsSaddleField.contMDiff_height (hU : IsSaddleField V F.toFun Z ι oU X φ) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ fun u => F.toFun (ι u) :=
  F.contMDiff_toFun.comp hU.isLocalDiffeomorph_incl.contMDiff

omit [T2Space U] in
/-- The slowed field is a pseudo-gradient of the height. -/
theorem IsSaddleField.isPseudoGradient (hU : IsSaddleField V F.toFun Z ι oU X φ) :
    IsPseudoGradient (fun u => F.toFun (ι u)) X where
  contMDiff_field := hU.contMDiff_field
  eq_zero u hu := by
    have hd := (hU.isLocalDiffeomorph_incl u).mfderivToContinuousLinearEquiv (by simp)
    have hcrit : Manifold.IsCriticalPoint (𝓡∂ 4) F.toFun (ι u) := by
      refine ⟨F.contMDiff_toFun.mdifferentiableAt (by simp), ContinuousLinearMap.ext fun v => ?_⟩
      obtain ⟨w, rfl⟩ := ((hU.isLocalDiffeomorph_incl u).mfderivToContinuousLinearEquiv
        (by simp)).surjective v
      have hc := hu.2
      rw [show (fun u => F.toFun (ι u)) = F.toFun ∘ ι from rfl,
        mfderiv_comp u (F.contMDiff_toFun.mdifferentiableAt (by simp))
          ((hU.isLocalDiffeomorph_incl u).mdifferentiableAt (by simp))] at hc
      exact DFunLike.congr_fun hc w
    apply ((hU.isLocalDiffeomorph_incl u).mfderivToContinuousLinearEquiv (by simp)).injective
    refine (hU.differential_field u).trans ?_
    rw [(h.isCriticalPoint_iff _).1 hcrit, h.field_center, smul_zero]
    exact (map_zero _).symm
  pos u hu := by
    rw [show (fun u => F.toFun (ι u)) = F.toFun ∘ ι from rfl, differential,
      mfderiv_comp u (F.contMDiff_toFun.mdifferentiableAt (by simp))
        ((hU.isLocalDiffeomorph_incl u).mdifferentiableAt (by simp))]
    refine lt_of_lt_of_eq (mul_pos (saddleSpeed_pos (apply_mem_Ioo_of_isInteriorPoint
      (hU.range_incl.le (mem_range_self u)))) (h.rate_pos _ fun he0 => hu ?_))
      ((congrArg _ (hU.differential_field u)).trans (map_smul _ _ _)).symm
    refine ⟨hU.contMDiff_height.mdifferentiableAt (by simp), ?_⟩
    have hc := ((h.isCriticalPoint_iff _).2 he0).2
    rw [show (fun u => F.toFun (ι u)) = F.toFun ∘ ι from rfl,
      mfderiv_comp u (F.contMDiff_toFun.mdifferentiableAt (by simp))
        ((hU.isLocalDiffeomorph_incl u).mdifferentiableAt (by simp)), hc]
    exact ContinuousLinearMap.zero_comp _

omit [T2Space U] in
/-- A point of the interior is critical exactly if it is the centre. -/
theorem IsSaddleField.isCriticalPoint_iff (hU : IsSaddleField V F.toFun Z ι oU X φ) {u : U} :
    Canon.IsCriticalPoint (𝓡 4) (fun u => F.toFun (ι u)) u ↔ ι u = e 0 := by
  rw [← (hU.isPseudoGradient h).eq_zero_iff]
  constructor
  · intro hX
    refine by_contra fun hne => ?_
    have h1 := hU.differential_field u
    rw [hX, map_zero] at h1
    rcases smul_eq_zero.1 h1.symm with h2 | h2
    · exact (saddleSpeed_pos (apply_mem_Ioo_of_isInteriorPoint
        (hU.range_incl.le (mem_range_self u)))).ne' h2
    · have h3 := h.rate_pos _ hne
      rw [h2, map_zero] at h3
      exact lt_irrefl _ h3
  · intro he0
    apply ((hU.isLocalDiffeomorph_incl u).mfderivToContinuousLinearEquiv (by simp)).injective
    refine (hU.differential_field u).trans ?_
    rw [he0, h.field_center, smul_zero]
    exact (map_zero _).symm

/-- An orbit which never gets near the incoming end comes from the centre. -/
theorem IsSaddleField.tendsto_atBot (hU : IsSaddleField V F.toFun Z ι oU X φ) {p : U}
    (hp : ι p = e 0) {x : U} (hx : ∀ t, δ ≤ F.toFun (ι (φ t x))) :
    Tendsto (fun t => φ t x) atBot (𝓝 p) := by
  have hP := hU.isPseudoGradient h
  have hs := hU.contMDiff_height
  have hmono := hP.monotone_height hU.isFlow hs x
  have hcpt : IsCompact (ι ⁻¹' (F.toFun ⁻¹' Icc δ (F.toFun (ι x)))) := by
    refine hU.isOpenEmbedding_incl.isInducing.isCompact_preimage'
      (isClosed_Icc.preimage F.contMDiff_toFun.continuous).isCompact fun y hy => ?_
    rw [hU.range_incl]
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).2 fun hb => ?_
    have hb' : y ∈ (𝓡∂ (3 + 1)).boundary V.carrier := hb
    rw [V.boundary_eq] at hb'
    have hx1 := (apply_mem_Ioo_of_isInteriorPoint (F := F)
      (hU.range_incl.le (mem_range_self x))).2
    rcases hb' with hb' | hb'
    · linarith [(mem_Icc.1 (mem_preimage.1 hy)).1, h.height.pos, show F.toFun y = 0 from F.preimage_zero.ge hb']
    · linarith [(mem_Icc.1 (mem_preimage.1 hy)).2, show F.toFun y = 1 from F.preimage_one.ge hb']
  refine tendsto_of_strictMono hs.continuous hU.isFlow.map_add
    (fun t => hU.isFlow.continuous.comp (continuous_const.prodMk continuous_id))
    (fun z hz => ?_) hmono hcpt fun t ht => ⟨hx t, ?_⟩
  · have hz' : ¬Canon.IsCriticalPoint (𝓡 4) (fun u => F.toFun (ι u)) z := fun hc =>
      hz (hU.isOpenEmbedding_incl.injective (((hU.isCriticalPoint_iff h).1 hc).trans hp.symm))
    have h1 := hP.strictMono_height hU.isFlow hs hz' (show (-1 : ℝ) < 0 by norm_num)
    simpa [hU.isFlow.map_zero] using h1
  · have h1 := hmono ht
    simpa [hU.isFlow.map_zero] using h1

/-- An orbit which never gets near the outgoing end goes to the centre. -/
theorem IsSaddleField.tendsto_atTop (hU : IsSaddleField V F.toFun Z ι oU X φ) {p : U}
    (hp : ι p = e 0) {x : U} (hx : ∀ t, F.toFun (ι (φ t x)) ≤ 1 - δ) :
    Tendsto (fun t => φ t x) atTop (𝓝 p) := by
  have hP := hU.isPseudoGradient h
  have hs := hU.contMDiff_height
  have hmono := hP.monotone_height hU.isFlow hs x
  have hcpt : IsCompact (ι ⁻¹' (F.toFun ⁻¹' Icc (F.toFun (ι x)) (1 - δ))) := by
    refine hU.isOpenEmbedding_incl.isInducing.isCompact_preimage'
      (isClosed_Icc.preimage F.contMDiff_toFun.continuous).isCompact fun y hy => ?_
    rw [hU.range_incl]
    refine ((𝓡∂ 4).isInteriorPoint_iff_not_isBoundaryPoint y).2 fun hb => ?_
    have hb' : y ∈ (𝓡∂ (3 + 1)).boundary V.carrier := hb
    rw [V.boundary_eq] at hb'
    have hx0 := (apply_mem_Ioo_of_isInteriorPoint (F := F)
      (hU.range_incl.le (mem_range_self x))).1
    rcases hb' with hb' | hb'
    · linarith [(mem_Icc.1 (mem_preimage.1 hy)).1, show F.toFun y = 0 from F.preimage_zero.ge hb']
    · linarith [(mem_Icc.1 (mem_preimage.1 hy)).2, h.height.pos, show F.toFun y = 1 from F.preimage_one.ge hb']
  have h2 := tendsto_of_strictMono (φ := fun t => φ (-t)) (f := fun u => -F.toFun (ι u))
    (c := p) hs.continuous.neg hU.isFlow.reverse.map_add
    (fun t => hU.isFlow.continuous.comp (continuous_const.prodMk continuous_id))
    (fun z hz => ?_) (x := x) (fun s t hst => neg_le_neg (hmono (neg_le_neg hst))) hcpt
    fun t ht => ⟨?_, hx _⟩
  · exact (h2.comp tendsto_neg_atTop_atBot).congr fun t => congrArg (φ · x) (neg_neg t)
  · have hz' : ¬Canon.IsCriticalPoint (𝓡 4) (fun u => F.toFun (ι u)) z := fun hc =>
      hz (hU.isOpenEmbedding_incl.injective (((hU.isCriticalPoint_iff h).1 hc).trans hp.symm))
    have h1 := hP.strictMono_height hU.isFlow hs hz' (show (0 : ℝ) < 1 by norm_num)
    simpa [hU.isFlow.map_zero] using h1
  · have h1 := hmono (show (0 : ℝ) ≤ -t by linarith)
    simpa [hU.isFlow.map_zero] using h1

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
