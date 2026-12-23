/-
Horizontal points of bordisms in space and critical points of the height.
-/
import Canon.Geometry.Manifold.Corners.CriticalPoint
import Canon.Geometry.Manifold.EmbeddedSubmanifoldWithCorners
import Canon.Lemmas.Links2.Proofs.Manifold.PieceChart
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.TangleGeneral.Generation.Proofs.StepLocal.Member

/-!
# Horizontal points

A member of a family of bordisms is a submanifold of `ℝ^∞ × ℝ^(k + 1)`.  The proofs call a point of
it horizontal when its tangent space does not map onto the last time, the height.  Officially this
is a critical point, `Manifold.IsConeCriticalPoint`, of the height as a function on the manifold.

## Main results

* `Published2.Links.HorizontalPoint.isHorizontalIn_iff`: the two notions agree on every manifold
  embedded as a member.
* `Published2.Links.HorizontalPoint.exists_isEmbeddedSubmanifold`: every member is such a manifold.
-/

noncomputable section

open Set Filter Function
open Canon.Bordism (Ambient inclLinear projLinear)
open HigherBord (FamilyMember IsMemberFamily)
open TangleGeneral.Generation (IsHorizontalIn timeHeight)
open scoped Manifold ContDiff Topology

namespace Published2.Links.HorizontalPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

omit [IsManifold I ∞ M] in
/-- The chart at a point of a manifold without boundary covers a neighbourhood. -/
theorem target_mem_nhds (p : M) : (extChartAt I p).target ∈ 𝓝 (extChartAt I p p) :=
  mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1
    (BoundarylessManifold.isInteriorPoint (I := I) (x := p)))

/-- On a manifold without boundary every tangent vector points inwards. -/
theorem inwardTangentCone_eq_univ (p : M) : _root_.Manifold.inwardTangentCone I p = univ := by
  refine eq_univ_of_forall fun v => ?_
  set x₀ := extChartAt I p p with hx₀
  have hinv := isInvertible_mfderivWithin_extChartAt_symm (I := I)
    (mem_extChartAt_target (I := I) p)
  obtain ⟨(w : E), rfl⟩ := hinv.bijective.surjective v
  have hc : Continuous fun t : ℝ => x₀ + t • w := by fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (hc.continuousAt.preimage_mem_nhds (x := 0)
    (t := (extChartAt I p).target) (by
      rw [zero_smul, add_zero]
      exact target_mem_nhds p))
  have hmaps : MapsTo (fun t : ℝ => x₀ + t • w) (Icc 0 (ε / 2)) (extChartAt I p).target :=
    fun t ht => hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1]
      linarith [ht.2])
  refine ⟨ε / 2, half_pos hε, fun t => (extChartAt I p).symm (x₀ + t • w), ?_, ?_, ?_⟩
  · simp [hx₀]
  · exact (contMDiffOn_extChartAt_symm p).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const)).contMDiff.contMDiffOn hmaps
  · have h1 : HasMFDerivWithinAt 𝓘(ℝ, E) I (extChartAt I p).symm (range I) (x₀ + (0 : ℝ) • w)
        (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) x₀) := by
      rw [zero_smul, add_zero]
      exact (mdifferentiableWithinAt_extChartAt_symm
        (mem_extChartAt_target (I := I) p)).hasMFDerivWithinAt
    have h2 : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => x₀ + t • w) (Icc 0 (ε / 2)) 0
        ((1 : ℝ →L[ℝ] ℝ).smulRight w) :=
      ((hasFDerivAt_id (0 : ℝ)).smul_const w |>.const_add x₀).hasFDerivWithinAt.hasMFDerivWithinAt
    have h3 := (h1.comp 0 h2 (hmaps.mono_right (extChartAt_target_subset_range p))).mfderivWithin
      ((uniqueDiffOn_Icc (half_pos hε) 0 ⟨le_rfl, (half_pos hε).le⟩).uniqueMDiffWithinAt)
    refine (congrArg (fun L => L (1 : ℝ)) h3).trans ?_
    exact congrArg (mfderivWithin 𝓘(ℝ, E) I (extChartAt I p).symm (range I) x₀) (one_smul ℝ w)

/-- The tangent cone of an embedded manifold without boundary is the image of the differential of
the embedding. -/
theorem tangentConeAt_range [FiniteDimensional ℝ E] {ι : M → V}
    (hι : _root_.Manifold.IsEmbeddedSubmanifold I 𝓘(ℝ, V) ι) (p : M) :
    tangentConeAt ℝ (range ι) (ι p) = range (mfderiv I 𝓘(ℝ, V) ι p) := by
  let L : E →L[ℝ] V := mfderiv I 𝓘(ℝ, V) ι p
  set x₀ := extChartAt I p p with hx₀
  set f : E → V := ι ∘ (extChartAt I p).symm with hf
  have hfp : f x₀ = ι p := by simp [hf, hx₀]
  have hd : HasFDerivAt f L x₀ := by
    have h := (hι.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt I 𝓘(ℝ, V) ι p)
      |>.hasMFDerivAt.2
    exact h.hasFDerivAt (mem_of_superset (target_mem_nhds p) (extChartAt_target_subset_range p))
  refine Subset.antisymm (fun v hv => ?_) ?_
  · obtain ⟨α, l, hl, c, d, hd0, hmem, hlim⟩ := exists_fun_of_mem_tangentConeAt hv
    have hex : ∀ a, ∃ q, ι p + d a ∈ range ι → ι q = ι p + d a := fun a => by
      by_cases h : ι p + d a ∈ range ι
      · exact ⟨h.choose, fun _ => h.choose_spec⟩
      · exact ⟨p, fun h' => absurd h' h⟩
    choose q hq using hex
    have hq' : ∀ᶠ a in l, ι (q a) = ι p + d a := hmem.mono hq
    have hqp : Tendsto q l (𝓝 p) := hι.isEmbedding.isInducing.tendsto_nhds_iff.2
      ((by simpa using hd0.const_add (ι p) : Tendsto (fun a => ι p + d a) l (𝓝 (ι p))).congr'
        (hq'.mono fun _ h => h.symm))
    have hx : Tendsto (fun a => extChartAt I p (q a)) l (𝓝 x₀) :=
      (continuousAt_extChartAt p).tendsto.comp hqp
    have hu : ∀ᶠ a in l, f (extChartAt I p (q a)) - f x₀ = d a := by
      filter_upwards [hq', hqp.eventually (extChartAt_source_mem_nhds (I := I) p)] with a ha has
      rw [hfp, hf, comp_apply, (extChartAt I p).left_inv has, ha, add_sub_cancel_left]
    obtain ⟨K, -, hK⟩ := L.toLinearMap.exists_antilipschitzWith
      (LinearMap.ker_eq_bot.2 (hι.injective_mfderiv p))
    have hequiv := (hd.isEquivalent_sub
      (hK.isUniformInducing L.uniformContinuous).isInducing).comp_tendsto hx
    have ho := (Asymptotics.isBigO_refl c l).smul_isLittleO hequiv.symm.isLittleO
    have hcu : Tendsto (fun a => c a • (f (extChartAt I p (q a)) - f x₀)) l (𝓝 v) :=
      hlim.congr' (hu.mono fun a ha => (congrArg (c a • ·) ha).symm)
    have h0 := (Asymptotics.isLittleO_one_iff ℝ).1 (ho.trans_isBigO (hcu.isBigO_one ℝ))
    have hL : Tendsto (fun a => L (c a • (extChartAt I p (q a) - x₀))) l (𝓝 v) := by
      have := h0.add hcu
      rw [zero_add] at this
      refine this.congr fun a => ?_
      simp [smul_sub]
    exact (Submodule.closed_of_finiteDimensional L.toLinearMap.range).mem_of_tendsto hL
      (Eventually.of_forall fun a => ⟨_, rfl⟩)
  · rintro _ ⟨w, rfl⟩
    have h := (hd.hasFDerivWithinAt (s := univ)).mapsTo_tangent_cone
      (show w ∈ tangentConeAt ℝ univ x₀ by rw [tangentConeAt_univ]; trivial)
    rw [hfp] at h
    exact tangentConeAt_mono (by rintro _ ⟨x, -, rfl⟩; exact ⟨_, rfl⟩) h

variable {k N : ℕ} {K : Fin (k + 1) → ℕ}

/-- **Horizontal points are critical points of the height.**  Let a manifold `M` without boundary be
embedded in `ℝ^N × ℝ^(k + 1)` with a member of a family of bordisms as its image.  Then a point of
the member is horizontal in the sense of the proofs exactly when it is a critical point of the
height on `M` in the official sense. -/
theorem isHorizontalIn_iff [FiniteDimensional ℝ E] {μ : FamilyMember (k + 1) 1 K}
    {ι : M → (Fin N → ℝ) × (Fin (k + 1) → ℝ)}
    (hι : _root_.Manifold.IsEmbeddedSubmanifold I 𝓘(ℝ, (Fin N → ℝ) × (Fin (k + 1) → ℝ)) ι)
    (hμ : μ.part 0 = range fun q => inclLinear (k + 1) N (ι q)) (p : M) :
    IsHorizontalIn μ (inclLinear (k + 1) N (ι p)) ↔
      _root_.Manifold.IsConeCriticalPoint I
        (fun q => timeHeight (inclLinear (k + 1) N (ι q))) p := by
  let D : E →L[ℝ] (Fin N → ℝ) × (Fin (k + 1) → ℝ) :=
    mfderiv I 𝓘(ℝ, (Fin N → ℝ) × (Fin (k + 1) → ℝ)) ι p
  let height : (Fin N → ℝ) × (Fin (k + 1) → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (Fin.last k)).comp (ContinuousLinearMap.snd ℝ _ _)
  have hcone : tangentConeAt ℝ (μ.part 0) (inclLinear (k + 1) N (ι p)) =
      ((LinearMap.range D.toLinearMap).map (inclLinear (k + 1) N).toLinearMap :
        Submodule ℝ (Ambient (k + 1))) := by
    rw [hμ, show (range fun q => inclLinear (k + 1) N (ι q)) = inclLinear (k + 1) N '' range ι from
      range_comp _ _, Canon.Bordism.tangentConeAt_image _ _ Canon.Bordism.projLinear_inclLinear]
    exact congrArg (image (inclLinear (k + 1) N)) (tangentConeAt_range hι p)
  have hD : ∀ v : E, mfderiv I 𝓘(ℝ, ℝ) (fun q => timeHeight (inclLinear (k + 1) N (ι q))) p v =
      (D v).2 (Fin.last k) := fun v => by
    have h := (height.hasMFDerivAt (x := ι p)).comp p
      (hι.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
    exact congrArg (fun L => L v) h.mfderiv
  have hmem : inclLinear (k + 1) N (ι p) ∈ μ.part 0 := hμ ▸ ⟨p, rfl⟩
  rw [IsHorizontalIn, and_iff_right hmem, hcone, Submodule.span_eq,
    _root_.Manifold.IsConeCriticalPoint, inwardTangentCone_eq_univ]
  refine not_congr ⟨fun h r => ?_, fun h w => ?_⟩
  · obtain ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, hv⟩ := h fun _ => r
    exact ⟨v, trivial, (hD v).trans (hv _ le_rfl)⟩
  · obtain ⟨v, -, hv⟩ := h (w (Fin.last k))
    refine ⟨_, ⟨_, ⟨v, rfl⟩, rfl⟩, fun j hj => ?_⟩
    rw [Fin.last_le_iff.1 hj]
    exact (hD v).symm.trans hv

/-- **Every member of a family of bordisms** is such a manifold, so that its horizontal points are
the critical points of the height on it. -/
theorem exists_isEmbeddedSubmanifold {n : ℕ} {P : Type} [TopologicalSpace P]
    {v : P → FamilyMember (k + 1) 1 K} (hv : IsMemberFamily n v) (s : P) :
    ∃ (N : ℕ) (S : Set ((Fin N → ℝ) × (Fin (k + 1) → ℝ))) (_ : ChartedSpace (Fin n → ℝ) S)
      (_ : IsManifold 𝓘(ℝ, Fin n → ℝ) ∞ S),
      _root_.Manifold.IsEmbeddedSubmanifold 𝓘(ℝ, Fin n → ℝ)
          𝓘(ℝ, (Fin N → ℝ) × (Fin (k + 1) → ℝ)) ((↑) : S → (Fin N → ℝ) × (Fin (k + 1) → ℝ)) ∧
        ((v s).part 0 = range fun q : S => inclLinear (k + 1) N q) ∧
        ∀ p : S, IsHorizontalIn (v s) (inclLinear (k + 1) N p) ↔
          _root_.Manifold.IsConeCriticalPoint 𝓘(ℝ, Fin n → ℝ)
            (fun q : S => timeHeight (inclLinear (k + 1) N q)) p := by
  obtain ⟨F, rfl⟩ := hv
  obtain ⟨N, hF⟩ := F.isFamily 0
  have hincl : ∀ x : (Fin N → ℝ) × (Fin (k + 1) → ℝ),
      HigherBord.paramIncl N (x, s) = (inclLinear (k + 1) N x, s) := fun x => by
    refine Prod.ext (Prod.ext (funext fun j => ?_) rfl) rfl
    by_cases h : j < N <;> simp [HigherBord.paramIncl, inclLinear, h]
  set S : Set ((Fin N → ℝ) × (Fin (k + 1) → ℝ)) :=
    {x | (x, s) ∈ HigherBord.paramIncl N ⁻¹' F.part 0} with hS
  have hsub := hF.isFibrewiseSubmanifold.isSubmanifold_fibre s
  have h : ∀ x : S, ∃ c : _root_.Manifold.PieceChart 𝓘(ℝ, Fin n → ℝ)
      𝓘(ℝ, (Fin N → ℝ) × (Fin (k + 1) → ℝ)) S, (x : (Fin N → ℝ) × (Fin (k + 1) → ℝ)) ∈ c.source :=
    fun x => by
      obtain ⟨c, hc⟩ := hsub x x.2
      exact ⟨{
        source := c.source
        domain := c.domain
        coord := c.coord
        param := c.param
        isOpen_source := c.isOpen_source
        isOpen_domain := c.isOpen_domain
        contMDiffOn_coord := c.contDiffOn_coord.contMDiffOn
        contMDiffOn_param := by simpa using c.contDiffOn_param.contMDiffOn
        coord_mem := fun x hx => ⟨c.coord_mem x hx.2, by simp⟩
        param_mem := fun z hz => c.param_mem z hz.1
        param_coord := c.param_coord
        coord_param := fun z hz => c.coord_param z hz.1 }, hc⟩
  let _ := _root_.Manifold.PieceChart.chartedSpace h
  have := _root_.Manifold.PieceChart.isManifold h
  have hemb := PieceChart.isEmbeddedSubmanifold h
  have hpart : (F.member s).part 0 = range fun q : S => inclLinear (k + 1) N q := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨x, s'⟩, hx⟩ := HigherBord.exists_paramIncl (p := (e, s)) (hF.eq_zero _ he)
      obtain rfl : s' = s := congrArg Prod.snd hx
      refine ⟨⟨x, ?_⟩, congrArg Prod.fst ((hincl x).symm.trans hx)⟩
      show HigherBord.paramIncl N (x, s') ∈ F.part 0
      rw [hx]
      exact he
    · rintro ⟨⟨x, hx⟩, rfl⟩
      show (inclLinear (k + 1) N x, s) ∈ F.part 0
      rw [← hincl]
      exact hx
  exact ⟨N, S, inferInstance, inferInstance, hemb, hpart, isHorizontalIn_iff hemb hpart⟩

end Published2.Links.HorizontalPoint

end
