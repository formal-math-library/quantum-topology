/-
The suspension of an exact motion is a confined pair.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Confining
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Coordinates
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Isotropic
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Subsets
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedPath
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Twist

/-!
# The suspension is a confined pair

The Liouville form of the fibre is not exact on the moving subset, as the time changes.  The
correction is a function times the differential of the time; a cutoff makes it vanish on the resting
subset.  With a large multiple of the forms of the planes the sum tames the structures.  The discs
stay over the half discs of the planes, and the motion is confined in the fibre.

## Main results

* `SeidelSmith.forms_restingSet`, `SeidelSmith.forms_movingSet`: both forms are exact on the two
  subsets.
* `SeidelSmith.IsSuspension.taming_forms`: they tame the structures.
* `SeidelSmith.mem_halfDisc`: the discs of the planes are bounded.
* `SeidelSmith.IsSuspension.exists_isConfinedPair`: the confined pair.
-/

open Set Metric HeegaardFloer EmbeddedKahler Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

universe u

namespace SeidelSmith

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined

/-! ### The cutoff -/

/-- A function of pairs of points that is zero on the axes and one on the circles where the time
changes. -/
def planeCutoff (ζ : PlanePair) : ℝ :=
  Real.smoothTransition (2 * ((ζ.1.1 0).im ^ 2 + (ζ.2.1 0).im ^ 2))

/-- The cutoff is smooth. -/
theorem contMDiff_planeCutoff : ContMDiff 𝓘(ℝ, Fin (1 + 1) → ℂ) 𝓘(ℝ, ℝ) ∞ planeCutoff := by
  have h1 : ContDiff ℝ ∞ fun q : ℂ × ℂ => Real.smoothTransition (2 * (q.1.im ^ 2 + q.2.im ^ 2)) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.mul
      (((Complex.imCLM.contDiff.comp contDiff_fst).pow 2).add
        ((Complex.imCLM.contDiff.comp contDiff_snd).pow 2)))
  exact (h1.contMDiff.comp ((contMDiff_coordinate.comp contMDiff_fst).prodMk_space
    (contMDiff_coordinate.comp contMDiff_snd))).comp contMDiff_ofJoined

/-- Over the circles the cutoff is one or the time is constant near the point. -/
theorem planeCutoff_eq_one_or {ζ : PlanePair} (h₁ : ζ.1 ∈ unitCircle) (h₂ : ζ.2 ∈ unitCircle) :
    planeCutoff ζ = 1 ∨ ∀ᶠ ξ in 𝓝 ζ, bend ξ = bend ζ := by
  rcases le_or_gt 1 (2 * ((ζ.1.1 0).im ^ 2 + (ζ.2.1 0).im ^ 2)) with h | h
  · exact .inl (Real.smoothTransition.one_of_one_le h)
  have key : ∀ ξ : puncturedPlane, ξ ∈ unitCircle → (ξ.1 0).im ^ 2 < 1 / 2 →
      position ξ < -1 / 4 ∨ 1 / 4 < position ξ := fun ξ hξ hi => by
    have h1 : ‖ξ.1 0‖ = 1 := hξ
    have h2 := Complex.sq_norm (ξ.1 0)
    rw [h1, Complex.normSq_apply] at h2
    rw [position, h1]
    by_contra hc
    rw [not_or, not_lt, not_lt] at hc
    nlinarith
  have c1 := (contMDiff_position.continuous.comp continuous_fst).tendsto ζ
  have c2 := (contMDiff_position.continuous.comp continuous_snd).tendsto ζ
  have i1 := sq_nonneg (ζ.1.1 0).im
  have i2 := sq_nonneg (ζ.2.1 0).im
  right
  rcases key ζ.1 h₁ (by linarith) with k1 | k1
  · filter_upwards [c1.eventually_le_const k1] with ξ hξ
    rw [bend_eq_zero (.inl hξ), bend_eq_zero (.inl k1.le)]
  rcases key ζ.2 h₂ (by linarith) with k2 | k2
  · filter_upwards [c1.eventually_const_le k1, c2.eventually_le_const k2] with ξ hξ hξ'
    rw [bend_eq_one hξ hξ', bend_eq_one k1.le k2.le]
  · filter_upwards [c2.eventually_const_le k2] with ξ hξ
    rw [bend_eq_zero (.inr hξ), bend_eq_zero (.inr k2.le)]

/-! ### Primitives -/

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M] {ι : M → E} {F F' : ℝ → M → M}
  {L₀ L₁ : Set M} {a : M × PlanePair → ℝ} {θ θ' : SuspensionSpace E →L[ℝ] SuspensionSpace E →L[ℝ] ℝ}

/-- On the resting subset the form of the fibre is a differential, and that of the planes is
zero. -/
theorem forms_restingSet (hθ : ∀ v w, θ v w = liouvilleForm v.1.1 w.1.1 + v.2.1 * w.2.2)
    (hθ' : ∀ v w, θ' v w = planeForm v.1.2.1 w.1.2.1 + planeForm v.1.2.2 w.1.2.2)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) {k : M → ℝ}
    (hk : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k)
    (hex : ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m,
      liouvilleForm (ι m) (differentialAt (d := d) ι m v) = derivAt k m v)
    {p : M × PlanePair} (hp : p ∈ restingSet L₀) (hap : a p = 0) {V : Fin (d + (1 + 1)) → ℂ}
    (hV : V ∈ tangentVectors (restingSet L₀) p) :
    θ (suspensionMap ι a p) (derivAt (suspensionMap ι a) p V) =
        derivAt (fun p : M × PlanePair => k p.1) p V ∧
      θ' (suspensionMap ι a p) (derivAt (suspensionMap ι a) p V) = 0 := by
  obtain ⟨v, hv, x, rfl⟩ := exists_of_mem_tangentVectors_restingSet hV
  obtain ⟨⟨t, t'⟩, ht⟩ := (joinEquiv 1 1).surjective fun j => (x j : ℂ)
  have h1 : (t 0).im = 0 := (congrArg Complex.im
    ((joinEquiv_castAdd (t, t') 0).symm.trans (congrFun ht _))).trans (Complex.ofReal_im _)
  have h2 : (t' 0).im = 0 := (congrArg Complex.im
    ((joinEquiv_natAdd (t, t') 0).symm.trans (congrFun ht _))).trans (Complex.ofReal_im _)
  have hp1 : (p.2.1.1 0).im = 0 := hp.2.1
  have hp2 : (p.2.2.1 0).im = 0 := hp.2.2
  have hpe : ∀ (ζ : puncturedPlane) (t : Fin 1 → ℂ), (derivAt planeEmbedding ζ t).1 = t 0 :=
    mfderiv_planeEmbedding_fst
  rw [← ht, derivAt_suspensionMap_join hι ha, derivAt_comp_fst _ _ (hk.mdifferentiableAt (by simp)),
    hθ, hθ', ← hex p.1 hp.1 v hv]
  constructor
  · show liouvilleForm (ι p.1) (derivAt ι p.1 v) + a p * _ = _
    rw [hap, zero_mul, add_zero]
    rfl
  · simp [planeForm, suspensionMap, planeEmbedding, hpe, h1, h2, hp1, hp2]

/-- On the moving subset both forms are differentials. -/
theorem forms_movingSet (hθ : ∀ v w, θ v w = liouvilleForm v.1.1 w.1.1 + v.2.1 * w.2.2)
    (hθ' : ∀ v w, θ' v w = planeForm v.1.2.1 w.1.2.1 + planeForm v.1.2.2 w.1.2.2)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι) (hF : IsExactMotion (d := d) ι F F' L₁)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) {k h : ℝ × M → ℝ}
    (hk : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, Fin d → ℂ)) 𝓘(ℝ, ℝ) ∞ k)
    (hkh : IsTwist (d := d) ι F L₁ k h)
    {g : ℂ × ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hgp : IsPrimitiveOn planeForm g (planeEmbedding '' unitCircle))
    {p : M × PlanePair} (hp : p ∈ movingSet F L₁)
    (hap : a p = h (bend p.2, F' (bend p.2) p.1) * planeCutoff p.2) {V : Fin (d + (1 + 1)) → ℂ}
    (hV : V ∈ tangentVectors (movingSet F L₁) p) :
    θ (suspensionMap ι a p) (derivAt (suspensionMap ι a) p V) =
        derivAt (fun p : M × PlanePair => k (bend p.2, F' (bend p.2) p.1)) p V ∧
      θ' (suspensionMap ι a p) (derivAt (suspensionMap ι a) p V) =
        derivAt (fun p : M × PlanePair => g (planeEmbedding p.2.1) + g (planeEmbedding p.2.2))
          p V := by
  obtain ⟨c, hc, hcT, rfl, rfl⟩ := hV
  obtain ⟨h1, h2, h3, h4⟩ := contMDiff_components (d := d) hι
  have hne : (∞ : ℕ∞ω) ≠ 0 := by simp
  have hcd := hc.mdifferentiableAt hne (x := 0)
  set V := mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) c 0 (1 : ℝ) with hV
  obtain ⟨hc1, hc2⟩ := contMDiff_curve_iff.1 hc
  rw [derivAt_suspensionMap hι ha, hθ, hθ']
  constructor
  · let y : ℝ → M := fun t => F' (bend (c t).2) (c t).1
    have hb : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun t => bend (c t).2 := contMDiff_bend.comp hc2
    have hy : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Fin d → ℂ) ∞ y := hF.contMDiff_inv.comp (hb.prodMk hc1)
    have hyL : ∀ t, y t ∈ L₁ ∧ F (bend (c t).2) (y t) = (c t).1 := fun t => by
      obtain ⟨l, hl, hlc : F (bend (c t).2) l = (c t).1⟩ := (hcT ⟨t, rfl⟩).2.2
      have h5 : y t = l := (congrArg (F' _) hlc.symm).trans (hF.leftInverse _ l)
      exact ⟨h5 ▸ hl, h5 ▸ hlc⟩
    have hkβ : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞
        fun p : M × PlanePair => k (bend p.2, F' (bend p.2) p.1) :=
      hk.comp (h4.prodMk
        (hF.contMDiff_inv.comp (h4.prodMk (contMDiff_fst.comp contMDiff_ofJoined))))
    have e1 := hasDerivAt_along (h4.mdifferentiableAt hne) hcd
    have e2 := hasDerivAt_along (h1.mdifferentiableAt hne) hcd
    have e3 := hasDerivAt_along (hkβ.mdifferentiableAt hne) hcd
    have key := hkh e1 hy (by rintro _ ⟨t, rfl⟩; exact (hyL t).1) (bend_mem _)
      (by simpa only [(hyL _).2] using e2) e3
    rw [(hyL 0).2] at key
    have hz : (1 - planeCutoff (c 0).2) *
        derivAt (fun p : M × PlanePair => bend p.2) (c 0) V = 0 := by
      rcases planeCutoff_eq_one_or hp.1 hp.2.1 with h5 | h5
      · rw [h5, sub_self, zero_mul]
      · rw [e1.unique ((hasDerivAt_const _ (bend (c 0).2)).congr_of_eventuallyEq
          (hc2.continuous.continuousAt.eventually h5)), mul_zero]
    show liouvilleForm (ι (c 0).1) _ + a (c 0) * _ = _
    rw [key, hap]
    linear_combination -h (bend (c 0).2, F' (bend (c 0).2) (c 0).1) * hz
  · have hq : ∀ {q : M × PlanePair → ℂ × ℂ},
        ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℂ × ℂ) ∞ q →
        (∀ t, q (c t) ∈ planeEmbedding '' unitCircle) →
        HasDerivAt (fun t => g (q (c t))) (planeForm (q (c 0)) (derivAt q (c 0) V)) 0 :=
      fun {q} hq hqT => by
        have e1 := hasDerivAt_along (hq.mdifferentiableAt hne) hcd
        have e2 := e1.hasFDerivAt.hasFDerivWithinAt (s := univ).mapsTo_tangent_cone
          (show (1 : ℝ) ∈ tangentConeAt ℝ univ 0 by rw [tangentConeAt_univ]; trivial)
        rw [ContinuousLinearMap.toSpanSingleton_apply, one_smul] at e2
        have e3 : derivAt q (c 0) V ∈ tangentConeAt ℝ (planeEmbedding '' unitCircle) (q (c 0)) :=
          tangentConeAt_mono (by rintro _ ⟨t, -, rfl⟩; exact hqT t) e2
        rw [hgp _ (hqT 0) _ e3]
        exact (hg.differentiable hne _).hasFDerivAt.comp_hasDerivAt (0 : ℝ) e1
    have hlβ : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞
        fun p : M × PlanePair => g (planeEmbedding p.2.1) + g (planeEmbedding p.2.2) :=
      (hg.contMDiff.comp h2).add (hg.contMDiff.comp h3)
    exact ((hq h2 fun t => mem_image_of_mem _ (hcT ⟨t, rfl⟩).1).add
      (hq h3 fun t => mem_image_of_mem _ (hcT ⟨t, rfl⟩).2.1)).unique
        (hasDerivAt_along (hlβ.mdifferentiableAt hne) hcd)

/-! ### Discs -/

/-- The closed upper half disc. -/
def halfDisc : Set puncturedPlane := {ζ | ‖ζ.1 0‖ ≤ 1 ∧ 0 ≤ (ζ.1 0).im}

/-- The half disc is compact. -/
theorem isCompact_halfDisc : IsCompact halfDisc := by
  refine (isClosedEmbedding_planeEmbedding.isCompact_preimage
    (ProperSpace.isCompact_closedBall (0 : ℂ × ℂ) 1)).of_isClosed_subset
      ((isClosed_le continuous_coordinate.norm continuous_const).inter
        (isClosed_le continuous_const (Complex.continuous_im.comp continuous_coordinate)))
      fun ζ hζ => mem_closedBall_zero_iff.2 (max_le hζ.1 ?_)
  rw [planeEmbedding, norm_inv]
  refine inv_le_one_of_one_le₀ ((?_ : (1 : ℝ) ≤ _).trans (Complex.abs_im_le_norm _))
  rw [Complex.add_im, Complex.I_im]
  exact (le_add_of_nonneg_left hζ.2).trans (le_abs_self _)

/-- The strips of the plane lie in the half disc. -/
theorem mem_halfDisc {x y : puncturedPlane} {v : C(closedBall (0 : ℂ) 1, puncturedPlane)}
    (hx : x ∈ realLine ∩ unitCircle) (hy : y ∈ realLine ∩ unitCircle)
    (hw : IsWhitneyDisk realLine unitCircle x y v)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath puncturedPlane) v)
    (z : closedBall (0 : ℂ) 1) : v z ∈ halfDisc := by
  rcases strips_plane hx hy hw hv with ⟨rfl, h⟩ | ⟨rfl, rfl, h⟩
  · rw [h z]
    exact ⟨le_of_eq hx.2, ge_of_eq hx.1⟩
  · obtain ⟨c, hc, rfl⟩ := h.exists_eq_comp_diskTranslation
    exact planeBigon_mem _

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- Straight subsets with a compact intersection have finitely many common points. -/
theorem IsStraightPair.finite_inter {Tα Tβ : Set M} (hT : IsStraightPair (d := d) Tα Tβ)
    (hc : IsCompact (Tα ∩ Tβ)) : (Tα ∩ Tβ).Finite := by
  refine hc.finite (isDiscrete_iff_forall_mem_exists_isOpen.2 fun x hx => ?_)
  obtain ⟨c, -, hxc, hx0, hcT⟩ := hT.exists_chart x hx
  refine ⟨c.source, c.open_source, Subset.antisymm (fun z hz => ?_)
    (singleton_subset_iff.2 ⟨hxc, hx⟩)⟩
  refine c.injOn hz.1 hxc (hx0 ▸ funext fun k => ?_)
  have h1 := (hcT z hz.1).1.1 hz.2.1 k
  have h2 := (hcT z hz.1).2.1 hz.2.2 k
  rw [Pi.smul_apply, smul_eq_mul, Complex.I_mul_im] at h2
  exact Complex.ext h2 h1

variable {K W W' : Set M} {J : ℝ → EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {O : Set (M × PlanePair)}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) (M × PlanePair)}

/-- The form of the planes is non-negative on complex lines, and that of the fibre is positive where
it vanishes. -/
theorem IsSuspension.taming_forms
    (hθ : ∀ v w, θ v w = liouvilleForm v.1.1 w.1.1 + v.2.1 * w.2.2)
    (hθ' : ∀ v w, θ' v w = planeForm v.1.2.1 w.1.2.1 + planeForm v.1.2.2 w.1.2.2)
    (hι : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ ι)
    (ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a) (hJ : IsTamedFamily ι K J)
    (hA : IsSuspension J O A) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (p : M × PlanePair)
    (V : TangentSpace 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) p) :
    0 ≤ taming (suspensionMap ι a) θ' (A s p) V ∧
      (V ≠ 0 → taming (suspensionMap ι a) θ' (A s p) V = 0 →
        0 < taming (suspensionMap ι a) θ (A s p) V) := by
  obtain ⟨b, hb⟩ := hA.exists_shear s hs p
  obtain ⟨v, t, t', rfl⟩ := exists_eq_joinEquiv V
  have h1 : taming (suspensionMap ι a) θ' (A s p)
      (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (t, t'))) = ‖t 0‖ ^ 2 + ‖t' 0‖ ^ 2 := by
    rw [hb]
    exact taming_planesForm hθ' hι ha p _ b v t t'
  rw [h1]
  refine ⟨by positivity, fun hV h0 => ?_⟩
  have ht : t = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact norm_eq_zero.1 (by nlinarith [sq_nonneg ‖t 0‖, sq_nonneg ‖t' 0‖])
  have ht' : t' = 0 := funext fun i => by
    rw [Subsingleton.elim i 0]
    exact norm_eq_zero.1 (by nlinarith [sq_nonneg ‖t 0‖, sq_nonneg ‖t' 0‖])
  subst ht ht'
  have h2 : taming (suspensionMap ι a) θ (A s p)
      (joinEquiv d (1 + 1) (v, joinEquiv 1 1 (0, 0))) =
        inducedForm ι p.1 v (J (bend p.2) s p.1 v) := by
    rw [hb]
    exact taming_fibreForm hθ hι ha p _ b v
  rw [h2]
  refine (hJ.isTamedStructure _).pos s hs _ v ?_
  rintro rfl
  refine hV ((congrArg (fun w => joinEquiv d (1 + 1) (0, w)) (map_zero (joinEquiv 1 1))).trans ?_)
  exact map_zero (joinEquiv d (1 + 1))

/-- The subsets of the suspension have finitely many common points. -/
theorem IsConfinedMotion.finite_inter (hW : IsConfinedMotion J F L₀ L₁ W W')
    (hF : IsExactMotion (d := d) ι F F' L₁) (h₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁))
    (h₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁)) : (restingSet L₀ ∩ movingSet F L₁).Finite := by
  have h : ∀ {ζ : puncturedPlane}, ζ ∈ realLine → ζ ∈ unitCircle → ζ ∈ halfDisc :=
    fun h h' => ⟨le_of_eq h', ge_of_eq h⟩
  exact (isStraightPair_suspension hF h₀ h₁).finite_inter ((hW.isCompact.prod
    (isCompact_halfDisc.prod isCompact_halfDisc)).of_isClosed_subset
      ((isClosed_restingSet hW.isClosed_resting).inter (isClosed_movingSet hF hW.isClosed_moving))
        fun p hp => ⟨interior_subset (hW.subset_interior (fst_mem_of_mem_inter hW.inter_subset hp)),
          h hp.1.2.1 hp.2.1, h hp.1.2.2 hp.2.2.1⟩)

variable [FiniteDimensional ℂ E]

/-- **The suspension of an exact motion is a confined pair.** -/
theorem IsSuspension.exists_isConfinedPair
    (hι : IsKahlerEmbedding (d := d) ι) (hF : IsExactMotion (d := d) ι F F' L₁)
    (hJ : IsTamedFamily ι K J) (hA : IsSuspension J O A) (hW : IsConfinedMotion J F L₀ L₁ W W')
    (hO : ∀ p ∈ O, p.1 ∈ W')
    (h₀ : IsStraightPair (d := d) L₀ (F 0 '' L₁)) (h₁ : IsStraightPair (d := d) L₀ (F 1 '' L₁))
    (hex : ∃ k : M → ℝ, ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k ∧
      ∀ m ∈ L₀, ∀ v ∈ tangentVectors (d := d) L₀ m,
        liouvilleForm (ι m) (differentialAt (d := d) ι m v) = derivAt k m v) :
    ∃ (W : Type u) (_ : NormedAddCommGroup W) (_ : NormedSpace ℝ W) (_ : FiniteDimensional ℝ W)
      (e : M × PlanePair → W) (θ : W → W →L[ℝ] ℝ) (gα gβ : W → ℝ) (K' : Set (M × PlanePair)),
      IsConfinedPair (d := d + (1 + 1)) (restingSet L₀) (movingSet F L₁) A e θ gα gβ K' := by
  have : FiniteDimensional ℝ E := FiniteDimensional.complexToReal E
  obtain ⟨k₀, hk₀, hk₀L⟩ := hex
  have hιs := hι.1.contMDiff
  have hιc : Topology.IsClosedEmbedding ι := ⟨hι.1.isEmbedding, hι.2.1⟩
  obtain ⟨k, h, hk, hh, hkh⟩ := hF.exists_isTwist hιs
  obtain ⟨g, hg, hgp⟩ := exists_isPrimitiveOn_unitCircle
  obtain ⟨θ, hθ⟩ := exists_fibreForm (E := E)
  obtain ⟨θ', hθ'⟩ := exists_planesForm (E := E)
  have : T2Space M := hιc.isEmbedding.t2Space
  have hT := isStraightPair_suspension hF h₀ h₁
  have hα := isClosed_restingSet hW.isClosed_resting
  have hβ := isClosed_movingSet hF hW.isClosed_moving
  have hJA := hA.isTamedPath hι hF hJ (fun m hm v hv w hw =>
    symplecticForm_eq_zero_of_isFlattened h₀.flattened_fst hιs hk₀ hk₀L hm hv hw) h₀.flattened_snd
  have hi : ∀ r ∈ ({0, 1} : Set ℝ), L₀ ∩ F r '' L₁ ⊆ W' := fun r hr =>
    (hW.inter_subset r hr).trans (hW.subset_interior.trans interior_subset)
  obtain ⟨-, h2, h3, hbs⟩ := contMDiff_components (d := d) hιs
  have hF's := hF.contMDiff_inv.comp (hbs.prodMk (contMDiff_fst.comp contMDiff_ofJoined))
  let a : M × PlanePair → ℝ := fun p => h (bend p.2, F' (bend p.2) p.1) * planeCutoff p.2
  have ha : ContMDiff 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) 𝓘(ℝ, ℝ) ∞ a := (hh.comp (hbs.prodMk hF's)).mul
    (contMDiff_planeCutoff.comp (contMDiff_snd.comp contMDiff_ofJoined))
  have ha0 : ∀ p ∈ restingSet L₀, a p = 0 := fun p hp => by
    have h1 : (p.2.1.1 0).im = 0 := hp.2.1
    have h2 : (p.2.2.1 0).im = 0 := hp.2.2
    simp [a, planeCutoff, h1, h2]
  have hdisc : ∀ x ∈ restingSet L₀ ∩ movingSet F L₁, ∀ y ∈ restingSet L₀ ∩ movingSet F L₁,
      ∀ u : C(closedBall (0 : ℂ) 1, M × PlanePair),
        IsWhitneyDisk (restingSet L₀) (movingSet F L₁) x y u →
        IsHolomorphicDisk 𝓘(ℝ, Fin (d + (1 + 1)) → ℂ) A u →
          ∀ z, u z ∈ W' ×ˢ (halfDisc ×ˢ halfDisc) := by
    intro x hx y hy u hw hu z
    obtain ⟨hw1, hw2⟩ := isWhitneyDisk_planes hw
    obtain ⟨hu1, hu2⟩ := hA.isHolomorphicDisk_planes hu
    exact ⟨hA.fibre_mem hW.isConfining_outer hi ⟨hx, hy, hw, hu⟩ (fun _ _ h => hO _ h) z,
      mem_halfDisc ⟨hx.1.2.1, hx.2.1⟩ ⟨hy.1.2.1, hy.2.1⟩ hw1 hu1 z,
      mem_halfDisc ⟨hx.1.2.2, hx.2.2.1⟩ ⟨hy.1.2.2, hy.2.2.1⟩ hw2 hu2 z⟩
  obtain ⟨e', θ₀, gα, gβ, hconf⟩ := exists_isConfinedPair_of_primitives hT hJA hα hβ
    (hW.finite_inter hF h₀ h₁)
    (contMDiff_suspensionMap hιs ha) (isClosedEmbedding_suspensionMap hιc ha.continuous)
    (injective_mfderiv_suspensionMap hιs (injective_mfderiv_of_isKahlerEmbedding hι) ha)
    θ.contDiff θ'.contDiff (hk₀.comp (contMDiff_fst.comp contMDiff_ofJoined))
    (contMDiff_const (c := (0 : ℝ))) (hk.comp (hbs.prodMk hF's))
    ((hg.contMDiff.comp h2).add (hg.contMDiff.comp h3))
    (fun x hx V hV => (forms_restingSet hθ hθ' hιs ha hk₀ hk₀L hx (ha0 x hx) hV).imp_right
      fun h => h.trans (by rw [derivAt, mfderiv_const]; rfl))
    (fun x hx V hV => forms_movingSet hθ hθ' hιs hF ha hk hkh hg hgp hx rfl hV)
    (hW.isCompact.prod (isCompact_halfDisc.prod isCompact_halfDisc))
    (fun s hs x _ V => (hA.taming_forms hθ hθ' hιs ha hJ hs x V).1)
    (fun s hs x _ V => (hA.taming_forms hθ hθ' hιs ha hJ hs x V).2) hdisc
  exact ⟨_, _, _, inferInstance, e', θ₀, gα, gβ, _, hconf⟩

end SeidelSmith
