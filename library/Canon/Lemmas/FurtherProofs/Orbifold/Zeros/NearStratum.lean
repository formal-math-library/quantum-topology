/-
The zeros of sections over orbifolds near a point, for all local groups.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame
import Canon.Lemmas.FurtherProofs.Orbifold.LocalOrder
import Canon.Lemmas.FurtherProofs.Orbifold.Numbers.FixedPoint
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.Equivariant
import Canon.Lemmas.FurtherProofs.Orbifold.Zeros.FixedVectors
import Mathlib.GroupTheory.CosetCover

/-!
# The zeros of sections near a point of a stratum

The zeros of a section of a quaternionic bundle over a four-dimensional orbifold can be moved along
the stratum of a point `x`, near `x`: the local group of `x` fixes a space of quaternions of no
smaller dimension than that of the vectors it fixes.

## Main results

* `FurtherProofs.Orbifold.IsLinearFrame.finrank_fixed_le`: fixed points and fixed values.
* `FurtherProofs.Orbifold.QuaternionBundle.exists_ne_zero_near_of_localOrder`: moving the zeros of
  a section near a point.
-/

open scoped Manifold ContDiff Topology Quaternion
open Filter Metric Module Set

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X]

section

variable {n : ℕ} {T : MetricFrame I X n} {k : T.cover.Index}
  {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k} {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)}
  {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}

/-- **The moves are rotations** in a chart in which they are linear. -/
theorem IsLinearChart.det_isometry (h : IsLinearChart T k p r R θ s L) {m : Move I X} (hm : m ∈ s) :
    LinearMap.det ((L m).toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = 1 := by
  classical
  have h0 : (0 : EuclideanSpace ℝ (Fin n)) ∈ ball 0 R := mem_ball_self h.pos
  have hm0 : (p 0 : Cover I X) ∈ (move m).source := h.isUniformized.subset_source hm ⟨0, h0, rfl⟩
  have hmp : move m (p 0 : Cover I X) = p 0 := by rw [← h.apply_isometry hm h0, map_zero]
  obtain ⟨ℓ, a, ha, hdet⟩ := T.exists_rotation hm0 hmp
  have hP := ((h.contMDiffAt_val h0).mdifferentiableAt (by simp)).hasMFDerivAt
  set D : EuclideanSpace ℝ (Fin n) →L[ℝ] E :=
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p y : Cover I X)) 0
  -- the differential of the chart is injective
  have hD : Function.Injective D := by
    let r' (w : Cover I X) : EuclideanSpace ℝ (Fin n) :=
      if hw : w ∈ T.cover.source k then r ⟨w, hw⟩ else 0
    have hrp : ∀ᶠ v in 𝓝 (0 : EuclideanSpace ℝ (Fin n)), r' (p v) = v := by
      filter_upwards [isOpen_ball.mem_nhds h0] with v hv using (dif_pos (p v).2).trans
        (h.left_inv v hv)
    have hr : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ r' (p 0) :=
      (h.contMDiffAt_iff le_rfl h0).2 (contDiffAt_id.congr_of_eventuallyEq hrp)
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 𝓘(ℝ, EuclideanSpace ℝ (Fin n))
        (fun v => r' (p v)) 0 _ := (hr.mdifferentiableAt (by simp)).hasMFDerivAt.comp 0 hP
    replace h1 := h1.congr_of_eventuallyEq (f₁ := id) (hrp.mono fun v hv => hv.symm)
    exact Function.LeftInverse.injective fun v =>
      congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) => A v)
        (hasMFDerivAt_unique h1 (hasMFDerivAt_id (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin n))) 0))
  have hDL (v) : D (L m v) = (mfderiv I I (move m) (p 0 : Cover I X) : E →L[ℝ] E) (D v) := by
    have h1 : HasMFDerivAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I (fun y => (p y : Cover I X)) (L m 0)
        D := by
      rwa [map_zero]
    have h2 : HasMFDerivAt I I (move m) (p 0 : Cover I X) _ :=
      (((contMDiffOn_move m).contMDiffAt ((move m).open_source.mem_nhds hm0)).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h3 := (h1.comp 0 (L m).toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt)
    have h4 := (h2.comp 0 hP).congr_of_eventuallyEq (f₁ := fun y => (p (L m y) : Cover I X)) (by
      filter_upwards [isOpen_ball.mem_nhds h0] with y hy using h.apply_isometry hm hy)
    exact congrArg (fun A : EuclideanSpace ℝ (Fin n) →L[ℝ] E => A v) (hasMFDerivAt_unique h3 h4)
  let Φ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) := ℓ.toLinearMap ∘ₗ D.toLinearMap
  have hΦ : Function.Injective Φ := ℓ.injective.comp hD
  have h1 : Φ ∘ₗ ((L m).toLinearEquiv : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] _) = a.toLinearMap ∘ₗ Φ :=
    LinearMap.ext fun v => (congrArg ℓ (hDL v)).trans (ha (D v)).symm
  have h2 := congrArg LinearMap.det h1
  rw [LinearMap.det_comp, LinearMap.det_comp, hdet, one_mul] at h2
  exact (mul_eq_left₀ (LinearEquiv.ofInjectiveEndo Φ hΦ).isUnit_det'.ne_zero).1 h2

/-- **An isometry which keeps the points below** the chart is one of the moves. -/
theorem IsLinearChart.exists_isometry_eq (h : IsLinearChart T k p r R θ s L)
    {a : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
    (ha : ∀ z ∈ ball 0 R, proj (p (a z) : Cover I X) = proj (p z : Cover I X)) :
    ∃ m ∈ s, L m = a := by
  classical
  let K (m : Move I X) : Submodule ℝ (EuclideanSpace ℝ (Fin n)) :=
    LinearMap.eqLocus (L m).toLinearIsometry.toLinearMap a.toLinearIsometry.toLinearMap
  have hK : IsClosed (⋃ m ∈ s, (K m : Set (EuclideanSpace ℝ (Fin n)))) :=
    s.finite_toSet.isClosed_biUnion fun m _ => (K m).closed_of_finiteDimensional
  have h1 : ball 0 R ⊆ ⋃ m ∈ s, (K m : Set (EuclideanSpace ℝ (Fin n))) := fun z hz => by
    have hza : a z ∈ ball 0 R := by simpa using hz
    obtain ⟨m, hm, h2⟩ := h.isUniformized.surjOn ⟨z, hz, rfl⟩ ⟨⟨a z, hza, rfl⟩, ha z hz⟩
    exact mem_biUnion hm
      (h.eq_of_val_eq (by simpa using hz) hza ((h.apply_isometry hm hz).trans h2))
  have h2 : ⋃ K' ∈ s.image K, (K' : Set (EuclideanSpace ℝ (Fin n))) = univ := by
    rw [Finset.set_biUnion_finset_image]
    refine eq_univ_of_forall fun v => ?_
    obtain ⟨t, ht, htv⟩ : ∃ t : ℝ, 0 < t ∧ t • v ∈ ball 0 R := by
      have h3 : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
        have h4 : Continuous fun t : ℝ => t • v := by fun_prop
        exact (h4.tendsto' 0 0 (zero_smul ℝ v)).mono_left nhdsWithin_le_nhds
      exact (eventually_mem_nhdsWithin.and (h3.eventually (ball_mem_nhds 0 h.pos))).exists
    obtain ⟨m, hm, h3⟩ := mem_iUnion₂.1 (h1 htv)
    exact mem_biUnion hm (((K m).smul_mem_iff ht.ne').1 h3)
  obtain ⟨m, hm, h3⟩ := Finset.mem_image.1 (Subspace.top_mem_of_biUnion_eq_univ h2)
  exact ⟨m, hm, LinearIsometryEquiv.ext fun v => (h3 ▸ Submodule.mem_top : v ∈ K m)⟩

variable [I.Boundaryless] {F : QuaternionBundle T}
  {G : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **Fixed points and fixed values**: in dimension four the moves fix a space of quaternions of no
smaller dimension than that of the fixed points. -/
theorem IsLinearFrame.finrank_fixed_le (h : IsLinearFrame F p R s L G C)
    (hp : IsLinearChart T k p r R θ s L) (hn : n = 4) :
    finrank ℝ (⨅ m : s, LinearMap.eqLocus (L m).toLinearIsometry.toLinearMap LinearMap.id :
      Submodule ℝ (EuclideanSpace ℝ (Fin n))) ≤
    finrank ℝ (⨅ m : s, LinearMap.eqLocus (C m).toLinearEquiv.toLinearMap LinearMap.id :
      Submodule ℝ ℍ[ℝ]) := by
  have hball {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
      (a : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) : a z ∈ ball 0 R := by
    simpa using hz
  obtain ⟨z₀, hz₀, hr₀⟩ : ∃ z ∈ ball (0 : EuclideanSpace ℝ (Fin n)) R,
      (p z : Cover I X) ∈ regular := by
    obtain ⟨z, hz⟩ := closure_nonempty_iff.1 ⟨0, hp.subset_closure (mem_ball_self hp.pos)⟩
    exact ⟨z, hz⟩
  have hreg {z z' : EuclideanSpace ℝ (Fin n)} (e : proj (p z : Cover I X) = proj (p z' : Cover I X))
      (hz : (p z' : Cover I X) ∈ regular) : (p z : Cover I X) ∈ regular := by
    rwa [← lift_mem_regular_iff, e, lift_mem_regular_iff]
  -- the group of the moves
  let S : Subgroup ((EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) ×
      (ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) :=
    { carrier := {x | ∀ z ∈ ball 0 R, proj (p (x.1 z) : Cover I X) = proj (p z : Cover I X) ∧
        ((p z : Cover I X) ∈ regular → ∀ q, G (x.1 z) q = x.2 (G z q))}
      mul_mem' := fun {x y} hx hy z hz => by
        have h1 := hy z hz
        have h2 := hx (y.1 z) (hball hz _)
        exact ⟨h2.1.trans h1.1, fun hr q => (h2.2 (hreg h1.1 hr) q).trans
          (congrArg x.2 (h1.2 hr q))⟩
      one_mem' := fun z _ => ⟨rfl, fun _ _ => rfl⟩
      inv_mem' := fun {x} hx z hz => by
        have h1 := hx (x.1.symm z) (hball hz _)
        rw [x.1.apply_symm_apply] at h1
        exact ⟨h1.1.symm, fun hr q => (x.2.symm_apply_eq.2 (h1.2 (hreg h1.1.symm hr) q)).symm⟩ }
  have hS {m : Move I X} (hm : m ∈ s) : (L m, C m) ∈ S := fun z hz =>
    ⟨(congrArg proj (hp.apply_isometry hm hz)).trans
      (proj_move m (hp.isUniformized.subset_source hm ⟨z, hz, rfl⟩)), h.apply_isometry hm hz⟩
  have hS' {x} (hx : x ∈ S) : ∃ m ∈ s, (L m, C m) = x := by
    obtain ⟨m, hm, h1⟩ := hp.exists_isometry_eq fun z hz => (hx z hz).1
    refine ⟨m, hm, Prod.ext h1 (LinearIsometryEquiv.ext fun q => ?_)⟩
    obtain ⟨q, rfl⟩ := (G z₀).surjective q
    show C m (G z₀ q) = x.2 (G z₀ q)
    rw [← h.apply_isometry hm hz₀ hr₀, ← (hx z₀ hz₀).2 hr₀, h1]
  have : Finite S :=
    ((s.finite_toSet.image fun m => (L m, C m)).subset fun x hx => hS' hx).to_subtype
  refine Orbifold.finrank_fixed_le (S := S) (by rw [finrank_euclideanSpace_fin, hn])
    (fun x hx => ?_) (fun x hx a b => ?_) (fun x hx h1 => ?_) (fun v hv x hx => ?_) fun q hq => ?_
  · obtain ⟨m, hm, rfl⟩ := hS' hx
    exact hp.det_isometry hm
  · obtain ⟨a, rfl⟩ := (G z₀).surjective a
    obtain ⟨b, rfl⟩ := (G z₀).surjective b
    rw [← h.map_mul, ← (hx z₀ hz₀).2 hr₀, ← (hx z₀ hz₀).2 hr₀, ← (hx z₀ hz₀).2 hr₀, h.map_mul]
  · refine LinearIsometryEquiv.ext fun q => ?_
    obtain ⟨q, rfl⟩ := (G z₀).surjective q
    rw [← (hx z₀ hz₀).2 hr₀, h1]
    rfl
  · obtain ⟨m, hm, rfl⟩ := hS' hx
    exact (Submodule.mem_iInf _).1 hv ⟨m, hm⟩
  · exact (Submodule.mem_iInf _).2 fun m => hq _ (hS m.2)

end

variable [I.Boundaryless] [T2Space X]

/-- **The zeros of a section near a point can be moved** along the stratum of the point, to any
other point nearby.  The section is changed near the point, and no zeros on the stratum appear in
the closed set `M`. -/
theorem QuaternionBundle.exists_ne_zero_near_of_localOrder {T : MetricFrame I X 4}
    (F : QuaternionBundle T) {x : X} {O : Set X} (hO : O ∈ 𝓝 x) :
    ∃ K ∈ 𝓝 x, K ⊆ O ∧ ∀ y ∈ K, localOrder I y = localOrder I x → ∀ N ∈ 𝓝 y,
      ∀ f : X → ℍ[ℝ], (∀ z ∈ O, F.IsSmoothAt f z) → ∀ M, IsClosed M →
        (∀ z ∈ M ∩ O, localOrder I z = localOrder I x → f z ≠ 0) →
          ∃ (f' : X → ℍ[ℝ]) (C : Set X), IsCompact C ∧ C ⊆ O ∧
            (∀ z ∈ C, localOrder I z ≤ localOrder I x) ∧ EqOn f' f Cᶜ ∧
            (∀ z ∈ O, F.IsSmoothAt f' z) ∧ ∀ z ∈ O, z ∈ M ∪ K → z ∉ N →
              localOrder I z = localOrder I x → f' z ≠ 0 := by
  classical
  have hk := T.cover.mem_source_index (lift x : Cover I X)
  have hO' : (proj : Cover I X → X) ⁻¹' (O ∩ {y | localOrder I y ≤ localOrder I x}) ∈
      𝓝 (lift x : Cover I X) := continuous_proj.continuousAt (by
    rw [proj_lift]
    exact inter_mem hO (eventually_localOrder_le I x))
  obtain ⟨p, r, R, s, L, hp, hp0, hpO⟩ := T.exists_isLinearChart hk hO' one_pos
  obtain ⟨G, C, hG⟩ := hp.exists_isLinearFrame F
  let π (z : EuclideanSpace ℝ (Fin 4)) : X := proj (p z : Cover I X)
  have h0 : (0 : EuclideanSpace ℝ (Fin 4)) ∈ ball 0 R := mem_ball_self hp.pos
  have hπ0 : π 0 = x := (congrArg proj hp0).trans (proj_lift x)
  have hπO {z} (hz : z ∈ ball 0 R) : π z ∈ O ∩ {y | localOrder I y ≤ localOrder I x} :=
    hpO ⟨z, hz, rfl⟩
  have hπc {z} (hz : z ∈ ball 0 R) : ContinuousAt π z :=
    continuous_proj.continuousAt.comp (hp.contMDiffAt_val hz).continuousAt
  -- the points of the stratum are those below fixed points
  have hkind {z} (hz : z ∈ ball 0 R) :
      localOrder I (π z) = localOrder I x ↔ ∀ m ∈ s, L m z = z := by
    rw [← hp.localOrder_eq_iff hz, ← (hp.localOrder_eq_iff h0).2 fun m _ => map_zero (L m)]
    exact iff_of_eq (congrArg (_ = localOrder I ·) hπ0.symm)
  refine ⟨π '' ball 0 (R / 4), ?_, ?_, ?_⟩
  · rw [← hπ0, ← hp.map_nhds h0]
    exact image_mem_map (ball_mem_nhds 0 (div_pos hp.pos four_pos))
  · rintro _ ⟨z, hz, rfl⟩
    exact (hπO (ball_subset_ball (by linarith [hp.pos]) hz)).1
  rintro _ ⟨v, hvR, rfl⟩ hvk N hN f hf M hM hfM
  have hv : v ∈ ball 0 R := ball_subset_ball (by linarith [hp.pos]) hvR
  obtain ⟨ε, hε, hεN⟩ : ∃ ε > 0, ∀ z, ‖z - v‖ < ε → π z ∈ N := by
    obtain ⟨ε, hε, h⟩ := Metric.eventually_nhds_iff.1 ((hπc hv).eventually hN)
    exact ⟨ε, hε, fun z hz => h (by rwa [dist_eq_norm])⟩
  have hcl {z} (hz : z ∈ closure (ball 0 R ∩ π ⁻¹' M) ∩ ball 0 R) : π z ∈ M := by
    refine hM.closure_subset_iff.2 ?_ ((hπc hz.2).continuousWithinAt.mem_closure_image hz.1)
    rintro _ ⟨w, hw, rfl⟩
    exact hw.2
  -- the section in the frame, and its change
  obtain ⟨r', ρ, hρ, hr, hrm, hrq, hr0⟩ := exists_equivariant_ne_zero (ι := s)
    (A := fun m => (L m).toLinearIsometry)
    (B := fun m => (C m).toContinuousLinearEquiv.toContinuousLinearMap) (R := R)
    (r := fun z => G z (f (π z))) (L := closure (ball 0 R ∩ π ⁻¹' M))
    (hG.finrank_fixed_le hp rfl)
    (fun z hz => ((hG.isSmoothAt_iff hz).1 (hf _ (hπO hz).1)).contDiffWithinAt)
    (fun m z hz => (congrArg (fun x => G (L m z) (f x)) ((congrArg proj
      (hp.apply_isometry m.2 hz)).trans (proj_move _ (hp.isUniformized.subset_source m.2
        ⟨z, hz, rfl⟩)))).trans (hG.apply_section hz hp (hf _ (hπO hz).1).isDiffAt m.2))
    isClosed_closure (fun z hz hzm => (map_ne_zero_iff _ (G z).injective).2
      (hfM _ ⟨hcl hz, (hπO hz.2).1⟩ ((hkind hz.2).2 fun m hm => hzm ⟨m, hm⟩)))
    (fun m => (hkind hv).1 hvk m m.2) (by simpa using hvR) hε
  obtain ⟨f', hf', hff⟩ := hG.exists_section r' f
  replace hf' {z} (hz : z ∈ ball 0 R) : G z (f' (π z)) = r' z :=
    hf' z hz fun m hm => hrm ⟨m, hm⟩ z hz
  have hCR : closedBall 0 ρ ⊆ ball (0 : EuclideanSpace ℝ (Fin 4)) R := closedBall_subset_ball hρ
  have hC : IsCompact (π '' closedBall 0 ρ) := (isCompact_closedBall _ _).image_of_continuousOn
    fun z hz => (hπc (hCR hz)).continuousWithinAt
  have hfC : EqOn f' f (π '' closedBall 0 ρ)ᶜ := fun y hy => by
    by_cases hyp : y ∈ π '' ball 0 R
    · obtain ⟨z, hz, rfl⟩ := hyp
      refine (G z).injective ((hf' hz).trans (hrq z ?_))
      by_contra! h1
      exact hy ⟨z, mem_closedBall_zero_iff.2 h1.le, rfl⟩
    · exact hff y hyp
  refine ⟨f', _, hC, fun y hy => ?_, fun y hy => ?_, hfC, fun y hy => ?_,
    fun y hy hyM hyN hyk => ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hy
    exact (hπO (hCR hz)).1
  · obtain ⟨z, hz, rfl⟩ := hy
    exact (hπO (hCR hz)).2
  · by_cases hyp : y ∈ π '' ball 0 R
    · obtain ⟨z, hz, rfl⟩ := hyp
      refine (hG.isSmoothAt_iff hz).2
        ((hr.contDiffAt (isOpen_ball.mem_nhds hz)).congr_of_eventuallyEq ?_)
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hf' hw
    · refine (hf y hy).congr_of_eventuallyEq ?_
      filter_upwards [hC.isClosed.isOpen_compl.mem_nhds (mt (image_mono hCR ·) hyp)] with w hw
        using hfC hw
  · have key {z} (hz : z ∈ ball 0 R) (hzy : π z = y)
        (h1 : z ∈ closure (ball 0 R ∩ π ⁻¹' M) ∨ ‖z‖ ≤ R / 4) : f' y ≠ 0 := by
      subst hzy
      refine (map_ne_zero_iff _ (G z).injective).1 ?_
      rw [hf' hz]
      exact hr0 z hz h1 (fun m => (hkind hz).1 hyk m m.2) (not_lt.1 fun h2 => hyN (hεN z h2))
    rcases hyM with hyM | ⟨z, hz, hzy⟩
    · by_cases hyp : y ∈ π '' ball 0 R
      · obtain ⟨z, hz, rfl⟩ := hyp
        exact key hz rfl (.inl (subset_closure ⟨hz, hyM⟩))
      · exact hff y hyp ▸ hfM y ⟨hyM, hy⟩ hyk
    · exact key (ball_subset_ball (by linarith [hp.pos]) hz) hzy (.inr (mem_ball_zero_iff.1 hz).le)

end FurtherProofs.Orbifold
