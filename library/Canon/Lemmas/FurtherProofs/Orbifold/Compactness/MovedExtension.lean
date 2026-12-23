/-
Extension of gauge transformations from holes at points of the same stratum.
-/
import Canon.Lemmas.Analysis.DirectionalShear
import Canon.Lemmas.FurtherProofs.Orbifold.Compactness.OuterExtension
import Canon.Lemmas.FurtherProofs.Orbifold.LinearFrame

/-!
# Extension from other points of a stratum

In a chart of an orbifold in which the moves are linear, the points of the stratum of the centre are
those which all moves keep.  A diffeomorphism of the ball which commutes with the moves carries such
a point to the centre, and the gauge transformations with it.  So the extension property depends on
the component of the stratum only.

## Main result

* `FurtherProofs.Orbifold.QuaternionBundle.isClopenOnStrata_extendsFrom`
-/

open scoped ContDiff Quaternion Topology
open Set Metric Filter

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n}
  {k : T.cover.Index} {p : EuclideanSpace ℝ (Fin n) → T.cover.piece k}
  {r : T.cover.piece k → EuclideanSpace ℝ (Fin n)} {R θ : ℝ} {s : Finset (Move I X)}
  {L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)}
  {F : QuaternionBundle T} {G : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {C : Move I X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- The map `φ` of the ball of a linear chart commutes with the moves and is the identity near the
boundary. -/
structure IsPush (R : ℝ) (s : Finset (Move I X))
    (L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : Prop where
  contDiff : ContDiff ℝ ∞ φ
  mapsTo : MapsTo φ (ball 0 R) (ball 0 R)
  apply_isometry {m : Move I X} (hm : m ∈ s) (z : EuclideanSpace ℝ (Fin n)) : φ (L m z) = L m (φ z)
  apply_eq {z : EuclideanSpace ℝ (Fin n)} (hz : R / 2 < ‖z‖) : φ z = z

/-- The map `φ` of the ball of a linear chart carries the points of the orbifold by `Ψ`, and the
sections by `P`. -/
structure IsCarried (F : QuaternionBundle T) (p : EuclideanSpace ℝ (Fin n) → T.cover.piece k)
    (R : ℝ) (G : EuclideanSpace ℝ (Fin n) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (Ψ : X → X)
    (P : (X → ℍ[ℝ]) → X → ℍ[ℝ]) : Prop where
  map_proj {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
    Ψ (proj (p z : Cover I X)) = proj (p (φ z) : Cover I X)
  map_eq {x : X} (hx : x ∉ (fun z => proj (p z : Cover I X)) '' ball 0 R) : Ψ x = x
  apply_proj {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) {v : X → ℍ[ℝ]}
    (hv : F.IsDiffAt v (proj (p (φ z) : Cover I X))) :
    G z (P v (proj (p z : Cover I X))) = G (φ z) (v (proj (p (φ z) : Cover I X)))
  apply_eq {x : X} (hx : x ∉ (fun z => proj (p z : Cover I X)) '' ball 0 R) (v : X → ℍ[ℝ]) :
    P v x = v x

section

variable [I.Boundaryless] (h : IsLinearFrame F p R s L G C) (hp : IsLinearChart T k p r R θ s L)
  {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφ : IsPush R s L φ)
include h hp hφ

/-- The points and sections are carried. -/
theorem IsPush.exists_isCarried : ∃ Ψ P, IsCarried F p R G φ Ψ P := by
  classical
  have hq {m : Move I X} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) :
      proj (p (L m z) : Cover I X) = proj (p z : Cover I X) := by
    rw [hp.apply_isometry hm hz, proj_move _ (hp.isUniformized.subset_source hm ⟨z, hz, rfl⟩)]
  have h1 (x : X) : ∃ y : X, (∀ z ∈ ball 0 R, proj (p z : Cover I X) = x →
      y = proj (p (φ z) : Cover I X)) ∧
        (x ∉ (fun z => proj (p z : Cover I X)) '' ball 0 R → y = x) := by
    by_cases hx : x ∈ (fun z => proj (p z : Cover I X)) '' ball 0 R
    · obtain ⟨z', hz', rfl⟩ := hx
      refine ⟨proj (p (φ z') : Cover I X), fun z hz hzz => ?_, fun hx => absurd ⟨z', hz', rfl⟩ hx⟩
      obtain ⟨m, hm, rfl, -⟩ := h.exists_apply_eq hz hz' hzz.symm
      rw [hφ.apply_isometry hm, hq hm (hφ.mapsTo hz)]
    · exact ⟨x, fun z hz hzx => absurd ⟨z, hz, hzx⟩ hx, fun _ => rfl⟩
  choose Ψ h2 h3 using h1
  choose P h4 h5 using fun v => h.exists_section
    (fun z => G (φ z) (v (proj (p (φ z) : Cover I X)))) v
  refine ⟨Ψ, P, fun hz => h2 _ _ hz rfl, fun hx => h3 _ hx, fun {z} hz {v} hv => ?_,
    fun hx v => h5 v _ hx⟩
  refine h4 v z hz fun m hm => ?_
  simp only [hφ.apply_isometry hm, hq hm (hφ.mapsTo hz)]
  exact h.apply_section (hφ.mapsTo hz) hp hv hm

variable {Ψ : X → X} {P : (X → ℍ[ℝ]) → X → ℍ[ℝ]} (hc : IsCarried F p R G φ Ψ P)
include hc

/-- Smooth sections are carried to smooth sections. -/
theorem IsPush.isSmoothAt [T2Space X] {v : X → ℍ[ℝ]} {x : X} (hv : F.IsSmoothAt v (Ψ x)) :
    F.IsSmoothAt (P v) x := by
  have hqc : ContinuousOn (fun z => proj (p z : Cover I X)) (ball 0 R) := fun z hz =>
    (continuous_proj.continuousAt.comp (hp.contMDiffAt_val hz).continuousAt).continuousWithinAt
  have hρ : R / 2 < R := half_lt_self hp.pos
  by_cases hx : x ∈ (fun z => proj (p z : Cover I X)) '' closedBall 0 (R / 2)
  · obtain ⟨z, hz, rfl⟩ := hx
    replace hz : z ∈ ball 0 R := closedBall_subset_ball hρ hz
    dsimp only at hv ⊢
    rw [hc.map_proj hz] at hv
    rw [h.isSmoothAt_iff hz]
    refine (((h.isSmoothAt_iff (hφ.mapsTo hz)).1 hv).comp z
      hφ.contDiff.contDiffAt).congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz, hφ.contDiff.continuous.continuousAt.eventually
      ((hqc.continuousAt (isOpen_ball.mem_nhds (hφ.mapsTo hz))).eventually hv.eventually_isDiffAt)]
      with y hy hy' using hc.apply_proj hy hy'
  · have h1 : IsClosed ((fun z => proj (p z : Cover I X)) '' closedBall 0 (R / 2)) :=
      ((isCompact_closedBall _ _).image_of_continuousOn
        (hqc.mono (closedBall_subset_ball hρ))).isClosed
    have h2 {z : EuclideanSpace ℝ (Fin n)} (hz : proj (p z : Cover I X) ∉
        (fun z => proj (p z : Cover I X)) '' closedBall 0 (R / 2)) : φ z = z :=
      hφ.apply_eq (not_le.1 fun h3 => hz ⟨z, mem_closedBall_zero_iff.2 h3, rfl⟩)
    have h3 : Ψ x = x := by
      by_cases hx' : x ∈ (fun z => proj (p z : Cover I X)) '' ball 0 R
      · obtain ⟨z, hz, rfl⟩ := hx'
        exact (hc.map_proj hz).trans (by rw [h2 hx])
      · exact hc.map_eq hx'
    rw [h3] at hv
    refine hv.congr_of_eventuallyEq ?_
    filter_upwards [h1.isOpen_compl.mem_nhds hx, hv.eventually_isDiffAt] with y hy hyv
    by_cases hy' : y ∈ (fun z => proj (p z : Cover I X)) '' ball 0 R
    · obtain ⟨z, hz, rfl⟩ := hy'
      have h4 := hc.apply_proj hz ((h2 hy).symm ▸ hyv)
      rw [h2 hy] at h4
      exact (G z).injective h4
    · exact hc.apply_eq hy' v

end

/-- The values of the sections are carried by isomorphisms of the fibres. -/
theorem IsCarried.exists_apply (h : IsLinearFrame F p R s L G C)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {Ψ : X → X}
    {P : (X → ℍ[ℝ]) → X → ℍ[ℝ]} (hc : IsCarried F p R G φ Ψ P) (x : X) :
    ∃ e : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ a b, e (a * b) = e a * e b) ∧
      ∀ v : X → ℍ[ℝ], F.IsDiffAt v (Ψ x) → P v x = e (v (Ψ x)) := by
  by_cases hx : x ∈ (fun z => proj (p z : Cover I X)) '' ball 0 R
  · obtain ⟨z, hz, rfl⟩ := hx
    refine ⟨(G (φ z)).trans (G z).symm, fun a b => (G z).injective ?_, fun v hv =>
      (G z).injective ?_⟩
    · simp [h.map_mul]
    · have h1 := hc.apply_proj hz (hc.map_proj hz ▸ hv)
      rw [← hc.map_proj hz] at h1
      simpa using h1
  · exact ⟨.refl ℝ _, fun a b => rfl, fun v _ => by rw [hc.apply_eq hx, hc.map_eq hx]; rfl⟩

/-- The preimages of neighbourhoods are neighbourhoods. -/
theorem IsCarried.preimage_mem_nhds {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Ψ : X → X} {P : (X → ℍ[ℝ]) → X → ℍ[ℝ]} (hc : IsCarried F p R G φ Ψ P)
    (hp : IsLinearChart T k p r R θ s L) (hφ : IsPush R s L φ)
    {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R) {N : Set X}
    (hN : N ∈ 𝓝 (proj (p (φ z) : Cover I X))) : Ψ ⁻¹' N ∈ 𝓝 (proj (p z : Cover I X)) := by
  rw [← hp.map_nhds (hφ.mapsTo hz)] at hN
  rw [← hp.map_nhds hz, mem_map]
  filter_upwards [isOpen_ball.mem_nhds hz, hφ.contDiff.continuous.continuousAt hN] with y hy hy'
  show Ψ (proj (p y : Cover I X)) ∈ N
  rwa [hc.map_proj hy]

/-- **Diffeomorphisms which commute with the moves** carry the extension property along. -/
theorem QuaternionBundle.ExtendsFrom.map [I.Boundaryless] [T2Space X]
    (h : IsLinearFrame F p R s L G C) (hp : IsLinearChart T k p r R θ s L)
    {φ ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hφ : IsPush R s L φ)
    (hψ : IsPush R s L ψ) (h1 : ∀ z, φ (ψ z) = z) (h2 : ∀ z, ψ (φ z) = z)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ ball 0 R)
    (hE : F.ExtendsFrom (proj (p a : Cover I X))) :
    F.ExtendsFrom (proj (p (φ a) : Cover I X)) := by
  obtain ⟨Ψ, P, hc⟩ := hφ.exists_isCarried h hp
  obtain ⟨Ψ', P', hc'⟩ := hψ.exists_isCarried h hp
  have hi (x : X) : Ψ (Ψ' x) = x ∧ Ψ' (Ψ x) = x ∧
      ∀ v, F.IsSmoothAt v x → P' (P v) x = v x := by
    by_cases hx : x ∈ (fun z => proj (p z : Cover I X)) '' ball 0 R
    · obtain ⟨z, hz, rfl⟩ := hx
      have h3 : Ψ (Ψ' (proj (p z : Cover I X))) = proj (p z : Cover I X) := by
        rw [hc'.map_proj hz, hc.map_proj (hψ.mapsTo hz), h1]
      refine ⟨h3, ?_, fun v hv => (G z).injective ?_⟩
      · dsimp only
        rw [hc.map_proj hz, hc'.map_proj (hφ.mapsTo hz), h2]
      · have h4 := (hφ.isSmoothAt h hp hc (v := v) (x := Ψ' (proj (p z : Cover I X)))
          (by rwa [h3])).isDiffAt
        rw [hc'.map_proj hz] at h4
        rw [hc'.apply_proj hz h4, hc.apply_proj (hψ.mapsTo hz) (by rw [h1]; exact hv.isDiffAt), h1]
    · exact ⟨by rw [hc'.map_eq hx, hc.map_eq hx], by rw [hc.map_eq hx, hc'.map_eq hx],
        fun v _ => by rw [hc'.apply_eq hx, hc.apply_eq hx]⟩
  intro N hN
  obtain ⟨B, hB, hBN, hv⟩ := hE (Ψ ⁻¹' N) (hc.preimage_mem_nhds hp hφ ha hN)
  refine ⟨Ψ' ⁻¹' B, hc'.preimage_mem_nhds hp hψ (hφ.mapsTo ha) (by rwa [h2]), fun x hx => ?_,
    fun K hK v hvK => ?_⟩
  · have h1 := hBN hx
    rwa [mem_preimage, (hi x).1] at h1
  · have h3 {v : X → ℍ[ℝ]} {x : X} (hv : F.IsSmoothAt v (Ψ x) ∧ ‖v (Ψ x)‖ = 1) :
        F.IsSmoothAt (P v) x ∧ ‖P v x‖ = 1 := by
      obtain ⟨e, -, he⟩ := hc.exists_apply h x
      exact ⟨hφ.isSmoothAt h hp hc hv.1, by rw [he v hv.1.isDiffAt, e.norm_map, hv.2]⟩
    have h3' {v : X → ℍ[ℝ]} {x : X} (hv : F.IsSmoothAt v (Ψ' x) ∧ ‖v (Ψ' x)‖ = 1) :
        F.IsSmoothAt (P' v) x ∧ ‖P' v x‖ = 1 := by
      obtain ⟨e, -, he⟩ := hc'.exists_apply h x
      exact ⟨hψ.isSmoothAt h hp hc' hv.1, by rw [he v hv.1.isDiffAt, e.norm_map, hv.2]⟩
    obtain ⟨V, g, hV, hg, hVg⟩ := hv (Ψ ⁻¹' K) (fun x hx => by
      have h4 := hK hx
      rwa [mem_preimage, (hi x).2.1] at h4) (P v) fun x hx => h3 (hvK _ hx)
    have hK' {x : X} (hx : x ∉ K) : Ψ' x ∉ Ψ ⁻¹' K := by rwa [mem_preimage, (hi x).1]
    refine ⟨P' V, P' g, fun x hx => h3' (hV _ (hK' hx)), fun x hx => h3' (hg _ hx), fun x hx => ?_⟩
    have h4 := hvK x ⟨by have h5 := hBN hx.1; rwa [mem_preimage, (hi x).1] at h5, hx.2⟩
    have h5 : F.IsSmoothAt (P v) (Ψ' x) := hφ.isSmoothAt h hp hc (by rw [(hi x).1]; exact h4.1)
    obtain ⟨e, he, he'⟩ := hc'.exists_apply h x
    rw [he' V (hV _ (hK' hx.2)).1.isDiffAt, hVg _ ⟨hx.1, hK' hx.2⟩, he, ← he' _ h5.isDiffAt,
      ← he' g (hg _ hx.1).1.isDiffAt, (hi x).2.2 v h4.1]

/-- **Small vectors which the moves keep** are carried to the origin. -/
theorem exists_isPush (hR : 0 < R) (s : Finset (Move I X))
    (L : Move I X → EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) :
    ∃ δ, 0 < δ ∧ δ ≤ R ∧ ∀ a ∈ ball (0 : EuclideanSpace ℝ (Fin n)) δ, (∀ m ∈ s, L m a = a) →
      ∃ φ ψ, IsPush R s L φ ∧ IsPush R s L ψ ∧ (∀ z, φ (ψ z) = z) ∧ (∀ z, ψ (φ z) = z) ∧
        φ a = 0 := by
  let f : ContDiffBump (0 : ℝ) := ⟨(R / 4) ^ 2, (R / 2) ^ 2, by positivity, by nlinarith⟩
  set σ : EuclideanSpace ℝ (Fin n) → ℝ := fun z => f (‖z‖ ^ 2) with hσf
  have hσ : ContDiff ℝ ∞ σ := f.contDiff.comp (contDiff_norm_sq ℝ)
  have h0 {z : EuclideanSpace ℝ (Fin n)} (hz : R / 2 ≤ ‖z‖) : σ z = 0 := by
    refine f.zero_of_le_dist ?_
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hz 2
  have h1 {z : EuclideanSpace ℝ (Fin n)} (hz : ‖z‖ ≤ R / 4) : σ z = 1 := by
    refine f.one_of_mem_closedBall ?_
    rw [mem_closedBall, Real.dist_0_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg z) hz 2
  have hc : HasCompactSupport σ := HasCompactSupport.intro (isCompact_closedBall 0 (R / 2))
    fun z hz => h0 (not_le.1 fun h2 => hz (mem_closedBall_zero_iff.2 h2)).le
  obtain ⟨B, hB⟩ := (hσ.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hc.fderiv (𝕜 := ℝ))
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  refine ⟨min (R / 4) (B + 1)⁻¹, by positivity, (min_le_left _ _).trans (by linarith),
    fun a ha hL => ?_⟩
  have ha' : ‖a‖ < min (R / 4) (B + 1)⁻¹ := mem_ball_zero_iff.1 ha
  obtain ⟨φ, hφ⟩ := DirectionalShear.exists_diffeomorph hσ (-a) (fun z => by
    have h2 : ‖fderiv ℝ σ z (-a)‖ ≤ B * ‖a‖ := by
      rw [← norm_neg a]
      exact (fderiv ℝ σ z).le_of_opNorm_le (hB z) _
    have h3 : B * ‖a‖ < 1 := by
      have h4 := mul_lt_mul_of_pos_right (ha'.trans_le (min_le_right _ _))
        (by positivity : 0 < B + 1)
      rw [inv_mul_cancel₀ (by positivity)] at h4
      nlinarith [norm_nonneg a]
    linarith [(abs_le.1 h2).1]) (M := 1) fun z => abs_le.2 ⟨by linarith [f.nonneg (x := ‖z‖ ^ 2)],
      f.le_one⟩
  have hφ0 {z : EuclideanSpace ℝ (Fin n)} (hz : R / 2 < ‖z‖) : φ z = z := by
    rw [hφ, h0 hz.le, zero_smul, add_zero]
  have hφ0' {z : EuclideanSpace ℝ (Fin n)} (hz : R / 2 < ‖z‖) : φ.symm z = z := by
    conv_lhs => rw [← hφ0 hz]
    exact φ.symm_apply_apply z
  have hφL {m : Move I X} (hm : m ∈ s) (z : EuclideanSpace ℝ (Fin n)) : φ (L m z) = L m (φ z) := by
    rw [hφ, hφ, map_add, map_smul, map_neg, hL m hm]
    simp only [hσf, (L m).norm_map]
  have hb {ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hi : Function.Injective ψ)
      (hψ : ∀ {z}, R / 2 < ‖z‖ → ψ z = z) : MapsTo ψ (ball 0 R) (ball 0 R) := fun z hz => by
    by_contra h2
    have h3 : ψ z = z := hi (hψ ((half_lt_self hR).trans_le (by simpa using h2)))
    exact h2 (h3.symm ▸ hz)
  refine ⟨φ, φ.symm, ⟨φ.contDiff, hb φ.injective hφ0, hφL, hφ0⟩, ⟨φ.symm.contDiff,
    hb φ.symm.injective hφ0', fun hm z => ?_, hφ0'⟩, φ.apply_symm_apply, φ.symm_apply_apply, ?_⟩
  · rw [← φ.symm_apply_apply (L _ (φ.symm z)), hφL hm, φ.apply_symm_apply]
  · rw [hφ, h1 (ha'.le.trans (min_le_left _ _)), one_smul, add_neg_cancel]

/-- **The points at which the extension property holds** form a union of components of strata. -/
theorem QuaternionBundle.isClopenOnStrata_extendsFrom [I.Boundaryless] [T2Space X]
    (F : QuaternionBundle T) : IsClopenOnStrata I {x | F.ExtendsFrom x} := by
  intro x
  obtain ⟨k, hk⟩ : ∃ k, lift x ∈ T.cover.source k := ⟨_, T.cover.mem_source_index _⟩
  obtain ⟨p, r, R, s, L, hp, hp0, -⟩ := T.exists_isLinearChart hk univ_mem one_pos
  obtain ⟨G, C, h⟩ := hp.exists_isLinearFrame F
  obtain ⟨δ, hδ, hδR, hpush⟩ := exists_isPush hp.pos s L
  have h0 : proj (p 0 : Cover I X) = x := by rw [hp0, proj_lift]
  have hL {m : Move I X} (hm : m ∈ s) {z : EuclideanSpace ℝ (Fin n)} (hz : z ∈ ball 0 R)
      (hmz : move m (p z) = p z) : L m z = z := by
    rw [← hp.apply_isometry hm hz] at hmz
    rw [← hp.left_inv _ (by simpa using hz : L m z ∈ ball 0 R), Subtype.ext hmz,
      hp.left_inv z hz]
  have hU : IsOpen ((fun z => proj (p z : Cover I X)) '' ball 0 δ) := by
    refine isOpen_iff_mem_nhds.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    rw [← hp.map_nhds (ball_subset_ball hδR hz)]
    exact image_mem_map (isOpen_ball.mem_nhds hz)
  refine ⟨(fun z => (p z : Cover I X)) '' ball 0 R ∩ proj ⁻¹' ((fun z => proj (p z : Cover I X)) ''
    ball 0 δ), s, ⟨⟨0, mem_ball_self hp.pos, hp0⟩, 0, mem_ball_self hδ, ?_⟩,
    hp.isUniformized.inter_preimage hU, fun m hm => ?_, ?_⟩
  · exact h0.trans (proj_lift x).symm
  · rw [← hp0, ← hp.apply_isometry hm (mem_ball_self hp.pos), map_zero]
  · rintro _ ⟨⟨z, hz, rfl⟩, a, ha, haz⟩ hm
    obtain ⟨m, hms, rfl, -⟩ := h.exists_apply_eq (ball_subset_ball hδR ha) hz haz.symm
    obtain ⟨φ, ψ, hφ, hψ, h1, h2, h3⟩ := hpush (L m a) (by simpa using ha)
      fun m' hm' => hL hm' hz (hm m' hm')
    rw [← h0]
    refine ⟨fun hE => h3 ▸ hE.map h hp hφ hψ h1 h2 hz, fun hE => ?_⟩
    have h4 := hE.map h hp hψ hφ h2 h1 (mem_ball_self hp.pos)
    rwa [← h3, h2] at h4

end FurtherProofs.Orbifold
