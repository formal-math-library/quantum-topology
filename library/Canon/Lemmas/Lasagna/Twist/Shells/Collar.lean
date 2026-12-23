/-
Radial collars of surfaces at centred spheres.
-/
import Canon.Lemmas.Lasagna.EmptyFilling
import Canon.Lemmas.Lasagna.FrameCombination
import Canon.Lemmas.Lasagna.SupportedIsotopy
import Canon.Lemmas.Lasagna.SurfaceField
import Canon.Lemmas.Lasagna.Twist.Field
import Canon.Lemmas.Lasagna.UnitBall.BallCongr
import Canon.Lemmas.Lasagna.UnitBall.StraightFrames

/-!
# Radial collars

Where a surface contains the segments over the points of a link, the radial vector and the
direction of the link span its planes.  This pair is positive all along the segments if it is so
at one radius, as it is at a centred sphere crossed along the link.  So the surface crosses all
centred spheres of such a collar along the link.

## Main results

* `Lasagna.Surface.mem_span_frames_of_hasDerivWithinAt`: velocities lie in the planes.
* `Lasagna.Surface.mem_frames_of_vol_pos`: positive bases recognised by a partner.
* `Lasagna.Surface.cone_mem_frames`: the positive bases of a collar.
* `Lasagna.Surface.Crosses.exists_centred`, `Lasagna.Surface.crosses_centred`: crossings of
  centred spheres.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Module Metric Set Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The tangent map of a sphere map that is a scaling on the closed ball. -/
theorem tangentMap_sphereMap_of_eq_smul (b : Ball (Manifold.Orientation.euclidean 4)) {r : ℝ}
    (hb : ∀ p ∈ closedBall (0 : E4) 1, b.toFun p = r • p)
    (v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)) :
    tangentMap (𝓡 3) (𝓡 4) b.sphereMap v = ⟨r • (v.proj : E4), r • sphereVec v⟩ := by
  rw [show b.sphereMap = fun p : sphere (0 : E4) 1 => r • (p : E4) from
    funext fun p => hb p (sphere_subset_closedBall p.2)]
  have : Fact (finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have h := (((contMDiff_coe_sphere (m := ∞)).mdifferentiable (by simp)) v.proj).hasMFDerivAt
    (I := 𝓡 3) (I' := 𝓡 4) (f := ((↑) : sphere (0 : E4) 1 → E4))
  refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
  exact DFunLike.congr_fun (h.const_smul r).mfderiv v.2

/-- Independent vectors in a plane with two transverse vectors beside it have nonzero
determinant with these. -/
theorem vol_ne_zero_of_mem_span {a b c d p w : E4} (h : vol a b c d ≠ 0)
    (hp : p ∈ Submodule.span ℝ ({a, b} : Set E4)) (hw : w ∈ Submodule.span ℝ ({a, b} : Set E4))
    (hind : ∀ x y : ℝ, x • p + y • w = 0 → x = 0 ∧ y = 0) : vol p w c d ≠ 0 := by
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hp
  obtain ⟨γ, δ, rfl⟩ := Submodule.mem_span_pair.1 hw
  intro h0
  rw [vol_change] at h0
  have hdet : α * δ - β * γ = 0 := (mul_eq_zero.1 h0).resolve_right h
  have e₁ : δ • (α • a + β • b) + -β • (γ • a + δ • b) = (α * δ - β * γ) • a := by module
  have e₂ : γ • (α • a + β • b) + -α • (γ • a + δ • b) = -(α * δ - β * γ) • b := by module
  rw [hdet, zero_smul] at e₁
  rw [hdet, neg_zero, zero_smul] at e₂
  obtain ⟨-, hβ⟩ := hind _ _ e₁
  obtain ⟨-, hα⟩ := hind _ _ e₂
  rw [neg_eq_zero] at hα hβ
  obtain ⟨h1, -⟩ := hind 1 0 (by rw [hα, hβ]; simp)
  exact one_ne_zero h1

namespace Surface

variable (S : Surface (𝓡 4) E4)

/-- **Velocities lie in the tangent planes.** -/
theorem mem_span_frames_of_hasDerivWithinAt {γ : ℝ → E4} {w : E4} {T : Set ℝ} {t : ℝ}
    (hT : UniqueDiffWithinAt ℝ T t) (ht : t ∈ T) (hγ : HasDerivWithinAt γ w T t)
    (hsub : MapsTo γ T S.carrier) {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4}
    (hq : q ∈ S.frames) (hqt : q.1.proj = γ t) :
    w ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := by
  obtain ⟨X, _, _, _, _, _, oX, i, ν, hi, hii, hid, -, -, -, hc, -, hf, -⟩ :=
    S.exists_parametrization'
  rw [hf] at hq
  obtain ⟨s, b, -, rfl⟩ := hq
  rw [hc] at hsub
  obtain ⟨x, hx⟩ := Manifold.mem_range_mfderiv_of_hasDerivWithinAt hi.continuous hii
    (hi.mdifferentiable (by simp) s) (hid s) hT ht hγ hsub hqt
  refine Submodule.mem_span_pair.2 ⟨b.repr x 0, b.repr x 1, ?_⟩
  refine Eq.trans ?_ hx
  conv_rhs => rw [← b.sum_repr x, Fin.sum_univ_two, map_add, map_smul, map_smul]
  rfl

variable {S}

/-- **Positive bases recognised by a partner.** -/
theorem mem_frames_of_vol_pos {n m : E4 → E4} (hm : S.IsPartner n m)
    {q : TangentBundle (𝓡 4) E4 × TangentBundle (𝓡 4) E4} (hq : q ∈ S.frames) {x a b : E4}
    (hx : q.1.proj = x) (ha : a ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4))
    (hb : b ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4)) (h : 0 < vol a b (n x) (m x)) :
    ((⟨x, a⟩ : TangentBundle (𝓡 4) E4), (⟨x, b⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames := by
  subst hx
  obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 ha
  obtain ⟨γ, δ, rfl⟩ := Submodule.mem_span_pair.1 hb
  have hdet : 0 < α * δ - β * γ := by
    by_contra hn
    have hp := hm q hq
    have e : vol (α • fibreVec q.1 + β • fibreVec q.2) (γ • fibreVec q.1 + δ • fibreVec q.2)
        (n q.1.proj) (m q.1.proj) = (α * δ - β * γ) *
          vol (fibreVec q.1) (fibreVec q.2) (n q.1.proj) (m q.1.proj) :=
      vol_change _ _ _ _ _ _ _ _
    have h' : 0 < vol (α • fibreVec q.1 + β • fibreVec q.2) (γ • fibreVec q.1 + δ • fibreVec q.2)
        (n q.1.proj) (m q.1.proj) := h
    rw [e] at h'
    exact absurd h' (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hn) hp.le))
  have he := S.proj_snd_of_mem_frames hq
  obtain ⟨q₁, q₂⟩ := q
  obtain ⟨x, u⟩ := q₁
  obtain ⟨y, w⟩ := q₂
  obtain rfl : y = x := he
  exact S.mem_frames_of_combination hq hdet

variable (S)

/-- **The positive bases of a collar.**  If the surface contains the segments over the radii
between `a` and `b` of a link and at one of them a vector on the outer side followed by the
direction of the link is positive, then at all of them the radial vector followed by the direction
is positive. -/
theorem cone_mem_frames {M : SphereLink} {a b : ℝ} (ha : 0 < a) (hab : a < b)
    (hsub : ∀ p ∈ M.carrier, ∀ t ∈ Icc a b, t • (p : E4) ∈ S.carrier)
    {v : TangentBundle (𝓡 3) (sphere (0 : E4) 1)} (hv : v ∈ M.tangents) {t₀ : ℝ}
    (ht₀ : t₀ ∈ Icc a b) {A : E4} (hA : 0 < ⟪A, (v.proj : E4)⟫)
    (hfr : ((⟨t₀ • (v.proj : E4), A⟩ : TangentBundle (𝓡 4) E4),
      (⟨t₀ • (v.proj : E4), t₀ • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames) :
    ∀ t ∈ Icc a b, ((⟨t • (v.proj : E4), (v.proj : E4)⟩ : TangentBundle (𝓡 4) E4),
      (⟨t • (v.proj : E4), t • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames := by
  obtain ⟨c, θ, hcθ, hc, hcmem, hpu, hu⟩ := SphereLink.exists_curve_of_mem_tangents hv
  set p : E4 := (v.proj : E4)
  set u : E4 := sphereVec v
  have hp : ‖p‖ = 1 := mem_sphere_zero_iff_norm.1 v.proj.2
  have hseg : ∀ t ∈ Icc a b, ∀ r, t • c r ∈ S.carrier := fun t ht r => by
    obtain ⟨q, hq, e⟩ := hcmem r
    exact e ▸ hsub q hq t ht
  have hspan : ∀ t ∈ Icc a b, ∀ q ∈ S.frames, q.1.proj = t • p →
      p ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) ∧
        t • u ∈ Submodule.span ℝ ({q.1.snd, q.2.snd} : Set E4) := fun t ht q hq hqt => by
    refine ⟨?_, ?_⟩
    · refine S.mem_span_frames_of_hasDerivWithinAt ((uniqueDiffOn_Icc hab) t ht) ht
        (γ := fun r => r • p) ?_ (fun r hr => hcθ ▸ hseg r hr θ) hq hqt
      simpa using ((hasDerivAt_id t).smul_const p).hasDerivWithinAt
    · exact S.mem_span_frames_of_hasDerivWithinAt (T := univ) uniqueDiffWithinAt_univ
        (mem_univ θ) ((hc.const_smul t).hasDerivWithinAt) (fun r _ => hseg t ht r) hq
        (hqt.trans (congrArg (t • ·) hcθ.symm))
  obtain ⟨N, hN, -, -, hNt⟩ := S.exists_continuousOn_field
  obtain ⟨n, hn, m, hmc, hm⟩ : ∃ n : E4 → E4, ContinuousOn n S.carrier ∧
      ∃ m : E4 → E4, ContDiff ℝ ∞ m ∧ S.IsPartner n m :=
    ⟨_, (contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4) (n := ∞)).continuous.comp_continuousOn
      hN, S.exists_partner ((contMDiff_snd_tangentBundle_modelSpace E4 (𝓡 4)
        (n := ∞)).continuous.comp_continuousOn hN) hNt⟩
  let σ : ℝ → ℝ := fun t => vol p (t • u) (n (t • p)) (m (t • p))
  have hmaps : MapsTo (fun t : ℝ => t • p) (Icc a b) S.carrier := fun t ht => hcθ ▸ hseg t ht θ
  have hσc : ContinuousOn σ (Icc a b) :=
    continuousOn_vol continuousOn_const (continuous_id.smul continuous_const).continuousOn
      (hn.comp (continuous_id.smul continuous_const).continuousOn hmaps)
      (hmc.continuous.comp (continuous_id.smul continuous_const)).continuousOn
  have hσ0 : ∀ t ∈ Icc a b, σ t ≠ 0 := fun t ht h0 => by
    obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames (hmaps ht)
    have hq := hT _ ⟨hmaps ht, mem_of_mem_nhds hO⟩
    obtain ⟨h1, h2⟩ := hspan t ht _ hq rfl
    refine vol_ne_zero_of_mem_span (a := T₁ (t • p)) (b := T₂ (t • p)) (hm _ hq).ne' h1 h2
      (fun x y hxy => ?_) h0
    have h' := congrArg (fun z => ⟪p, z⟫) hxy
    simp [inner_add_right, inner_smul_right, hp, hpu] at h'
    refine ⟨h', ?_⟩
    rw [h', zero_smul, zero_add, smul_smul] at hxy
    exact (mul_eq_zero.1 ((smul_eq_zero.1 hxy).resolve_right hu)).resolve_right
      (ha.trans_le ht.1).ne'
  -- positive at the one radius
  have hσ₀ : 0 < σ t₀ := by
    obtain ⟨h1, -⟩ := hspan t₀ ht₀ _ hfr rfl
    obtain ⟨x, y, hxy⟩ := Submodule.mem_span_pair.1 h1
    have hx : x * ⟪A, p⟫ = 1 := by
      have h' := congrArg (fun z => ⟪z, p⟫) hxy
      have hup : ⟪u, p⟫ = (0 : ℝ) := by rw [real_inner_comm]; exact hpu
      simp [inner_add_left, real_inner_smul_left, hup, hp] at h'
      exact h'
    have hx0 : 0 < x := pos_of_mul_pos_left (hx ▸ one_pos) hA.le
    have e : σ t₀ = (x * 1 - y * 0) * vol A (t₀ • u) (n (t₀ • p)) (m (t₀ • p)) := by
      rw [← vol_change A (t₀ • u) _ _ x y 0 1, zero_smul, zero_add, one_smul]
      exact congrArg (fun z => vol z (t₀ • u) (n (t₀ • p)) (m (t₀ • p))) hxy.symm
    have h0 : 0 < vol A (t₀ • u) (n (t₀ • p)) (m (t₀ • p)) :=
      hm (⟨t₀ • p, A⟩, ⟨t₀ • p, t₀ • u⟩) hfr
    rw [e, mul_zero, sub_zero, mul_one]
    exact mul_pos hx0 h0
  intro t ht
  have hpos : 0 < σ t := by
    by_contra hn'
    obtain ⟨z, hz, hz0⟩ := intermediate_value_uIcc
      (hσc.mono (ordConnected_Icc.uIcc_subset ht ht₀))
      (Icc_subset_uIcc ⟨not_lt.1 hn', hσ₀.le⟩ : (0 : ℝ) ∈ uIcc (σ t) (σ t₀))
    exact hσ0 z (ordConnected_Icc.uIcc_subset ht ht₀ hz) hz0
  obtain ⟨O, T₁, T₂, hO, -, -, hT⟩ := S.exists_local_frames (hmaps ht)
  have hq := hT _ ⟨hmaps ht, mem_of_mem_nhds hO⟩
  obtain ⟨h1, h2⟩ := hspan t ht _ hq rfl
  exact mem_frames_of_vol_pos hm hq rfl h1 h2 hpos

variable {S}

/-- **A crossing of a centred sphere** in vectors of `ℝ⁴`. -/
theorem Crosses.exists_centred {b : Ball (Manifold.Orientation.euclidean 4)} {M : SphereLink}
    {r : ℝ} (h : S.Crosses b M) (hr : 0 < r)
    (hb : ∀ p ∈ closedBall (0 : E4) 1, b.toFun p = r • p) :
    (∀ v ∈ M.tangents, ∃ A : E4, 0 < ⟪A, (v.proj : E4)⟫ ∧
      ((⟨r • (v.proj : E4), A⟩ : TangentBundle (𝓡 4) E4),
        (⟨r • (v.proj : E4), r • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames) ∧
    ∀ v ∈ M.framing,
      (⟨r • (v.proj : E4), r • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ S.normal := by
  refine ⟨fun v hv => ?_, fun v hv => ?_⟩
  · obtain ⟨a, ha, hmem⟩ := h.2.1 v hv
    have hp : (v.proj : E4) ∈ closedBall (0 : E4) 1 := sphere_subset_closedBall v.proj.2
    obtain ⟨U, hU, hUc, hbs, -⟩ := b.exists_open'
    have e : (⟨b.toFun v.proj, mfderiv (𝓡 4) (𝓡 4) b.toFun v.proj a⟩ : TangentBundle (𝓡 4) E4) =
        ⟨r • (v.proj : E4), r • a⟩ := by
      refine (tangentMap_eq_of_eqOn_closedBall (v := ⟨(v.proj : E4), a⟩) (g := fun x => r • x) hb hp
        ((hbs.contMDiffAt (hU.mem_nhds (hUc hp))).mdifferentiableAt (by simp))
        (mdifferentiableAt_iff_differentiableAt.2 (differentiableAt_id.const_smul r))).trans ?_
      rw [tangentMap_euclidean_apply]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      exact DFunLike.congr_fun ((hasFDerivAt_id (v.proj : E4)).const_smul r).fderiv a
    rw [e, tangentMap_sphereMap_of_eq_smul b hb] at hmem
    exact ⟨r • a, by rw [real_inner_smul_left]; exact mul_pos hr ha, hmem⟩
  · rw [← tangentMap_sphereMap_of_eq_smul b hb v]
    exact h.2.2 (mem_image_of_mem _ hv)

/-- **A centred sphere crossed** along a link. -/
theorem crosses_centred {ρ : ℝ} (hρ : 0 < ρ) {M : SphereLink}
    (hc : ∀ p : sphere (0 : E4) 1, ρ • (p : E4) ∈ S.carrier ↔ p ∈ M.carrier)
    (hf : ∀ v ∈ M.tangents, ((⟨ρ • (v.proj : E4), (v.proj : E4)⟩ : TangentBundle (𝓡 4) E4),
      (⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames)
    (hn : ∀ v ∈ M.framing,
      (⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) E4) ∈ S.normal) :
    S.Crosses (Ball.affine 0 ρ hρ) M := by
  have hb : ∀ p, (Ball.affine 0 ρ hρ).toFun p = ρ • p := fun p => by simp [Ball.affine]
  have hb' := fun p (_ : p ∈ closedBall (0 : E4) 1) => hb p
  refine ⟨?_, fun v hv => ?_, ?_⟩
  · ext x
    constructor
    · rintro ⟨hx, p, rfl⟩
      refine ⟨p, (hc p).1 ?_, rfl⟩
      rwa [← hb]
    · rintro ⟨p, hp, rfl⟩
      refine ⟨?_, mem_range_self p⟩
      show (Ball.affine 0 ρ hρ).toFun p ∈ S.carrier
      rw [hb]
      exact (hc p).2 hp
  · have hd : HasFDerivAt (Ball.affine 0 ρ hρ).toFun (ρ • ContinuousLinearMap.id ℝ E4)
        (v.proj : E4) :=
      ((hasFDerivAt_id (v.proj : E4)).const_smul ρ).congr_of_eventuallyEq
        (Filter.Eventually.of_forall hb)
    refine ⟨ρ⁻¹ • (v.proj : E4), ?_, ?_⟩
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.1 v.proj.2]
      simpa using hρ
    · rw [tangentMap_sphereMap_of_eq_smul _ hb', hb]
      rw [mfderiv_eq_fderiv, hd.fderiv]
      have he : (ρ • ContinuousLinearMap.id ℝ E4) (ρ⁻¹ • (v.proj : E4)) = (v.proj : E4) :=
        smul_inv_smul₀ hρ.ne' (v.proj : E4)
      exact Eq.subst (motive := fun z : E4 => ((⟨ρ • (v.proj : E4), z⟩ : TangentBundle (𝓡 4) E4),
        (⟨ρ • (v.proj : E4), ρ • sphereVec v⟩ : TangentBundle (𝓡 4) E4)) ∈ S.frames) he.symm
        (hf v hv)
  · rintro _ ⟨v, hv, rfl⟩
    rw [tangentMap_sphereMap_of_eq_smul _ hb']
    exact hn v hv

end Surface

end Lasagna

end
