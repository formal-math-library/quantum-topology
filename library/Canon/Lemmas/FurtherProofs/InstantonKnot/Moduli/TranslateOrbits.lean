/-
Charts of the space of orbits from sums with one solution.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Invariance.Translates
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.OrbitChart

/-!
# Translates parametrise orbits

Let the solutions near a solution `z` be the sums of `z` and of the zeros of a map `Ψ`, and let the
derivative of `Ψ` at `0` be onto with a kernel of finite dimension.  The zeros are a manifold with
this kernel as its tangent space, and their sums with `z` parametrise the orbits near `z`.

## Main results

* `FurtherProofs.InstantonKnot.exists_contDiffAt_zeros`: the zeros near a regular zero.
* `FurtherProofs.InstantonKnot.isOrbitChart_of_translates`: translates by zeros as a
  parametrisation of orbits, on a given domain.
* `FurtherProofs.InstantonKnot.exists_isOrbitChart_ball`: the same on a ball.
* `FurtherProofs.InstantonKnot.exists_isOrbitChart_of_zeros`: the same for a given parametrisation
  of the zeros.
* `FurtherProofs.InstantonKnot.exists_isOrbitChart`: the parametrisation near a solution.
-/

open Set Filter Topology Module Metric
open scoped ENNReal NNReal

namespace FurtherProofs.InstantonKnot

variable {X F : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- **The zeros near a regular zero** have a parametrisation with a linear inverse. -/
theorem exists_contDiffAt_zeros {k : ℕ} {Ψ : X → F} (hΨ : ContDiffAt ℝ 1 Ψ 0) (h0 : Ψ 0 = 0)
    (honto : Function.Surjective (fderiv ℝ Ψ 0)) [FiniteDimensional ℝ (fderiv ℝ Ψ 0).ker]
    (hk : finrank ℝ (fderiv ℝ Ψ 0).ker = k) :
    ∃ (θ : EuclideanSpace ℝ (Fin k) → X) (P : X →L[ℝ] EuclideanSpace ℝ (Fin k)), θ 0 = 0 ∧
      (∀ᶠ s in 𝓝 0, ContDiffAt ℝ 1 θ s ∧ Ψ (θ s) = 0 ∧ P (θ s) = s) ∧
        ∀ᶠ x in 𝓝 0, Ψ x = 0 → θ (P x) = x := by
  obtain ⟨p, hp⟩ := Submodule.ClosedComplemented.of_finiteDimensional (fderiv ℝ Ψ 0).ker
  obtain ⟨e⟩ : Nonempty (EuclideanSpace ℝ (Fin k) ≃L[ℝ] (fderiv ℝ Ψ 0).ker) :=
    FiniteDimensional.nonempty_continuousLinearEquiv_of_finrank_eq (by simp [hk])
  set P := (e.symm : (fderiv ℝ Ψ 0).ker →L[ℝ] EuclideanSpace ℝ (Fin k)) ∘L p
  let Θ (x : X) : F × EuclideanSpace ℝ (Fin k) := (Ψ x, P x)
  have hbij : Function.Bijective ((fderiv ℝ Ψ 0).prod P) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun ⟨y, s⟩ => ?_⟩
    · have h1 : (⟨x, congrArg Prod.fst hx⟩ : (fderiv ℝ Ψ 0).ker) = 0 := by
        rw [← hp ⟨x, congrArg Prod.fst hx⟩]
        exact e.symm.map_eq_zero_iff.1 (congrArg Prod.snd hx)
      exact congrArg Subtype.val h1
    · obtain ⟨x, rfl⟩ := honto y
      have h1 (v : (fderiv ℝ Ψ 0).ker) : fderiv ℝ Ψ 0 v = 0 := v.2
      refine ⟨x - p x + e s, Prod.ext ?_ ?_⟩
      · show fderiv ℝ Ψ 0 (x - p x + e s) = _
        rw [map_add, map_sub, h1, h1, sub_zero, add_zero]
      · show e.symm (p (x - p x + e s)) = s
        rw [map_add, map_sub, hp, hp, sub_self, zero_add, e.symm_apply_apply]
  let A := ContinuousLinearEquiv.ofBijective ((fderiv ℝ Ψ 0).prod P)
    (LinearMap.ker_eq_bot.2 hbij.1) (LinearMap.range_eq_top.2 hbij.2)
  have hΘ : ContDiffAt ℝ 1 Θ 0 := hΨ.prodMk P.contDiff.contDiffAt
  have hA : HasFDerivAt Θ (A : X →L[ℝ] F × EuclideanSpace ℝ (Fin k)) 0 :=
    ((hΨ.differentiableAt one_ne_zero).hasFDerivAt).prodMk P.hasFDerivAt
  set φ := hΘ.toOpenPartialHomeomorph Θ hA one_ne_zero
  have hφ0 : 0 ∈ φ.source := hΘ.mem_toOpenPartialHomeomorph_source hA one_ne_zero
  have hΘ0 : Θ 0 = 0 := Prod.ext h0 (map_zero P)
  have h1 : Continuous fun s : EuclideanSpace ℝ (Fin k) => ((0 : F), s) := by fun_prop
  refine ⟨fun s => φ.symm (0, s), P, ?_, ?_, ?_⟩
  · have h := φ.left_inv hφ0
    rwa [show φ 0 = 0 from hΘ0] at h
  · have h2 : ∀ᶠ q in 𝓝 (0 : F × EuclideanSpace ℝ (Fin k)), ContDiffAt ℝ 1 φ.symm q ∧
        q ∈ φ.target := by
      have h3 := hΘ.to_localInverse hA one_ne_zero
      have h4 := φ.open_target.mem_nhds (φ.map_source hφ0)
      rw [hΘ0] at h3
      rw [show φ 0 = 0 from hΘ0] at h4
      exact (h3.eventually (by simp)).and h4
    filter_upwards [(h1.tendsto' 0 0 rfl).eventually h2] with s hs
    have h3 : Θ (φ.symm (0, s)) = (0, s) := φ.right_inv hs.2
    exact ⟨hs.1.comp s (contDiff_const.prodMk contDiff_id).contDiffAt, congrArg Prod.fst h3,
      congrArg Prod.snd h3⟩
  · filter_upwards [φ.open_source.mem_nhds hφ0] with x hx hx0
    rw [← hx0]
    exact φ.left_inv hx

variable {G S : Type*} [Group G] [MulAction G S] [PseudoEMetricSpace S] [IsIsometricSMul G S]
  {k : ℕ} {ω : S → S → EuclideanSpace ℝ (Fin k)} {t : S → X → S → Prop} {Ψ : S → X → F}
  {U : S → Set X}

omit [CompleteSpace X] [CompleteSpace F] in
/-- **Translates by zeros parametrise orbits** where they absorb them. -/
theorem isOrbitChart_of_translates (hchart : ∀ z, IsTranslateChart G (t z) z (Ψ z) (U z))
    (ht0 : ∀ z, t z 0 z) (ht : ∀ z x y y', t z x y → t z x y' → ∃ g : G, g • y = y') {z : S}
    {θ : EuclideanSpace ℝ (Fin k) → X} {γ : EuclideanSpace ℝ (Fin k) → S}
    {K V : Set (EuclideanSpace ℝ (Fin k))} (hK : IsCompact K) (hV : IsOpen V) (hVK : V ⊆ K)
    (hθ : ContinuousOn θ K) (hθi : InjOn θ K)
    (hγ : ∀ s ∈ K, θ s ∈ U z ∧ Ψ z (θ s) = 0 ∧ t z (θ s) (γ s))
    (hnear : ∀ s ∈ V, ∀ᶠ y in 𝓝 (γ s), ∃ u ∈ K, ∃ g : G, t z (θ u) (g • y))
    (hθV : ContDiffOn ℝ 1 θ V) (hω : ∀ s ∈ V, ∃ q : X → X →L[ℝ] EuclideanSpace ℝ (Fin k),
      ContinuousWithinAt q {x | Ψ z x = 0} (θ s) ∧ (q (θ s) ∘L fderiv ℝ θ s).det ≠ 0 ∧
        ∀ᶠ x in 𝓝 (θ s), Ψ z x = 0 → ∀ y, t z x y → ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
          ∀ᶠ x' in 𝓝 x, ∀ y', t z x' y' → ω y y' = R (q x (x' - x))) :
    IsOrbitChart G edist ω V γ := by
  obtain ⟨C, hC⟩ := (hchart z).edist_le
  have hdist {s u : EuclideanSpace ℝ (Fin k)} (hs : s ∈ K) (hu : u ∈ K) {y : S}
      (hy : t z (θ u) y) : edist y (γ s) ≤ C * edist (θ u) (θ s) :=
    hC _ (hγ u hu).1 _ (hγ s hs).1 _ _ hy (hγ s hs).2.2
  have hinj {s u : EuclideanSpace ℝ (Fin k)} (hs : s ∈ K) (hu : u ∈ K)
      (h : ∃ g : G, g • γ s = γ u) : s = u := by
    obtain ⟨g, hg⟩ := h
    exact hθi hs hu ((hchart z).eq_of_smul _ (hγ s hs).1 _ (hγ u hu).1 (hγ s hs).2.1 (hγ u hu).2.1
      g _ (hγ s hs).2.2 (hg ▸ (hγ u hu).2.2))
  have hd {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V) : ContDiffAt ℝ 1 θ s :=
    hθV.contDiffAt (hV.mem_nhds hs)
  have hder {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ V) :
      ∃ q : X → X →L[ℝ] EuclideanSpace ℝ (Fin k), ContinuousWithinAt q {x | Ψ z x = 0} (θ s) ∧
        (q (θ s) ∘L fderiv ℝ θ s).det ≠ 0 ∧ ∀ᶠ u in 𝓝 s,
          ∃ L : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k),
            HasFDerivAt (fun v => ω (γ u) (γ v)) L u ∧
              |L.det| = |(q (θ u) ∘L fderiv ℝ θ u).det| := by
    obtain ⟨q, hq, hdet, hR⟩ := hω s hs
    refine ⟨q, hq, hdet, ?_⟩
    filter_upwards [hV.mem_nhds hs, (hd hs).continuousAt.eventually hR] with u hu hu'
    obtain ⟨R, hR⟩ := hu' (hγ u (hVK hu)).2.1 _ (hγ u (hVK hu)).2.2
    have h1 := ((hd hu).differentiableAt one_ne_zero).hasFDerivAt.sub_const (θ u)
    refine ⟨_, (R.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.comp u
      ((q (θ u)).hasFDerivAt.comp u h1)).congr_of_eventuallyEq ?_, ?_⟩
    · filter_upwards [hV.mem_nhds hu, (hd hu).continuousAt.eventually hR] with v hv hv'
        using hv' _ (hγ v (hVK hv)).2.2
    · have h2 (A B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
        (A ∘L B).det = A.det * B.det := LinearMap.det_comp _ _
      have h3 : |R.toContinuousLinearEquiv.toContinuousLinearMap.det| = 1 :=
        (LinearMap.normDet_eq_abs_det _).symm.trans R.toLinearIsometry.normDet_eq_one
      rw [h2, abs_mul, h3, one_mul]
  refine ⟨hV, fun s hs => ?_, fun s hs u hu h => hinj (hVK hs) (hVK hu) h, fun s hs N' hN' => ?_,
    fun s hs => ?_, fun s hs => ?_, fun s hs => ?_⟩
  · have h1 : Tendsto (fun u => C * edist (θ u) (θ s)) (𝓝[V] s) (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := C) (tendsto_iff_edist_tendsto_0.1
        (hθ.mono hVK s hs)) (.inr ENNReal.coe_ne_top)
      rwa [mul_zero] at h2
    refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds h1 (.of_forall fun _ => zero_le) ?_)
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact hdist (hVK hs) (hVK hu) (hγ u (hVK hu)).2.2
  · by_contra hcon
    have := frequently_iff_neBot.1 (not_eventually.1 hcon)
    obtain ⟨l, hl⟩ := Ultrafilter.exists_le
      (𝓝 (γ s) ⊓ 𝓟 {y | ¬∃ t ∈ N', ∃ g : G, g • γ t = y})
    have hl1 : (l : Filter S) ≤ 𝓝 (γ s) := hl.trans inf_le_left
    have hbad := hl.trans inf_le_right
    have : ∀ y, ∃ (u : EuclideanSpace ℝ (Fin k)) (g : G), (∃ u ∈ K, ∃ g : G,
        t z (θ u) (g • y)) → u ∈ K ∧ t z (θ u) (g • y) := fun y => by
      by_cases h : ∃ u ∈ K, ∃ g : G, t z (θ u) (g • y)
      · obtain ⟨u, hu, g, hg⟩ := h
        exact ⟨u, g, fun _ => ⟨hu, hg⟩⟩
      · exact ⟨0, 1, fun h' => (h h').elim⟩
    choose u g hug using this
    have hy : ∀ᶠ y in l, u y ∈ K ∧ t z (θ (u y)) (g y • y) :=
      hl1 ((hnear s hs).mono fun y => hug y)
    obtain ⟨s', hs', hu⟩ := hK.ultrafilter_le_nhds (l.map u)
      (le_principal_iff.2 (hy.mono fun y hy => hy.1))
    replace hu : Tendsto u l (𝓝 s') := hu
    -- the transforms of the limit are near the solution at another parameter
    have h2 : Tendsto (fun y => g y • γ s) l (𝓝 (γ s')) := by
      have h3 : Tendsto (fun y => edist y (γ s) + C * edist (θ (u y)) (θ s')) l (𝓝 0) := by
        have h4 := ENNReal.Tendsto.const_mul (a := C) (tendsto_iff_edist_tendsto_0.1
          ((hθ s' hs').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hu, hy.mono fun y hy => hy.1⟩)))
          (.inr ENNReal.coe_ne_top)
        have h5 := (tendsto_iff_edist_tendsto_0.1 (tendsto_id.mono_left hl1)).add h4
        rwa [mul_zero, add_zero] at h5
      refine tendsto_iff_edist_tendsto_0.2 (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds h3 (.of_forall fun _ => zero_le) (hy.mono fun y hy => ?_))
      refine (edist_triangle _ (g y • y) _).trans (add_le_add ?_ (hdist hs' hy.1 hy.2))
      rw [edist_smul_left, edist_comm]
    obtain ⟨a, ha⟩ : ∃ a : G, a • γ s = γ s' := by
      have h3 {N'} (hN' : N' ∈ 𝓝 (0 : X)) : ∃ x ∈ N', Ψ (γ s') x = 0 ∧
          ∃ a : G, t (γ s') x (a • γ s) := by
        obtain ⟨y, x, hx, hx0, a, ha⟩ := (h2.eventually ((hchart _).eventually_exists _ hN')).exists
        exact ⟨x, hx, hx0, a * g y, by rwa [mul_smul]⟩
      have hU := (hchart (γ s')).isOpen.mem_nhds (hchart (γ s')).zero_mem
      obtain ⟨x, hx, hx0, a, ha⟩ := h3 hU
      have h4 : x = 0 := by
        by_contra h
        obtain ⟨x', hx', hx0', b, hb⟩ := h3 (inter_mem hU (isOpen_ne.mem_nhds (Ne.symm h)))
        exact hx'.2 ((hchart _).eq_of_smul x' hx'.1 x hx hx0' hx0 (a * b⁻¹) _ hb (by
          rwa [mul_smul, inv_smul_smul]))
      subst h4
      obtain ⟨b, hb⟩ := ht _ _ _ _ ha (ht0 _)
      exact ⟨b * a, by rw [mul_smul, hb]⟩
    obtain rfl := hinj (hVK hs) hs' ⟨a, ha⟩
    obtain ⟨y, hyN, hy, hyb⟩ := ((hu.eventually hN').and (hy.and (le_principal_iff.1 hbad))).exists
    obtain ⟨b, hb⟩ := ht z _ _ _ (hγ _ hy.1).2.2 hy.2
    exact hyb ⟨u y, hyN, (g y)⁻¹ * b, by rw [mul_smul, hb, inv_smul_smul]⟩
  · obtain ⟨B, N', hN', hB⟩ := (hd hs).exists_lipschitzOnWith
    refine ⟨C * B, ?_⟩
    filter_upwards [hN', hV.mem_nhds hs] with u hu hu'
    rw [ENNReal.coe_mul, mul_assoc]
    exact (hdist (hVK hs) (hVK hu') (hγ u (hVK hu')).2.2).trans
      (mul_le_mul_right (hB hu (mem_of_mem_nhds hN')) _)
  · obtain ⟨q, -, hdet, h⟩ := hder hs
    obtain ⟨L, hL, hL'⟩ := h.self_of_nhds
    have h1 : L.det ≠ 0 := by
      rw [← abs_ne_zero, hL', abs_ne_zero]
      exact hdet
    exact ⟨L.toContinuousLinearEquivOfDetNeZero h1, by
      rwa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]⟩
  · obtain ⟨q, hq, -, h⟩ := hder hs
    have h1 : ContinuousAt (fun u => |(q (θ u) ∘L fderiv ℝ θ u).det|) s := by
      refine continuous_abs.continuousAt.comp (ContinuousLinearMap.continuous_det.continuousAt.comp
        (ContinuousAt.clm_comp ?_ ((hd hs).fderiv_right (m := 0) (by simp)).continuousAt))
      exact hq.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨(hd hs).continuousAt,
        (hV.eventually_mem hs).mono fun u hu => (hγ u (hVK hu)).2.1⟩)
    refine (h1.congr (h.mono fun u ⟨L, hL, hL'⟩ => ?_)).continuousWithinAt
    rw [orbitDensity, hL.fderiv, hL']

omit [CompleteSpace X] [CompleteSpace F] in
/-- **Translates parametrise the orbits** on a given ball. -/
theorem exists_isOrbitChart_ball (hchart : ∀ z, IsTranslateChart G (t z) z (Ψ z) (U z))
    (ht0 : ∀ z, t z 0 z) (ht : ∀ z x y y', t z x y → t z x y' → ∃ g : G, g • y = y') {z : S}
    {θ : EuclideanSpace ℝ (Fin k) → X} {r r' : ℝ} {δ : ℝ≥0∞} (hr : r' ≤ r)
    (hθ0 : θ 0 = 0) (hinj : InjOn θ (closedBall 0 r))
    (hθ : ∀ s ∈ closedBall 0 r, ContDiffAt ℝ 1 θ s ∧ Ψ z (θ s) = 0 ∧ θ s ∈ U z)
    (hcov : ∀ y, edist y z < δ → ∃ u ∈ closedBall 0 r, ∃ g : G, t z (θ u) (g • y))
    (hδ : ∀ s ∈ ball 0 r', ∀ y, t z (θ s) y → edist y z < δ)
    (hω : ∀ s ∈ ball 0 r', ∃ q : X → X →L[ℝ] EuclideanSpace ℝ (Fin k),
      ContinuousWithinAt q {x | Ψ z x = 0} (θ s) ∧ (q (θ s) ∘L fderiv ℝ θ s).det ≠ 0 ∧
        ∀ᶠ x in 𝓝 (θ s), Ψ z x = 0 → ∀ y, t z x y → ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
          ∀ᶠ x' in 𝓝 x, ∀ y', t z x' y' → ω y y' = R (q x (x' - x))) :
    ∃ γ : EuclideanSpace ℝ (Fin k) → S, γ 0 = z ∧ (∀ s ∈ closedBall 0 r, t z (θ s) (γ s)) ∧
      IsOrbitChart G edist ω (ball 0 r') γ := by
  classical
  let γ (s : EuclideanSpace ℝ (Fin k)) : S :=
    if θ s = 0 then z else if h : ∃ y, t z (θ s) y then h.choose else z
  have hγ {s} (hs : s ∈ closedBall 0 r) : t z (θ s) (γ s) := by
    by_cases h1 : θ s = 0
    · rw [show γ s = z from if_pos h1, h1]
      exact ht0 z
    · have h2 := (hchart z).exists_of_eq_zero _ (hθ s hs).2.2 (hθ s hs).2.1
      rw [show γ s = h2.choose from (if_neg h1).trans (dif_pos h2)]
      exact h2.choose_spec
  have hV : ball (0 : EuclideanSpace ℝ (Fin k)) r' ⊆ closedBall 0 r :=
    (ball_subset_ball hr).trans ball_subset_closedBall
  exact ⟨γ, if_pos hθ0, fun s hs => hγ hs, isOrbitChart_of_translates hchart ht0 ht
    (isCompact_closedBall 0 r) isOpen_ball hV
    (fun s hs => (hθ s hs).1.continuousAt.continuousWithinAt) hinj
    (fun s hs => ⟨(hθ s hs).2.2, (hθ s hs).2.1, hγ hs⟩)
    (fun s hs => Filter.mem_of_superset (isOpen_eball.mem_nhds (hδ s hs _ (hγ (hV hs)))) hcov)
    (fun s hs => (hθ s (hV hs)).1.contDiffWithinAt) hω⟩

omit [CompleteSpace X] [CompleteSpace F] in
/-- **Translates parametrise the orbits near a solution** if the zeros near `0` have the
parametrisation `θ`. -/
theorem exists_isOrbitChart_of_zeros (hchart : ∀ z, IsTranslateChart G (t z) z (Ψ z) (U z))
    (ht0 : ∀ z, t z 0 z) (ht : ∀ z x y y', t z x y → t z x y' → ∃ g : G, g • y = y') {z : S}
    {θ : EuclideanSpace ℝ (Fin k) → X} (hθ0 : θ 0 = 0)
    (hθ : ∀ᶠ s in 𝓝 0, ContDiffAt ℝ 1 θ s ∧ Ψ z (θ s) = 0) (hinj : ∃ N ∈ 𝓝 0, InjOn θ N)
    (hder : Function.Injective (fderiv ℝ θ 0))
    (himage : ∀ N ∈ 𝓝 0, ∀ᶠ x in 𝓝 0, Ψ z x = 0 → x ∈ θ '' N)
    (hω : ∃ N ∈ 𝓝 (0 : X), ∃ q : X → X →L[ℝ] EuclideanSpace ℝ (Fin k),
      ContinuousOn q (N ∩ {x | Ψ z x = 0}) ∧ (∀ v, fderiv ℝ (Ψ z) 0 v = 0 → q 0 v = 0 → v = 0) ∧
        ∀ x ∈ N, Ψ z x = 0 → ∀ y, t z x y → ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
          ∀ x' ∈ N, ∀ y', t z x' y' → ω y y' = R (q x (x' - x))) :
    ∃ r > 0, ∃ γ : EuclideanSpace ℝ (Fin k) → S, γ 0 = z ∧ (∀ s ∈ ball 0 r, t z (θ s) (γ s)) ∧
      IsOrbitChart G edist ω (ball 0 r) γ := by
  have hΨ := (hchart z).contDiffOn.contDiffAt ((hchart z).isOpen.mem_nhds (hchart z).zero_mem)
  obtain ⟨N, hN, q, hq, hq0, hωq⟩ := hω
  obtain ⟨N', hN', hinj⟩ := hinj
  -- the parameters at which all is well
  have hgood : ∀ᶠ s in 𝓝 0, (ContDiffAt ℝ 1 θ s ∧ Ψ z (θ s) = 0) ∧ s ∈ N' ∧
      θ s ∈ U z ∧ θ s ∈ interior N := by
    refine hθ.and (Filter.Eventually.and hN' (hθ.self_of_nhds.1.continuousAt.eventually
      (p := fun x => x ∈ U z ∧ x ∈ interior N) ?_))
    rw [hθ0]
    exact inter_mem ((hchart z).isOpen.mem_nhds (hchart z).zero_mem) (interior_mem_nhds.2 hN)
  have hA : ContinuousAt (fun s => q (θ s) ∘L fderiv ℝ θ s) 0 := by
    have h1 := hgood.self_of_nhds
    refine ContinuousAt.clm_comp ?_ (h1.1.1.fderiv_right (m := 0) (by simp)).continuousAt
    exact (hq _ ⟨interior_subset h1.2.2.2, h1.1.2⟩).tendsto.comp (tendsto_nhdsWithin_iff.2
      ⟨h1.1.1.continuousAt, hgood.mono fun u hu => ⟨interior_subset hu.2.2.2, hu.1.2⟩⟩)
  have hA0 : (q (θ 0) ∘L fderiv ℝ θ 0).det ≠ 0 := fun h => by
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
    have h1 : fderiv ℝ (Ψ z) 0 (fderiv ℝ θ 0 v) = 0 := by
      have h2 : HasFDerivAt (Ψ z) (fderiv ℝ (Ψ z) 0) (θ 0) := by
        rw [hθ0]
        exact (hΨ.differentiableAt one_ne_zero).hasFDerivAt
      exact DFunLike.congr_fun ((h2.comp 0
        (hθ.self_of_nhds.1.differentiableAt one_ne_zero).hasFDerivAt).unique
          ((hasFDerivAt_const 0 0).congr_of_eventuallyEq (hθ.mono fun s hs => hs.2))) v
    refine hv0 (hder ((hq0 _ h1 ?_).trans (map_zero _).symm))
    rw [← hθ0]
    exact hv
  obtain ⟨r, hr, hgood⟩ := nhds_basis_closedBall.mem_iff.1 hgood
  obtain ⟨δ, hδ, hcov⟩ := nhds_basis_eball.mem_iff.1
    ((hchart z).eventually_exists _ (himage _ (closedBall_mem_nhds 0 hr)))
  have hnear := hθ.self_of_nhds.1.continuousAt.eventually (by
    rw [hθ0]
    exact (hchart z).eventually_mem (ht0 z) (eball_mem_nhds z hδ))
  obtain ⟨r', hr', hV⟩ := nhds_basis_ball.mem_iff.1 (inter_mem hnear
    (hA.eventually (ContinuousLinearMap.continuous_det.continuousAt.eventually_ne hA0)))
  have hV' {s : EuclideanSpace ℝ (Fin k)} (hs : s ∈ ball 0 (min r r')) :
      s ∈ closedBall 0 r ∧ s ∈ ball 0 r' :=
    ⟨ball_subset_closedBall (ball_subset_ball (min_le_left _ _) hs),
      ball_subset_ball (min_le_right _ _) hs⟩
  obtain ⟨γ, hγ0, hγ, h⟩ := exists_isOrbitChart_ball (ω := ω) hchart ht0 ht (min_le_left r r') hθ0
    (hinj.mono fun s hs => (hgood hs).2.1)
    (fun s hs => ⟨(hgood hs).1.1, (hgood hs).1.2, (hgood hs).2.2.1⟩)
    (fun y hy => by
      obtain ⟨x, hx, hx0, g, hg⟩ := hcov hy
      obtain ⟨s, hs, rfl⟩ := hx hx0
      exact ⟨s, hs, g, hg⟩)
    (fun s hs => (hV (hV' hs).2).1) fun s hs => by
      have h1 := hgood (hV' hs).1
      refine ⟨q, ?_, (hV (hV' hs).2).2, ?_⟩
      · exact (hq _ ⟨interior_subset h1.2.2.2, h1.1.2⟩).mono_of_mem_nhdsWithin
          (inter_mem (mem_nhdsWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 h1.2.2.2))
            self_mem_nhdsWithin)
      · filter_upwards [isOpen_interior.mem_nhds h1.2.2.2] with x hx hx0 y hy
        obtain ⟨R, hR⟩ := hωq x (interior_subset hx) hx0 y hy
        exact ⟨R, Filter.mem_of_superset (isOpen_interior.mem_nhds hx) fun x' hx' =>
          hR x' (interior_subset hx')⟩
  exact ⟨_, lt_min hr hr', γ, hγ0, fun s hs => hγ s (hV' hs).1, h⟩

/-- **Translates parametrise the orbits near a regular solution.** -/
theorem exists_isOrbitChart (hchart : ∀ z, IsTranslateChart G (t z) z (Ψ z) (U z))
    (ht0 : ∀ z, t z 0 z) (ht : ∀ z x y y', t z x y → t z x y' → ∃ g : G, g • y = y')
    (honto : ∀ z, Function.Surjective (fderiv ℝ (Ψ z) 0))
    (hker : ∀ z, FiniteDimensional ℝ (fderiv ℝ (Ψ z) 0).ker ∧ finrank ℝ (fderiv ℝ (Ψ z) 0).ker = k)
    (hω : ∀ z, ∃ N ∈ 𝓝 (0 : X), ∃ q : X → X →L[ℝ] EuclideanSpace ℝ (Fin k),
      ContinuousOn q (N ∩ {x | Ψ z x = 0}) ∧ (∀ v, fderiv ℝ (Ψ z) 0 v = 0 → q 0 v = 0 → v = 0) ∧
        ∀ x ∈ N, Ψ z x = 0 → ∀ y, t z x y → ∃ R : EuclideanSpace ℝ (Fin k) ≃ₗᵢ[ℝ] _,
          ∀ x' ∈ N, ∀ y', t z x' y' → ω y y' = R (q x (x' - x))) (z : S) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin k))) (γ : EuclideanSpace ℝ (Fin k) → S),
      IsOrbitChart G edist ω V γ ∧ ∃ s ∈ V, γ s = z := by
  have hΨ0 : ContDiffAt ℝ 1 (Ψ z) 0 ∧ Ψ z 0 = 0 := by
    have h := (hchart z).contDiffOn.contDiffAt ((hchart z).isOpen.mem_nhds (hchart z).zero_mem)
    refine ⟨h, ?_⟩
    by_contra h0
    obtain ⟨x, hx, hx0, -⟩ := ((hchart z).eventually_exists _
      (h.continuousAt.eventually_ne h0)).self_of_nhds
    exact hx hx0
  have := (hker z).1
  obtain ⟨θ, P, hθ0, hθ, hθP⟩ := exists_contDiffAt_zeros hΨ0.1 hΨ0.2 (honto z) (hker z).2
  have hder : Function.Injective (fderiv ℝ θ 0) := by
    have hd := (hθ.self_of_nhds.1.differentiableAt one_ne_zero).hasFDerivAt
    refine Function.Injective.of_comp (f := P) ?_
    rw [← ContinuousLinearMap.coe_comp, (P.hasFDerivAt.comp 0 hd).unique
      ((hasFDerivAt_id 0).congr_of_eventuallyEq (hθ.mono fun s hs => hs.2.2))]
    exact Function.injective_id
  obtain ⟨r, hr, γ, hγ0, -, hγ⟩ := exists_isOrbitChart_of_zeros hchart ht0 ht hθ0
    (hθ.mono fun s hs => ⟨hs.1, hs.2.1⟩)
    ⟨_, hθ, fun s hs u hu h => by rw [← hs.2.2, h, hu.2.2]⟩ hder (fun N hN => by
      filter_upwards [hθP, (P.continuous.tendsto' 0 0 (map_zero P)).eventually hN] with x hx hN hx0
      exact ⟨P x, hN, hx hx0⟩) (hω z)
  exact ⟨_, γ, hγ, 0, mem_ball_self hr, hγ0⟩

end FurtherProofs.InstantonKnot
