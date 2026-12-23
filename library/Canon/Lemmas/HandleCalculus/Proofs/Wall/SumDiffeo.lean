/-
Diffeomorphisms of a connected sum from those of a summand.
-/
import Canon.Bordism.ProjectivePlaneStable.Proofs.Neck
import Canon.Bordism.StablyDiffeomorphic.Proofs.DiscTheorem
import Canon.Lemmas.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.HandleCalculus.Proofs.Wall.HomologyTubes
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumForm
import Canon.Lemmas.Manifold.BallNormalise

/-!
# Diffeomorphisms of sums

A positive diffeomorphism of a summand which fixes the centre of the sum is homotopic to one
which fixes the ball of the sum, and so gives a diffeomorphism of the sum, the identity on the
other summand.

## Main results

* `HandleCalculus.Wall.exists_homotopic_eqOn_ball`: fixing a ball.
* `HandleCalculus.Wall.exists_sumDiffeo`: the diffeomorphism of the sum and its action.
-/

open Set Function Filter Topology Metric Manifold BordismB
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace HandleCalculus.Wall

/-- Four-dimensional Euclidean space. -/
private abbrev R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- A smooth map which embeds a neighbourhood of the closed unit ball agrees there with a
diffeomorphism with compact support. -/
private theorem exists_supportedDiffeo {f : R4 → R4} {W : Set R4} (hW : IsOpen W)
    (hDW : closedBall (0 : R4) 1 ⊆ W) (hf : ContDiffOn ℝ ∞ f W) (hinj : InjOn f W)
    (hbij : ∀ x ∈ W, Bijective (fderiv ℝ f x)) (hdet : 0 < (fderiv ℝ f 0).det) :
    ∃ (G : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4) (C : Set R4), IsCompact C ∧ (∀ x ∉ C, G x = x) ∧
      ∀ x ∈ closedBall (0 : R4) 1, G x = f x := by
  obtain ⟨Θ, hΘ, hag⟩ := exists_supportedFamily_eqOn_ball hW hDW hf hinj hbij hdet
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  obtain ⟨C, hC, -, hCfix⟩ := hΘ.2.2.2
  exact ⟨{ toEquiv := ⟨Θ 1, Θ' 1, fun x => (hinv 1 x).1, fun x => (hinv 1 x).2⟩
           contMDiff_toFun := contMDiff_iff_contDiff.2 (hΘ.contDiff 1)
           contMDiff_invFun := contMDiff_iff_contDiff.2 (hΘ'.contDiff 1) },
    C, hC, hCfix 1, fun x hx => hag.self_of_nhdsSet x hx⟩

/-- A multiplication by a positive number agrees on the unit ball with a diffeomorphism with
compact support. -/
private theorem exists_supportedScaling {c : ℝ} (hc : 0 < c) :
    ∃ (G : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4) (C : Set R4), IsCompact C ∧ (∀ x ∉ C, G x = x) ∧
      ∀ x ∈ closedBall (0 : R4) 1, G x = c • x := by
  have hd : ∀ x : R4, fderiv ℝ (fun x : R4 => c • x) x = c • ContinuousLinearMap.id ℝ R4 :=
    fun x => ((hasFDerivAt_id x).const_smul c).fderiv
  refine exists_supportedDiffeo isOpen_univ (subset_univ _) (by fun_prop)
    (smul_right_injective R4 hc.ne').injOn (fun x _ => ?_) ?_
  · rw [hd]
    exact ⟨smul_right_injective R4 hc.ne', fun y => ⟨c⁻¹ • y, by simp [smul_smul, hc.ne']⟩⟩
  · rw [hd]
    show 0 < LinearMap.det (c • LinearMap.id : R4 →ₗ[ℝ] R4)
    rw [LinearMap.det_smul, LinearMap.det_id, mul_one]
    positivity

variable {S : ClosedFour} {i : R4 → S.carrier}

/-- A diffeomorphism with compact support in a ball extends to one homotopic to the identity. -/
private theorem exists_extend_homotopic (hi : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i)
    (hinj : Injective i) (G : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4) {C : Set R4} (hC : IsCompact C)
    (hGC : ∀ x ∉ C, G x = x) :
    ∃ g : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier, S.orientation.Preserves S.orientation g ∧
      (∀ v, g (i v) = i (G v)) ∧
      ContinuousMap.Homotopic (⟨g, g.continuous⟩ : C(S.carrier, S.carrier))
        (ContinuousMap.id S.carrier) := by
  obtain ⟨g, hgo, hgi, hgout⟩ := exists_diffeomorph_extend_ball hi hinj G hC hGC
  refine ⟨g, hgo _, hgi, ?_⟩
  have hemb : IsOpenEmbedding i :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hi.contMDiff.continuous hinj hi.isOpenMap
  let A : I × R4 → S.carrier := fun q => i ((1 - (q.1 : ℝ)) • G q.2 + (q.1 : ℝ) • q.2)
  let H : I × S.carrier → S.carrier := Function.extend (Prod.map id i) A Prod.snd
  have hin : ∀ q : I × R4, H (q.1, i q.2) = A q :=
    fun q => (injective_id.prodMap hinj).extend_apply _ _ q
  have hout : ∀ y : I × S.carrier, y.2 ∉ i '' C → H y = y.2 := by
    rintro ⟨s, y⟩ hy
    by_cases hr : y ∈ range i
    · obtain ⟨v, rfl⟩ := hr
      rw [hin (s, v)]
      show i _ = i v
      rw [hGC v fun h => hy ⟨v, h, rfl⟩, ← add_smul, sub_add_cancel, one_smul]
    · exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hr ⟨q.2, congrArg Prod.snd hq⟩
  have hH : Continuous H := continuous_iff_continuousAt.2 fun y => by
    by_cases hy : y.2 ∈ range i
    · obtain ⟨v, hv⟩ := hy
      obtain ⟨s, x⟩ := y
      obtain rfl : i v = x := hv
      refine ((IsOpenEmbedding.id.prodMap hemb).continuousAt_iff
        (x := (s, v))).1 ?_
      rw [show H ∘ Prod.map id i = A from funext hin]
      exact (hi.contMDiff.continuous.comp (by
        have := G.continuous
        fun_prop)).continuousAt
    · refine (continuousAt_snd (p := y)).congr (eventually_of_mem
        ((((hC.image hemb.continuous).isClosed.isOpen_compl).preimage continuous_snd).mem_nhds
          fun h => hy (image_subset_range _ _ h)) fun z hz => (hout z hz).symm)
  refine ⟨⟨⟨H, hH⟩, fun x => ?_, fun x => ?_⟩⟩
  · by_cases hx : x ∈ range i
    · obtain ⟨v, rfl⟩ := hx
      show H (0, i v) = g (i v)
      rw [hin (0, v), hgi]
      show i ((1 - ((0 : I) : ℝ)) • G v + ((0 : I) : ℝ) • v) = _
      rw [Set.Icc.coe_zero, sub_zero, one_smul, zero_smul, add_zero]
    · exact (hout (0, x) fun h => hx (image_subset_range _ _ h)).trans
        (hgout x fun h => hx (image_subset_range _ _ h)).symm
  · by_cases hx : x ∈ range i
    · obtain ⟨v, rfl⟩ := hx
      show H (1, i v) = i v
      rw [hin (1, v)]
      simp [A]
    · exact hout (1, x) fun h => hx (image_subset_range _ _ h)

/-- **Fixing a ball.**  A positive diffeomorphism which fixes the centre of a ball is homotopic to
one which fixes the ball of radius two pointwise. -/
theorem exists_homotopic_eqOn_ball (hi : IsLocalDiffeomorph 𝓘(ℝ, R4) (𝓡∂ 4) ∞ i)
    (hinj : Injective i) (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier)
    (hψ : S.orientation.Preserves S.orientation ψ) (h0 : ψ (i 0) = i 0) :
    ∃ ψ' : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier, S.orientation.Preserves S.orientation ψ' ∧
      (∀ v ∈ ball (0 : R4) 2, ψ' (i v) = i v) ∧
      ContinuousMap.Homotopic (⟨ψ', ψ'.continuous⟩ : C(S.carrier, S.carrier))
        ⟨ψ, ψ.continuous⟩ := by
  obtain ⟨og, hog⟩ : ∃ og : Manifold.Orientation (𝓡∂ 4) S.carrier,
      (og = S.orientation ∨ og = -S.orientation) ∧
        (Manifold.Orientation.euclidean 4).Preserves og i := by
    rcases Manifold.Orientation.preservesAt_or_neg (Manifold.Orientation.euclidean 4)
      S.orientation ((hi 0).mfderivToContinuousLinearEquiv (by simp)).bijective with h | h
    exacts [⟨_, Or.inl rfl, Manifold.Orientation.preserves_of_connected hi h⟩,
      ⟨_, Or.inr rfl, Manifold.Orientation.preserves_of_connected hi h⟩]
  have hψg : og.Preserves og ψ := by
    rcases hog.1 with rfl | rfl
    exacts [hψ, Manifold.Orientation.preserves_neg_neg_iff.2 hψ]
  -- the map read in the ball, near the centre
  let hloc := hi 0
  let U : Set R4 := (ψ ∘ i) ⁻¹' hloc.localInverse.source
  let j : R4 → R4 := hloc.localInverse ∘ ψ ∘ i
  have hUo : IsOpen U :=
    hloc.localInverse.open_source.preimage (ψ.continuous.comp hi.contMDiff.continuous)
  have h0U : (0 : R4) ∈ U := by
    show ψ (i 0) ∈ hloc.localInverse.source
    rw [h0]
    exact hloc.localInverse_mem_source
  have hj : ∀ v ∈ U, i (j v) = ψ (i v) := fun v hv => hloc.localInverse_right_inv hv
  have hjs : ContDiffOn ℝ ∞ j U :=
    contMDiffOn_iff_contDiffOn.1 (hloc.contmdiffOn_localInverse.comp
      (ψ.contMDiff.comp hi.contMDiff).contMDiffOn fun v hv => hv)
  have hjd : ∀ v ∈ U, Bijective (fderiv ℝ j v) := fun v hv => by
    have hev : i ∘ j =ᶠ[𝓝 v] ψ ∘ i := eventually_of_mem (hUo.mem_nhds hv) hj
    have h2 : IsLocalDiffeomorphAt 𝓘(ℝ, R4) (𝓡∂ 4) ∞ (ψ ∘ i) v :=
      IsLocalDiffeomorphAt.comp _ _ (hi v) (ψ.isLocalDiffeomorph _)
    have h3 := Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h2 hev.symm
    have hd : MDifferentiableAt 𝓘(ℝ, R4) 𝓘(ℝ, R4) j v :=
      ((hjs.contDiffAt (hUo.mem_nhds hv)).differentiableAt (by simp)).mdifferentiableAt
    have hcomp := mfderiv_comp v ((hi (j v)).contMDiffAt.mdifferentiableAt (by simp)) hd
    have hb : Bijective ((mfderiv 𝓘(ℝ, R4) (𝓡∂ 4) i (j v)).comp (mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, R4) j v)) :=
      hcomp ▸ (h3.mfderivToContinuousLinearEquiv (by simp)).bijective
    rw [← mfderiv_eq_fderiv]
    exact (((hi (j v)).mfderivToContinuousLinearEquiv (by simp)).bijective.of_comp_iff'
      (mfderiv 𝓘(ℝ, R4) 𝓘(ℝ, R4) j v)).1 hb
  have hjinj : InjOn j U := fun v hv w hw h =>
    hinj (ψ.injective ((hj v hv).symm.trans ((congrArg i h).trans (hj w hw))))
  have hdet : 0 < LinearMap.det (fderiv ℝ j 0).toLinearMap := by
    refine Manifold.Orientation.det_pos_of_preservesAt_euclidean ?_
    refine Manifold.Orientation.PreservesAt.of_comp_left (hog.2 (j 0)) ?_
      ((hi _).contMDiffAt.mdifferentiableAt (by simp))
      ((hjs.contDiffAt (hUo.mem_nhds h0U)).differentiableAt (by simp)).mdifferentiableAt
    exact (Manifold.Orientation.PreservesAt.comp (hψg (i 0)) (hog.2 0)
      (ψ.contMDiff.mdifferentiable (by simp) _)
      ((hi 0).contMDiffAt.mdifferentiableAt (by simp))).congr_of_eventuallyEq
        (Filter.EventuallyEq.symm (eventually_of_mem (hUo.mem_nhds h0U) hj))
  obtain ⟨δ₀, hδ₀, hδU⟩ := Metric.isOpen_iff.1 hUo 0 h0U
  let δ := min (δ₀ / 2) 1
  have hδ : 0 < δ := lt_min (by linarith) one_pos
  have hδsub : closedBall (0 : R4) 1 ⊆ (fun x => δ • x) ⁻¹' U := fun x hx => by
    refine hδU ?_
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg hδ.le]
    calc δ * ‖x‖ ≤ δ * 1 := by gcongr
      _ ≤ δ₀ / 2 := by rw [mul_one]; exact min_le_left _ _
      _ < δ₀ := by linarith
  have hs : ∀ x, HasFDerivAt (fun x : R4 => δ • x) (δ • ContinuousLinearMap.id ℝ R4) x :=
    fun x => (hasFDerivAt_id x).const_smul δ
  have hfd : ∀ x, δ • x ∈ U → fderiv ℝ (fun x => j (δ • x)) x =
      (fderiv ℝ j (δ • x)).comp (δ • ContinuousLinearMap.id ℝ R4) := fun x hx =>
    (((hjs.contDiffAt (hUo.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt.comp x
      (hs x)).fderiv
  obtain ⟨A, CA, hCA, hAout, hA⟩ := exists_supportedDiffeo
    (f := fun x => j (δ • x)) (hUo.preimage (continuous_const_smul δ)) hδsub
    (hjs.comp (contDiff_const_smul δ).contDiffOn fun x hx => hx)
    (fun x hx y hy h => smul_right_injective R4 hδ.ne' (hjinj hx hy h))
    (fun x hx => by
      rw [hfd x hx]
      exact (hjd _ hx).comp ⟨smul_right_injective R4 hδ.ne',
        fun y => ⟨δ⁻¹ • y, by simp [smul_smul, hδ.ne']⟩⟩)
    (by
      rw [hfd 0 (by simpa using h0U)]
      show 0 < LinearMap.det ((fderiv ℝ j (δ • (0 : R4))).toLinearMap ∘ₗ (δ • LinearMap.id))
      rw [LinearMap.det_comp, LinearMap.det_smul, LinearMap.det_id, mul_one, smul_zero]
      positivity)
  obtain ⟨B, CB, hCB, hBout, hB⟩ := exists_supportedScaling hδ
  obtain ⟨D, CD, hCD, hDout, hD⟩ := exists_supportedScaling (zero_lt_two (α := ℝ))
  have hsymm : ∀ {G : R4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ R4} {C : Set R4}, (∀ x ∉ C, G x = x) →
      ∀ x ∉ C, G.symm x = x := fun {G C} h x hx =>
    (congrArg G.symm (h x hx)).symm.trans (G.symm_apply_apply x)
  obtain ⟨p, hpo, hpi, hph⟩ := exists_extend_homotopic hi hinj (A.symm.trans B)
    (hCA.union hCB) fun x hx => by
      show B (A.symm x) = x
      rw [hsymm hAout x fun h => hx (Or.inl h), hBout x fun h => hx (Or.inr h)]
  obtain ⟨k, hko, hki, hkh⟩ := exists_extend_homotopic hi hinj (D.symm.trans B)
    (hCD.union hCB) fun x hx => by
      show B (D.symm x) = x
      rw [hsymm hDout x fun h => hx (Or.inl h), hBout x fun h => hx (Or.inr h)]
  -- the ball of radius two is squeezed into the ball where the correction fixes
  refine ⟨((k.trans ψ).trans p).trans k.symm, fun x => ?_, fun v hv => ?_, ?_⟩
  · exact (((hko.diffeomorph_trans hψ).diffeomorph_trans hpo).diffeomorph_trans
      hko.diffeomorph_symm) x
  · have hw : (2 : ℝ)⁻¹ • v ∈ closedBall (0 : R4) 1 := by
      rw [mem_ball_zero_iff] at hv
      rw [mem_closedBall_zero_iff, norm_smul]
      norm_num
      linarith
    have hDw : D.symm v = (2 : ℝ)⁻¹ • v := by
      rw [← D.symm_apply_apply ((2 : ℝ)⁻¹ • v), hD _ hw, smul_smul]
      norm_num
    have hkv : k (i v) = i (δ • (2 : ℝ)⁻¹ • v) := by
      rw [hki]
      show i (B (D.symm v)) = _
      rw [hDw, hB _ hw]
    show k.symm (p (ψ (k (i v)))) = i v
    rw [hkv, ← hj _ (hδsub hw), hpi]
    show k.symm (i (B (A.symm (j (δ • (2 : ℝ)⁻¹ • v))))) = i v
    rw [← hA _ hw, A.symm_apply_apply, hB _ hw, ← hkv, k.symm_apply_apply]
  · let ks : C(S.carrier, S.carrier) := ⟨k.symm, k.symm.continuous⟩
    let kc : C(S.carrier, S.carrier) := ⟨k, k.continuous⟩
    let ψc : C(S.carrier, S.carrier) := ⟨ψ, ψ.continuous⟩
    have hks : ks.Homotopic (ContinuousMap.id S.carrier) := by
      have h := ContinuousMap.Homotopic.comp (.refl ks) hkh
      rw [show ks.comp kc = ContinuousMap.id S.carrier from
        ContinuousMap.ext k.symm_apply_apply, ContinuousMap.comp_id] at h
      exact h.symm
    have h := ContinuousMap.Homotopic.comp hks (ContinuousMap.Homotopic.comp hph
      (ContinuousMap.Homotopic.comp (.refl ψc) hkh))
    simp only [ContinuousMap.id_comp, ContinuousMap.comp_id] at h
    exact h

/-- A punctured ball pushes into the complement of its open unit ball. -/
private theorem exists_pushOut {X : Type} [TopologicalSpace X] [T2Space X] {i : R4 → X}
    (hi : IsOpenEmbedding i) :
    ∃ ρ : C(↥({i 0}ᶜ : Set X), ↥({i 0}ᶜ : Set X)),
      ((inclCompl (i 0)).comp ρ).Homotopic (inclCompl (i 0)) ∧
      ρ.Homotopic (ContinuousMap.id ↥({i 0}ᶜ : Set X)) ∧
      ∀ x, (ρ x : X) ∉ i '' closedBall 0 (1 / 2) := by
  let c : I → R4 → ℝ := fun s v => (1 - (s : ℝ)) * max 1 ‖v‖⁻¹ + (s : ℝ)
  have hc : ∀ s v, 1 ≤ c s v := fun s v => by
    have : 1 ≤ max 1 ‖v‖⁻¹ := le_max_left _ _
    show 1 ≤ (1 - (s : ℝ)) * max 1 ‖v‖⁻¹ + (s : ℝ)
    nlinarith [s.2.2]
  let H : I × X → X :=
    Function.extend (Prod.map id i) (fun q : I × R4 => i (c q.1 q.2 • q.2)) Prod.snd
  have hinj : Injective (Prod.map (id : I → I) i) := injective_id.prodMap hi.injective
  have hin : ∀ s v, H (s, i v) = i (c s v • v) := fun s v => hinj.extend_apply _ _ (s, v)
  have hout : ∀ y : I × X, y.2 ∉ i '' closedBall 0 1 → H y = y.2 := by
    rintro ⟨s, y⟩ hy
    by_cases hr : y ∈ range i
    · obtain ⟨v, rfl⟩ := hr
      rw [hin]
      have hv : 1 < ‖v‖ := not_le.1 fun h => hy ⟨v, mem_closedBall_zero_iff.2 h, rfl⟩
      have : max 1 ‖v‖⁻¹ = 1 := max_eq_left (inv_le_one_of_one_le₀ hv.le)
      show i (((1 - (s : ℝ)) * max 1 ‖v‖⁻¹ + (s : ℝ)) • v) = i v
      rw [this, mul_one, sub_add_cancel, one_smul]
    · exact Function.extend_apply' _ _ _ fun ⟨q, hq⟩ => hr ⟨q.2, congrArg Prod.snd hq⟩
  have hne : ∀ y : I × X, y.2 ≠ i 0 → H y ≠ i 0 := by
    rintro ⟨s, y⟩ hy h
    by_cases hr : y ∈ range i
    · obtain ⟨v, rfl⟩ := hr
      rw [hin] at h
      rcases smul_eq_zero.1 (hi.injective h) with h' | h'
      · linarith [hc s v]
      · exact hy (congrArg i h')
    · rw [hout _ fun h => hr (image_subset_range _ _ h)] at h
      exact hy h
  have hH : Continuous fun y : I × ↥({i 0}ᶜ : Set X) => H (y.1, y.2) := by
    refine continuous_iff_continuousAt.2 fun ⟨s, x⟩ => ?_
    have hx : (s, (x : X)).2 ≠ i 0 := x.2
    refine ContinuousAt.comp (g := H) ?_
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousAt
    by_cases hr : (x : X) ∈ range i
    · obtain ⟨v, hv⟩ := hr
      have hv0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 fun h => x.2 (by rw [← hv, h]; rfl)
      show ContinuousAt H (s, (x : X))
      rw [← hv]
      refine ((IsOpenEmbedding.id.prodMap hi).continuousAt_iff (x := (s, v))).1 ?_
      rw [show H ∘ Prod.map id i = fun q => i (c q.1 q.2 • q.2) from funext fun q => hin _ _]
      have hcc : ContinuousAt (fun q : I × R4 => c q.1 q.2) (s, v) := by
        refine ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).continuousAt.mul
          (continuousAt_const.max ?_)).add (continuous_subtype_val.comp continuous_fst).continuousAt
        exact (continuous_norm.comp continuous_snd).continuousAt.inv₀ hv0
      exact hi.continuous.continuousAt.comp (hcc.smul continuous_snd.continuousAt)
    · refine (continuousAt_snd (p := (s, (x : X)))).congr (eventually_of_mem
        ((((isCompact_closedBall (0 : R4) 1).image hi.continuous).isClosed.isOpen_compl.preimage
          continuous_snd).mem_nhds fun h => hr (image_subset_range _ _ h)) fun z hz =>
            (hout z hz).symm)
  let K : C(I × ↥({i 0}ᶜ : Set X), ↥({i 0}ᶜ : Set X)) :=
    ⟨fun y => ⟨H (y.1, y.2), hne _ y.2.2⟩, hH.subtype_mk _⟩
  let ρ := K.comp ⟨fun x => (0, x), by fun_prop⟩
  have hρ : ρ.Homotopic (ContinuousMap.id ↥({i 0}ᶜ : Set X)) :=
    ⟨⟨K, fun x => rfl, fun x => Subtype.ext <| by
      by_cases hr : (x : X) ∈ range i
      · obtain ⟨v, hv⟩ := hr
        show H (1, (x : X)) = x
        rw [← hv, hin]
        simp [c]
      · exact hout (1, (x : X)) fun h => hr (image_subset_range _ _ h)⟩⟩
  refine ⟨ρ, by simpa using ContinuousMap.Homotopic.comp (.refl (inclCompl (i 0))) hρ, hρ,
    fun x hmem => ?_⟩
  change H (0, (x : X)) ∈ _ at hmem
  by_cases hr : (x : X) ∈ range i
  · obtain ⟨v, hv⟩ := hr
    rw [← hv, hin] at hmem
    obtain ⟨u, hu, huv⟩ := hmem
    have h0 : 0 < ‖v‖ := norm_pos_iff.2 fun h => x.2 (by rw [← hv, h]; rfl)
    rw [hi.injective huv, mem_closedBall_zero_iff] at hu
    have hge : 1 ≤ ‖c 0 v • v‖ := by
      have : c 0 v = max 1 ‖v‖⁻¹ := by simp [c]
      rw [this, norm_smul, Real.norm_of_nonneg (le_max_of_le_left zero_le_one),
        max_mul_of_nonneg _ _ h0.le, inv_mul_cancel₀ h0.ne']
      exact le_max_right _ _
    linarith
  · rw [hout _ fun h => hr (image_subset_range _ _ h)] at hmem
    exact hr (image_subset_range _ _ hmem)

variable {W W' : ClosedFour} {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))}
  {i₁ : R4 → W.carrier} {i₂ : R4 → S.carrier} {j₁ : W.carrier → W'.carrier}
  {j₂ : S.carrier → W'.carrier}

/-- **A diffeomorphism of a summand gives one of the sum**, which is the identity on the classes
of the other summand and acts on those of its summand as the given one does. -/
theorem exists_sumDiffeo (hd : IsSumData o S W W' i₁ i₂ j₁ j₂)
    (ψ : S.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ S.carrier)
    (hψ : S.orientation.Preserves S.orientation ψ) (h0 : ψ (i₂ 0) = i₂ 0) :
    ∃ φ : W'.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier, W'.orientation.Preserves W'.orientation φ ∧
      (∀ u, push₂ (⟨φ, φ.continuous⟩ : C(W'.carrier, W'.carrier))
        (push₂ (isNeck_of_sumData hd).glueLeft u) = push₂ (isNeck_of_sumData hd).glueLeft u) ∧
      ∀ v, ∃ v', push₂ (⟨φ, φ.continuous⟩ : C(W'.carrier, W'.carrier))
          (push₂ (isNeck_of_sumData hd).symm.glueLeft v) =
            push₂ (isNeck_of_sumData hd).symm.glueLeft v' ∧
        push₂ (inclCompl (i₂ 0)) v' =
          push₂ (⟨ψ, ψ.continuous⟩ : C(S.carrier, S.carrier)) (push₂ (inclCompl (i₂ 0)) v) := by
  have hn := isNeck_of_sumData hd
  obtain ⟨ψ', hψ', hfix, hhom⟩ := exists_homotopic_eqOn_ball hd.right hd.right_inj ψ hψ h0
  have he₂ : EqOn i₂ (ψ'.symm ∘ i₂) (ball 0 2) := fun v hv => by
    show i₂ v = ψ'.symm (i₂ v)
    conv_rhs => rw [← hfix v hv, ψ'.symm_apply_apply]
  obtain ⟨φ, hφ, hφ₁, hφ₂, -, -⟩ := exists_diffeomorph_of_sumData_eqOn hd
    (hd.map_summand ψ'.symm hψ'.diffeomorph_symm) (fun _ _ => rfl) he₂
  obtain ⟨ρ₁, -, hρ₁, hout₁⟩ := exists_pushOut hn.left
  obtain ⟨ρ₂, hρ₂i, hρ₂, hout₂⟩ := exists_pushOut hn.right
  let φc : C(W'.carrier, W'.carrier) := ⟨φ, φ.continuous⟩
  have hfixc : ψ' (i₂ 0) = i₂ 0 := hfix 0 (mem_ball_self two_pos)
  let ψc : C(↥({i₂ 0}ᶜ : Set S.carrier), ↥({i₂ 0}ᶜ : Set S.carrier)) :=
    ⟨fun y => ⟨ψ' y, fun h => y.2 (ψ'.injective (h.trans hfixc.symm))⟩,
      (ψ'.continuous.comp continuous_subtype_val).subtype_mk _⟩
  refine ⟨φ, hφ, fun u => ?_, fun v => ⟨push₂ (ψc.comp ρ₂) v, ?_, ?_⟩⟩
  · have hu : push₂ hn.glueLeft u = push₂ (hn.glueLeft.comp ρ₁) u := by
      rw [← push₂_comp, push₂_congr hρ₁, push₂_id]
    rw [hu, push₂_comp]
    exact LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun x => hφ₁ _ (hout₁ x))) u
  · have hv : push₂ hn.symm.glueLeft v = push₂ (hn.symm.glueLeft.comp ρ₂) v := by
      rw [← push₂_comp, push₂_congr hρ₂, push₂_id]
    rw [hv, push₂_comp, push₂_comp]
    refine LinearMap.congr_fun (congrArg push₂ (ContinuousMap.ext fun x => ?_)) v
    exact hφ₂ _ (hout₂ x)
  · rw [push₂_comp, push₂_comp, ← push₂_congr (ContinuousMap.Homotopic.comp hhom hρ₂i)]
    rfl

end HandleCalculus.Wall
