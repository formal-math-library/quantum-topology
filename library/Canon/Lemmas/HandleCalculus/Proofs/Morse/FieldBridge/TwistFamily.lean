/-
A flow twisted in a product by the stages of an isotopy.
-/
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.FlowTwist

/-!
# The family of twists of a flow

An isotopy with compact support of the base of a product on which a flow is the translation gives,
by twisting with its stages, a family of flows smooth in the parameter, the time and the point
together: at the parameter zero it is the given flow, and all members are the given one along
orbit segments off the twisted slab.

## Main results

* `HandleCalculus.exists_twistFamily`: the family of fields and flows.
-/

noncomputable section

open Set Filter Function Real Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {m n : ℕ} {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin m)) S]
  {X : Type*} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin n)) X]
  [IsManifold (𝓡 n) ∞ X]

/-- The time derivatives of a smooth family of smooth maps form a smooth family of fields. -/
theorem contMDiff_velocity_family {ψ : ℝ → ℝ → X → X}
    (h : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓡 n) ∞
      fun q : ℝ × ℝ × X => ψ q.1 q.2.1 q.2.2)
    (h0 : ∀ u x, ψ u 0 x = x) :
    ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n).tangent ∞ fun q : ℝ × X =>
      (⟨q.2, GraphSplitting.velocity (n := n) (ψ q.1) q.2⟩ : TangentBundle (𝓡 n) X) := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓘(ℝ).tangent.prod (𝓡 n).tangent) ∞ fun q : ℝ × X =>
      ((⟨0, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ), (⟨q.2, 0⟩ : TangentBundle (𝓡 n) X)) :=
    contMDiff_const.prodMk ((Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_snd)
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 n))
      (𝓘(ℝ).tangent.prod (𝓘(ℝ).prod (𝓡 n)).tangent) ∞ fun q : ℝ × X =>
      ((⟨q.1, (0 : ℝ)⟩ : TangentBundle 𝓘(ℝ) ℝ),
        (⟨(0, q.2), (1, 0)⟩ : TangentBundle (𝓘(ℝ).prod (𝓡 n)) (ℝ × X))) :=
    ((Bundle.contMDiff_zeroSection ℝ _).comp contMDiff_fst).prodMk
      ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := 𝓡 n) (M' := X)
        (n := ∞)).comp h1)
  have h3 := (h.contMDiff_tangentMap (m := ∞) le_rfl).comp
    ((contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ)) (M := ℝ) (I' := 𝓘(ℝ).prod (𝓡 n))
      (M' := ℝ × X) (n := ∞)).comp h2)
  refine h3.congr fun q => ?_
  refine Bundle.TotalSpace.ext (h0 q.1 q.2).symm (heq_of_eq ?_)
  show differential (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) (fun p : ℝ × X => ψ q.1 p.1 p.2) (0, q.2) (1, 0) =
    mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓡 n) (fun q : ℝ × ℝ × X => ψ q.1 q.2.1 q.2.2)
      (q.1, (0, q.2)) ((0 : ℝ), ((1 : ℝ), 0))
  refine (DFunLike.congr_fun (mfderiv_comp (f := fun p : ℝ × X => ((q.1, p) : ℝ × ℝ × X))
    ((0 : ℝ), q.2) (h.mdifferentiableAt (by simp))
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)) _).trans ?_
  exact congrArg (mfderiv (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓡 n)
      (fun q : ℝ × ℝ × X => ψ q.1 q.2.1 q.2.2) (q.1, (0, q.2)))
    (DFunLike.congr_fun (((hasMFDerivAt_const (I := 𝓘(ℝ).prod (𝓡 n)) (I' := 𝓘(ℝ)) q.1
      ((0 : ℝ), q.2)).prodMk (hasMFDerivAt_id _)).mfderiv) _)

variable [Nonempty S] [T2Space X] {φ : ℝ → X → X} {V : X → EuclideanSpace ℝ (Fin n)}
  {C : S × ℝ → X} {r r' : ℝ} {Φ : ℝ → (S ≃ₘ⟮𝓡 m, 𝓡 m⟯ S)} {K : Set S}

/-- A flow which translates a product is twisted in it by the stages of an isotopy: the members
translate the twisted products and agree with the flow along orbit segments off the slab. -/
theorem exists_twistFamily (hinj : Injective C)
    (hflow : ∀ p s t, φ t (C (p, s)) = C (p, t + s))
    (hΦ : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => (Φ p.1).symm p.2)
    (hΦ0 : ∀ p, Φ 0 p = p) (hfix : ∀ t, ∀ p ∉ K, Φ t p = p) (hK : IsCompact K)
    (hφ : IsFlowOf φ V)
    (hC : IsLocalDiffeomorph ((𝓡 m).prod 𝓘(ℝ)) (𝓡 n) ∞ C) (hr : r < r') :
    ∃ (W : ℝ → X → EuclideanSpace ℝ (Fin n)) (ψ : ℝ → ℝ → X → X),
      ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n).tangent ∞
        (fun q : ℝ × X => (⟨q.2, W q.1 q.2⟩ : TangentBundle (𝓡 n) X)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓡 n) ∞
        (fun q : ℝ × ℝ × X => ψ q.1 q.2.1 q.2.2) ∧
      (∀ u, IsFlowOf (ψ u) (W u)) ∧ W 0 = V ∧
      (∀ u p s t, ψ u t (C ((Φ (u * smoothTransition ((s - r) / (r' - r)))).symm p, s)) =
        C ((Φ (u * smoothTransition ((t + s - r) / (r' - r)))).symm p, t + s)) ∧
      (∀ u, ∀ x ∉ C '' (K ×ˢ Icc r r'), W u x = V x) ∧
      ∀ u x t, (∀ v ∈ uIcc 0 t, φ v x ∉ C '' (K ×ˢ Icc r r')) → ψ u t x = φ t x := by
  have hu : ∀ u, ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => Φ (u * p.1) p.2 :=
    fun u => hΦ.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  have hu' : ∀ u, ContMDiff (𝓘(ℝ).prod (𝓡 m)) (𝓡 m) ∞ fun p : ℝ × S => (Φ (u * p.1)).symm p.2 :=
    fun u => hΦ'.comp (((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      contMDiff_snd)
  set T : ℝ → (S × ℝ) ≃ₘ⟮(𝓡 m).prod 𝓘(ℝ), (𝓡 m).prod 𝓘(ℝ)⟯ (S × ℝ) :=
    fun u => productTwist (fun t => Φ (u * t)) (hu u) (hu' u) r r'
  set ψ : ℝ → ℝ → X → X := fun u => twistedTranslation φ C (T u)
  have hoff : ∀ u x t, (∀ v ∈ uIcc 0 t, φ v x ∉ C '' (K ×ˢ Icc r r')) → ψ u t x = φ t x :=
    fun u x t h => twistedTranslation_eq_flow hinj hflow (fun v p hp => hfix _ p hp) hr h
  have htr : ∀ u p s t, ψ u t (C (T u (p, s))) = C (T u (p, t + s)) := fun u p s t =>
    twistedTranslation_apply hinj p s t
  have hz : ∀ u x, ψ u 0 x = x := fun u x => by
    by_cases hx : x ∈ range C
    · obtain ⟨z, rfl⟩ := hx
      rw [← (T u).apply_symm_apply z, show ψ u 0 _ = _ from htr u _ _ 0, zero_add]
    · rw [show ψ u 0 x = _ from twistedTranslation_of_notMem hx 0, hφ.map_zero]
  have hadd : ∀ u s t x, ψ u (s + t) x = ψ u s (ψ u t x) := fun u s t x => by
    by_cases hx : x ∈ range C
    · obtain ⟨z, rfl⟩ := hx
      rw [← (T u).apply_symm_apply z]
      simp only [htr, add_assoc]
    · rw [show ψ u (s + t) x = φ (s + t) x from twistedTranslation_of_notMem hx _,
        show ψ u t x = φ t x from twistedTranslation_of_notMem hx t,
        show ψ u s (φ t x) = φ s (φ t x) from twistedTranslation_of_notMem
          (mt (hφ.flow_mem_range_product_iff hflow t).1 hx) s, hφ.map_add]
  -- smoothness in the three variables together
  have hσ : ContDiff ℝ ∞ fun s => smoothTransition ((s - r) / (r' - r)) :=
    smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hs : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) (𝓡 n) ∞
      fun q : ℝ × ℝ × X => ψ q.1 q.2.1 q.2.2 := by
    rintro ⟨u, t, x⟩
    by_cases hx : x ∈ range C
    · have hz' : ContMDiffAt (𝓘(ℝ).prod (𝓘(ℝ).prod (𝓡 n))) ((𝓡 m).prod 𝓘(ℝ)) ∞
          (fun q : ℝ × ℝ × X => invFun C q.2.2) (u, t, x) :=
        ((hC.toPartialDiffeomorphOfInjective hinj).contMDiffOn_invFun.contMDiffAt
          (hC.isOpen_range.mem_nhds hx)).comp (u, t, x) (contMDiffAt_snd.comp _ contMDiffAt_snd)
      have hmul : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ) ∞
          fun p : ℝ × ℝ => p.1 * smoothTransition ((p.2 - r) / (r' - r)) :=
        by
          rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
          exact (contDiff_fst.mul (hσ.comp contDiff_snd)).contMDiff
      have hp := hΦ.contMDiffAt.comp (u, t, x)
        ((hmul.contMDiffAt.comp _ (contMDiffAt_fst.prodMk hz'.snd)).prodMk hz'.fst)
      have ht := contMDiffAt_snd.fst.add hz'.snd
      refine ((hC.contMDiff.contMDiffAt.comp _ ((hΦ'.contMDiffAt.comp (u, t, x)
        ((hmul.contMDiffAt.comp _ (contMDiffAt_fst.prodMk ht)).prodMk hp)).prodMk
          ht))).congr_of_eventuallyEq ?_
      filter_upwards [(continuousAt_snd.comp continuousAt_snd).preimage_mem_nhds (x := (u, t, x))
        (hC.isOpen_range.mem_nhds hx)] with q hq
      exact if_pos hq
    · have hKo := ((hK.prod (isCompact_Icc (a := r) (b := r'))).image
        hC.contMDiff.continuous).isClosed.isOpen_compl
      have hc : Continuous fun q : (ℝ × ℝ × X) × ℝ => φ q.2 q.1.2.2 :=
        hφ.continuous.comp (continuous_snd.prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))
      have hev : ∀ᶠ q : ℝ × ℝ × X in 𝓝 (u, t, x), ∀ v ∈ Icc (-(|t| + 1)) (|t| + 1),
          φ v q.2.2 ∈ (C '' (K ×ˢ Icc r r'))ᶜ :=
        isCompact_Icc.eventually_forall_of_forall_eventually fun v _ =>
          hc.continuousAt.preimage_mem_nhds (hKo.mem_nhds fun hm =>
            hx ((hφ.flow_mem_range_product_iff hflow v).1 (image_subset_range _ _ hm)))
      refine (hφ.contMDiff.contMDiffAt.comp (u, t, x) contMDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [hev, (continuousAt_fst.comp continuousAt_snd).preimage_mem_nhds
        (x := (u, t, x)) (Ioo_mem_nhds (sub_one_lt t) (lt_add_one t))] with q hq hq'
      refine hoff q.1 q.2.2 q.2.1 fun v hv => hq v ?_
      obtain ⟨hv₁, hv₂⟩ := hv
      simp only [mem_preimage, Function.comp_apply, mem_Ioo] at hq'
      have := abs_nonneg t
      constructor
      · refine le_trans (le_min (by linarith) ?_) hv₁
        linarith [neg_abs_le t]
      · refine hv₂.trans (max_le (by linarith) ?_)
        linarith [le_abs_self t]
  have hsu : ∀ u, ContMDiff (𝓘(ℝ).prod (𝓡 n)) (𝓡 n) ∞ fun q : ℝ × X => ψ u q.1 q.2 :=
    fun u => hs.comp ((contMDiff_const (c := u)).prodMk contMDiff_id)
  have hF : ∀ u, IsFlowOf (ψ u) (GraphSplitting.velocity (n := n) (ψ u)) := fun u =>
    GraphSplitting.isFlowOf_velocity (hsu u) (hz u) (hadd u)
  have hfield : ∀ u x, (∀ᶠ t in 𝓝 (0 : ℝ), ψ u t x = φ t x) →
      GraphSplitting.velocity (n := n) (ψ u) x = V x := fun u x h =>
    GraphSplitting.field_eq_of_eventuallyEq (hF u) hφ h
  refine ⟨fun u => GraphSplitting.velocity (n := n) (ψ u), ψ, contMDiff_velocity_family hs hz,
    hs, hF, funext fun x => hfield 0 x (.of_forall fun t => ?_), htr, fun u x hx => hfield u x ?_,
    hoff⟩
  · have h0 : ∀ z, T 0 z = z := fun z => by
      rw [productTwist_apply, zero_mul]
      exact Prod.ext ((Φ 0).symm_apply_eq.2 (hΦ0 _).symm) rfl
    by_cases hx : x ∈ range C
    · obtain ⟨⟨p, s⟩, rfl⟩ := hx
      have h := htr 0 p s t
      rwa [h0, h0, ← hflow] at h
    · exact twistedTranslation_of_notMem hx t
  · have hclosed := ((hK.prod (isCompact_Icc (a := r) (b := r'))).image
      hC.contMDiff.continuous).isClosed
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1
      ((hφ.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
        (x := (0 : ℝ)) |>.preimage_mem_nhds
        (hclosed.isOpen_compl.mem_nhds (show φ 0 x ∉ _ by rwa [hφ.map_zero])))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with t ht
    refine hoff u x t fun v hv => hball ?_
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at ht ⊢
    exact lt_of_le_of_lt (by simpa using abs_sub_left_of_mem_uIcc hv) ht

end HandleCalculus

end
