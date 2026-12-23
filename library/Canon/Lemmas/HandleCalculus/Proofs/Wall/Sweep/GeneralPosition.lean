/-
General position of families of loops in manifolds of dimension above three.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Sweep.Stable
import Canon.Lemmas.Manifold.DenseComplImage
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# General position of families of loops

In a manifold without boundary of dimension at least four a smooth one-parameter family of closed
curves, embedded outside an interval of parameters, is moved within a slightly larger interval to
a family of embedded curves.  The family is pushed in charts, once for each of finitely many
boxes: first to give it velocity, which fails on the image of a surface, then to separate double
points, which fail on the image of a three-manifold.

## Main definitions

* `HandleCalculus.Wall.pushFamily`: a family pushed in a chart by a multiple of a vector.
* `HandleCalculus.Wall.IsMovedWithin`: homotopic families with the same curves outside a set.

## Main results

* `HandleCalculus.Wall.exists_isEmbeddedLoop_family`: general position.
-/

open Set Function Filter Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus.Wall

attribute [local instance] finrank_real_complex_fact'

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : ℝ × Circle → M} {a b : ℝ}

/-- Two families of closed curves are homotopic by a homotopy which keeps the curves outside a
set of parameters. -/
def IsMovedWithin (T : Set ℝ) (F G : ℝ × Circle → M) : Prop :=
  ∃ (hF : Continuous F) (hG : Continuous G),
    (⟨F, hF⟩ : C(ℝ × Circle, M)).HomotopicRel ⟨G, hG⟩ (Tᶜ ×ˢ univ)

omit [T2Space M] in
/-- A continuous family is moved to itself. -/
theorem IsMovedWithin.refl (T : Set ℝ) (hF : Continuous F) : IsMovedWithin T F F :=
  ⟨hF, hF, ContinuousMap.HomotopicRel.refl _⟩

omit [T2Space M] in
/-- Two moves in succession are a move. -/
theorem IsMovedWithin.trans {T : Set ℝ} {G K : ℝ × Circle → M} (h : IsMovedWithin T F G)
    (h' : IsMovedWithin T G K) : IsMovedWithin T F K :=
  let ⟨hF, _, hFG⟩ := h
  let ⟨_, hK, hGK⟩ := h'
  ⟨hF, hK, hFG.trans hGK⟩

omit [T2Space M] in
/-- A move keeps the curves outside its set of parameters. -/
theorem IsMovedWithin.apply_eq {T : Set ℝ} {G : ℝ × Circle → M} (h : IsMovedWithin T F G)
    {p : ℝ × Circle} (hp : p.1 ∉ T) : G p = F p := by
  obtain ⟨hF, hG, ⟨K⟩⟩ := h
  exact (K.eq_snd 1 ⟨hp, trivial⟩).symm.trans (K.eq_fst 1 ⟨hp, trivial⟩)

section Push

variable (I) in
open scoped Classical in
/-- A family pushed in the chart at `z` by `β • v` on the support of `β`. -/
def pushFamily (F : ℝ × Circle → M) (z : M) (β : ℝ × Circle → ℝ) (x : E × (ℝ × Circle)) : M :=
  if x.2 ∈ tsupport β then (extChartAt I z).symm (extChartAt I z (F x.2) + β x.2 • x.1) else F x.2

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- **One push.**  A stable property is kept by some push by a vector outside a given set with
dense complement. -/
theorem exists_push (hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F) {β : ℝ × Circle → ℝ}
    (hβ : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞ β) (hS : IsCompact (tsupport β)) {T : Set ℝ}
    (hST : tsupport β ⊆ T ×ˢ univ) {z : M} (hSz : MapsTo F (tsupport β) (extChartAt I z).source)
    {C : (ℝ × Circle → M) → Prop} (hC : IsStable I C) (hCF : C F) {B : Set E} (hB : Dense Bᶜ) :
    ∃ v ∉ B, ∃ G : ℝ × Circle → M, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin T F G ∧
      C G ∧ ∀ p, F p ∈ (extChartAt I z).source →
        G p ∈ (extChartAt I z).source ∧
          extChartAt I z (G p) = extChartAt I z (F p) + β p • v := by
  classical
  set φ := extChartAt I z with hφ
  have htarget : IsOpen φ.target := isOpen_extChartAt_target z
  have hev : ∀ᶠ v : E in 𝓝 0, ∀ p ∈ tsupport β, φ (F p) + β p • v ∈ φ.target := by
    refine hS.eventually_forall_of_forall_eventually fun p hp => ?_
    have h1 : ContinuousAt (fun q => φ (F q)) p := ContinuousAt.comp (g := φ) (f := F)
      (continuousAt_extChartAt' (hSz hp)) hF.continuous.continuousAt
    have hc : ContinuousAt (fun y : E × (ℝ × Circle) => φ (F y.2) + β y.2 • y.1) (0, p) :=
      (ContinuousAt.comp (g := fun q => φ (F q)) (f := Prod.snd) (x := ((0 : E), p)) h1
        continuous_snd.continuousAt).add
        ((hβ.continuous.comp continuous_snd).continuousAt.smul continuous_fst.continuousAt)
    exact hc.preimage_mem_nhds (htarget.mem_nhds (by simpa using φ.map_source (hSz hp)))
  obtain ⟨ε, hε, hεT⟩ := Metric.eventually_nhds_iff_ball.1 hev
  have hform : ∀ v ∈ Metric.ball (0 : E) ε, ∀ p, F p ∈ φ.source →
      φ (F p) + β p • v ∈ φ.target ∧
        pushFamily I F z β (v, p) = φ.symm (φ (F p) + β p • v) := by
    intro v hv p hp
    by_cases hpS : p ∈ tsupport β
    · exact ⟨hεT v hv p hpS, if_pos hpS⟩
    · rw [image_eq_zero_of_notMem_tsupport hpS, zero_smul, add_zero]
      exact ⟨φ.map_source hp, by rw [pushFamily, if_neg hpS, φ.left_inv hp]⟩
  have hG : ContMDiffOn (𝓘(ℝ, E).prod (𝓘(ℝ).prod (𝓡 1))) I ∞ (pushFamily I F z β)
      (Metric.ball (0 : E) ε ×ˢ univ) := by
    rintro ⟨v, p⟩ ⟨hv, -⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    by_cases hpS : p ∈ tsupport β
    · have h1 : ContMDiffAt (𝓘(ℝ, E).prod (𝓘(ℝ).prod (𝓡 1))) 𝓘(ℝ, E) ∞
          (fun y : E × (ℝ × Circle) => φ (F y.2) + β y.2 • y.1) (v, p) :=
        (((contMDiffAt_extChartAt' (by simpa [hφ, extChartAt_source] using hSz hpS)).comp p
          (hF p)).comp (v, p) contMDiffAt_snd).add
          (((hβ p).comp (v, p) contMDiffAt_snd).smul contMDiffAt_fst)
      refine (((contMDiffOn_extChartAt_symm z).contMDiffAt
        (htarget.mem_nhds (hform v hv p (hSz hpS)).1)).comp (v, p) h1).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds (Metric.isOpen_ball.mem_nhds hv)
        (hF.continuous.continuousAt.preimage_mem_nhds
          ((isOpen_extChartAt_source z).mem_nhds (hSz hpS)))] with y hy
      exact (hform y.1 hy.1 y.2 hy.2).2
    · refine ((hF p).comp (v, p) contMDiffAt_snd).congr_of_eventuallyEq ?_
      filter_upwards [prod_mem_nhds univ_mem
        ((isClosed_tsupport β).isOpen_compl.mem_nhds hpS)] with y hy
      exact if_neg hy.2
  have h0 : (fun p => pushFamily I F z β (0, p)) = F := funext fun p => by
    by_cases hpS : p ∈ tsupport β
    · rw [(hform 0 (Metric.mem_ball_self hε) p (hSz hpS)).2, smul_zero, add_zero,
        φ.left_inv (hSz hpS)]
    · exact if_neg hpS
  have hCv : ∀ᶠ v : E in 𝓝 0, C fun p => pushFamily I F z β (v, p) :=
    hC _ _ Metric.isOpen_ball (Metric.mem_ball_self hε) hG (by rw [h0]; exact hCF)
  obtain ⟨v, hvB, hv, hCv⟩ :
      ∃ v, v ∉ B ∧ v ∈ Metric.ball (0 : E) ε ∧ C fun p => pushFamily I F z β (v, p) := by
    obtain ⟨v, hvU, hvB⟩ := (mem_closure_iff_nhds.1 (hB (0 : E))) _
      (inter_mem (Metric.ball_mem_nhds (0 : E) hε) hCv)
    exact ⟨v, hvB, hvU.1, hvU.2⟩
  have hline : ∀ s : unitInterval, ((s : ℝ) • v) ∈ Metric.ball (0 : E) ε := fun s => by
    rw [mem_ball_zero_iff] at hv ⊢
    rw [norm_smul, Real.norm_of_nonneg s.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg v) s.2.2) hv
  have hGs : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ fun p => pushFamily I F z β (v, p) :=
    contMDiffOn_univ.1 (hG.comp (contMDiff_const.prodMk contMDiff_id).contMDiffOn
      fun _ _ => ⟨hv, trivial⟩)
  refine ⟨v, hvB, _, hGs, ⟨hF.continuous, hGs.continuous, ⟨?_⟩⟩, hCv, fun p hp => ?_⟩
  · exact
      { toFun := fun y => pushFamily I F z β ((y.1 : ℝ) • v, y.2)
        continuous_toFun := hG.continuousOn.comp_continuous (by fun_prop)
          fun y => ⟨hline y.1, trivial⟩
        map_zero_left := fun p => by simpa using congrFun h0 p
        map_one_left := fun p => by simp
        prop' := fun s p hp => if_neg fun hpS => hp.1 (hST hpS).1 }
  · obtain ⟨h1, h2⟩ := hform v hv p hp
    rw [h2]
    exact ⟨φ.map_target h1, φ.right_inv h1⟩

end Push

/-- A compact set in an open one has a smooth function that is one near it with compact support
inside the open set. -/
theorem exists_cutoff {K W : Set (ℝ × Circle)} (hK : IsCompact K) (hW : IsOpen W) (hKW : K ⊆ W) :
    ∃ χ : ℝ × Circle → ℝ, ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞ χ ∧ IsCompact (tsupport χ) ∧
      tsupport χ ⊆ W ∧ ∀ x ∈ K, ∀ᶠ y in 𝓝 x, χ y = 1 := by
  obtain ⟨L₁, hL₁, hKL₁, hL₁W⟩ := exists_compact_between hK hW hKW
  obtain ⟨L₂, hL₂, hL₁L₂, hL₂W⟩ := exists_compact_between hL₁ hW hL₁W
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓘(ℝ).prod (𝓡 1)) (n := ⊤)
    isOpen_interior.isClosed_compl hL₁.isClosed
    (disjoint_compl_left_iff_subset.2 hL₁L₂)
  have hsupp : tsupport χ ⊆ L₂ := closure_minimal
    (fun y hy => by_contra fun hy' => hy (hχ0 fun h => hy' (interior_subset h))) hL₂.isClosed
  refine ⟨χ, χ.contMDiff, hL₂.of_isClosed_subset (isClosed_tsupport _) hsupp, hsupp.trans hL₂W,
    fun x hx => ?_⟩
  filter_upwards [isOpen_interior.mem_nhds (hKL₁ hx)] with y hy
  exact hχ1 (interior_subset hy)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M] in
/-- Finitely many conditions are met one after the other. -/
theorem exists_moved_forall {T : Set ℝ} {Base : (ℝ × Circle → M) → Prop} (hBase : IsStable I Base)
    {ι : Type*} [DecidableEq ι] (t : Finset ι) {Pre Post : ι → (ℝ × Circle → M) → Prop}
    (hPre : ∀ i ∈ t, IsStable I (Pre i)) (hPost : ∀ i ∈ t, IsStable I (Post i))
    (step : ∀ i ∈ t, ∀ F, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F → Base F → Pre i F →
      ∀ C, IsStable I C → C F →
        ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin T F G ∧ C G ∧ Post i G) :
    ∀ F, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F → Base F → (∀ i ∈ t, Pre i F) →
      ∀ C, IsStable I C → C F →
        ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin T F G ∧ C G ∧ Base G ∧
          ∀ i ∈ t, Post i G := by
  induction t using Finset.induction_on with
  | empty => exact fun F hF hB _ C _ hC =>
      ⟨F, hF, .refl T hF.continuous, hC, hB, fun i hi => by simp at hi⟩
  | @insert j s _ IH =>
    intro F hF hB hP C hCs hC
    have hs : ∀ i ∈ s, i ∈ insert j s := fun i hi => Finset.mem_insert_of_mem hi
    have hj : j ∈ insert j s := Finset.mem_insert_self j s
    obtain ⟨G₁, hG₁, hm₁, ⟨hC₁, hP₁⟩, hB₁, hQ₁⟩ := IH (fun i hi => hPre i (hs i hi))
      (fun i hi => hPost i (hs i hi)) (fun i hi => step i (hs i hi)) F hF hB
      (fun i hi => hP i (hs i hi)) _ (hCs.and (hPre j hj)) ⟨hC, hP j hj⟩
    obtain ⟨G₂, hG₂, hm₂, ⟨hC₂, hB₂, hQ₂⟩, hj₂⟩ := step j hj G₁ hG₁ hB₁ hP₁ _
      (hCs.and (hBase.and (isStable_forall s fun i hi => hPost i (hs i hi)))) ⟨hC₁, hB₁, hQ₁⟩
    refine ⟨G₂, hG₂, hm₁.trans hm₂, hC₂, hB₂, fun i hi => ?_⟩
    rcases Finset.mem_insert.1 hi with rfl | hi
    exacts [hj₂, hQ₂ i hi]

omit [T2Space M] in
/-- **Velocity.**  A family is moved to give its curves velocity on a small box. -/
theorem exists_regular_step (hdim : 3 < finrank ℝ E) {F : ℝ × Circle → M}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F) {z : M} {K : Set (ℝ × ℝ)} (hK : IsCompact K) {s : ℝ}
    (hcos : ∀ x ∈ K, Real.cos (x.2 - s) ≠ 0) {T : Set ℝ} (hT : IsOpen T) (hKT : ∀ x ∈ K, x.1 ∈ T)
    (hKz : MapsTo F ((fun x : ℝ × ℝ => (x.1, Circle.exp x.2)) '' K) (extChartAt I z).source)
    {C : (ℝ × Circle → M) → Prop} (hC : IsStable I C) (hCF : C F) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin T F G ∧ C G ∧
      ∀ x ∈ K, IsRegularAt I (fun θ => G (x.1, θ)) x.2 := by
  set φ := extChartAt I z with hφ
  obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := exists_cutoff (hK.image (by fun_prop))
    ((hT.prod isOpen_univ).inter (hF.continuous.isOpen_preimage _ (isOpen_extChartAt_source z)))
    (fun y hy => ⟨⟨by obtain ⟨x, hx, rfl⟩ := hy; exact hKT x hx, trivial⟩, hKz hy⟩)
  have hρ : ContMDiff (𝓘(ℝ).prod (𝓡 1)) 𝓘(ℝ) ∞
      fun y : ℝ × Circle => ((y.2 : ℂ) * (Circle.exp (-s) : ℂ)).im :=
    (Complex.imCLM.contMDiff.comp
      (((ContinuousLinearMap.mul ℝ ℂ).flip (Circle.exp (-s) : ℂ)).contMDiff.comp
        (contMDiff_coe_sphere.comp contMDiff_snd)))
  have hsin : ∀ w, ((Circle.exp w : ℂ) * (Circle.exp (-s) : ℂ)).im = Real.sin (w - s) := fun w => by
    rw [← Circle.coe_mul, ← Circle.exp_add, Circle.coe_exp, Complex.exp_ofReal_mul_I_im,
      sub_eq_add_neg]
  set L : ℝ × ℝ → M := fun x => F (x.1, Circle.exp x.2) with hL
  have hLs : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ L :=
    hF.comp ((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.prodMk
    (Manifold.isLocalDiffeomorph_circleExp.contMDiff.comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff))
  set W : Set (ℝ × ℝ) := L ⁻¹' φ.source ∩ {x | Real.cos (x.2 - s) ≠ 0} with hW
  have hWo : IsOpen W := (hLs.continuous.isOpen_preimage _ (isOpen_extChartAt_source z)).inter
    (isOpen_ne_fun (by fun_prop) continuous_const)
  have hsmooth : ContDiffOn ℝ ∞ (fun x => φ (L x)) W :=
    contMDiffOn_iff_contDiffOn.1 (contMDiffOn_extChartAt.comp hLs.contMDiffOn
      fun x hx => by simpa [hφ, extChartAt_source] using hx.1)
  set g : ℝ × ℝ → E := fun x => fderiv ℝ (fun x => φ (L x)) x (0, 1) with hg
  have hbad : Dense ((fun x => (Real.cos (x.2 - s))⁻¹ • -g x) '' W)ᶜ := by
    refine Manifold.dense_compl_image_of_contMDiffOn (I := 𝓘(ℝ, ℝ × ℝ)) hWo
      (contMDiffOn_iff_contDiffOn.2 (ContDiffOn.smul
        (((by fun_prop : ContDiff ℝ 1 fun x : ℝ × ℝ => Real.cos (x.2 - s))).contDiffOn.inv
          fun x hx => hx.2)
        ((hsmooth.fderiv_of_isOpen hWo (m := 1) (by norm_cast)).clm_apply
          contDiffOn_const).neg)) ?_
    rw [finrank_prod, finrank_self]
    omega
  obtain ⟨v, hv, G, hG, hmove, hCG, hform⟩ := exists_push hF (hχ.mul hρ)
    (hχc.of_isClosed_subset (isClosed_tsupport _) (tsupport_mul_subset_left ..))
    (T := T) ((tsupport_mul_subset_left ..).trans fun y hy => (hχW hy).1)
    (z := z) (fun y hy => (hχW ((tsupport_mul_subset_left ..) hy)).2) hC hCF hbad
  refine ⟨G, hG, hmove, hCG, fun x hx => ?_⟩
  have hxW : x ∈ W := ⟨hKz ⟨x, hx, rfl⟩, hcos x hx⟩
  have hd : HasDerivAt (fun w => φ (L (x.1, w))) (g x) x.2 := by
    have h1 : HasFDerivAt (fun x => φ (L x)) (fderiv ℝ (fun x => φ (L x)) x) (x.1, x.2) :=
      ((hsmooth.differentiableOn (by simp) x hxW).differentiableAt (hWo.mem_nhds hxW)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (x.1, u)) ((0 : ℝ), (1 : ℝ)) x.2 :=
      (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
    exact h1.comp_hasDerivAt x.2 h2
  have hd2 : HasDerivAt (fun w => φ (G (x.1, Circle.exp w)))
      (g x + Real.cos (x.2 - s) • v) x.2 := by
    have h3 : HasDerivAt (fun w => φ (L (x.1, w)) + Real.sin (w - s) • v)
        (g x + Real.cos (x.2 - s) • v) x.2 :=
      hd.add (((Real.hasDerivAt_sin _).comp_sub_const x.2 s).smul_const v)
    refine h3.congr_of_eventuallyEq ?_
    filter_upwards [(by fun_prop : Continuous fun w => ((x.1, Circle.exp w) : ℝ × Circle))
      |>.continuousAt.preimage_mem_nhds (hχ1 _ ⟨x, hx, rfl⟩),
      (hLs.continuous.comp (Continuous.prodMk_right x.1)).continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source z).mem_nhds hxW.1)] with w hw1 hw2
    rw [(hform _ hw2).2]
    show φ (L (x.1, w)) + (χ (x.1, Circle.exp w) *
      ((Circle.exp w : ℂ) * (Circle.exp (-s) : ℂ)).im) • v = φ (L (x.1, w)) + Real.sin (w - s) • v
    rw [show χ (x.1, Circle.exp w) = 1 from hw1, one_mul, hsin]
  have hGc : ContMDiff (𝓡 1) I ∞ fun θ => G (x.1, θ) :=
    hG.comp (contMDiff_const.prodMk contMDiff_id)
  rw [IsRegularAt, injective_mfderiv_iff_deriv_ne_zero
    ((contMDiff_comp_circleExp hGc).mdifferentiableAt (by simp)) (hform _ hxW.1).1]
  rw [show deriv (fun w => φ (G (x.1, Circle.exp w))) x.2 = _ from hd2.deriv]
  intro h0
  exact hv ⟨x, hxW, by
    show (Real.cos (x.2 - s))⁻¹ • -g x = v
    rw [neg_eq_of_add_eq_zero_right h0, inv_smul_smul₀ (hcos x hx)]⟩

omit [T2Space M] in
/-- **Double points.**  A family is moved to separate the points over a small box of parameters
and pairs of points with disjoint sides. -/
theorem exists_separated_step (hdim : 3 < finrank ℝ E) {F : ℝ × Circle → M}
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F) {z : M} {J : Set ℝ} (hJ : IsCompact J)
    {A A' : Set Circle} (hA : IsCompact A) (hA' : IsClosed A') (hAA' : Disjoint A A') {T : Set ℝ}
    (hT : IsOpen T) (hJT : J ⊆ T) (hAz : MapsTo F (J ×ˢ A) (extChartAt I z).source)
    (hAz' : MapsTo F (J ×ˢ A') (extChartAt I z).source)
    {C : (ℝ × Circle → M) → Prop} (hC : IsStable I C) (hCF : C F) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin T F G ∧ C G ∧
      ∀ x ∈ J ×ˢ A ×ˢ A', G (x.1, x.2.1) ≠ G (x.1, x.2.2) := by
  set φ := extChartAt I z with hφ
  obtain ⟨χ, hχ, hχc, hχW, hχ1⟩ := exists_cutoff (hJ.prod hA)
    ((hT.prod hA'.isOpen_compl).inter
      (hF.continuous.isOpen_preimage _ (isOpen_extChartAt_source z)))
    (fun y hy => ⟨⟨hJT hy.1, disjoint_left.1 hAA' hy.2⟩, hAz hy⟩)
  set W : Set (ℝ × Circle × Circle) :=
    {x | F (x.1, x.2.1) ∈ φ.source ∧ F (x.1, x.2.2) ∈ φ.source} with hW
  have hWo : IsOpen W := ((isOpen_extChartAt_source z).preimage (hF.continuous.comp
    (by fun_prop : Continuous fun x : ℝ × Circle × Circle => (x.1, x.2.1)))).inter
    ((isOpen_extChartAt_source z).preimage (hF.continuous.comp
    (by fun_prop : Continuous fun x : ℝ × Circle × Circle => (x.1, x.2.2))))
  have hbad : Dense ((fun x : ℝ × Circle × Circle =>
      φ (F (x.1, x.2.2)) - φ (F (x.1, x.2.1))) '' W)ᶜ := by
    have hsrc : ∀ {y : M}, y ∈ φ.source → y ∈ (chartAt H z).source := fun {y} hy => by
      simpa [hφ, extChartAt_source] using hy
    refine Manifold.dense_compl_image_of_contMDiffOn (I := 𝓘(ℝ).prod ((𝓡 1).prod (𝓡 1))) hWo
      ((((contMDiffOn_extChartAt.comp (hF.comp (contMDiff_fst.prodMk
          (contMDiff_snd.comp contMDiff_snd))).contMDiffOn fun x hx => hsrc hx.2).sub
        (contMDiffOn_extChartAt.comp (hF.comp (contMDiff_fst.prodMk
          (contMDiff_fst.comp contMDiff_snd))).contMDiffOn fun x hx => hsrc hx.1))).of_le
        (by simp)) ?_
    rw [finrank_prod, finrank_prod, finrank_self, finrank_euclideanSpace_fin]
    omega
  obtain ⟨v, hv, G, hG, hmove, hCG, hform⟩ := exists_push hF hχ hχc
    (T := T) (fun y hy => ⟨(hχW hy).1.1, trivial⟩) (z := z) (fun y hy => (hχW hy).2) hC hCF hbad
  refine ⟨G, hG, hmove, hCG, fun x hx h => ?_⟩
  have h0 : χ (x.1, x.2.2) = 0 := image_eq_zero_of_notMem_tsupport fun h' => (hχW h').1.2 hx.2.2
  have h1 : χ (x.1, x.2.1) = 1 := (hχ1 _ ⟨hx.1, hx.2.1⟩).self_of_nhds
  obtain ⟨hp, hp'⟩ : F (x.1, x.2.1) ∈ φ.source ∧ F (x.1, x.2.2) ∈ φ.source :=
    ⟨hAz ⟨hx.1, hx.2.1⟩, hAz' ⟨hx.1, hx.2.2⟩⟩
  have h2 := congrArg φ h
  rw [(hform _ hp).2, (hform _ hp').2, h0, h1, one_smul, zero_smul, add_zero] at h2
  exact hv ⟨x, ⟨hp, hp'⟩, by
    show extChartAt I z (F (x.1, x.2.2)) - extChartAt I z (F (x.1, x.2.1)) = v
    rw [← h2]; exact add_sub_cancel_left _ _⟩

/-- A family embedded outside an interval is moved to one whose curves all have velocity, a
stable property being kept. -/
theorem exists_regular_family (hdim : 3 < finrank ℝ E) {a' b' : ℝ} (ha : a' < a) (hb : b < b')
    (hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F)
    (hout : ∀ t ∈ Icc a' a ∪ Icc b b', IsEmbeddedLoop I fun θ => F (t, θ))
    {C : (ℝ × Circle → M) → Prop} (hC : IsStable I C) (hCF : C F) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin (Ioo a' b') F G ∧ C G ∧
      (∀ t ∈ Icc a' a ∪ Icc b b', IsEmbeddedLoop I fun θ => G (t, θ)) ∧
      ∀ t ∈ Icc a' b', ∀ s, IsRegularAt I (fun θ => G (t, θ)) s := by
  classical
  have hbox : ∀ x ∈ Icc a b ×ˢ Icc (-Real.pi) Real.pi, ∃ r > (0 : ℝ),
      ∀ y ∈ Metric.closedBall x r, y.1 ∈ Ioo a' b' ∧ Real.cos (y.2 - x.2) ≠ 0 ∧
        F (y.1, Circle.exp y.2) ∈ (extChartAt I (F (x.1, Circle.exp x.2))).source := by
    intro x hx
    have h1 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, y.1 ∈ Ioo a' b' := continuous_fst.continuousAt.eventually_mem
      (Ioo_mem_nhds (lt_of_lt_of_le ha hx.1.1) (lt_of_le_of_lt hx.1.2 hb))
    have h2 : ∀ᶠ y : ℝ × ℝ in 𝓝 x, Real.cos (y.2 - x.2) ≠ 0 :=
      (by fun_prop : Continuous fun y : ℝ × ℝ => Real.cos (y.2 - x.2)).continuousAt.eventually_ne
        (by simp)
    have hc : Continuous fun y : ℝ × ℝ => F (y.1, Circle.exp y.2) :=
      hF.continuous.comp (by fun_prop)
    have h3 : ∀ᶠ y in 𝓝 x, F (y.1, Circle.exp y.2) ∈
        (extChartAt I (F (x.1, Circle.exp x.2))).source :=
      hc.continuousAt.eventually_mem (extChartAt_source_mem_nhds _)
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h1.and (h2.and h3))
    exact ⟨r, hr, fun y hy => hsub hy⟩
  choose! r hr hrbox using hbox
  obtain ⟨t, htX, htcover⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover
    (fun x => Metric.closedBall x (r x)) fun x hx => Metric.closedBall_mem_nhds x (hr x hx)
  have hE2 := (isCompact_Icc (a := a') (b := a)).union (isCompact_Icc (a := b) (b := b'))
  obtain ⟨G, hG, hm, hCG, hE, hreg⟩ := exists_moved_forall (T := Ioo a' b')
    (isStable_isEmbeddedLoop (I := I) (M := M) hE2) t
    (Pre := fun x F' => MapsTo F' ((fun y : ℝ × ℝ => (y.1, Circle.exp y.2)) ''
      Metric.closedBall x (r x)) (extChartAt I (F (x.1, Circle.exp x.2))).source)
    (Post := fun x F' => ∀ y ∈ Metric.closedBall x (r x),
      IsRegularAt I (fun θ => F' (y.1, θ)) y.2)
    (fun x _ => isStable_mapsTo ((isCompact_closedBall _ _).image (by fun_prop))
      (isOpen_extChartAt_source _))
    (fun x _ => isStable_isRegularAt (isCompact_closedBall _ _))
    (fun x hx F' hF' _ hpre C hC hCF => exists_regular_step hdim hF' (isCompact_closedBall _ _)
      (s := x.2) (fun y hy => (hrbox x (htX x hx) y hy).2.1) isOpen_Ioo
      (fun y hy => (hrbox x (htX x hx) y hy).1) hpre hC hCF)
    F hF hout (fun x hx => by
      rintro _ ⟨y, hy, rfl⟩
      exact (hrbox x (htX x hx) y hy).2.2)
    _ hC hCF
  refine ⟨G, hG, hm, hCG, hE, fun u hu s => ?_⟩
  rcases lt_or_ge u a with hua | hua
  · exact (hE u (Or.inl ⟨hu.1, hua.le⟩)).2 s
  rcases lt_or_ge b u with hub | hub
  · exact (hE u (Or.inr ⟨hub.le, hu.2⟩)).2 s
  set w := toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s with hw
  have hmem := toIcoMod_mem_Ico (mul_pos two_pos Real.pi_pos) (-Real.pi) s
  obtain ⟨x, hxt, hwx⟩ := mem_iUnion₂.1 (htcover (show (u, w) ∈ Icc a b ×ˢ _ from
    ⟨⟨hua, hub⟩, hmem.1, by linarith [hmem.2]⟩))
  have h1 := (isRegularAt_add_two_pi_mul (c := fun θ => G (u, θ))
    (hG.comp (contMDiff_const.prodMk contMDiff_id)) w
    (toIcoDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) s)).2 (hreg x hxt (u, w) hwx)
  have hs := toIcoMod_add_toIcoDiv_zsmul (mul_pos two_pos Real.pi_pos) (-Real.pi) s
  rw [zsmul_eq_mul] at hs
  rwa [hw, hs] at h1

/-- **General position.**  A family embedded outside an interval is moved within a larger one to
a family of embedded curves, a stable property being kept. -/
theorem exists_isEmbeddedLoop_family (hdim : 3 < finrank ℝ E) {a' b' : ℝ} (ha : a' < a)
    (hb : b < b') (hF : ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F)
    (hout : ∀ t, t ∉ Ioo a b → IsEmbeddedLoop I fun θ => F (t, θ))
    {C : (ℝ × Circle → M) → Prop} (hC : IsStable I C) (hCF : C F) :
    ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin (Ioo a' b') F G ∧ C G ∧
      ∀ t, IsEmbeddedLoop I fun θ => G (t, θ) := by
  classical
  obtain ⟨F₁, hF₁, hm₁, hC₁, hE₁, hR₁⟩ := exists_regular_family hdim ha hb hF (fun t ht =>
    hout t fun h => ht.elim (fun h' => absurd h'.2 (not_le.2 h.1))
      fun h' => absurd h'.1 (not_le.2 h.2)) hC hCF
  have hbox : ∀ x ∈ Icc a b ×ˢ (univ : Set (Circle × Circle)), ∃ N ∈ 𝓝 x,
      ∃ Pre Post : (ℝ × Circle → M) → Prop, IsStable I Pre ∧ IsStable I Post ∧ Pre F₁ ∧
        (∀ F', ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ F' → Pre F' → ∀ C, IsStable I C → C F' →
          ∃ G, ContMDiff (𝓘(ℝ).prod (𝓡 1)) I ∞ G ∧ IsMovedWithin (Ioo a' b') F' G ∧ C G ∧
            Post G) ∧
        ∀ G, Post G → ∀ y ∈ N, G (y.1, y.2.1) = G (y.1, y.2.2) → y.2.1 = y.2.2 := by
    rintro ⟨u, p, q⟩ ⟨hu, -⟩
    have hu' : u ∈ Ioo a' b' := ⟨lt_of_lt_of_le ha hu.1, lt_of_le_of_lt hu.2 hb⟩
    by_cases hpq : p = q
    · subst hpq
      obtain ⟨w, rfl⟩ : ∃ w : ℝ, Circle.exp w = p := ⟨_, Circle.exp_arg p⟩
      obtain ⟨U, hU, -, c, hc, hUc⟩ := exists_nhds_regular_injOn (I := I) (G := F₁) isOpen_univ
        hF₁.contMDiffOn (p := u) (mem_univ u) (hR₁ u (Ioo_subset_Icc_self hu') w)
      obtain ⟨J, hJu, hJU, hJc⟩ := local_compact_nhds (inter_mem hU (Icc_mem_nhds hu'.1 hu'.2))
      set A : Set Circle := Circle.exp '' Icc (w - c) (w + c) with hAdef
      have hA : IsCompact A := isCompact_Icc.image (by fun_prop)
      have hAnhds : A ∈ 𝓝 (Circle.exp w) :=
        (Manifold.isLocalDiffeomorph_circleExp.isOpenMap (n := ∞)).image_mem_nhds
          (Icc_mem_nhds (by linarith) (by linarith))
      have hst := isStable_injOn (I := I) (M := M) hJc hA
      refine ⟨J ×ˢ A ×ˢ A, prod_mem_nhds hJu (prod_mem_nhds hAnhds hAnhds), _, _, hst, hst,
        ⟨fun y hy => hR₁ y.1 (hJU hy.1).2 y.2, ?_⟩,
        fun F' hF' hP C _ hC => ⟨F', hF', .refl _ hF'.continuous, hC, hP⟩,
        fun G hG y hy h => hG.2 y.1 hy.1 hy.2.1 hy.2.2 h⟩
      rintro v hv _ ⟨x₁, h₁, rfl⟩ _ ⟨x₂, h₂, rfl⟩ h
      exact congrArg Circle.exp ((hUc v (hJU hv).1).2 h₁ h₂ h)
    by_cases heq : F₁ (u, p) = F₁ (u, q)
    · obtain ⟨V, V', hV, hV', hpV, hqV', hVV'⟩ := t2_separation hpq
      set S := (extChartAt I (F₁ (u, p))).source with hSdef
      have hp : F₁ ⁻¹' S ∈ 𝓝 (u, p) :=
        hF₁.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds _)
      have hq : F₁ ⁻¹' S ∈ 𝓝 (u, q) := hF₁.continuous.continuousAt.preimage_mem_nhds
        ((isOpen_extChartAt_source _).mem_nhds (heq ▸ mem_extChartAt_source _))
      obtain ⟨J₁, hJ₁, A₁, hA₁, hsub₁⟩ := mem_nhds_prod_iff.1 hp
      obtain ⟨J₂, hJ₂, A₂, hA₂, hsub₂⟩ := mem_nhds_prod_iff.1 hq
      obtain ⟨J, hJu, hJs, hJc⟩ := local_compact_nhds
        (inter_mem (inter_mem hJ₁ hJ₂) (isOpen_Ioo.mem_nhds hu'))
      obtain ⟨A, hAp, hAs, hAc⟩ := local_compact_nhds (inter_mem hA₁ (hV.mem_nhds hpV))
      obtain ⟨A', hAq, hAs', hAc'⟩ := local_compact_nhds (inter_mem hA₂ (hV'.mem_nhds hqV'))
      refine ⟨J ×ˢ A ×ˢ A', prod_mem_nhds hJu (prod_mem_nhds hAp hAq),
        fun F' => MapsTo F' (J ×ˢ A) S ∧ MapsTo F' (J ×ˢ A') S,
        fun F' => ∀ y ∈ J ×ˢ A ×ˢ A', F' (y.1, y.2.1) ≠ F' (y.1, y.2.2),
        (isStable_mapsTo (hJc.prod hAc) (isOpen_extChartAt_source _)).and
          (isStable_mapsTo (hJc.prod hAc') (isOpen_extChartAt_source _)),
        isStable_ne (hJc.prod (hAc.prod hAc')),
        ⟨fun y hy => hsub₁ ⟨(hJs hy.1).1.1, (hAs hy.2).1⟩,
          fun y hy => hsub₂ ⟨(hJs hy.1).1.2, (hAs' hy.2).1⟩⟩,
        fun F' hF' hP C hCs hC => exists_separated_step hdim hF' hJc hAc hAc'.isClosed
          (hVV'.mono (fun y hy => (hAs hy).2) fun y hy => (hAs' hy).2) isOpen_Ioo
          (fun y hy => (hJs hy).2) hP.1 hP.2 hCs hC,
        fun G hG y hy h => absurd h (hG y hy)⟩
    · have hc : ContinuousAt (fun y : ℝ × Circle × Circle =>
          (F₁ (y.1, y.2.1), F₁ (y.1, y.2.2))) (u, p, q) :=
        ((hF₁.continuous.comp (by fun_prop)).prodMk
          (hF₁.continuous.comp (by fun_prop))).continuousAt
      obtain ⟨N, hN, hNs, hNc⟩ := local_compact_nhds
        (hc.preimage_mem_nhds (isClosed_diagonal.isOpen_compl.mem_nhds heq))
      exact ⟨N, hN, _, _, isStable_ne hNc, isStable_ne hNc, fun y hy => hNs hy,
        fun F' hF' hP C _ hC => ⟨F', hF', .refl _ hF'.continuous, hC, hP⟩,
        fun G hG y hy h => absurd h (hG y hy)⟩
  choose! N hN Pre Post hPre hPost hPre₁ hstep hsol using hbox
  obtain ⟨t, htX, htcover⟩ :=
    (isCompact_Icc.prod isCompact_univ).elim_nhds_subcover N fun x hx => hN x hx
  have hE2 := (isCompact_Icc (a := a') (b := a)).union (isCompact_Icc (a := b) (b := b'))
  obtain ⟨G, hG, hm, hCG, ⟨hE, hR⟩, hQ⟩ := exists_moved_forall (T := Ioo a' b')
    ((isStable_isEmbeddedLoop (I := I) (M := M) hE2).and (isStable_isRegularAt
      ((isCompact_Icc (a := a') (b := b')).prod (isCompact_Icc (a := -Real.pi) (b := Real.pi))))) t
    (fun x hx => hPre x (htX x hx)) (fun x hx => hPost x (htX x hx))
    (fun x hx F' hF' _ => hstep x (htX x hx) F' hF')
    F₁ hF₁ ⟨hE₁, fun y hy => hR₁ y.1 hy.1 y.2⟩ (fun x hx => hPre₁ x (htX x hx))
    _ hC hC₁
  refine ⟨G, hG, hm₁.trans hm, hCG, fun u => ?_⟩
  by_cases hu : u ∈ Icc a' b'
  · rcases lt_or_ge u a with hua | hua
    · exact hE u (Or.inl ⟨hu.1, hua.le⟩)
    rcases lt_or_ge b u with hub | hub
    · exact hE u (Or.inr ⟨hub.le, hu.2⟩)
    refine ⟨fun p q h => ?_, fun s => ?_⟩
    · obtain ⟨x, hxt, hy⟩ := mem_iUnion₂.1 (htcover (show (u, p, q) ∈ Icc a b ×ˢ _ from
        ⟨⟨hua, hub⟩, trivial⟩))
      exact hsol x (htX x hxt) G (hQ x hxt) _ hy h
    · have hmem := toIcoMod_mem_Ico (mul_pos two_pos Real.pi_pos) (-Real.pi) s
      have h1 := (isRegularAt_add_two_pi_mul (c := fun θ => G (u, θ))
        (hG.comp (contMDiff_const.prodMk contMDiff_id))
        (toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s)
        (toIcoDiv (mul_pos two_pos Real.pi_pos) (-Real.pi) s)).2
        (hR (u, toIcoMod (mul_pos two_pos Real.pi_pos) (-Real.pi) s)
          ⟨hu, hmem.1, (by linarith [hmem.2] : toIcoMod _ (-Real.pi) s ≤ Real.pi)⟩)
      have hs := toIcoMod_add_toIcoDiv_zsmul (mul_pos two_pos Real.pi_pos) (-Real.pi) s
      rw [zsmul_eq_mul] at hs
      rwa [hs] at h1
  · have hnot : u ∉ Ioo a' b' := fun h => hu (Ioo_subset_Icc_self h)
    have hnot' : u ∉ Ioo a b := fun h => hu ⟨(ha.trans h.1).le, (h.2.trans hb).le⟩
    rw [show (fun θ => G (u, θ)) = fun θ => F (u, θ) from
      funext fun θ => (hm₁.trans hm).apply_eq hnot]
    exact hout u hnot'

end HandleCalculus.Wall
