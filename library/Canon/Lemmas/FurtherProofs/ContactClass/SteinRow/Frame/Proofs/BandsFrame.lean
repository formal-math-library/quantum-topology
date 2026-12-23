/-
Lemmas only: the frame of upper bands.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Frame.Proofs.UpperBands
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.AngleCollapse
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Proofs.UpperFrame

/-!
# The frame of upper bands

The halves over the page of the upper circles about the tunnels are upper arcs for the lower
circles of upper bands.  The angle of the pages, made constant on the lower circles, then gives a
frame whose last lower circle has tips of fingers beside the longitude.

## Main results

* `FurtherProofs.ContactClass.IsUpperBands.isUpperArcs`: the upper arcs.
* `FurtherProofs.ContactClass.IsUpperBands.exists_tubeFrame`: the frame.
-/

open Set Function Topology Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
open FloerAnalysis.Diag FarFloer.LensSpace
open scoped Manifold ContDiff Real ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} {d : ℕ} {T : Knot.Tube K} {θ : M → ℂ}

/-- **The upper arcs** of upper bands. -/
theorem IsUpperBands.isUpperArcs {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] {φ : Fin d → EuclideanSpace ℝ (Fin 3) → M} {ι : S → M}
    {a₀ θ₀ : ℝ} {α : Fin (d + 1) → Circle → S} {B : Fin (d + 1) → ℝ × ℝ → S} {c : Circle → S}
    {δ : ℝ} {σ : ℝ × ℝ → ℝ} (R : IsUpperBands θ T φ ι a₀ θ₀ α B c δ σ) (hι : IsEmbedding ι)
    (hθ : Continuous (θ ∘ ι)) (hφ : ∀ i, Continuous (φ i))
    (hφθ : ∀ i v, θ (φ i v) = -(Circle.exp (Real.arctan (v 0)) : ℂ)) :
    IsUpperArcs α (fun j => graphCircle (B j) 0) (Fin.last d) (Fin.last d) (upperArcs θ ι B)
      {x | (θ (ι x)).im < 0} := by
  have hr : 0 < √(sideSq 0) := Real.sqrt_pos.2 (sideSq_pos (by simp))
  -- the angle on the cores about the tunnels
  have him : ∀ {x j u}, ι x = φ j (Surgery.sidePoint 0 u) →
      ((θ (ι x)).im < 0 ↔ 0 < (u : ℂ).re) ∧ ((θ (ι x)).im ≤ 0 ↔ 0 ≤ (u : ℂ).re) := by
    intro x j u e
    have e1 : (θ (ι x)).im = -Real.sin (Real.arctan (√(sideSq 0) * (u : ℂ).re)) := by
      rw [e, hφθ, Complex.neg_im, Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      simp [Surgery.sidePoint]
    rw [e1, neg_neg_iff_pos, neg_nonpos, Real.sin_arctan_pos, Real.sin_arctan_nonneg,
      mul_pos_iff_of_pos_left hr, mul_nonneg_iff_of_pos_left hr]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hone : ∀ {x j u}, ι x = φ j (Surgery.sidePoint 0 u) → (u : ℂ).re = 0 →
      x ∈ range (α (Fin.last d)) := by
    intro x j u e h0
    rw [R.mem_last_iff, e, hφθ]
    simp [Surgery.sidePoint, h0]
  -- the points of the cores
  have hcore : ∀ j : Fin d, ι '' range (graphCircle (B j.castSucc) 0) =
      range fun u => φ j (Surgery.sidePoint 0 u) := fun j => by
    rw [R.isRadialBands.level_core, upperCircle, Fin.snoc_castSucc]
  have hmem : ∀ {j : Fin d} {x}, x ∈ range (graphCircle (B j.castSucc) 0) →
      ∃ u, ι x = φ j (Surgery.sidePoint 0 u) := fun {j x} hx => by
    obtain ⟨u, hu⟩ := (hcore j).subset (mem_image_of_mem ι hx)
    exact ⟨u, hu.symm⟩
  have hlift : ∀ (j : Fin d) (u : Circle), ∃ x ∈ range (graphCircle (B j.castSucc) 0),
      ι x = φ j (Surgery.sidePoint 0 u) := fun j u => by
    rw [← mem_image, hcore]
    exact mem_range_self u
  choose β hβr hβ using hlift
  have hs : Continuous (Surgery.sidePoint 0) :=
    (isSmoothEmbedding_sidePoint (by simp)).isEmbedding.continuous
  have hβc : ∀ j, Continuous (β j) := fun j =>
    hι.continuous_iff.2 (((hφ j).comp hs).congr fun u => (hβ j u).symm)
  have hBs : ∀ j, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (graphCircle (B j) 0) := fun j =>
    (R.isRadialBands.isBand j).isSmoothEmbedding_graph contDiff_const (fun _ => rfl)
      fun _ => by simp
  have hθi := Complex.continuous_im.comp hθ
  refine ⟨(isClosed_le hθi continuous_const).inter (isClosed_iUnion_of_finite fun j =>
      (isCompact_range (hBs _).isEmbedding.continuous).isClosed), isOpen_lt hθi continuous_const,
    fun p hp => ?_, fun p hp j hj hpj => ?_, fun i hi x hx y hy => ?_, fun p hp hpα => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
    exact ⟨j.castSucc, Fin.castSucc_ne_last j, hj⟩
  · obtain ⟨j, rfl⟩ := Fin.exists_castSucc_eq.2 hj
    exact ⟨(show (θ (ι p)).im < 0 from hp).le, mem_iUnion.2 ⟨j, hpj⟩⟩
  · obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hi
    have key : ∀ z ∈ upperArcs θ ι B ∩ range (α i.castSucc),
        ι z = φ i (Surgery.sidePoint 0 1) := by
      rintro z ⟨⟨hz, hzc⟩, hzα⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hzc
      obtain ⟨u, hu⟩ := hmem hj
      have hlt := ((him hu).2.1 hz).lt_of_ne fun h0 =>
        disjoint_left.1 (R.isRadialBands.lower_disjoint (Fin.castSucc_ne_last i)) hzα
          (hone hu h0.symm)
      obtain ⟨rfl, rfl⟩ := (R.mem_top_iff i j z u hlt hu).1 hzα
      exact hu
    exact hι.injective ((key x hx).trans (key y hy).symm)
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hp.2
    obtain ⟨u, hu⟩ := hmem hj
    have hlt := ((him hu).2.1 hp.1).lt_of_ne fun h0 =>
      hpα (mem_iUnion.2 ⟨_, hone hu h0.symm⟩)
    -- the way on the core to the crossing at the top
    set r := Complex.arg (u : ℂ)
    have hur : Circle.exp r = u := Circle.exp_arg u
    have hr2 : |r| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hlt)
    have hsr : ∀ s ∈ Icc (0 : ℝ) 1, |s * r| < π / 2 := fun s hs => by
      rw [abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg r) hs.2).trans_lt hr2
    have hre : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (Circle.exp (s * r) : ℂ).re := fun s hs => by
      rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      exact Real.cos_pos_of_mem_Ioo (abs_lt.1 (hsr s hs))
    have hr0 : r ≠ 0 := fun h0 => hpα (mem_iUnion.2 ⟨j.castSucc,
      (R.mem_top_iff j j p u hlt hu).2 ⟨rfl, by rw [← hur, h0, Circle.exp_zero]⟩⟩)
    have hc : Continuous fun s : ℝ => β j (Circle.exp (s * r)) :=
      (hβc j).comp (Circle.exp.continuous.comp (by fun_prop))
    refine ⟨(fun s : ℝ => β j (Circle.exp (s * r))) '' Ioc 0 1, ?_,
      isPreconnected_Ioc.image _ hc.continuousOn, ⟨1, right_mem_Ioc.2 one_pos, hι.injective ?_⟩,
      j.castSucc, Fin.castSucc_ne_last j, β j 1, ⟨?_, ?_⟩, ?_⟩
    · rintro _ ⟨s, hs, rfl⟩
      have hs' := Ioc_subset_Icc_self hs
      have h1 := (him (hβ j (Circle.exp (s * r)))).1.2 (hre s hs')
      refine ⟨⟨h1, h1.le, mem_iUnion.2 ⟨j, hβr j _⟩⟩, fun hm => ?_⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 hm
      induction i using Fin.lastCases with
      | last => simp [(R.mem_last_iff _).1 hi] at h1
      | cast i =>
        have h2 := ((R.mem_top_iff i j _ _ (hre s hs') (hβ j _)).1 hi).2
        obtain ⟨h3, h4⟩ := abs_lt.1 (hsr s hs')
        have h5 := Circle.arg_exp (x := s * r) (by linarith [Real.pi_pos])
          (by linarith [Real.pi_pos])
        rw [h2, Circle.coe_one, Complex.arg_one] at h5
        exact mul_ne_zero hs.1.ne' hr0 h5.symm
    · show ι (β j (Circle.exp (1 * r))) = ι p
      rw [one_mul, hur, hβ, hu]
    · exact (him (hβ j 1)).1.2 (by simp)
    · have h0 : (0 : ℝ) ∈ closure (Ioc 0 1) := by
        rw [closure_Ioc zero_ne_one]
        exact left_mem_Icc.2 zero_le_one
      have h := image_closure_subset_closure_image hc (mem_image_of_mem _ h0)
      simpa using h
    · exact (R.mem_top_iff j j _ 1 (by simp) (hβ j 1)).2 ⟨rfl, rfl⟩

variable [T2Space M] [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
  {H : ℝ → M ≃ₜ M} {G : Fin d → ℝ × ℝ → M} {X : Type} [TopologicalSpace X] [T2Space X]
  [CompactSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → M}

/-- **The frame of upper bands.** -/
theorem IsUpperBands.exists_tubeFrame (h : IsPageTunnels θ H T G)
    (hθ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ θ (⋃ j, range (K j))ᶜ)
    (hC : SurfaceCollar oM (backTube T) (pageTunnel H G) oX C) {S : Type} [TopologicalSpace S]
    [ChartedSpace ℂ S] [RiemannSurface S] (Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X)
    (hS : _root_.Surface.IsOfType S (d + 1) 0 0) {a₀ θ₀ : ℝ} {α : Fin (d + 1) → Circle → S}
    {B : Fin (d + 1) → ℝ × ℝ → S} {c : Circle → S} {δ : ℝ} {σ : ℝ × ℝ → ℝ}
    (R : IsUpperBands θ (backTube T) (pageTunnel H G) (level C ∘ Φ) a₀ θ₀ α B c δ σ) {N : ℕ}
    (hN : 0 < N) :
    ∃ (F : WindingFrame S (d + 1)) (δ' : ℝ) (σ' : ℝ × ℝ → ℝ)
      (D : Isotopy.AmbientIsotopy 𝓘(ℝ, ℂ) (range (α (Fin.last d)) ∪
        upperArcs θ (level C ∘ Φ) B ∪ B (Fin.last d) '' (Icc θ₀ (2 * π) ×ˢ {0}))),
      IsTubeFrame (backTube T) (pageTunnel H G) (level C ∘ Φ) F a₀ δ' σ' ∧
      F.lower = (fun i => D.map 1 ∘ α i) ∧ F.s₀ = θ₀ ∧ (∀ j s, F.band j (s, 0) = B j (s, 0)) ∧
      range F.long = range c ∧ (∀ (i : Fin d) (p : ℝ × ℝ), |p.2| < 1 →
        (level C ∘ Φ) (F.band i.castSucc p) ∉ (backTube T).boundaryTorus 0) ∧
      HasTipsBeside F (Fin.last d) N ∧
      (∃ r : ℝ → ℝ, Continuous r ∧ Monotone r ∧ (∀ s, r (s + 2 * π) = r s + 2 * π) ∧
        ∀ p s, θ (level C (Φ p)) = -(Circle.exp (-s) : ℂ) →
          F.map (D.map 1 p) = Circle.exp (r s)) ∧
      ∃ (Q K' : Set S) (circ : S → Fin (d + 1)) (lo hi : S → ℝ)
        (ch : S → OpenPartialHomeomorph (univ : Set S) ℂ) (q : S → ZMod 4 → S),
        HS.IsFarData F.lower F.core Q K' circ lo hi ch q ∧
        F.band F.μ (F.s₀, -(3 / 4)) ∈ Q ∧ F.band F.μ (F.s₀, 3 / 4) ∈ Q ∧
        ∀ j (p : ℝ × ℝ), |p.2| ≤ 1 / 2 → F.band j p ∉ K' := by
  obtain ⟨A, hAθ, hAs, hAT, hAφ⟩ := exists_backAngle h hθ
  have hφ : IsTunnelCharts (backTube T).closedTube (pageTunnel H G) :=
    (closedTube_backTube T).symm ▸ h.isTunnelCharts
  have hιs : ContMDiff 𝓘(ℝ, ℂ) (𝓡 3) ∞ (level C ∘ Φ) :=
    (contMDiff_level hC.isLocalDiffeomorph).comp Φ.contMDiff
  have : CompactSpace S := Φ.symm.toHomeomorph.compactSpace
  have hι : IsEmbedding (level C ∘ Φ) := (hιs.continuous.isClosedEmbedding fun x y e =>
    Φ.injective (congrArg Prod.fst (hC.injective e))).isEmbedding
  -- the angle on the surface
  have hout : ∀ x, level C x ∈ (⋃ j, range (K j))ᶜ := fun x => hC.mem_complement (x, 0)
  obtain ⟨g, hg⟩ : ∃ g : C(X, Circle), ∀ x, g x = A (level C x) :=
    ⟨⟨_, IsEmbedding.subtypeVal.continuous_iff.2
      (hAs.comp_contMDiff (contMDiff_level hC.isLocalDiffeomorph) hout).continuous⟩, fun _ => rfl⟩
  have hθg : ∀ x, θ (level C x) = -conj (g x : ℂ) := fun x => by
    rw [hg, hAθ _ (hout x), map_neg, Complex.conj_conj, neg_neg]
  have hone : ∀ x, θ (level C x) = -1 ↔ g x = 1 := fun x => by
    rw [hθg, neg_inj, ← map_one conj, (starRingEnd ℂ).injective.eq_iff, Circle.coe_eq_one]
  have hlast : ∀ x, x ∈ range (α (Fin.last d)) ↔ g (Φ x) = 1 := fun x =>
    (R.mem_last_iff x).trans (hone _)
  -- the lower circles miss a short arc beneath a whole turn
  obtain ⟨ε, hε, hεW⟩ : ∃ ε ∈ Ioo 0 (2 * π), ∀ i : Fin d, ∀ v, ∀ s ∈ Ioo (2 * π - ε) (2 * π),
      g (Φ (α i.castSucc v)) ≠ Circle.exp s := by
    have hW : IsClosed (⋃ i : Fin d, range fun v => g (Φ (α i.castSucc v))) :=
      isClosed_iUnion_of_finite fun i => (isCompact_range (g.continuous.comp (Φ.continuous.comp
        ((R.isRadialBands.isRadial_lower i.castSucc).isSmoothEmbedding
          _).isEmbedding.continuous))).isClosed
    obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 (hW.isOpen_compl.preimage Circle.exp.continuous)
      (2 * π) fun hm => by
        obtain ⟨i, v, e⟩ := mem_iUnion.1 hm
        rw [Circle.exp_two_pi] at e
        exact disjoint_left.1 (R.isRadialBands.lower_disjoint (Fin.castSucc_ne_last i))
          (mem_range_self v) ((hlast _).2 e)
    refine ⟨min η π, ⟨lt_min hη Real.pi_pos, by linarith [min_le_right η π, Real.pi_pos]⟩,
      fun i v s hs e => hball (Metric.mem_ball.2 ?_) (mem_iUnion.2 ⟨i, v, e⟩)⟩
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hs.1, min_le_left η π], by linarith [hs.2]⟩
  obtain ⟨f, r, hr, hrm, hrp, hr0, hfg, hdeg⟩ := exists_angleCollapse g hε
  have hf1 : ∀ i v, f (Φ (α i v)) = 1 := fun i v => by
    obtain ⟨s, hs, e⟩ : ∃ s ∈ Icc (0 : ℝ) (2 * π - ε), g (Φ (α i v)) = Circle.exp s := by
      induction i using Fin.lastCases with
      | last => exact ⟨0, ⟨le_rfl, by linarith [hε.2]⟩, by
          rw [(hlast _).1 (mem_range_self v), Circle.exp_zero]⟩
      | cast i =>
        obtain ⟨s, hs, e⟩ := Circle.periodic_exp.exists_mem_Ico₀ Real.two_pi_pos
          (Complex.arg (g (Φ (α i.castSucc v))))
        rw [Circle.exp_arg] at e
        exact ⟨s, ⟨hs.1, not_lt.1 fun hlt => hεW i v s ⟨hlt, hs.2⟩ e⟩, e⟩
    rw [hfg _ s e, hr0 s hs, Circle.exp_zero]
  have hμ : ∀ s, g (Φ (B (Fin.last d) (s, 0))) = Circle.exp s := fun s => by
    have e := R.isRadialBands.level_band (s, 0) (by simp)
    rw [R.isRadialBands.angle_zero] at e
    rw [hg]
    exact (congrArg A e).trans (hAT _ _)
  have hband := R.isRadialBands.isBand (Fin.last d)
  have hx₀ : range (α (Fin.last d)) ∩ range (graphCircle (B (Fin.last d)) 0) =
      {B (Fin.last d) (2 * π, 0)} := by
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨(hlast _).2 ?_, Circle.exp (2 * π),
      graphCircle_zero_exp hband _⟩)
    · rintro x ⟨hx, u, rfl⟩
      obtain ⟨s, -, e⟩ := exists_graphCircle_zero_eq hband u
      rw [e, hlast, hμ] at hx
      obtain ⟨m, rfl⟩ := Circle.exp_eq_one.1 hx
      have h1 := hband.periodic_int m 0 0
      have h2 := hband.periodic 0 0
      rw [zero_add] at h1 h2
      rw [e, mem_singleton_iff, h1, h2]
    · rw [hμ, Circle.exp_two_pi]
  have hside : ∀ (i : Fin d) (k : C(Circle, X)),
      ⇑k = Φ ∘ graphCircle (B i.castSucc) 0 → Circle.degree (f.comp k) = 0 := fun i k hk => by
    rw [hdeg]
    refine Circle.degree_eq_zero_of_ne_neg_one fun z e => ?_
    obtain ⟨u, hu⟩ := (R.isRadialBands.level_core i.castSucc).subset
      (mem_image_of_mem _ (mem_range_self z))
    rw [upperCircle, Fin.snoc_castSucc] at hu
    rw [ContinuousMap.comp_apply, hk, hg, comp_apply, ← comp_apply (f := level C), ← hu, hAφ] at e
    set v := Real.arctan (Surgery.sidePoint 0 u 0)
    have h1 := Real.neg_pi_div_two_lt_arctan (Surgery.sidePoint 0 u 0)
    have h2 := Real.arctan_lt_pi_div_two (Surgery.sidePoint 0 u 0)
    have h3 := Circle.arg_exp (x := -v) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [e, Circle.coe_neg, Circle.coe_one, Complex.arg_neg_one] at h3
    linarith [Real.pi_pos]
  have hmer : ∀ k : C(Circle, X), ⇑k = Φ ∘ graphCircle (B (Fin.last d)) 0 →
      Circle.degree (f.comp k) = 1 := fun k hk => by
    rw [hdeg, ← Circle.degree_id]
    congr 1
    ext1 z
    obtain ⟨s, rfl, e⟩ := exists_graphCircle_zero_eq hband z
    rw [ContinuousMap.comp_apply, hk, comp_apply, e, hμ, ContinuousMap.id_apply]
  have hpar : ∀ (k : C(Circle, X)) (b : ℝ → ℝ), Continuous b →
      (∀ s, b (s + 2 * π) = b s + (-1) * (2 * π)) →
      (∀ s, level C (k (Circle.exp s)) = backTube T 0 (b s, (Circle.exp θ₀ : ℂ))) →
      Circle.degree (f.comp k) = 0 := fun k b _ _ hk => by
    rw [hdeg, ← Circle.degree_const (Circle.exp θ₀)]
    congr 1
    ext1 z
    obtain ⟨s, rfl⟩ := Circle.exp_surjective z
    rw [ContinuousMap.comp_apply, hg, hk, hAT, ContinuousMap.const_apply]
  have hθc : Continuous (θ ∘ (level C ∘ Φ)) := by
    rw [show θ ∘ (level C ∘ Φ) = fun x => -conj (g (Φ x) : ℂ) from funext fun x => hθg _]
    exact (Complex.continuous_conj.comp (continuous_subtype_val.comp
      (g.continuous.comp Φ.continuous))).neg
  obtain ⟨F, δ', σ', D, hF, hlow, hs₀, hcore, hlong, htor, hmap, htip, hfar⟩ :=
    exists_tubeFrame_of_upperArcs hC hφ Φ hS R.isRadialBands R.isPreconnected_compl
      R.boundsSingularDisc f hf1 hside hmer hpar
      (R.isUpperArcs hι hθc (fun i => (isOpenEmbedding_chart hφ i).continuous) fun i v =>
        h.angle_turn (h.mem_page i _).1 (h.mem_page i _).2 _)
      (by linarith [R.angle_mem.2, Real.pi_pos]) (by linarith [R.angle_mem.1, Real.pi_pos]) hx₀
      R.notMem_meridian hN
  refine ⟨F, δ', σ', D, hF, hlow, hs₀, hcore, hlong, htor, htip,
    ⟨r, hr, hrm, hrp, fun p s e => ?_⟩, hfar⟩
  rw [hmap]
  refine hfg _ s (Circle.ext ?_)
  rw [hθg, neg_inj, Circle.exp_neg, Circle.coe_inv_eq_conj, (starRingEnd ℂ).injective.eq_iff] at e
  exact e

end FurtherProofs.ContactClass

end
