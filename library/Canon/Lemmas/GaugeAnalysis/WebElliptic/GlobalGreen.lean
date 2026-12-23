/-
The extended Hessian is symmetric on a closed bifold without singular set.
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Canon.Lemmas.Manifold.DifferentialOperator.FiniteVolume
import Canon.Lemmas.GaugeAnalysis.WebElliptic.ChartGreen
import Canon.Lemmas.GaugeAnalysis.WebElliptic.FreeOperator
import Canon.Lemmas.GaugeAnalysis.WebElliptic.VolumeRatio

/-!
# Green's identity on a closed bifold

On a closed bifold without singular set the product of two pairs of forms has a density against the
Riemannian measure of any metric of the manifold, and the unperturbed extended Hessian is symmetric
for the integral of this density.

## Main definitions

* `GaugeAnalysis.pairProduct`: the product of two pairs, as a function on the manifold.

## Main results

* `GaugeAnalysis.integral_pairProduct_eq`: its integral, in a chart section.
* `GaugeAnalysis.integral_pairProduct_freePart_symm`: **Green's identity**.
-/

open Filter Set InstantonWeb GaugeAnalysis.Marking MeasureTheory Manifold Bundle
open scoped Manifold ContDiff Topology
open FarTopology.Excision.FrameHolonomy (isRotation_star)

set_option maxSynthPendingDepth 3

noncomputable section

namespace GaugeAnalysis

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Coord 3) M] [IsManifold (𝓡 3) ∞ M]
  (G : ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
    (fun x : M => TangentSpace (𝓡 3) x))
  {A : BifoldAtlas 3 (𝓡 3) M (∅ : Set M)} {P : BifoldBundle A} {B : FrameOneForm A}
  {g : BifoldMetric A}

omit [IsManifold (𝓡 3) ∞ M] in
/-- The density of two pairs of forms changes by the absolute Jacobian. -/
theorem pairDensity_lift (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) {i j : A.Index} {U : Set (Coord 3)} {ψ : Coord 3 → Coord 3}
    (hl : A.IsLift i j U ψ) {r : Coord 3} (hr : r ∈ U) :
    pairDensity g i u v r = |(jacobian ψ r).det| * pairDensity g j u v (ψ r) := by
  have hreg := isRegularPoint_of_mem_domain (hl.2.1 hr)
  have hT := P.isRotation i j r (ψ r) hreg (isRegularPoint_of_mem_domain (hl.2.2.1 hr))
    (hl.2.2.2.2 r hr).symm
  set T := P.transition i j r (ψ r)
  have hz : ∀ {w : FramePair A}, w ∈ pairForms P →
      w.1 i r = star T * w.1 j (ψ r) * T := fun {w} hw => by
    rw [mul_assoc, hw.1.2.2.2 i j U ψ hl r hr hreg.2, ← mul_assoc, hT.1, one_mul]
  have hi : innerEnd (u.1 i r) (v.1 i r) = innerEnd (u.1 j (ψ r)) (v.1 j (ψ r)) := by
    have h := innerEnd_conj (isRotation_star hT) (u.1 j (ψ r)) (v.1 j (ψ r))
    rw [star_star] at h
    rw [hz hu, hz hv, h]
  obtain ⟨hdet, -⟩ := gram_congruence (det_jacobian_lift_ne_zero hl hr hreg)
    (g.gram_lift i j U ψ hl r hr)
  have hs : Real.sqrt (g.gram i r).det =
      |(jacobian ψ r).det| * Real.sqrt (g.gram j (ψ r)).det := by
    rw [hdet, show (jacobian ψ r).det * (g.gram j (ψ r)).det * (jacobian ψ r).det =
      (jacobian ψ r).det ^ 2 * (g.gram j (ψ r)).det by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]
  rw [pairDensity, pairDensity, hi, hs, innerDensity_lift g hu.2 hv.2 hl hr hreg]
  ring

/-- The product of two pairs of forms, as a density against the measure of `G`. -/
def pairProduct (g : BifoldMetric A) (P : BifoldBundle A) (u v : FramePair A) (p : M) : ℝ :=
  pairDensity g ((pairCore P).indexAt p).index u v (((pairCore P).indexAt p).toFun p) /
    pullbackDensity G ((pairCore P).indexAt p).index (((pairCore P).indexAt p).toFun p)

/-- The product read in any chart. -/
theorem pairProduct_chart (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) {i : A.Index} {x : Coord 3} (hx : x ∈ A.domain i) :
    pairProduct G g P u v (A.chart i x) = pairDensity g i u v x / pullbackDensity G i x := by
  have hl := isLift_chartChange ((pairCore P).indexAt (A.chart i x)) i
  have hr : x ∈ changeDomain ((pairCore P).indexAt (A.chart i x)) i :=
    ⟨hx, (pairCore P).mem_baseSet_at (A.chart i x)⟩
  have hJ := abs_ne_zero.2 (det_jacobian_lift_ne_zero hl hr (isRegularPoint_of_mem_domain hx))
  rw [pairDensity_lift g hu hv hl hr, pullbackDensity_lift G hl hr, mul_div_mul_left _ _ hJ]
  rfl

/-- The product of two pairs of forms is continuous. -/
theorem continuous_pairProduct (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) : Continuous (pairProduct G g P u v) := by
  refine continuous_iff_continuousAt.2 fun p => ?_
  obtain ⟨σ, hp⟩ := exists_chartSection_mem A p
  have hx := (A.isOpen_domain σ.index).mem_nhds (σ.mapsTo hp)
  have hc : ContinuousAt (fun x => pairDensity g σ.index u v x / pullbackDensity G σ.index x)
      (σ.toFun p) :=
    ((contDiffOn_pairDensity g hu hv σ.index).continuousOn.continuousAt hx).div₀
      ((contDiffOn_pullbackDensity G σ.index).1.continuousOn.continuousAt hx)
      ((contDiffOn_pullbackDensity G σ.index).2 _ (σ.mapsTo hp)).ne'
  refine (hc.comp (σ.continuousAt_toFun hp)).congr ?_
  filter_upwards [σ.isOpen_baseSet.mem_nhds hp] with q hq
  rw [Function.comp_apply, ← pairProduct_chart G g hu hv (σ.mapsTo hq), σ.chart_toFun q hq]

variable [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M]

/-- The product of two pairs of forms is integrable. -/
theorem integrable_pairProduct (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) :
    Integrable (pairProduct G g P u v) (Riemannian.volumeMeasure G) := by
  have := Riemannian.volumeMeasure_isFiniteMeasure G
  exact (continuous_pairProduct G g hu hv).integrable_of_hasCompactSupport
    (HasCompactSupport.intro isCompact_univ fun x hx => (hx (mem_univ x)).elim)

omit [CompactSpace M] [T2Space M] in
/-- The integral of the product, when it is supported over a compact part of a section. -/
theorem integral_pairProduct_eq (g : BifoldMetric A) {u v : FramePair A} (hu : u ∈ pairForms P)
    (hv : v ∈ pairForms P) (σ : ChartSection A) {C : Set M}
    (hCσ : C ⊆ σ.baseSet)
    (h0 : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ C → pairDensity g i u v x = 0) :
    ∫ p, pairProduct G g P u v p ∂Riemannian.volumeMeasure G =
      ∫ x in σ.toFun '' C, pairDensity g σ.index u v x := by
  have hsupp : Function.support (pairProduct G g P u v) ⊆ σ.baseSet := fun p hp => hCσ <| by
    by_contra h
    refine hp ?_
    have hq := (pairCore P).mem_baseSet_at p
    rw [pairProduct, h0 _ _ (ChartSection.mapsTo _ hq)
      (by rwa [ChartSection.chart_toFun _ p hq]), zero_div]
  rw [integral_eq_setIntegral_section G σ (continuous_pairProduct G g hu hv) hsupp,
    setIntegral_congr_fun (g := pairDensity g σ.index u v)
      (isOpen_sectionTarget σ).measurableSet fun x hx => by
        simp only [pairProduct_chart G g hu hv hx.1.1]
        exact mul_div_cancel₀ _ ((contDiffOn_pullbackDensity G σ.index).2 x hx.1.1).ne']
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
    (isOpen_sectionTarget σ).measurableSet (fun x hx => ?_) fun x hx => ?_
  · obtain ⟨p, hp, rfl⟩ := hx
    exact (sectionChart σ).map_source (hCσ hp)
  · exact h0 σ.index x hx.1.1.1 fun h => hx.2 ⟨_, h, hx.1.2⟩

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] [IsManifold (𝓡 3) ∞ M] in
/-- Where a pair vanishes nearby, its image under the Hessian vanishes. -/
theorem freePart_eq_zero_of_eventually (g : BifoldMetric A) {v : FramePair A} {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i)
    (h : ∀ᶠ y in 𝓝 x, v.1 i y = 0 ∧ v.2 i y = 0) :
    (freePart g B v).1 i x = 0 ∧ (freePart g B v).2 i x = 0 := by
  have hc : ∀ (μ : Fin 3) {f : Coord 3 → End3}, f =ᶠ[𝓝 x] 0 → covAt (B i) μ f x = 0 :=
    fun μ f hf => by simp [covAt, pderiv, hf.fderiv_eq, hf.eq_of_nhds]
  have hγ : ∀ μ, covAt (B i) μ (v.1 i) x = 0 := fun μ => hc μ (h.mono fun y hy => hy.1)
  have hb : ∀ μ ν, covAt (B i) μ (fun y => v.2 i y ν) x = 0 := fun μ ν =>
    hc μ (h.mono fun y hy => by simp [hy.2])
  have hR : ∀ μ, covAt (B i) μ (raised g v.2 i μ) x = 0 := fun μ =>
    hc μ (h.mono fun y hy => by simp [raised, hy.2])
  refine ⟨?_, funext fun μ => ?_⟩
  · rw [show (freePart g B v).1 i x = (Real.sqrt (g.gram i x).det)⁻¹ •
        ∑ μ, covAt (B i) μ (raised g v.2 i μ) x by simp [freePart, hx, covAdjoint, covAt]]
    simp [hR]
  · rw [show (freePart g B v).2 i x μ = starTwo g (covCurl B v.2) i x μ -
        covAt (B i) μ (v.1 i) x by simp [freePart, hx, covDeriv, covAt]]
    simp [starTwo, covCurl_eq, hb, hγ]

/-- Green's identity against a pair supported over a compact part of a section. -/
theorem integral_pairProduct_freePart_symm_of_support (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) {u v : FramePair A} (hu : u ∈ pairForms P) (hv : v ∈ pairForms P)
    (σ : ChartSection A) {C : Set M} (hC : IsCompact C) (hCσ : C ⊆ σ.baseSet)
    (h0 : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∉ C → v.1 i x = 0 ∧ v.2 i x = 0) :
    ∫ p, pairProduct G g P (freePart g B u) v p ∂Riemannian.volumeMeasure G =
      ∫ p, pairProduct G g P u (freePart g B v) p ∂Riemannian.volumeMeasure G := by
  have hz : ∀ (a : FramePair A) {b : FramePair A} {i : A.Index} {x : Coord 3},
      b.1 i x = 0 → b.2 i x = 0 → pairDensity g i a b x = 0 := fun a b i x h1 h2 => by
    simp [pairDensity, Perturbation.innerDensity, h1, h2, innerEnd]
  rw [integral_pairProduct_eq G g (freePart_mem g hA hB hu) hv σ hCσ
      fun i x hx hxC => hz _ (h0 i x hx hxC).1 (h0 i x hx hxC).2,
    integral_pairProduct_eq G g hu (freePart_mem g hA hB hv) σ hCσ fun i x hx hxC => ?_]
  · refine integral_pairDensity_freePart_symm g hA hB hu hv (isOpen_sectionTarget σ)
      (fun x hx => hx.1.1) (hC.image_of_continuousOn (σ.contMDiffOn_toFun.continuousOn.mono hCσ))
      ?_ fun x hx => h0 _ x hx.1.1.1 fun h => hx.2 ⟨_, h, hx.1.2⟩
    rintro _ ⟨p, hp, rfl⟩
    exact (sectionChart σ).map_source (hCσ hp)
  · have hn : ∀ᶠ y in 𝓝 x, y ∈ A.domain i ∧ A.chart i y ∉ C :=
      Filter.inter_mem ((A.isOpen_domain i).mem_nhds hx)
        (((A.continuousOn_chart i).continuousAt ((A.isOpen_domain i).mem_nhds hx)).preimage_mem_nhds
          (hC.isClosed.isOpen_compl.mem_nhds hxC))
    obtain ⟨h1, h2⟩ := freePart_eq_zero_of_eventually (B := B) g hx
      (hn.mono fun y hy => h0 i y hy.1 hy.2)
    exact hz _ h1 h2

omit [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- A pair of forms times a function is a pair of forms. -/
theorem exists_smulPair (f : C^∞⟮𝓡 3, M; 𝓘(ℝ, ℝ), ℝ⟯) (v : pairForms P) :
    ∃ w : pairForms P, ∀ i, ∀ x ∈ A.domain i,
      pairValue w.1 i x = f (A.chart i x) • pairValue v.1 i x := by
  refine ⟨pairSectionsEquiv P (contMDiffSections.smulFun f ((pairSectionsEquiv P).symm v)),
    fun i x hx => ?_⟩
  rw [pairSectionsEquiv_apply, sectionValue_smulFun f _ hx, ← pairSectionsEquiv_apply,
    LinearEquiv.apply_symm_apply]

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The components of a pair of forms from its coefficients. -/
theorem components_eq {w : FramePair A} (hw : w ∈ pairForms P) (i : A.Index) (x : Coord 3) :
    w.1 i x = (pairValue w i x).1 ∧ ∀ μ, w.2 i x μ = (pairValue w i x).2 μ :=
  ⟨(congrArg Subtype.val (skewPart_coe ⟨_, hw.1.2.2.1 i x⟩)).symm,
    fun μ => (congrArg Subtype.val (skewPart_coe ⟨_, hw.2.2.2.1 i x μ⟩)).symm⟩

omit [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [MeasurableSpace M] [BorelSpace M] in
/-- The product is additive in the second pair. -/
theorem pairDensity_sum_right {ι : Type*} (g : BifoldMetric A) (i : A.Index) (x : Coord 3)
    (u : FramePair A) (s : Finset ι) (w : ι → FramePair A) :
    pairDensity g i u (∑ k ∈ s, w k) x = ∑ k ∈ s, pairDensity g i u (w k) x := by
  simp only [pairDensity, Perturbation.innerDensity, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply,
    innerEnd_sum_right, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (s := s)]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm

/-- **Green's identity.**  The unperturbed extended Hessian is symmetric. -/
theorem integral_pairProduct_freePart_symm (g : BifoldMetric A) (hA : A.IsOriented)
    (hB : P.IsConnection B) {u v : FramePair A} (hu : u ∈ pairForms P) (hv : v ∈ pairForms P) :
    ∫ p, pairProduct G g P (freePart g B u) v p ∂Riemannian.volumeMeasure G =
      ∫ p, pairProduct G g P u (freePart g B v) p ∂Riemannian.volumeMeasure G := by
  classical
  choose σ hσ using fun p : M => exists_chartSection_mem A p
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun p => (σ p).baseSet)
    (fun p => (σ p).isOpen_baseSet) fun p _ => mem_iUnion.2 ⟨p, hσ p⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) isClosed_univ
    (fun k : t => (σ k).baseSet) (fun k => (σ k).isOpen_baseSet) fun p hp => by
      obtain ⟨q, hq, hpq⟩ := mem_iUnion₂.1 (ht hp)
      exact mem_iUnion.2 ⟨⟨q, hq⟩, hpq⟩
  choose w hw using fun k : t => exists_smulPair (ρ k) ⟨v, hv⟩
  have hsum : v = ∑ k, ((w k).1 : FramePair A) := by
    refine eq_of_pairValue_eq hv (Submodule.sum_mem _ fun k _ => (w k).2) fun i x hx => ?_
    have h1 : ∑ k, ρ k (A.chart i x) = 1 := by
      rw [← finsum_eq_sum_of_fintype]
      exact ρ.sum_eq_one (mem_univ _)
    have h2 : pairValue (∑ k, ((w k).1 : FramePair A)) i x = ∑ k, pairValue (w k).1 i x :=
      map_sum (AddMonoidHom.mk' (fun u : FramePair A => pairValue u i x) fun _ _ =>
        PairFibre.ext (map_add skewPart _ _) fun _ => map_add skewPart _ _) _ _
    rw [h2, Finset.sum_congr rfl fun k _ => hw k i x hx, ← Finset.sum_smul, h1, one_smul]
  have hstep : ∀ k, ∫ p, pairProduct G g P (freePart g B u) (w k).1 p ∂Riemannian.volumeMeasure G =
      ∫ p, pairProduct G g P u (freePart g B (w k).1) p ∂Riemannian.volumeMeasure G := fun k =>
    integral_pairProduct_freePart_symm_of_support G g hA hB hu (w k).2 (σ k)
      (isClosed_tsupport _).isCompact (hρ k) fun i x hx hxC => by
        obtain ⟨h1, h2⟩ := components_eq (w k).2 i x
        have hz : pairValue (w k).1 i x = 0 := by
          rw [hw k i x hx, image_eq_zero_of_notMem_tsupport hxC, zero_smul]
        exact ⟨by rw [h1, hz]; rfl, funext fun μ => by rw [h2 μ, hz]; rfl⟩
  have hfree : freePart g B v = ∑ k, freePart g B (w k).1 :=
    (congrArg (freePart g B) (hsum.trans (Submodule.coe_sum _ _ _).symm)).trans
      ((congrArg Subtype.val (map_sum (freeHessian g hA hB (P := P)) w Finset.univ)).trans
        (Submodule.coe_sum _ _ _))
  have hsplit : ∀ {a : FramePair A}, a ∈ pairForms P → ∀ b : t → FramePair A,
      (∀ k, b k ∈ pairForms P) →
        ∫ p, pairProduct G g P a (∑ k, b k) p ∂Riemannian.volumeMeasure G =
          ∑ k, ∫ p, pairProduct G g P a (b k) p ∂Riemannian.volumeMeasure G := fun ha b hb => by
    rw [← integral_finsetSum _ fun k _ => integrable_pairProduct G g ha (hb k)]
    simp only [pairProduct, pairDensity_sum_right, Finset.sum_div]
  rw [hfree, hsplit hu _ fun k => freePart_mem g hA hB (w k).2]
  conv_lhs => rw [hsum, hsplit (freePart_mem g hA hB hu) _ fun k => (w k).2]
  exact Finset.sum_congr rfl fun k _ => hstep k

end GaugeAnalysis

end
