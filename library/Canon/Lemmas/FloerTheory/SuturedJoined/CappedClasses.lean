/-
Classes of a capping join generators with one Spin^c structure.
-/
import Canon.Lemmas.FloerAnalysis.CLS.ClassFromDomain
import Canon.Lemmas.FloerAnalysis.CLS.DomainJump
import Canon.Lemmas.FloerAnalysis.CLS.Sides
import Canon.Lemmas.Sutured.CappedDiagram.Counts
import Canon.Lemmas.Sutured.CountedSpinc

/-!
# Classes of a capping and structures of the diagram

The domain of a class on a capping, less its value at the basepoint, is a function of compact
support on the surface of the diagram that jumps like corners from one generator to the other and
back.  So generators joined on a capping have one `Spin^c` structure.

## Main results

* `FarFloer.Sutured.hasJump_comp_of_isCapOff`: jumps read back from a capped surface.
* `FarFloer.Sutured.exists_jumps_of_capped_class`: the domain on the diagram.
* `FarFloer.Sutured.exists_isGeneratorSpinc_of_capped_class`: one structure.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis Sutured
  SymmetricProductSpace

noncomputable section

namespace FarFloer.Sutured

section Jump

variable {S Y : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {K : Set S}
  {ι : OpenPartialHomeomorph S Y}

/-- **Jumps are read back** along the open part of a capped surface, for a function that is
constant near the points off the curve. -/
theorem hasJump_comp_of_isCapOff (hι : Surface.CapOff.IsCapOff K ι) {c : Circle → S}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hsub : range c ⊆ ι.source) (hinj : Injective (ι ∘ c))
    (hc' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => (ι ∘ c) (Circle.exp θ))
    (hv : ∀ s, velocity (ι ∘ c) s ≠ 0) {g : Y → ℤ} {θ : ℝ}
    (hg : ∀ᶠ y in 𝓝 ((ι ∘ c) (Circle.exp θ)), y ∉ range (ι ∘ c) → ∀ᶠ z in 𝓝 y, g z = g y)
    {n : ℤ} (hn : HasJump g (ι ∘ c) θ n) : HasJump (g ∘ ι) c θ n := by
  set p := c (Circle.exp θ) with hp
  set v := velocity c (Circle.exp θ)
  set a := Surface.CapOff.chartFactor ι p
  have hps : p ∈ ι.source := hsub (mem_range_self _)
  have hw : velocity (ι ∘ c) (Circle.exp θ) = a * v := hι.velocity_comp hc hps
  have hcv : coordVelocity (ι ∘ c) (ι p) (Circle.exp θ) = a * v := by
    rw [coordVelocity, comp_apply, ← hp, tangentCoordChange_self (mem_extChartAt_source (ι p)),
      hw]
  obtain ⟨L, R, hLR⟩ := exists_sides hinj hc' hv (x₀ := ι p) (mem_chart_source ℂ (ι p)) hg
  obtain ⟨-, hσ⟩ := hLR.self_of_nhds
  have h0 : sidePoint c θ 0 = p := by
    simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
    exact (chartAt ℂ p).left_inv (mem_chart_source ℂ p)
  have hright : 0 < ((starRingEnd ℂ) (a * v) * (Complex.I * (a * v))).im := by
    rw [mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.I_mul_im, Complex.ofReal_re]
    exact Complex.normSq_pos.2 (hw ▸ hv _)
  -- the side points of the image curve
  have h1 : HasDerivAt (fun ε => chartAt ℂ (ι p) (sidePoint (ι ∘ c) θ ε))
      (Complex.I * (a * v)) 0 :=
    hcv ▸ hasDerivAt_chartAt_sidePoint (mem_chart_source ℂ (ι p))
  have hev₁ := hσ (sidePoint (ι ∘ c) θ)
    (by
      simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
      exact (chartAt ℂ (ι p)).left_inv (mem_chart_source ℂ (ι p)))
    (by
      rw [ContinuousAt, show sidePoint (ι ∘ c) θ 0 = ι p by
        simp only [sidePoint, Complex.ofReal_zero, zero_mul, add_zero]
        exact (chartAt ℂ (ι p)).left_inv (mem_chart_source ℂ (ι p))]
      exact tendsto_sidePoint _ _) _ h1 (hcv ▸ hright)
  -- the images of the side points
  have hl : HasDerivAt (fun ε : ℝ => chartAt ℂ p p + (ε : ℂ) * (Complex.I * v))
      (Complex.I * v) 0 :=
    (((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const
      (Complex.I * v)).const_add (chartAt ℂ p p)).congr_deriv (by simp)
  have h2 : HasDerivAt (fun ε => chartAt ℂ (ι p) (ι (sidePoint c θ ε)))
      (Complex.I * (a * v)) 0 := by
    have hf := Surface.CapOff.hasDerivAt_chartFactor
      ((hι.mdifferentiableOn p hps).mdifferentiableAt (ι.open_source.mem_nhds hps))
    exact ((hf.hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt_of_eq (0 : ℝ) hl
      (by simp [hp])).congr_deriv (by simp [a]; ring)
  have hev₂ := hσ (fun ε => ι (sidePoint c θ ε)) (by rw [h0]; rfl)
    (by
      refine ContinuousAt.comp_of_eq (ι.continuousAt hps) ?_ h0
      rw [ContinuousAt, h0]
      exact tendsto_sidePoint _ _) _ h2 (hcv ▸ hright)
  have hnLR : n = L - R := by
    obtain ⟨ε, hε, -, -, hL, hR⟩ := ((hn : ∀ᶠ ε in _, _).and hev₁).exists
    rw [← hε, hL, hR]
  filter_upwards [hev₂] with ε ⟨_, _, hL, hR⟩
  rw [hnLR, comp_apply, comp_apply, hL, hR]

end Jump

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} [Nonempty D.Surface] {K : Set D.Surface}
  (C : D.Capping K)

omit [Nonempty D.Surface] in
/-- **The domain of a class on a capping, read on the diagram**: a function of compact support,
constant on the regions, with the jumps of corners from `x` to `y` and back. -/
theorem exists_jumps_of_capped_class {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x : SymmetricProductSpace C.Closed D.size) (C.generatorEquiv y).1) :
    ∃ (n : D.Surface → ℤ) (a₀ a₁ b₀ b₁ : Fin D.size → ℝ),
      (∀ u ∈ ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ,
        ∀ w ∈ connectedComponentIn ((⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k))ᶜ u,
          n w = n u) ∧
      IsCompact (closure C.map.source) ∧ (∀ u ∉ closure C.map.source, n u = 0) ∧
      SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (a₀ k))) = (x : D.SymProduct) ∧
      SymmetricProductSpace.mk (fun k => D.lower k (Circle.exp (a₁ k))) = (y : D.SymProduct) ∧
      SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (b₀ k))) = (y : D.SymProduct) ∧
      SymmetricProductSpace.mk (fun k => D.upper k (Circle.exp (b₁ k))) = (x : D.SymProduct) ∧
      (∀ k θ, (∀ j, D.lower k (Circle.exp θ) ∉ range (D.upper j)) →
        HasJump n (D.lower k) θ (crossCount θ (a₀ k) (a₁ k))) ∧
      ∀ k θ, (∀ j, D.upper k (Circle.exp θ) ∉ range (D.lower j)) →
        HasJump n (D.upper k) θ (crossCount θ (b₀ k) (b₁ k)) := by
  classical
  have : T2Space D.Surface := D.t2Space_surface
  set T := (⋃ k, range (D.lower k)) ∪ ⋃ k, range (D.upper k) with hT
  set Uc := offCurves (range ∘ C.lower) (range ∘ C.upper)
  obtain ⟨g, hg⟩ := exists_isDomain φ
  obtain ⟨a₀, a₁, b₀, b₁, hax, hay, hby, hbx, hjA, hjB⟩ :=
    exists_boundary_jumps C.isCurveFamily_lower' C.isCurveFamily_upper' hg
  have hTs : T ⊆ C.map.source :=
    union_subset (iUnion_subset C.lower_mem_source) (iUnion_subset C.upper_mem_source)
  have hTc : IsCompact T := (D.isCompact_iUnion_range D.isCurveFamily_lower).union
    (D.isCompact_iUnion_range D.isCurveFamily_upper)
  have hUc : Uc = (C.map '' T)ᶜ := by
    simp only [Uc, hT, image_union, image_iUnion, offCurves, curveUnion, comp_apply,
      BalancedDiagram.Capping.lower, BalancedDiagram.Capping.upper, range_comp]
  have hconst : ∀ p ∈ Uc, ∀ q ∈ connectedComponentIn Uc p, g q = g p := fun p hp q hq =>
    hg.eq_of_mem_connectedComponentIn C.isCurveFamily_lower'.isClosed_range
      C.isCurveFamily_upper'.isClosed_range hp hq
  have hmem : ∀ {p}, p ∈ C.map.source → p ∉ T → C.map p ∈ Uc := fun {p} hp hpT => by
    rw [hUc]
    rintro ⟨q, hq, he⟩
    exact hpT (C.map.injOn (hTs hq) hp he ▸ hq)
  -- the domain less its value at the basepoint
  set n : D.Surface → ℤ := C.map.source.indicator fun p => g (C.map p) - g C.base with hn
  have hn0 : ∀ p ∉ T, ¬ connectedComponentIn Tᶜ p ⊆ C.map.source → n p = 0 := fun p hpT hR => by
    by_cases hp : p ∈ C.map.source
    · rw [hn, indicator_of_mem hp]
      have hb := C.isCapOff.subset_connectedComponentIn hTc hTs hp hpT hR C.base_notMem
      rw [← hUc] at hb
      simp [hconst _ (hmem hp hpT) _ hb]
    · exact indicator_of_notMem hp _
  have hnc : ∀ u ∈ Tᶜ, ∀ w ∈ connectedComponentIn Tᶜ u, n w = n u := fun u hu w hw => by
    by_cases hsub : connectedComponentIn Tᶜ u ⊆ C.map.source
    · rw [hn, indicator_of_mem (hsub hw), indicator_of_mem (hsub (mem_connectedComponentIn hu))]
      refine congrArg (· - g C.base) (hconst _ (hmem (hsub (mem_connectedComponentIn hu)) hu) _ ?_)
      refine (isPreconnected_connectedComponentIn.image _ (C.map.continuousOn.mono hsub))
        |>.subset_connectedComponentIn (mem_image_of_mem _ (mem_connectedComponentIn hu)) ?_
        (mem_image_of_mem _ hw)
      rintro _ ⟨q, hq, rfl⟩
      exact hmem (hsub hq) (connectedComponentIn_subset _ _ hq)
    · rw [hn0 u hu hsub, hn0 w (connectedComponentIn_subset _ _ hw)
        (connectedComponentIn_eq hw ▸ hsub)]
  -- its ends
  have hends : ∀ {c : Fin D.size → Circle → D.Surface} (_ : ∀ k, range (c k) ⊆ C.map.source)
      {a : Fin D.size → ℝ} {z : D.Generator},
      SymmetricProductSpace.mk (fun k => C.map (c k (Circle.exp (a k)))) =
          (C.generatorEquiv z : SymmetricProductSpace C.Closed D.size) →
        SymmetricProductSpace.mk (fun k => c k (Circle.exp (a k))) = (z : D.SymProduct) := by
    intro c hc a z he
    refine (Stab.mapPoints D.size C.map).injOn (fun q hq => ?_) (C.torus_facts.1.2.2.1 z.2.1)
      ((map_mk C.map _).trans he)
    obtain ⟨k, rfl⟩ := mem_points_mk.1 hq
    exact hc k (mem_range_self _)
  -- its jumps
  have hjump : ∀ {c : Fin D.size → Circle → D.Surface}
      (_ : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (c k))
      (hs : ∀ k, range (c k) ⊆ C.map.source)
      (_ : IsCurveFamily fun k => C.map ∘ c k) (k : Fin D.size) (θ : ℝ) (m : ℤ),
      (∀ᶠ y in 𝓝 (C.map (c k (Circle.exp θ))), y ∉ range (C.map ∘ c k) → y ∈ Uc) →
      HasJump g (C.map ∘ c k) θ m → HasJump n (c k) θ m := by
    intro c hce hs hcf k θ m hnear hj
    have h := (hasJump_comp_of_isCapOff C.isCapOff (hce k).contMDiff (hs k) (hcf.injective k)
      (hcf.contMDiff k) (hcf.velocity_ne_zero k) (hnear.mono fun y hy hyr => hg.eventually_eq
        C.isCurveFamily_lower' C.isCurveFamily_upper' (hy hyr)) hj).sub
      (hasJump_const (g C.base))
    rw [sub_zero] at h
    have hs' := C.map.open_source.mem_nhds (hs k (mem_range_self (Circle.exp θ)))
    have hneg : Tendsto (fun ε : ℝ => sidePoint (c k) θ (-ε)) (𝓝[>] 0) (𝓝 _) :=
      (tendsto_sidePoint _ _).comp
        ((continuous_neg.tendsto' 0 0 neg_zero).mono_left nhdsWithin_le_nhds)
    filter_upwards [h, ((tendsto_sidePoint (c k) θ).mono_left nhdsWithin_le_nhds).eventually hs',
      hneg.eventually hs'] with ε he h1 h2
    rw [hn, indicator_of_mem h1, indicator_of_mem h2]
    exact he
  refine ⟨n, a₀, a₁, b₀, b₁, hnc, C.isCapOff.isCompact_closure,
    fun u hu => indicator_of_notMem (fun h => hu (subset_closure h)) _,
    hends C.lower_mem_source hax, hends C.lower_mem_source hay, hends C.upper_mem_source hby,
    hends C.upper_mem_source hbx, fun k θ hθ => ?_, fun k θ hθ => ?_⟩
  · refine hjump D.lower_isSmoothEmbedding C.lower_mem_source C.isCurveFamily_lower' k θ _ ?_
      (hjA k θ fun j ⟨s, hs⟩ => hθ j ⟨s, C.map.injOn (C.upper_mem_source j (mem_range_self s))
        (C.lower_mem_source k (mem_range_self _)) hs⟩)
    have hother : IsClosed
        ((⋃ (i) (_ : i ≠ k), range (C.lower i)) ∪ ⋃ j, range (C.upper j)) :=
      ((Set.toFinite _).isClosed_biUnion fun i _ => C.isCurveFamily_lower'.isClosed_range i).union
        (isClosed_iUnion_of_finite fun j => C.isCurveFamily_upper'.isClosed_range j)
    filter_upwards [hother.isOpen_compl.mem_nhds (x := C.map (D.lower k (Circle.exp θ))) (by
      rintro (h | h)
      · obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (C.lower_disjoint hi) hm (mem_range_self _)
      · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
        exact hθ j ⟨s, C.map.injOn (C.upper_mem_source j (mem_range_self s))
          (C.lower_mem_source k (mem_range_self _)) hs⟩)] with y hy hyk
    rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · rcases eq_or_ne i k with rfl | hik
      exacts [hyk hi, hy (Or.inl (mem_iUnion₂.2 ⟨i, hik, hi⟩))]
    · exact hy (Or.inr (mem_iUnion.2 ⟨i, hi⟩))
  · refine hjump D.upper_isSmoothEmbedding C.upper_mem_source C.isCurveFamily_upper' k θ _ ?_
      (hjB k θ fun j ⟨s, hs⟩ => hθ j ⟨s, C.map.injOn (C.lower_mem_source j (mem_range_self s))
        (C.upper_mem_source k (mem_range_self _)) hs⟩)
    have hother : IsClosed
        ((⋃ j, range (C.lower j)) ∪ ⋃ (i) (_ : i ≠ k), range (C.upper i)) :=
      (isClosed_iUnion_of_finite fun j => C.isCurveFamily_lower'.isClosed_range j).union
        ((Set.toFinite _).isClosed_biUnion fun i _ => C.isCurveFamily_upper'.isClosed_range i)
    filter_upwards [hother.isOpen_compl.mem_nhds (x := C.map (D.upper k (Circle.exp θ))) (by
      rintro (h | h)
      · obtain ⟨j, s, hs⟩ := mem_iUnion.1 h
        exact hθ j ⟨s, C.map.injOn (C.lower_mem_source j (mem_range_self s))
          (C.upper_mem_source k (mem_range_self _)) hs⟩
      · obtain ⟨i, hi, hm⟩ := mem_iUnion₂.1 h
        exact disjoint_left.1 (C.upper_disjoint hi) hm (mem_range_self _))] with y hy hyk
    rintro (h | h) <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
    · exact hy (Or.inl (mem_iUnion.2 ⟨i, hi⟩))
    · rcases eq_or_ne i k with rfl | hik
      exacts [hyk hi, hy (Or.inr (mem_iUnion₂.2 ⟨i, hik, hi⟩))]

/-- **A class on a capping joins generators of one structure.** -/
theorem exists_isGeneratorSpinc_of_capped_class {x y : D.Generator}
    (φ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper))
      (C.generatorEquiv x : SymmetricProductSpace C.Closed D.size) (C.generatorEquiv y).1) :
    ∃ S, D.IsGeneratorSpinc x S ∧ D.IsGeneratorSpinc y S := by
  obtain ⟨n, a₀, a₁, b₀, b₁, hnc, hK, hn, hax, hay, hby, hbx, hA, hB⟩ :=
    exists_jumps_of_capped_class C φ
  exact BalancedDiagram.exists_isGeneratorSpinc_of_jumps hnc hK (fun u _ => hn u) hax hay hby hbx
    hA hB

end FarFloer.Sutured

end
