/-
The Euler measure on a capping of a domain over a nice picture.
-/
import Canon.Bridge.Proofs.Sutured.Decomposition.DomainBijection
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.SectionRegion
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.RiemannSurface.LocalBiholomorphism
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.SeveralVariables
import Canon.Lemmas.Sutured.CappedDiagram.ClassTransfer

/-!
# The Euler measure on a capping of a domain over a nice picture

Let the surface of a diagram lie over a nice picture.  Over the image of the surface in a capping
there are two sections of the fourth power of the tangent lines: that of the capped circles and the
one pulled back from that of the fine pair.  Both are positive on the tangent lines of the lower
circles and turned by phases on the upper ones that agree at the crossings, so their quotient has a
continuous logarithm on the circles and each region with closure in the image holds equally many
zeros of both.  So a function constant on the regions with compact support in the image has as
Euler measure on the capping that of its sum over the fibres in the fine pair, though it need not
be the domain of a class.

## Main results

* `FarFloer.Sutured.eulerMeasure_extend_eq`: the two Euler measures agree.
-/

noncomputable section

open Set Filter Topology HeegaardFloer HeegaardFloer.CurveFamily FloerAnalysis FloerAnalysis.Cells
open _root_.Sutured _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open scoped Manifold ContDiff ComplexConjugate
open Manifold (isLocalDiffeomorph_subtype_val)

namespace FarFloer.Sutured

section Lift

variable {U S : Type*} [TopologicalSpace U] [ChartedSpace ℂ U] [RiemannSurface U]
  [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {π : U → S}

/-- A continuous curve over a smooth curve along a local biholomorphism is smooth. -/
theorem contMDiff_lift (hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π) {g : ℝ → U} (hg : Continuous g)
    (hπg : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (π ∘ g)) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ g := by
  intro t
  obtain ⟨e, hte, heq, -, he⟩ := IND.exists_sheet hπ (g t)
  have hev : ∀ᶠ s in 𝓝 t, g s ∈ e.source :=
    hg.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hte)
  have ht : (π ∘ g) t ∈ e.target := by
    rw [Function.comp_apply, heq hte]
    exact e.map_source hte
  refine (((StableMappingClass.Moduli.contMDiffOn_real_of_mdifferentiableOn e.open_target
    (he.mdifferentiableOn (by simp))).contMDiffAt (e.open_target.mem_nhds ht)).comp t
      (hπg t)).congr_of_eventuallyEq ?_
  filter_upwards [hev] with s hs
  simp [heq hs, e.left_inv hs]

end Lift

/-- The crossings and their charts see the two families only through their points. -/
theorem crossingChart_congr_union {S : Type*} [TopologicalSpace S] {d d' : ℕ}
    {a b : Fin d → Set S} {a' b' : Fin d' → Set S} (ha : curveUnion a = curveUnion a')
    (hb : curveUnion b = curveUnion b') :
    (∀ p, IsCrossing a b p ↔ IsCrossing a' b' p) ∧
      ∀ p (h : IsCrossing a b p) (h' : IsCrossing a' b' p), crossingChart h = crossingChart h' := by
  have hchoose : ∀ {α : Type _} (P P' : α → Prop) (h : ∃ c, P c) (h' : ∃ c, P' c), P = P' →
      Classical.choose h = Classical.choose h' := by
    rintro α P _ h h' rfl
    rfl
  exact ⟨fun p => by simp only [IsCrossing, ha, hb],
    fun p h h' => hchoose _ _ h h' (by rw [ha, hb])⟩

/-- The point measures see the two families only through their points. -/
theorem pointMeasureAt_congr_union {S : Type*} [TopologicalSpace S] {d d' : ℕ}
    {a b : Fin d → Set S} {a' b' : Fin d' → Set S} (ha : curveUnion a = curveUnion a')
    (hb : curveUnion b = curveUnion b') (f : S → ℤ) :
    pointMeasureAt a b f = pointMeasureAt a' b' f := by
  funext p
  obtain ⟨hiff, hchart⟩ := crossingChart_congr_union ha hb
  unfold pointMeasureAt
  by_cases h : IsCrossing a b p
  · rw [dif_pos h, dif_pos ((hiff p).1 h), hchart p h ((hiff p).1 h)]
  · rw [dif_neg h, dif_neg (mt (hiff p).2 h)]

/-- The Euler measure sees the two families only through their points. -/
theorem eulerMeasure_congr_union {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d d' : ℕ}
    {a b : Fin d → Set S} {a' b' : Fin d' → Set S} (ha : curveUnion a = curveUnion a')
    (hb : curveUnion b = curveUnion b') (f : S → ℤ) :
    eulerMeasure a b f = eulerMeasure a' b' f := by
  classical
  obtain ⟨hiff, hchart⟩ := crossingChart_congr_union ha hb
  have hcount : ∀ R, FloerAnalysis.cornerCount a b R = FloerAnalysis.cornerCount a' b' R := by
    intro R
    rw [FurtherNotions.cornerCount_eq_ncard_crossings, FurtherNotions.cornerCount_eq_ncard_crossings]
    exact Set.ncard_congr (fun e _ => (⟨e.1.1, (hiff _).1 e.1.2⟩, e.2))
      (fun e he => by rwa [mem_ofPred_eq, hchart _ e.1.2] at he)
      (fun e e' _ _ h => by
        simp only [Prod.mk.injEq, Subtype.mk.injEq] at h
        exact Prod.ext (Subtype.ext h.1) h.2)
      fun e he => ⟨(⟨e.1.1, (hiff _).2 e.1.2⟩, e.2),
        by rwa [mem_ofPred_eq, hchart _ _ e.1.2], rfl⟩
  simp only [eulerMeasure, regions, hcount, show offCurves a b = offCurves a' b' by
    simp only [offCurves, ha, hb]]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C₀ : SurfaceCut D.Surface}
  {N : NicePicture D C₀} {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {E : BalancedDiagram γ'}
  {L : N.LiftedPair E.Surface} {K : Set E.Surface} (C : E.Capping K)
  (hlo : L.pair.union false = Manifold3.circleSet E.lower)
  (hup : L.pair.union true = Manifold3.circleSet E.upper)

include hlo hup in
/-- The circles of the pair lie in the domain of the capping. -/
theorem curve_mem_source (c : Bool) (i : Fin D.size) (t : Circle) :
    L.pair.curve c i t ∈ C.map.source := by
  have h : L.pair.curve c i t ∈ L.pair.union c := mem_iUnion.2 ⟨i, mem_range_self t⟩
  cases c
  · rw [hlo] at h
    exact iUnion_subset C.lower_mem_source h
  · rw [hup] at h
    exact iUnion_subset C.upper_mem_source h

/-- The image of the surface in the capping. -/
def cappedPart : TopologicalSpace.Opens C.Closed := ⟨C.map.target, C.map.open_target⟩

/-- The projection to the picture, on the image. -/
def cappedProj (L : N.LiftedPair E.Surface) (y : cappedPart C) : N.Closed :=
  L.proj (C.map.symm y)

/-- The projection on the image is a local biholomorphism. -/
theorem isLocalDiffeomorph_cappedProj :
    IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (cappedProj C L) := by
  obtain ⟨-, hsymm⟩ := C.contMDiffOn_omega
  have hval : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : cappedPart C → C.Closed) :=
    isLocalDiffeomorph_subtype_val _
  refine RiemannSurfaceInverse.isLocalDiffeomorph_of_mdifferentiable
    (L.isLocalDiffeomorph.isLocalHomeomorph.comp ?_) fun y => ?_
  · intro y
    obtain ⟨e, hye, he⟩ := hval.isLocalHomeomorph y
    refine ⟨e ≫ₕ C.map.symm, ⟨hye, ?_⟩, funext fun z => ?_⟩
    · show e y ∈ C.map.target
      rw [← congrFun he y]
      exact y.2
    · show C.map.symm (z : C.Closed) = C.map.symm (e z)
      rw [congrFun he z]
  · exact ((L.isLocalDiffeomorph.contMDiff.mdifferentiable (by simp)) _).comp y
      (((hsymm.mdifferentiableOn (by simp)).mdifferentiableAt
        (C.map.open_target.mem_nhds y.2)).comp y ((hval.contMDiff.mdifferentiable (by simp)) y))

/-- The fibres of the projection on the image are finite. -/
theorem finite_fibre_cappedProj (q : N.Closed) : (cappedProj C L ⁻¹' {q}).Finite :=
  (L.finite_fibre q).preimage' fun _ _ => Set.Subsingleton.finite fun a ha b hb =>
    Subtype.ext (C.map.symm.injOn a.2 b.2 (ha.trans (Eq.symm hb)))

include hlo hup in
/-- **The pair on the capping**: the images of the circles of the pair, with their parametrisations
over the picture. -/
theorem exists_cappedPair : ∃ (Q : CurvePair C.Closed D.size)
    (κ : Bool → Fin D.size → Circle → cappedPart C),
    (∀ c i t, Q.curve c i t = C.map (L.pair.curve c i t) ∧ (κ c i t : C.Closed) = Q.curve c i t ∧
      cappedProj C L (κ c i t) = N.coarse.curve c i t) ∧
    (∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => κ c i (Circle.exp θ)) ∧
    ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => Q.curve c i (Circle.exp θ) := by
  have hs := curve_mem_source C hlo hup
  set κ : Bool → Fin D.size → Circle → cappedPart C := fun c i t =>
    ⟨C.map (L.pair.curve c i t), C.map.map_source (hs c i t)⟩ with hκ
  have hπ := isLocalDiffeomorph_cappedProj C (L := L)
  have hκπ : ∀ c i, cappedProj C L ∘ κ c i = N.coarse.curve c i := fun c i => by
    rw [← L.curve_eq]
    funext t
    exact congrArg L.proj (C.map.left_inv (hs c i t))
  have hκc : ∀ c i, Continuous (κ c i) := fun c i => (C.map.continuousOn.comp_continuous
    ((L.pair.isCurveFamily c).continuous i) (hs c i)).subtype_mk _
  have hsm : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => κ c i (Circle.exp θ) := fun c i =>
    contMDiff_lift hπ ((hκc c i).comp Circle.exp.continuous) <| by
      show ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ fun θ : ℝ => cappedProj C L (κ c i (Circle.exp θ))
      have heq : (fun θ : ℝ => cappedProj C L (κ c i (Circle.exp θ))) =
          fun θ : ℝ => N.fine.curve c (N.refinement.index c i) (Circle.exp θ) := funext fun θ =>
        (congrFun (hκπ c i) _).trans (congrFun (N.refinement.curve_eq c i).symm _)
      rw [heq]
      exact N.contMDiff_fine _ _
  have hκ1 : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => κ c i (Circle.exp θ) :=
    fun c i => (hsm c i).of_le (by simp)
  have hval : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : cappedPart C → C.Closed) :=
    isLocalDiffeomorph_subtype_val _
  have hvel : ∀ c i t, velocity (Subtype.val ∘ κ c i) t =
      IND.chartDeriv (Subtype.val : cappedPart C → C.Closed) (κ c i t) * velocity (κ c i) t :=
    fun c i t => IND.velocity_comp hval (hκ1 c i) t
  have hvel' : ∀ c i t, velocity (N.coarse.curve c i) t =
      IND.chartDeriv (cappedProj C L) (κ c i t) * velocity (κ c i) t := fun c i t => by
    rw [← hκπ c i]
    exact IND.velocity_comp hπ (hκ1 c i) t
  have hfam : ∀ c, IsCurveFamily fun i => Subtype.val ∘ κ c i := fun c =>
    ⟨fun i s t h => (L.pair.isCurveFamily c).injective i (C.map.injOn (hs c i s) (hs c i t) h),
      fun i j hij => Set.disjoint_left.2 fun z ⟨s, hz⟩ ⟨t, hz'⟩ => Set.disjoint_left.1
        ((L.pair.isCurveFamily c).disjoint hij) ⟨s, rfl⟩
        ⟨t, C.map.injOn (hs c j t) (hs c i s) (hz'.trans hz.symm)⟩,
      fun i => contMDiff_subtype_val.comp (hκ1 c i), fun i t h => by
        rw [hvel, mul_eq_zero, or_iff_right (IND.hasDerivAt_chartDeriv hval _).2] at h
        exact (N.coarse.isCurveFamily c).velocity_ne_zero i t (by rw [hvel', h, mul_zero])⟩
  refine ⟨⟨fun c i => Subtype.val ∘ κ c i, hfam, fun i j s t h => ?_⟩, κ,
    fun c i t => ⟨rfl, rfl, congrFun (hκπ c i) t⟩, hsm,
    fun c i => contMDiff_subtype_val.comp (hsm c i)⟩
  have hst : κ false i s = κ true j t := Subtype.ext h
  have hcc := N.coarse.crosses i j s t (by
    rw [← hκπ, ← hκπ, Function.comp_apply, Function.comp_apply, hst])
  rw [hvel', hvel', hst] at hcc
  rw [hvel, hvel, hst]
  have hprod : ∀ d v w : ℂ, (conj (d * v) * (d * w)).im = Complex.normSq d * (conj v * w).im :=
    fun d v w => by
      rw [map_mul, mul_mul_mul_comm, mul_comm (conj d) d, Complex.mul_conj, Complex.im_ofReal_mul]
  rw [hprod] at hcc ⊢
  exact mul_ne_zero (Complex.normSq_pos.2 (IND.hasDerivAt_chartDeriv hval _).2).ne'
    (right_ne_zero_of_mul hcc)

/-- **The extension is constant on regions** of a pair with the images of the circles: the
function vanishes off a compact part of the domain. -/
theorem isRegionConstant_extend {Q : CurvePair C.Closed D.size}
    (hQ : ∀ c, Q.union c = C.map '' L.pair.union c) {f : E.Surface → ℤ}
    (hf : L.pair.IsRegionConstant f) {K₁ : Set E.Surface} (hK₁ : IsCompact K₁)
    (hsub : K₁ ⊆ C.map.source) (hsupp : ∀ z ∈ L.pair.off, z ∉ K₁ → f z = 0) :
    Q.IsRegionConstant (C.extend f) ∧ ∀ y ∈ Q.off, y ∉ C.map '' K₁ → C.extend f y = 0 := by
  have hK₁' : IsClosed (C.map '' K₁) :=
    (hK₁.image_of_continuousOn (C.map.continuousOn.mono hsub)).isClosed
  set F : C.Closed → ℤ := C.extend f
  have hoff : ∀ y ∈ C.map.target, y ∈ Q.off → C.map.symm y ∈ L.pair.off := fun y hy hyo =>
    L.pair.mem_off_iff.2 fun c hc => Q.mem_off_iff.1 hyo c
      (hQ c ▸ ⟨_, hc, C.map.right_inv hy⟩)
  have hF0 : ∀ y ∈ Q.off, y ∉ C.map '' K₁ → F y = 0 := fun y hyo hy => by
    by_cases hyt : y ∈ C.map.target
    · rw [show F y = f (C.map.symm y) by simp [F, BalancedDiagram.Capping.extend, hyt]]
      exact hsupp _ (hoff y hyt hyo) fun h => hy ⟨_, h, C.map.right_inv hyt⟩
    · exact C.extend_of_notMem f hyt
  have hFloc : ∀ y ∈ Q.off, ∀ᶠ z in 𝓝 y, F z = F y := fun y hyo => by
    by_cases hyt : y ∈ C.map.target
    · have hz := hoff y hyt hyo
      filter_upwards [C.map.open_target.mem_nhds hyt,
        (C.map.continuousAt_symm hyt).preimage_mem_nhds
          ((L.pair.isOpen_regionOf _).mem_nhds (mem_connectedComponentIn hz))] with z hzt hzr
      simp only [F, BalancedDiagram.Capping.extend, indicator_of_mem hyt, indicator_of_mem hzt,
        Function.comp_apply]
      exact hf _ hz _ hzr
    · have hy : y ∉ C.map '' K₁ := fun ⟨z, hz, he⟩ => hyt (he ▸ C.map.map_source (hsub hz))
      filter_upwards [Q.isOpen_off.mem_nhds hyo, hK₁'.isOpen_compl.mem_nhds hy] with z hzo hzK
      rw [hF0 z hzo hzK, hF0 y hyo hy]
  refine ⟨fun y hyo z hz => ?_, hF0⟩
  have hcont : ContinuousOn F (Q.regionOf y) := fun w hw => (continuousAt_const.congr
    ((hFloc w (connectedComponentIn_subset _ _ hw)).mono fun _ h => h.symm)).continuousWithinAt
  exact isPreconnected_connectedComponentIn.constant hcont hz (mem_connectedComponentIn hyo)

include hlo hup in
/-- The images of the circles of the pair are those of the diagram. -/
theorem curveUnion_lower_eq {Q : CurvePair C.Closed D.size}
    (hQ : ∀ c i t, Q.curve c i t = C.map (L.pair.curve c i t)) :
    (∀ c, Q.union c = C.map '' L.pair.union c) ∧ curveUnion (range ∘ C.lower) = Q.union false ∧
      curveUnion (range ∘ C.upper) = Q.union true := by
  have hunion : ∀ c, Q.union c = C.map '' L.pair.union c := fun c => by
    ext q
    simp only [CurvePair.union, curveUnion, mem_iUnion, mem_range, mem_image]
    exact ⟨fun ⟨i, t, h⟩ => ⟨_, ⟨i, t, rfl⟩, (hQ c i t).symm.trans h⟩,
      fun ⟨_, ⟨i, t, hz⟩, h⟩ => ⟨i, t, by rw [hQ c i t, hz, h]⟩⟩
  refine ⟨hunion, ?_, ?_⟩ <;> rw [hunion]
  · rw [hlo]
    simp [curveUnion, Manifold3.circleSet, BalancedDiagram.Capping.lower, range_comp, image_iUnion]
  · rw [hup]
    simp [curveUnion, Manifold3.circleSet, BalancedDiagram.Capping.upper, range_comp, image_iUnion]

include hlo hup in
open scoped Classical in
/-- **The Euler measure on a capping.**  A function constant on the regions, with compact support
in the domain of the capping, has on the capping the Euler measure of its sum over the fibres. -/
theorem eulerMeasure_extend_eq {f : E.Surface → ℤ} (hf : L.pair.IsRegionConstant f)
    {K₁ : Set E.Surface} (hK₁ : IsCompact K₁) (hsub : K₁ ⊆ C.map.source)
    (hsupp : ∀ z ∈ L.pair.off, z ∉ K₁ → f z = 0) :
    eulerMeasure (range ∘ C.lower) (range ∘ C.upper) (C.extend f) =
      eulerMeasure (N.fine.circles false) (N.fine.circles true) (Sheet.fibreSum L.proj f) := by
  have : T2Space E.Surface := E.t2Space_surface
  obtain ⟨Q, κ, hκ, hκsm, hQsm⟩ := exists_cappedPair C hlo hup
  obtain ⟨hunion, hcl, hcu⟩ := curveUnion_lower_eq C hlo hup fun c i t => (hκ c i t).1
  rw [eulerMeasure_congr_union (a' := Q.circles false) (b' := Q.circles true) hcl hcu]
  set π := cappedProj C L with hπdef
  have hπ : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω π := isLocalDiffeomorph_cappedProj C
  have hval : IsLocalDiffeomorph 𝓘(ℂ) 𝓘(ℂ) ω (Subtype.val : cappedPart C → C.Closed) :=
    isLocalDiffeomorph_subtype_val _
  have hκ1 : ∀ c i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun θ : ℝ => κ c i (Circle.exp θ) :=
    fun c i => (hκsm c i).of_le (by simp)
  have hκv : ∀ c i, Subtype.val ∘ κ c i = Q.curve c i := fun c i =>
    funext fun t => (hκ c i t).2.1
  have hκp : ∀ c i, π ∘ κ c i = N.coarse.curve c i := fun c i =>
    funext fun t => (hκ c i t).2.2
  obtain ⟨σ', Z', sgn', ψ', hσ', hzero', hsgn', hσa', hψ', hσb', hψX', hsum'⟩ :=
    RegionIndex.exists_quarticSection (Q.isCurveFamily false) (Q.isCurveFamily true) Q.crosses
      (hQsm false) (hQsm true)
  obtain ⟨σ, Z, sgn, ψ, hσ, hzero, hsgn, hσa, hψ, hσb, hψX, hsum⟩ :=
    RegionIndex.exists_quarticSection (N.fine.isCurveFamily false) (N.fine.isCurveFamily true)
      N.fine.crosses (N.contMDiff_fine false) (N.contMDiff_fine true)
  have hZ : ↑Z ⊆ N.fine.off := IND.zeros_subset_offCurves (N.fine.isCurveFamily false)
    (N.fine.isCurveFamily true) hzero hσa hσb
  have hZ' : ↑Z' ⊆ Q.off := IND.zeros_subset_offCurves (Q.isCurveFamily false)
    (Q.isCurveFamily true) hzero' hσa' hσb'
  -- the two sections on the image
  set σ₁ : cappedPart C → ℂ := IND.pullSection Subtype.val σ' with hσ₁
  set σ₂ : cappedPart C → ℂ := IND.pullSection π σ with hσ₂
  set Z₁ : Finset (cappedPart C) := Z'.subtype fun q => q ∈ cappedPart C with hZ₁
  set Z₂ : Finset (cappedPart C) := Z.biUnion fun q =>
    (finite_fibre_cappedProj C (L := L) q).toFinset
  have hmem₂ : ∀ y, y ∈ Z₂ ↔ π y ∈ Z := fun y => by simp [Z₂, hπdef]
  have hzero₁ : ∀ y, σ₁ y = 0 ↔ y ∈ Z₁ := fun y => by
    rw [hσ₁, IND.pullSection_eq_zero_iff hval, hzero', hZ₁, Finset.mem_subtype]
  have hzero₂ : ∀ y, σ₂ y = 0 ↔ y ∈ Z₂ := fun y => by
    rw [hσ₂, IND.pullSection_eq_zero_iff hπ, hzero, hmem₂]
  set δ : cappedPart C → ℝ := fun y => ψ (π y) - ψ' y
  -- the ratio on the circles
  have hlow : ∀ i t, ∃ r : ℝ, 0 < r ∧ σ₁ (κ false i t) ≠ 0 ∧
      σ₂ (κ false i t) = σ₁ (κ false i t) * r := by
    intro i t
    obtain ⟨r', hr', h'⟩ := hσa' i t
    obtain ⟨r, hr, h⟩ := hσa (N.refinement.index false i) t
    have h1 := IND.pullSection_apply_curve hval (σ := σ') (hκ1 false i) (t := t) (r := r') (w := 1)
      (by rw [hκv, (hκ false i t).2.1, mul_one]; exact h')
    have h2 := IND.pullSection_apply_curve hπ (σ := σ) (hκ1 false i) (t := t) (r := r) (w := 1)
      (by rw [hκp, (hκ false i t).2.2, mul_one, ← N.refinement.curve_eq]; exact h)
    rw [mul_one] at h1 h2
    have hv : velocity (κ false i) t ≠ 0 := fun hv => by
      refine (Q.isCurveFamily false).velocity_ne_zero i t ?_
      rw [← hκv, IND.velocity_comp hval (hκ1 false i) t, hv, mul_zero]
    refine ⟨r / r', div_pos hr hr', ?_, ?_⟩
    · rw [hσ₁, h1]
      exact mul_ne_zero (Complex.ofReal_ne_zero.2 hr'.ne') (pow_ne_zero _ hv)
    · rw [hσ₁, hσ₂, h1, h2]
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 hr'.ne']
  have hupp : ∀ j t, ∃ r : ℝ, 0 < r ∧ σ₁ (κ true j t) ≠ 0 ∧
      σ₂ (κ true j t) = σ₁ (κ true j t) * (r * Complex.exp (δ (κ true j t) * Complex.I)) := by
    intro i t
    obtain ⟨r', hr', h'⟩ := hσb' i t
    obtain ⟨r, hr, h⟩ := hσb (N.refinement.index true i) t
    have h1 := IND.pullSection_apply_curve hval (σ := σ') (hκ1 true i) (t := t) (r := r')
      (w := Complex.exp (ψ' (κ true i t) * Complex.I))
      (by rw [hκv, (hκ true i t).2.1]; exact h')
    have h2 := IND.pullSection_apply_curve hπ (σ := σ) (hκ1 true i) (t := t) (r := r)
      (w := Complex.exp (ψ (π (κ true i t)) * Complex.I))
      (by rw [hκp, (hκ true i t).2.2, ← N.refinement.curve_eq]; exact h)
    have hv : velocity (κ true i) t ≠ 0 := fun hv => by
      refine (Q.isCurveFamily true).velocity_ne_zero i t ?_
      rw [← hκv, IND.velocity_comp hval (hκ1 true i) t, hv, mul_zero]
    refine ⟨r / r', div_pos hr hr', ?_, ?_⟩
    · rw [hσ₁, h1]
      exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.2 hr'.ne') (pow_ne_zero _ hv))
        (Complex.exp_ne_zero _)
    · rw [hσ₁, hσ₂, h1, h2]
      have he : Complex.exp (ψ (π (κ true i t)) * Complex.I) =
          Complex.exp (ψ' (κ true i t) * Complex.I) *
            Complex.exp (δ (κ true i t) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        simp only [δ]
        push_cast
        ring
      rw [he]
      push_cast
      field_simp [Complex.ofReal_ne_zero.2 hr'.ne']
  have hcross : ∀ i j s t, κ false i s = κ true j t → δ (κ true j t) = 0 := by
    intro i j s t h
    have h1 := hψX' i j s t (by rw [← hκv, ← hκv, Function.comp_apply, Function.comp_apply, h])
    have h2 := hψX (N.refinement.index false i) (N.refinement.index true j) s t (by
      rw [N.refinement.curve_eq, N.refinement.curve_eq, ← hκp, ← hκp, Function.comp_apply,
        Function.comp_apply, h])
    rw [N.refinement.curve_eq, N.refinement.curve_eq, ← hκp, ← hκp,
      IND.lineAngle_velocity_comp hπ (hκ1 false i) (hκ1 true j) h] at h2
    rw [← hκv, ← hκv,
      IND.lineAngle_velocity_comp hval (hκ1 false i) (hκ1 true j) h] at h1
    simp only [Function.comp_apply] at h1 h2
    simp only [δ, h1, h2, sub_self]
  have hcurve : ∀ y : cappedPart C, ∀ c, (y : C.Closed) ∈ Q.union c → ∃ i t, κ c i t = y := by
    intro y c hy
    obtain ⟨i, t, ht⟩ := mem_iUnion.1 hy
    exact ⟨i, t, Subtype.ext ((hκ c i t).2.1.trans ht)⟩
  -- a logarithm of the ratio on the circles
  set ρ : C.Closed → ℂ := Function.extend Subtype.val (fun y => σ₂ y / σ₁ y) 1
  set δ' : C.Closed → ℝ := fun p => if p ∈ Q.union true then ψ (L.proj (C.map.symm p)) - ψ' p else 0
  have hδ : ∀ y : cappedPart C, (y : C.Closed) ∈ Q.union true → δ' y = δ y := fun y hy => if_pos hy
  have hδc : ContinuousOn δ' ((Q.union false ∪ Q.union true) ∩ C.map.target) := by
    have hsub : ∀ c, Q.union c ∩ C.map.target = Q.union c := fun c => by
      refine inter_eq_left.2 ?_
      rw [hunion]
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
      exact C.map.map_source (curve_mem_source C hlo hup c i t)
    rw [union_inter_distrib_right, hsub, hsub]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (Q.isClosed_union _) (Q.isClosed_union _)
    · refine continuousOn_const (c := (0 : ℝ)).congr fun p hp => ?_
      by_cases hpt : p ∈ Q.union true
      · obtain ⟨i, s, hs⟩ := hcurve ⟨p, (hsub false).ge hp |>.2⟩ false hp
        obtain ⟨j, t, ht⟩ := hcurve ⟨p, (hsub false).ge hp |>.2⟩ true hpt
        have := hcross i j s t (hs.trans ht.symm)
        rw [ht, ← hδ _ hpt] at this
        exact this
      · exact if_neg hpt
    · refine ContinuousOn.congr ?_ fun p hp => if_pos hp
      refine (((hψ.comp L.isLocalDiffeomorph.isLocalHomeomorph.continuous).comp_continuousOn
        (C.map.continuousOn_symm.mono fun p hp => ((hsub true).ge hp).2)).sub hψ'.continuousOn)
  set ℓ : C.Closed → ℂ := fun p => Real.log ‖ρ p‖ + δ' p * Complex.I
  have hρ : ∀ y : cappedPart C, ρ y = σ₂ y / σ₁ y := fun y =>
    Subtype.val_injective.extend_apply _ _ _
  have hfr : ∀ y : cappedPart C, (y : C.Closed) ∈ Q.union false ∪ Q.union true →
      σ₁ y ≠ 0 ∧ σ₂ y = σ₁ y * Complex.exp (ℓ y) := by
    intro y hy
    have key : ∃ r : ℝ, 0 < r ∧ σ₁ y ≠ 0 ∧
        σ₂ y = σ₁ y * (r * Complex.exp (δ' y * Complex.I)) := by
      by_cases hyt : (y : C.Closed) ∈ Q.union true
      · obtain ⟨j, t, rfl⟩ := hcurve y true hyt
        rw [hδ _ hyt]
        exact hupp j t
      · obtain ⟨i, t, rfl⟩ := hcurve y false (hy.resolve_right hyt)
        obtain ⟨r, hr, h0, h⟩ := hlow i t
        exact ⟨r, hr, h0, by rw [h, show δ' (κ false i t) = 0 from if_neg hyt]; simp⟩
    obtain ⟨r, hr, h0, h⟩ := key
    refine ⟨h0, h.trans ?_⟩
    have hn : ‖ρ y‖ = r := by
      rw [hρ, h, mul_div_cancel_left₀ _ h0, norm_mul, Complex.norm_exp_ofReal_mul_I,
        Complex.norm_real, Real.norm_of_nonneg hr.le, mul_one]
    simp only [ℓ, Complex.exp_add, hn, ← Complex.ofReal_exp, Real.exp_log hr]
  have hℓc : ContinuousOn ℓ ((Q.union false ∪ Q.union true) ∩ C.map.target) := by
    refine ContinuousOn.add ?_ ((Complex.continuous_ofReal.comp_continuousOn hδc).mul
      continuousOn_const)
    intro p hp
    obtain ⟨h0, h⟩ := hfr ⟨p, hp.2⟩ hp.1
    have hc : ContinuousAt ρ p := by
      refine ((cappedPart C).isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff
        (x := (⟨p, hp.2⟩ : cappedPart C))).1 ?_
      exact (continuousAt_section_div
        (fun φ hφ => IND.continuousOn_quarticComponent_pullSection hval hσ' hφ)
        (fun φ hφ => IND.continuousOn_quarticComponent_pullSection hπ hσ hφ) h0).congr
        (Eventually.of_forall fun z => (hρ z).symm)
    refine (Complex.continuous_ofReal.continuousAt.comp
      (hc.norm.log ?_)).continuousWithinAt
    rw [hρ ⟨p, hp.2⟩, h, mul_div_cancel_left₀ _ h0]
    exact norm_ne_zero_iff.2 (Complex.exp_ne_zero _)
  -- the extension is constant on regions
  obtain ⟨hFr, hF0⟩ := isRegionConstant_extend C hunion hf hK₁ hsub hsupp
  set F : C.Closed → ℤ := C.extend f
  have hK₁' : IsClosed (C.map '' K₁) :=
    (hK₁.image_of_continuousOn (C.map.continuousOn.mono hsub)).isClosed
  have hrv : ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] {n : ℕ}
      (P : CurvePair S n) {g : S → ℤ}, P.IsRegionConstant g →
      ∀ R ∈ regions (P.circles false) (P.circles true), ∀ s ∈ R, g s = regionValue g R := by
    intro S _ _ _ n P g hg
    rintro _ ⟨q, hq, rfl⟩ s hs
    rw [regionValue, dif_pos ⟨s, hs⟩]
    exact (hg q hq s hs).trans (hg q hq _ (Exists.choose_spec (⟨s, hs⟩ : Set.Nonempty _))).symm
  have hg : N.fine.IsRegionConstant (Sheet.fibreSum L.proj f) := N.refinement.isRegionConstant
    (Sheet.isRegionConstant_fibreSum L.curve_eq L.isLocalDiffeomorph L.finite_fibre hf hK₁ hsupp)
  have e1 := IND.sum_mul_eq_four_mul_eulerMeasure (hrv Q hFr) hZ' hsum'
  have e2 := IND.sum_mul_eq_four_mul_eulerMeasure (hrv N.fine hg) hZ hsum
  suffices hkey : ∑ q ∈ Z', sgn' q * F q = ∑ q ∈ Z, sgn q * Sheet.fibreSum L.proj f q by
    rw [hkey, e2] at e1
    exact (mul_left_cancel₀ (four_ne_zero : (4 : ℚ) ≠ 0) e1).symm
  -- both sums over the image
  have hL' : ∑ q ∈ Z', sgn' q * F q = ∑ y ∈ Z₁, sgn' y * F y := by
    rw [hZ₁, Finset.sum_subtype_eq_sum_filter (f := fun q => sgn' q * F q)]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun q hq hq' => ?_).symm
    rw [show F q = 0 from C.extend_of_notMem f fun h => hq' (Finset.mem_filter.2 ⟨hq, h⟩),
      mul_zero]
  have hR' : ∑ q ∈ Z, sgn q * Sheet.fibreSum L.proj f q = ∑ y ∈ Z₂, sgn (π y) * F y := by
    rw [Finset.sum_biUnion fun q _ q' _ hne => Finset.disjoint_left.2 fun z hz hz' => hne (by
      rw [Set.Finite.mem_toFinset] at hz hz'
      exact hz.symm.trans hz')]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [Sheet.fibreSum_eq_sum (L.finite_fibre q), Finset.mul_sum,
      ← Finset.sum_filter_of_ne (p := fun z => z ∈ C.map.source) fun z hz hne => by_contra
        fun h => hne ?_]
    · refine Finset.sum_bij (fun z hz => (⟨C.map z, C.map.map_source (Finset.mem_filter.1 hz).2⟩ :
          cappedPart C)) (fun z hz => ?_) (fun z hz w hw h => ?_) (fun y hy => ?_) fun z hz => ?_
      all_goals first
        | rw [Finset.mem_filter, Set.Finite.mem_toFinset] at hz
        | rw [Set.Finite.mem_toFinset] at hy
      · rw [Set.Finite.mem_toFinset]
        show L.proj (C.map.symm (C.map z)) = q
        rw [C.map.left_inv hz.2]
        exact hz.1
      · rw [Finset.mem_filter] at hw
        exact C.map.injOn hz.2 hw.2 (congrArg Subtype.val h)
      · exact ⟨C.map.symm y, Finset.mem_filter.2 ⟨(L.finite_fibre q).mem_toFinset.2 hy,
          C.map.map_target y.2⟩, Subtype.ext (C.map.right_inv y.2)⟩
      · simp only [F, π, cappedProj, C.extend_map f hz.2, C.map.left_inv hz.2,
          show L.proj z = q from hz.1]
    · rw [hsupp z (Sheet.mem_off_of_mem_off L.curve_eq ?_) fun hK => h (hsub hK), mul_zero]
      rw [show L.proj z = q from (L.finite_fibre q).mem_toFinset.1 hz]
      exact N.off_subset (hZ hq)
  rw [hL', hR']
  -- region by region
  set reg : cappedPart C → Set C.Closed := fun y => Q.regionOf y
  have hoff₁ : ∀ y ∈ Z₁, (y : C.Closed) ∈ Q.off := fun y hy =>
    hZ' (Finset.mem_subtype.1 hy)
  have hoff₂ : ∀ y ∈ Z₂, (y : C.Closed) ∈ Q.off := fun y hy => Q.mem_off_iff.2 fun c hc => by
    obtain ⟨i, t, rfl⟩ := hcurve y c hc
    refine N.coarse.mem_off_iff.1 (N.off_subset (hZ ((hmem₂ _).1 hy))) c ?_
    exact mem_iUnion.2 ⟨i, t, (hκ c i t).2.2.symm⟩
  have hT₁ : ∀ y ∈ Z₁, reg y ∈ Z₁.image reg ∪ Z₂.image reg := fun y hy =>
    Finset.mem_union_left _ (Finset.mem_image_of_mem reg hy)
  have hT₂ : ∀ y ∈ Z₂, reg y ∈ Z₁.image reg ∪ Z₂.image reg := fun y hy =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem reg hy)
  rw [← Finset.sum_fiberwise_of_maps_to hT₁, ← Finset.sum_fiberwise_of_maps_to hT₂]
  refine Finset.sum_congr rfl fun R hR => ?_
  obtain ⟨y₀, hy₀, rfl⟩ : ∃ y₀ : cappedPart C, (y₀ : C.Closed) ∈ Q.off ∧ reg y₀ = R := by
    rcases Finset.mem_union.1 hR with h | h <;> obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 h
    exacts [⟨y, hoff₁ y hy, rfl⟩, ⟨y, hoff₂ y hy, rfl⟩]
  set R := reg y₀ with hRdef
  have hval' : ∀ A : Finset (cappedPart C), (∀ y ∈ A, (y : C.Closed) ∈ Q.off) →
      ∀ w : cappedPart C → ℤ, ∑ y ∈ A with reg y = R, w y * F y =
        (∑ y ∈ A.filter fun y : cappedPart C => (y : C.Closed) ∈ R, w y) * F y₀ := by
    intro A hA w
    rw [Finset.sum_mul]
    refine Finset.sum_congr (Finset.filter_congr fun y hy => ?_) fun y hy => ?_
    · exact ⟨fun h => h ▸ mem_connectedComponentIn (hA y hy),
        fun h => (connectedComponentIn_eq h).symm⟩
    · rw [hFr _ hy₀ _ (Finset.mem_filter.1 hy).2]
  rw [hval' Z₁ hoff₁ fun y => sgn' y, hval' Z₂ hoff₂ fun y => sgn (π y)]
  rcases eq_or_ne (F y₀) 0 with h0 | h0
  · simp [h0]
  congr 1
  have hRK : R ⊆ C.map '' K₁ := fun z hz => by_contra fun h => h0 <| by
    rw [← hFr _ hy₀ z hz]
    exact hF0 z (connectedComponentIn_subset _ _ hz) h
  have hcl : closure R ⊆ C.map.target := (closure_minimal hRK hK₁').trans
    (image_subset_iff.2 fun z hz => C.map.map_source (hsub hz))
  have hRo : IsOpen R := Q.isOpen_regionOf _
  have hfront : frontier R ⊆ (Q.union false ∪ Q.union true) ∩ C.map.target := by
    rintro z ⟨hzc, hzi⟩
    refine ⟨by_contra fun h => ?_, hcl hzc⟩
    have hzo : z ∈ Q.off := Q.mem_off_iff.2 fun c hc => h (by
      cases c; exacts [Or.inl hc, Or.inr hc])
    obtain ⟨w, hw1, hw2⟩ := mem_closure_iff.1 hzc _ (Q.isOpen_regionOf z)
      (mem_connectedComponentIn hzo)
    rw [hRo.interior_eq] at hzi
    have he : Q.regionOf z = R :=
      (connectedComponentIn_eq hw1).trans (connectedComponentIn_eq hw2).symm
    exact hzi (he ▸ mem_connectedComponentIn hzo)
  exact sum_sgn_filter_eq (σ := σ₁) (τ := σ₂) (sgn := fun y => sgn' y) (sgn' := fun y => sgn (π y))
    (fun φ hφ => IND.continuousOn_quarticComponent_pullSection hval hσ' hφ) hzero₁
    (fun y hy => by
      obtain ⟨hs, L', hL, hdet⟩ := hsgn' _ (Finset.mem_subtype.1 hy)
      exact ⟨hs, IND.exists_hasFDerivAt_pullSection hval
        ((hzero' _).2 (Finset.mem_subtype.1 hy)) hL hdet⟩)
    (fun φ hφ => IND.continuousOn_quarticComponent_pullSection hπ hσ hφ) hzero₂
    (fun y hy => by
      obtain ⟨hs, L', hL, hdet⟩ := hsgn _ ((hmem₂ y).1 hy)
      exact ⟨hs, IND.exists_hasFDerivAt_pullSection hπ ((hzero _).2 ((hmem₂ y).1 hy)) hL hdet⟩)
    hRo hcl (hℓc.mono hfront) fun y hy => hfr y (hfront hy).1

end FarFloer.Sutured
