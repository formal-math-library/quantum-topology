/-
A function on the universal cover with a given cocycle, constant off finitely many small circles.
-/
import Canon.Lemmas.Goldman.Product.CrossingCocycle
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cut functions of a cocycle

A cocycle of the fundamental group of a surface is the change under the deck translations of a
function on the universal cover which is locally constant off the points over a closed set.  This
set can be taken to meet a given immersed closed curve in distinct simple points, and to be near
them a coordinate circle transverse to the curve.

* `Goldman.exists_sheet`: a continuous choice of classes of paths near a point.
* `Goldman.exists_regular_circle`: coordinate circles transverse to a curve.
* `Goldman.exists_cutFunction`: the function.
-/

open Set Filter Topology MeasureTheory MulOpposite
open scoped Manifold ContDiff Real

noncomputable section

namespace Goldman

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [PathConnectedSpace S] {x : S}

/-- The point of the universal cover over `y` of a choice of classes of paths. -/
def sheetLift (r : ∀ y, Path.Homotopic.Quotient x y) (y : S) : UniversalCover S x :=
  ⟨y, r y⟩

/-- Near every point there is a continuous choice of classes of paths from the base point. -/
theorem exists_sheet (y₀ : S) :
    ∃ (U : Set S) (r : ∀ y, Path.Homotopic.Quotient x y), IsOpen U ∧ y₀ ∈ U ∧
      ContinuousOn (sheetLift r) U := by
  classical
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨h, hz, hh⟩ := (UniversalCover.isCoveringMap_proj (x₀ := x) hX).isLocalHomeomorph
    ⟨y₀, Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y₀)⟩
  refine ⟨h.target, fun y => if hy : (h.symm y).1 = y then (h.symm y).2.cast rfl hy.symm
    else Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x y), h.open_target, ?_, ?_⟩
  · have := h.map_source hz
    rwa [← hh] at this
  · refine h.continuousOn_symm.congr fun y hy => ?_
    have h1 : (h.symm y).1 = y := (congrFun hh (h.symm y)).trans (h.right_inv hy)
    have key : ∀ (z : UniversalCover S x) (y' : S) (e : z.1 = y'),
        (⟨y', z.2.cast rfl e.symm⟩ : UniversalCover S x) = z := by
      rintro ⟨_, c⟩ y' rfl
      simp
    rw [sheetLift, dif_pos h1]
    exact key _ _ h1

/-- The group element from a continuous choice of classes of paths to the points over its domain
is locally constant. -/
theorem eventually_classElem_sheet_eq {U : Set S} {r : ∀ y, Path.Homotopic.Quotient x y}
    (hU : IsOpen U) (hr : ContinuousOn (sheetLift r) U)
    {z : UniversalCover S x} (hz : z.1 ∈ U) :
    ∀ᶠ z' in 𝓝 z, classElem (z'.2.trans (r z'.1).symm) = classElem (z.2.trans (r z.1).symm) := by
  obtain ⟨y, c⟩ := z
  have : LocallyPathConnectedSpace S :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  have hX := ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨W, hW, hyW, -, hpc, hsc⟩ :=
    hX.exists_isOpen_isPathConnected (univ_mem : univ ∈ 𝓝 y)
  have hnhds : ∀ d : Path.Homotopic.Quotient x y,
      ∀ᶠ z' in 𝓝 (⟨y, d⟩ : UniversalCover S x), z' ∈ UniversalCover.basicSet W d := fun d =>
    (show IsOpen (UniversalCover.basicSet W d) from TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨W, y, d, UniversalCover.isBasicOpen_of_isRelSimplyConnected hW hpc hsc, hyW, rfl⟩).mem_nhds
        ⟨Path.refl _, fun _ => hyW, (Path.Homotopic.Quotient.trans_refl _).symm⟩
  have hproj : ContinuousAt (fun z' : UniversalCover S x => z'.1) ⟨y, c⟩ :=
    (UniversalCover.isCoveringMap_proj (x₀ := x) hX).isLocalHomeomorph.continuous.continuousAt
  filter_upwards [hnhds c, hproj.eventually
    ((hr.continuousAt (hU.mem_nhds hz)).eventually (hnhds (r y)))] with ⟨y', c'⟩ hc hr'
  obtain ⟨η, hη, hc'⟩ : ∃ η : Path y y', (∀ s, η s ∈ W) ∧
      c' = c.trans (Path.Homotopic.Quotient.mk η) := hc
  obtain ⟨η', hη', hr''⟩ : ∃ η' : Path y y', (∀ s, η' s ∈ W) ∧
      r y' = (r y).trans (Path.Homotopic.Quotient.mk η') := hr'
  refine congrArg classElem ?_
  show c'.trans (r y').symm = c.trans (r y).symm
  rw [hc', hr'', show Path.Homotopic.Quotient.mk η' = Path.Homotopic.Quotient.mk η from
    Path.Homotopic.Quotient.eq.2 (hsc η' η hη' hη), quotient_symm_trans,
    Path.Homotopic.Quotient.trans_assoc,
    ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk η),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

variable [IsManifold (𝓡 2) ∞ S]

omit [PathConnectedSpace S] in
/-- A coordinate circle around `p` of a radius between two bounds can be chosen to miss a finite
set and to be transverse to a given closed curve. -/
theorem exists_regular_circle (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (p : S) {X : Set S} (hX : X.Finite)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    ∃ r ∈ Ioo a b,
      (∀ y ∈ X, ‖chartAt (EuclideanSpace ℝ (Fin 2)) p y -
        chartAt (EuclideanSpace ℝ (Fin 2)) p p‖ ≠ r) ∧
      ∀ t : Circle, β t ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).source →
        ‖chartAt (EuclideanSpace ℝ (Fin 2)) p (β t) -
          chartAt (EuclideanSpace ℝ (Fin 2)) p p‖ = r →
        deriv (fun u => ‖chartAt (EuclideanSpace ℝ (Fin 2)) p (β (t * Circle.exp u)) -
          chartAt (EuclideanSpace ℝ (Fin 2)) p p‖ ^ 2) 0 ≠ 0 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) p
  set f : ℝ → ℝ := fun s => ‖φ (β (Circle.exp s)) - φ p‖ ^ 2 with hf
  set O : Set ℝ := {s | β (Circle.exp s) ∈ φ.source}
  have hb : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun s : ℝ => β (Circle.exp s) :=
    β.contMDiff.comp contMDiff_circleExp
  have hO : IsOpen O := φ.open_source.preimage hb.continuous
  have hfd : ∀ s ∈ O, DifferentiableAt ℝ f s := fun s hs => by
    have h1 : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
        (fun s => φ (β (Circle.exp s))) O :=
      (contMDiffOn_chart (I := 𝓡 2)).comp hb.contMDiffOn Subset.rfl
    exact ((((h1.contDiffOn).contDiffAt (hO.mem_nhds hs)).differentiableAt (by simp)).sub
      (differentiableAt_const _)).norm_sq ℝ
  have hnull : volume (f '' {s | s ∈ O ∧ deriv f s = 0}) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
      (fun s hs => (hfd s hs.1).hasFDerivAt.hasFDerivWithinAt) fun s hs => by
        have h0 : fderiv ℝ f s = 0 := by
          ext
          simpa using hs.2
        rw [h0]
        show LinearMap.det (0 : ℝ →ₗ[ℝ] ℝ) = 0
        simp
  set bad : Set ℝ := f '' {s | s ∈ O ∧ deriv f s = 0} ∪ (fun y => ‖φ y - φ p‖ ^ 2) '' X
  have hbad : volume bad = 0 :=
    measure_union_null hnull ((hX.image _).measure_zero volume)
  have hsq : a ^ 2 < b ^ 2 := by nlinarith
  obtain ⟨ρ, ⟨hρa, hρb⟩, hρ⟩ : (Ioo (a ^ 2) (b ^ 2) \ bad).Nonempty := by
    refine nonempty_of_measure_ne_zero (μ := volume) ?_
    rw [measure_sdiff_null hbad, Real.volume_Ioo]
    simp [hsq]
  have hρ0 : 0 ≤ ρ := le_trans (sq_nonneg a) hρa.le
  refine ⟨√ρ, ⟨?_, ?_⟩, fun y hy h => hρ (Or.inr ⟨y, hy, ?_⟩), fun t ht h hd => ?_⟩
  · rw [← Real.sqrt_sq ha]
    exact Real.sqrt_lt_sqrt (sq_nonneg a) hρa
  · rw [← Real.sqrt_sq (ha.trans hab.le)]
    exact Real.sqrt_lt_sqrt hρ0 hρb
  · show ‖φ y - φ p‖ ^ 2 = ρ
    rw [h, Real.sq_sqrt hρ0]
  · obtain ⟨s, rfl⟩ : ∃ s, Circle.exp s = t := ⟨_, Circle.exp_arg t⟩
    refine hρ (Or.inl ⟨s, ⟨ht, ?_⟩, ?_⟩)
    · rw [← hd]
      simp only [← Circle.exp_add]
      exact (deriv_comp_const_add f s 0).trans (by rw [add_zero]) |>.symm
    · show ‖φ (β (Circle.exp s)) - φ p‖ ^ 2 = ρ
      rw [h, Real.sq_sqrt hρ0]

omit [PathConnectedSpace S] in
/-- The squared distance from the centre of a coordinate circle is a function near a crossing with
a transverse curve whose differential does not vanish on the velocity of the curve. -/
theorem exists_circle_differential (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯) (p : S) (r : ℝ) (t : Circle)
    (ht : β t ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).source)
    (hd : deriv (fun u => ‖chartAt (EuclideanSpace ℝ (Fin 2)) p (β (t * Circle.exp u)) -
      chartAt (EuclideanSpace ℝ (Fin 2)) p p‖ ^ 2) 0 ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ,
      HasFDerivAt (fun a => ‖chartAt (EuclideanSpace ℝ (Fin 2)) p
          ((chartAt (EuclideanSpace ℝ (Fin 2)) (β t)).symm a) -
        chartAt (EuclideanSpace ℝ (Fin 2)) p p‖ ^ 2 - r ^ 2) L
        (chartAt (EuclideanSpace ℝ (Fin 2)) (β t) (β t)) ∧
      L (circleVelocity β t) ≠ 0 := by
  set φ := chartAt (EuclideanSpace ℝ (Fin 2)) p
  set χ := chartAt (EuclideanSpace ℝ (Fin 2)) (β t)
  have hχ : β t ∈ χ.source := mem_chart_source _ _
  have hd1 : DifferentiableAt ℝ (fun a => φ (χ.symm a)) (χ (β t)) := by
    have h1 : ContMDiffAt (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ (χ.symm (χ (β t))) := by
      rw [χ.left_inv hχ]
      exact (contMDiffOn_chart (I := 𝓡 2)).contMDiffAt (φ.open_source.mem_nhds ht)
    exact (h1.comp (χ (β t)) ((contMDiffOn_chart_symm (I := 𝓡 2)).contMDiffAt
      (χ.open_target.mem_nhds (χ.map_source hχ)))).contDiffAt.differentiableAt (by simp)
  have hd2 : DifferentiableAt ℝ (fun a => ‖φ (χ.symm a) - φ p‖ ^ 2 - r ^ 2) (χ (β t)) :=
    ((hd1.sub_const _).norm_sq ℝ).sub_const _
  refine ⟨fderiv ℝ (fun a => ‖φ (χ.symm a) - φ p‖ ^ 2 - r ^ 2) (χ (β t)), hd2.hasFDerivAt,
    fun h0 => hd ?_⟩
  have hb : ContMDiff 𝓘(ℝ) (𝓡 2) ∞ fun u : ℝ => β (t * Circle.exp u) :=
    β.contMDiff.comp (contMDiff_const.mul contMDiff_circleExp)
  have hsrc : β (t * Circle.exp 0) ∈ χ.source := by simpa using hχ
  have h1 := hasDerivAt_chart_comp (p := β t) (hb.mdifferentiableAt (by simp) (x := (0 : ℝ))) hsrc
  rw [pathVelocity_mul_circleExp] at h1
  simp only [Circle.exp_zero, mul_one] at h1
  rw [tangentCoordChange_self (mem_extChartAt_source (β t))] at h1
  have h2 := (hd2.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1 (by simp [χ])).congr_of_eventuallyEq
    (f₁ := fun u => ‖φ (β (t * Circle.exp u)) - φ p‖ ^ 2 - r ^ 2) (by
      filter_upwards [hb.continuous.continuousAt.eventually (χ.open_source.mem_nhds hsrc)]
        with u hu
      show _ = ‖φ (χ.symm (χ (β (t * Circle.exp u)))) - φ p‖ ^ 2 - r ^ 2
      rw [χ.left_inv hu])
  rw [h0] at h2
  have h3 := h2.add_const (r ^ 2)
  simp only [sub_add_cancel] at h3
  exact h3.deriv

variable [T2Space S] {k : Type} [CommRing k] {V : Type*} [AddCommGroup V]
  [Module k V] (ρ : Representation k (FundamentalGroup S x)ᵐᵒᵖ V)

/-- **The cut function.**  A cocycle is the change under the deck translations of a function that
is locally constant off a closed set which crosses a given immersed closed curve transversally at
finitely many simple points. -/
theorem exists_cutFunction (β : C^∞⟮𝓡 1, Circle; 𝓡 2, S⟯)
    (hfin : {y : S | ∃ t t', t ≠ t' ∧ β t = y ∧ β t' = y}.Finite)
    {v : (FundamentalGroup S x)ᵐᵒᵖ → V} (hv : ∀ a b, v (a * b) = v a + ρ a (v b)) :
    ∃ (H : UniversalCover S x → V) (D : Set S), IsClosed D ∧
      (∀ δ z, H (deckMap (loopClassOf δ) z) = v δ + ρ δ (H z)) ∧
      (∀ z : UniversalCover S x, z.1 ∉ D → ∀ᶠ z' in 𝓝 z, H z' = H z) ∧
      {t | β t ∈ D}.Finite ∧
      ∀ t, β t ∈ D → (∀ t', β t' = β t → t' = t) ∧
        ∃ (ψ : S → ℝ) (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ), ψ (β t) = 0 ∧
          (∀ᶠ y in 𝓝 (β t), y ∈ D → ψ y = 0) ∧
          HasFDerivAt (fun a => ψ ((chartAt (EuclideanSpace ℝ (Fin 2)) (β t)).symm a)) L
            (chartAt (EuclideanSpace ℝ (Fin 2)) (β t) (β t)) ∧
          L (circleVelocity β t) ≠ 0 := by
  classical
  choose U sec hU hpU hsec using fun p : S => exists_sheet (x := x) p
  have hex : ∀ p : S, ∃ R > (0 : ℝ), ∀ a ∈ Metric.closedBall
      (chartAt (EuclideanSpace ℝ (Fin 2)) p p) R,
      a ∈ (chartAt (EuclideanSpace ℝ (Fin 2)) p).target ∧
        (chartAt (EuclideanSpace ℝ (Fin 2)) p).symm a ∈ U p := fun p => by
    set φ := chartAt (EuclideanSpace ℝ (Fin 2)) p
    have hp : p ∈ φ.source := mem_chart_source _ _
    obtain ⟨R, hR, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (inter_mem (φ.open_target.mem_nhds (φ.map_source hp))
        ((φ.continuousAt_symm (φ.map_source hp)).preimage_mem_nhds
          (by rw [φ.left_inv hp]; exact (hU p).mem_nhds (hpU p))))
    exact ⟨R, hR, fun a ha => hsub ha⟩
  choose R hR hball using hex
  let disc : S → ℝ → Set S := fun p r => (chartAt (EuclideanSpace ℝ (Fin 2)) p).source ∩
    chartAt (EuclideanSpace ℝ (Fin 2)) p ⁻¹'
      Metric.ball (chartAt (EuclideanSpace ℝ (Fin 2)) p p) r
  have hdisc : ∀ p r, IsOpen (disc p r) := fun p r =>
    (chartAt (EuclideanSpace ℝ (Fin 2)) p).isOpen_inter_preimage Metric.isOpen_ball
  obtain ⟨T, hT⟩ := (isCompact_range β.contMDiff.continuous).elim_finite_subcover
    (fun p => disc p (R p / 2)) (fun p => hdisc p _) fun p _ => mem_iUnion.2
      ⟨p, mem_chart_source _ _, Metric.mem_ball_self (half_pos (hR p))⟩
  let circ : S → ℝ → Set S := fun p r => (chartAt (EuclideanSpace ℝ (Fin 2)) p).source ∩
    {y | ‖chartAt (EuclideanSpace ℝ (Fin 2)) p y - chartAt (EuclideanSpace ℝ (Fin 2)) p p‖ = r}
  -- circles of small radius are closed, and discs have compact closures in their sheets
  have hcompact : ∀ p r, r ≤ R p →
      IsClosed ((chartAt (EuclideanSpace ℝ (Fin 2)) p).symm ''
        Metric.closedBall (chartAt (EuclideanSpace ℝ (Fin 2)) p p) r) := fun p r hr =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((chartAt (EuclideanSpace ℝ (Fin 2)) p).continuousOn_symm.mono fun a ha =>
        (hball p a (Metric.closedBall_subset_closedBall hr ha)).1)).isClosed
  have hcirc : ∀ p r, r ≤ R p → IsClosed (circ p r) := fun p r hr => by
    set φ := chartAt (EuclideanSpace ℝ (Fin 2)) p
    have h : circ p r = φ.symm '' Metric.sphere (φ p) r := by
      refine Subset.antisymm (fun y hy => ⟨φ y, mem_sphere_iff_norm.2 hy.2, φ.left_inv hy.1⟩) ?_
      rintro _ ⟨a, ha, rfl⟩
      have hat := (hball p a (Metric.closedBall_subset_closedBall hr
        (Metric.sphere_subset_closedBall ha))).1
      exact ⟨φ.map_target hat, by
        show ‖φ (φ.symm a) - φ p‖ = r
        rw [φ.right_inv hat]; exact mem_sphere_iff_norm.1 ha⟩
    rw [h]
    exact ((isCompact_sphere _ _).image_of_continuousOn (φ.continuousOn_symm.mono fun a ha =>
      (hball p a (Metric.closedBall_subset_closedBall hr
        (Metric.sphere_subset_closedBall ha))).1)).isClosed
  -- the radii
  let Good : S → ℝ → Prop := fun p r => r ∈ Ioo (R p / 2) (R p) ∧
    ∀ t, β t ∈ circ p r → deriv (fun u => ‖chartAt (EuclideanSpace ℝ (Fin 2)) p
      (β (t * Circle.exp u)) - chartAt (EuclideanSpace ℝ (Fin 2)) p p‖ ^ 2) 0 ≠ 0
  have hfinite : ∀ p r, Good p r → {t | β t ∈ circ p r}.Finite := by
    rintro p r ⟨hr, hd⟩
    refine ((hcirc p r hr.2.le).preimage β.contMDiff.continuous).isCompact.finite ?_
    rw [isDiscrete_iff_nhdsNE]
    intro t ht
    rw [inf_principal_eq_bot, mem_nhdsWithin_iff_eventually, ← map_mul_circleExp_nhds t,
      eventually_map]
    set φ := chartAt (EuclideanSpace ℝ (Fin 2)) p
    have hne := hd t ht
    have hD : HasDerivAt (fun u => ‖φ (β (t * Circle.exp u)) - φ p‖ ^ 2) _ 0 :=
      (differentiableAt_of_deriv_ne_zero hne).hasDerivAt
    filter_upwards [eventually_nhdsWithin_iff.1 (hD.eventually_ne (c := r ^ 2) hne)]
      with u hu hne'
    intro hmem
    refine hu (fun h0 => hne' (by simp [show u = 0 from h0])) ?_
    rw [show ‖φ (β (t * Circle.exp u)) - φ p‖ = r from hmem.2]
  have hrad : ∀ T' : Finset S, ∃ r : S → ℝ, (∀ p ∈ T', Good p (r p) ∧
      ∀ t, β t ∈ circ p (r p) → ∀ t', β t' = β t → t' = t) ∧
      ∀ p ∈ T', ∀ p' ∈ T', p ≠ p' → ∀ t, β t ∈ circ p (r p) → β t ∉ circ p' (r p') := by
    intro T'
    induction T' using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp, by simp⟩
    | insert a T' ha ih =>
      obtain ⟨r, h1, h2⟩ := ih
      obtain ⟨ra, hra, hXa, hda⟩ := exists_regular_circle β a
        (X := {y : S | ∃ t t', t ≠ t' ∧ β t = y ∧ β t' = y} ∪
          β '' (⋃ p ∈ T', {t | β t ∈ circ p (r p)}))
        (hfin.union ((T'.finite_toSet.biUnion fun p hp => hfinite p _ (h1 p hp).1).image β))
        (half_pos (hR a)).le (half_lt_self (hR a))
      have hold : ∀ p ∈ T', Function.update r a ra p = r p := fun p hp =>
        Function.update_of_ne (fun h : p = a => ha (h ▸ hp)) _ _
      have hnew : ∀ p ∈ T', ∀ t, β t ∈ circ a ra → β t ∉ circ p (r p) := fun p hp t ht ht' =>
        hXa _ (Or.inr (mem_image_of_mem β (mem_biUnion hp ht'))) ht.2
      refine ⟨Function.update r a ra, fun p hp => ?_, fun p hp p' hp' hne t ht => ?_⟩
      · rcases Finset.mem_insert.1 hp with rfl | hp
        · rw [Function.update_self]
          exact ⟨⟨hra, fun t ht => hda t ht.1 ht.2⟩, fun t ht t' htt' => by
            by_contra hne
            exact hXa _ (Or.inl ⟨t', t, hne, htt', rfl⟩) ht.2⟩
        · rw [hold p hp]
          exact h1 p hp
      · rcases Finset.mem_insert.1 hp with hpa | hpT
        · rw [hpa, Function.update_self] at ht
          rcases Finset.mem_insert.1 hp' with hpa' | hpT'
          · exact absurd (hpa.trans hpa'.symm) hne
          · rw [hold p' hpT']
            exact hnew p' hpT' t ht
        · rw [hold p hpT] at ht
          rcases Finset.mem_insert.1 hp' with hpa' | hpT'
          · rw [hpa', Function.update_self]
            exact fun h => hnew p hpT t h ht
          · rw [hold p' hpT']
            exact h2 p hpT p' hpT' hne t ht
  obtain ⟨r, hgood, hsep⟩ := hrad T
  set n := T.card
  let P : Fin n → S := fun i => T.equivFin.symm i
  have hPT : ∀ i, P i ∈ T := fun i => (T.equivFin.symm i).2
  -- the circles, and the points off all the discs
  let D : Set S := (⋃ i, circ (P i) (r (P i))) ∪ (⋃ i, disc (P i) (r (P i)))ᶜ
  have hne : ∀ t, ∃ i, β t ∈ disc (P i) (r (P i)) := fun t => by
    obtain ⟨p, hp, hy⟩ := mem_iUnion₂.1 (hT (mem_range_self t))
    refine ⟨T.equivFin ⟨p, hp⟩, ?_⟩
    simp only [P, Equiv.symm_apply_apply]
    exact ⟨hy.1, Metric.ball_subset_ball (hgood p hp).1.1.1.le hy.2⟩
  have hDβ : ∀ t, β t ∈ D → ∃ i, β t ∈ circ (P i) (r (P i)) := fun t ht =>
    mem_iUnion.1 (ht.resolve_right fun h => h (mem_iUnion.2 (hne t)))
  let J : S → Fin n := fun y =>
    if h : (Finset.univ.filter fun i => y ∈ disc (P i) (r (P i))).Nonempty then
      (Finset.univ.filter fun i => y ∈ disc (P i) (r (P i))).min' h else (hne 1).choose
  have hJ : ∀ y ∉ D, y ∈ disc (P (J y)) (r (P (J y))) := fun y hy => by
    obtain ⟨i, hi⟩ := mem_iUnion.1 (not_not.1 fun h => hy (Or.inr h))
    have h : (Finset.univ.filter fun i => y ∈ disc (P i) (r (P i))).Nonempty :=
      ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩⟩
    simp only [J, dif_pos h]
    exact (Finset.mem_filter.1 (Finset.min'_mem _ h)).2
  have hsheet : ∀ i, disc (P i) (r (P i)) ⊆ U (P i) := fun i y hy => by
    have h := (hball (P i) _ (Metric.closedBall_subset_closedBall (hgood _ (hPT i)).1.1.2.le
      (Metric.ball_subset_closedBall hy.2))).2
    rwa [(chartAt (EuclideanSpace ℝ (Fin 2)) (P i)).left_inv hy.1] at h
  refine ⟨fun z => v (classElem (z.2.trans (sec (P (J z.1)) z.1).symm)), D,
    (isClosed_iUnion_of_finite fun i => hcirc _ _ (hgood _ (hPT i)).1.1.2.le).union
      (isOpen_iUnion fun i => hdisc _ _).isClosed_compl,
    fun δ ⟨y, c⟩ => ?_, fun z hz => ?_, ?_, fun t ht => ?_⟩
  · show v (classElem (((loopClassOf δ).trans c).trans (sec (P (J y)) y).symm)) = _
    rw [Path.Homotopic.Quotient.trans_assoc, classElem_trans, classElem_loopClassOf, hv]
  · have hstable : ∀ i, ∀ᶠ y in 𝓝 z.1,
        (y ∈ disc (P i) (r (P i)) ↔ z.1 ∈ disc (P i) (r (P i))) := fun i => by
      by_cases hi : z.1 ∈ disc (P i) (r (P i))
      · filter_upwards [(hdisc _ _).mem_nhds hi] with y hy
        exact iff_of_true hy hi
      · set φ := chartAt (EuclideanSpace ℝ (Fin 2)) (P i)
        have hcl : z.1 ∉ φ.symm '' Metric.closedBall (φ (P i)) (r (P i)) := by
          rintro ⟨a, ha, hza⟩
          have hat := (hball (P i) a
            (Metric.closedBall_subset_closedBall (hgood _ (hPT i)).1.1.2.le ha)).1
          have hzs : z.1 ∈ φ.source := hza ▸ φ.map_target hat
          have hle : ‖φ z.1 - φ (P i)‖ ≤ r (P i) := by
            rw [← hza, φ.right_inv hat]
            exact mem_closedBall_iff_norm.1 ha
          rcases hle.lt_or_eq with h | h
          · exact hi ⟨hzs, mem_ball_iff_norm.2 h⟩
          · exact hz (Or.inl (mem_iUnion.2 ⟨i, hzs, h⟩))
        filter_upwards [(hcompact _ _ (hgood _ (hPT i)).1.1.2.le).isOpen_compl.mem_nhds hcl]
          with y hy
        exact iff_of_false (fun h => hy ⟨φ y, Metric.ball_subset_closedBall h.2,
          φ.left_inv h.1⟩) hi
    have hproj : ContinuousAt (fun z' : UniversalCover S x => z'.1) z := by
      have : LocallyPathConnectedSpace S :=
        ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
      exact (UniversalCover.isCoveringMap_proj (x₀ := x)
        (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 2))
          S)).isLocalHomeomorph.continuous.continuousAt
    filter_upwards [hproj.eventually (eventually_all.2 hstable),
      eventually_classElem_sheet_eq (hU _) (hsec (P (J z.1))) (hsheet _ (hJ z.1 hz))] with z' hz' he
    have hJe : J z'.1 = J z.1 := by
      simp only [J, hz']
    show v (classElem (z'.2.trans (sec (P (J z'.1)) z'.1).symm)) = _
    rw [hJe, he]
  · refine ((T.finite_toSet.biUnion fun p hp => hfinite p _ (hgood p hp).1)).subset fun t ht => ?_
    obtain ⟨i, hi⟩ := hDβ t ht
    exact mem_biUnion (hPT i) hi
  · obtain ⟨i, hi⟩ := hDβ t ht
    obtain ⟨hg, hsimple⟩ := hgood _ (hPT i)
    obtain ⟨L, hL, hLv⟩ := exists_circle_differential β (P i) (r (P i)) t hi.1 (hg.2 t hi)
    refine ⟨hsimple t hi, fun y => ‖chartAt (EuclideanSpace ℝ (Fin 2)) (P i) y -
      chartAt (EuclideanSpace ℝ (Fin 2)) (P i) (P i)‖ ^ 2 - r (P i) ^ 2, L, ?_, ?_, hL, hLv⟩
    · show _ - _ = (0 : ℝ)
      rw [hi.2, sub_self]
    · have hoth : β t ∉ ⋃ j ∈ {j | j ≠ i}, circ (P j) (r (P j)) := fun h => by
        obtain ⟨j, hj, hjt⟩ := mem_iUnion₂.1 h
        exact hsep _ (hPT j) _ (hPT i)
          (fun e => hj (T.equivFin.symm.injective (Subtype.ext e))) t hjt hi
      filter_upwards [((toFinite _).isClosed_biUnion fun j _ =>
        hcirc _ _ (hgood _ (hPT j)).1.1.2.le).isOpen_compl.mem_nhds hoth,
        (isOpen_iUnion fun i => hdisc (P i) (r (P i))).mem_nhds (mem_iUnion.2 (hne t))]
        with y hy hyd hyD
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hyD.resolve_right fun h => h hyd)
      obtain rfl : j = i := by
        by_contra hji
        exact hy (mem_biUnion (show j ∈ {j | j ≠ i} from hji) hj)
      rw [hj.2, sub_self]

end Goldman

end
