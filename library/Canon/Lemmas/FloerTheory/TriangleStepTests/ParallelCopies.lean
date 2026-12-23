/-
Parallel copies of the two circles of the Clifford torus, as data for changes of one family.
-/
import Canon.Lemmas.FloerTheory.TriangleStepTests.CliffordMoves
import Mathlib.Tactic

/-!
# Parallel copies on the Clifford torus

Each circle of the standard diagram of the three-sphere, turned by a right angle, is a parallel
copy of it.  A rotation of one pair of coordinates, cut off near one point, makes the diagram
with the copy.  A circle and its copy bound an annulus off the basepoint `(0, 0)`: a periodic
domain of one sign, whose two pairs with the other circle have no periodic domain but zero.
Nothing here mentions steps.

## Main definitions and results

* `FloerTheory.ParallelCopies.base`, `upperImage`, `lowerImage`: the diagrams.
* `FloerTheory.ParallelCopies.isotopy_upperCopy`, `isotopy_lowerCopy`: the moves.
* `FloerTheory.ParallelCopies.upperAnnulus`, `lowerAnnulus`: the periodic domains.
-/

open scoped Manifold ContDiff Real Topology
open Set Topology HeegaardFloer FloerAnalysis
open CliffordFinger TorusSphereMaps TorusCircles StabilisationExample
open FloerTheory.CliffordMoves

noncomputable section

namespace FloerTheory.ParallelCopies

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The right angle. -/
abbrev rightAngle : Circle := Circle.exp (π / 2)

/-- The parallel copy of the upper circle. -/
abbrev upperCopy : Fin (1 + 1 - 1) → Circle → AngleTorus :=
  longitudeCurve (Circle.exp π * rightAngle)

/-- The parallel copy of the lower circle. -/
abbrev lowerCopy : Fin (1 + 1 - 1) → Circle → AngleTorus :=
  meridianCurve (Circle.exp π * rightAngle)

/-- The basepoint, with both angles zero. -/
abbrev basept : AngleTorus := AngleTorus.mk 1 1

/-! ### Rotations of the sphere -/

/-- The right angle, cut off where the third coordinate is above nine tenths. -/
def quarterAngle (t : ℝ) : ℝ := π / 2 * Real.smoothTransition (9 - 10 * t)

/-- The angle is smooth. -/
theorem contDiff_quarterAngle : ContDiff ℝ ∞ quarterAngle :=
  contDiff_const.mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_const.mul contDiff_id)))

/-- On the Clifford torus the angle is right. -/
theorem quarterAngle_re (v : Circle) : quarterAngle ((v : ℂ).re / √2) = π / 2 := by
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hle : (v : ℂ).re / √2 ≤ 4 / 5 := by
    rw [div_le_iff₀ h2]
    nlinarith [(Complex.re_le_norm _).trans_eq (Circle.norm_coe v), Real.sq_sqrt zero_le_two,
      Real.sqrt_nonneg 2]
  rw [quarterAngle, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

/-- The rotation of the first pair of coordinates, as a bijection. -/
def quarterEquiv : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toFun := turnMap quarterAngle
  invFun := turnMap fun t => -quarterAngle t
  left_inv := turnMap_neg_turnMap quarterAngle
  right_inv x := by
    have h := turnMap_neg_turnMap (fun t => -quarterAngle t) x
    rwa [show (fun t => - -quarterAngle t) = quarterAngle from funext fun t => neg_neg _] at h

/-- The rotation is smooth with its inverse. -/
theorem contMDiff_quarterEquiv :
    ContMDiff (𝓡 3) (𝓡 3) ∞ quarterEquiv ∧ ContMDiff (𝓡 3) (𝓡 3) ∞ quarterEquiv.symm := by
  rw [show ⇑quarterEquiv = turnMap quarterAngle from rfl,
    show ⇑quarterEquiv.symm = turnMap fun t => -quarterAngle t from rfl]
  exact ⟨contMDiff_turnMap contDiff_quarterAngle,
    contMDiff_turnMap (contDiff_quarterAngle.neg : ContDiff ℝ ∞ fun t => -quarterAngle t)⟩

/-- The rotation of the first pair of coordinates. -/
def quarterTurn : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 where
  toEquiv := quarterEquiv
  contMDiff_toFun := contMDiff_quarterEquiv.1
  contMDiff_invFun := contMDiff_quarterEquiv.2

/-- The rotation of the second pair of coordinates. -/
def quarterTurn' : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  let s : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
    { toEquiv := Manifold.sphereEquiv Manifold.swapPairs
      contMDiff_toFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top
      contMDiff_invFun := (Manifold.contMDiff_sphereEquiv _).of_le le_top }
  (s.trans quarterTurn).trans s

/-- The first rotation in coordinates. -/
theorem coe_quarterTurn (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (quarterTurn x : EuclideanSpace ℝ (Fin 4)) =
      turn (quarterAngle ((x : EuclideanSpace ℝ (Fin 4)) 2)) x :=
  rfl

/-- The second rotation in coordinates. -/
theorem coe_quarterTurn' (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (quarterTurn' x : EuclideanSpace ℝ (Fin 4)) = Manifold.swapPairs
      (quarterTurn (Manifold.sphereEquiv Manifold.swapPairs x) :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  rfl

/-- The first rotation on the torus. -/
theorem quarterTurn_comp :
    ⇑quarterTurn ∘ torusEmbed =
      torusEmbed ∘ fun q : AngleTorus => AngleTorus.mk (q.1 * rightAngle) q.2 := by
  funext q
  obtain ⟨u, v, rfl⟩ : ∃ u v, q = AngleTorus.mk u v := ⟨q.1, q.2, rfl⟩
  refine Subtype.ext ?_
  show _ = (torusEmbed (AngleTorus.mk (u * rightAngle) v) : EuclideanSpace ℝ (Fin 4))
  rw [Function.comp_apply, coe_quarterTurn, coe_torusEmbed, coe_torusEmbed,
    show quarterAngle (!₂[(u : ℂ).re / √2, (u : ℂ).im / √2, (v : ℂ).re / √2, (v : ℂ).im / √2] 2) =
      π / 2 from quarterAngle_re v]
  ext i
  fin_cases i <;> simp [turn, rightAngle, Circle.coe_exp] <;> ring

/-- The second rotation on the torus. -/
theorem quarterTurn'_comp :
    ⇑quarterTurn' ∘ torusEmbed =
      torusEmbed ∘ fun q : AngleTorus => AngleTorus.mk q.1 (q.2 * rightAngle) := by
  funext q
  obtain ⟨u, v, rfl⟩ : ∃ u v, q = AngleTorus.mk u v := ⟨q.1, q.2, rfl⟩
  refine Subtype.ext ?_
  show _ = (torusEmbed (AngleTorus.mk u (v * rightAngle)) : EuclideanSpace ℝ (Fin 4))
  rw [Function.comp_apply, coe_quarterTurn', coe_quarterTurn, coe_torusEmbed]
  ext i
  fin_cases i <;> simp [turn, coe_torusEmbed u v, Manifold.swapPairs_apply, quarterAngle_re,
    rightAngle, Circle.coe_exp] <;> ring

/-- Both rotations keep the two solid tori. -/
theorem image_quarterTurns :
    (quarterTurn '' lowerTorus = lowerTorus ∧ quarterTurn '' upperTorus = upperTorus) ∧
      (quarterTurn' '' lowerTorus = lowerTorus ∧ quarterTurn' '' upperTorus = upperTorus) := by
  refine ⟨image_torus _ fun x => ?_, image_torus _ fun x => ?_⟩
  · constructor
    · simp [coe_quarterTurn, turn]
      linear_combination ((x : EuclideanSpace ℝ (Fin 4)) 0 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 1 ^ 2) *
          Real.sin_sq_add_cos_sq (quarterAngle ((x : EuclideanSpace ℝ (Fin 4)) 2))
    · simp [coe_quarterTurn, turn]
  · constructor
    · simp [coe_quarterTurn', Manifold.swapPairs_apply, coe_quarterTurn, turn]
    · simp [coe_quarterTurn', Manifold.swapPairs_apply, coe_quarterTurn, turn]
      linear_combination ((x : EuclideanSpace ℝ (Fin 4)) 2 ^ 2 +
        (x : EuclideanSpace ℝ (Fin 4)) 3 ^ 2) *
          Real.sin_sq_add_cos_sq (quarterAngle ((x : EuclideanSpace ℝ (Fin 4)) 0))

/-- Both rotations fix the points near one point, so they preserve the orientation. -/
theorem preserves_quarterTurns :
    (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) quarterTurn ∧
      (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) quarterTurn' := by
  have near : ∀ j : Fin 4, ∀ᶠ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 in
      𝓝 ⟨EuclideanSpace.single j 1, by simp⟩,
      quarterAngle ((y : EuclideanSpace ℝ (Fin 4)) j) = 0 := fun j => by
    have hc : Continuous fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
        (y : EuclideanSpace ℝ (Fin 4)) j :=
      (EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val
    filter_upwards [hc.continuousAt.eventually (lt_mem_nhds
      (show (9 / 10 : ℝ) < (EuclideanSpace.single j (1 : ℝ)) j by simp; norm_num))] with y hy
    rw [quarterAngle, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]
  constructor
  · refine preserves_of_eventuallyEq_id _ ?_ (x₀ := ⟨EuclideanSpace.single 2 1, by simp⟩)
    filter_upwards [near 2] with y hy
    refine Subtype.ext ?_
    rw [coe_quarterTurn, hy]
    ext i
    fin_cases i <;> simp [turn]
  · refine preserves_of_eventuallyEq_id _ ?_ (x₀ := ⟨EuclideanSpace.single 0 1, by simp⟩)
    filter_upwards [near 0] with y hy
    refine Subtype.ext ?_
    rw [coe_quarterTurn']
    ext i
    fin_cases i <;> simp [Manifold.swapPairs_apply, coe_quarterTurn, turn, hy]

/-! ### The diagrams -/

/-- A diagram carried by a rotation of the torus that extends to the sphere. -/
theorem isDiagram_moved {ι : AngleTorus → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    {γ δ : Fin (1 + 1 - 1) → Circle → AngleTorus} {y : AngleTorus}
    (Φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    (hΦ : (Manifold.sphereOrientation 3).Preserves (Manifold.sphereOrientation 3) Φ)
    (hT : Φ '' lowerTorus = lowerTorus ∧ Φ '' upperTorus = upperTorus)
    (τ : AngleTorus → AngleTorus) (hτ : ⇑Φ ∘ ι = ι ∘ τ)
    (h : IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => ι ∘ γ i) (fun i => ι ∘ δ i) (fun _ => ι y) ι) :
    IsComplexHeegaardDiagram (Manifold.sphereOrientation 3) 1 1 lowerTorus upperTorus
      (fun i => ι ∘ (τ ∘ γ i)) (fun i => ι ∘ (τ ∘ δ i)) (fun _ => ι (τ y)) ι := by
  have hm := h.map_diffeomorph Φ hΦ
  have e : ∀ c : Circle → AngleTorus, ⇑Φ ∘ (ι ∘ c) = ι ∘ (τ ∘ c) := fun c =>
    congrArg (fun k => k ∘ c) hτ
  have ew : (⇑Φ ∘ fun _ : Fin 1 => ι y) = fun _ => ι (τ y) :=
    funext fun _ => congrFun hτ y
  simp only [e, ew, hT.1, hT.2] at hm
  exact ⟨hm.isPointed, h.complexStructure, hm.lower_isSmoothEmbedding,
    hm.upper_isSmoothEmbedding, hm.exists_crossing⟩

/-- The basepoint is away from the circles. -/
theorem basept_away : (fun _ => basept) ∈ awayFromCircles := by
  refine ⟨?_, ?_⟩ <;>
  · show -(1 / 2) < ((1 : Circle) : ℂ).re
    norm_num

/-- The standard diagram at the basepoint. -/
abbrev base : AnalyticDiagram baseSphere.orientation :=
  diagramAt cliffordBase.isDiagram basept basept_away

/-- The diagram with the copy as upper circle. -/
abbrev upperImage : AnalyticDiagram baseSphere.orientation :=
  diagramOn (isDiagram_moved (γ := lowerCircle) (δ := upperCircle) (y := swap point) quarterTurn
    preserves_quarterTurns.1 image_quarterTurns.1
    (fun q => AngleTorus.mk (q.1 * rightAngle) q.2) quarterTurn_comp lowerBase.isDiagram)

/-- The diagram with the copy as lower circle. -/
abbrev lowerImage : AnalyticDiagram baseSphere.orientation :=
  diagramOn (isDiagram_moved (γ := lowerCircle) (δ := upperCircle) (y := point) quarterTurn'
    preserves_quarterTurns.2 image_quarterTurns.2
    (fun q => AngleTorus.mk q.1 (q.2 * rightAngle)) quarterTurn'_comp upperBase.isDiagram)

/-- The rotations carry their points to the basepoint. -/
theorem basepoint_images :
    upperImage.basepoint = basept ∧ lowerImage.basepoint = basept := by
  have h : Circle.exp (-(π / 2)) * rightAngle = 1 := by
    rw [Circle.exp_neg, inv_mul_cancel]
  exact ⟨Prod.ext h rfl, Prod.ext rfl h⟩

/-- The circles of the two images. -/
theorem ranges_images :
    ((range fun i => range (lowerCircle i)) = range (range ∘ upperImage.lower) ∧
      (range fun i => range (upperCopy i)) = range (range ∘ upperImage.upper)) ∧
    ((range fun i => range (lowerCopy i)) = range (range ∘ lowerImage.lower) ∧
      (range fun i => range (upperCircle i)) = range (range ∘ lowerImage.upper)) := by
  have hs : Function.Surjective fun u : Circle => u * rightAngle := mul_right_surjective _
  exact ⟨⟨congrArg range (funext fun i => (hs.range_comp (lowerCircle i)).symm), rfl⟩, rfl,
    congrArg range (funext fun i => (hs.range_comp (upperCircle i)).symm)⟩

/-- A stage of the turn is not through the angle zero. -/
theorem exp_stage_ne_one {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : Circle.exp (π + t * (π / 2)) ≠ 1 := by
  rw [Ne, Circle.exp_eq_one]
  rintro ⟨n, hn⟩
  have h1 : (0 : ℝ) < n := by nlinarith [Real.pi_pos, ht.1]
  have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos, ht.2]
  norm_cast at h1 h2
  omega

/-- The copy is another angle. -/
theorem copyAngle_ne : Circle.exp π * rightAngle ≠ Circle.exp π ∧
    Circle.exp π * rightAngle ≠ 1 ∧ Circle.exp π ≠ 1 := by
  refine ⟨fun h => ?_, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (mul_eq_left.1 h)
    have h1 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have h2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    norm_cast at h1 h2
    omega
  · rw [← Circle.exp_add]
    simpa using exp_stage_ne_one (t := 1) (by norm_num)
  · simpa using exp_stage_ne_one (t := 0) (by norm_num)

/-- The upper circle moves to its copy off the basepoint. -/
theorem isotopy_upperCopy : IsSmoothCircleIsotopy {basept} upperCircle upperCopy := by
  refine ⟨fun i p => TorusCross.graph (fun _ => π + p.1 * (π / 2)) i p.2,
    TorusCross.contMDiff_graph_family (g := fun p : ℝ × ℂ => π + p.1 * (π / 2))
      (contDiff_const.add (contDiff_fst.mul contDiff_const)), ?_, ?_, fun t ht => ⟨fun i =>
      ⟨TorusCross.isSmoothEmbedding_graph (g := fun _ => π + t * (π / 2)) contDiff_const i, ?_⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩⟩
  · refine congrArg range (funext fun i => congrArg range (funext fun u => ?_))
    simp only [TorusCross.graph, zero_mul, add_zero]
    rfl
  · refine congrArg range (funext fun i => congrArg range (funext fun u => ?_))
    simp only [TorusCross.graph, one_mul, Circle.exp_add]
    rfl
  · rw [disjoint_singleton_right]
    rintro ⟨u, hu⟩
    exact exp_stage_ne_one ht (congrArg Prod.fst hu)

/-- The lower circle moves to its copy off the basepoint. -/
theorem isotopy_lowerCopy : IsSmoothCircleIsotopy {basept} lowerCircle lowerCopy := by
  refine ⟨fun i p => swap (TorusCross.graph (fun _ => π + p.1 * (π / 2)) i p.2),
    fun i => swap.contMDiff.comp (TorusCross.contMDiff_graph_family
      (g := fun p : ℝ × ℂ => π + p.1 * (π / 2))
      (contDiff_const.add (contDiff_fst.mul contDiff_const)) i), ?_, ?_, fun t ht => ⟨fun i =>
      ⟨(TorusCross.isSmoothEmbedding_graph (g := fun _ => π + t * (π / 2)) contDiff_const
        i).diffeomorph_comp swap, ?_⟩,
      fun i j h => absurd (Subsingleton.elim (α := Fin 1) i j) h⟩⟩
  · refine congrArg range (funext fun i => congrArg range (funext fun u => ?_))
    simp only [swap_apply, TorusCross.graph, zero_mul, add_zero]
    rfl
  · refine congrArg range (funext fun i => congrArg range (funext fun u => ?_))
    simp only [swap_apply, TorusCross.graph, one_mul, Circle.exp_add]
    rfl
  · rw [disjoint_singleton_right]
    rintro ⟨u, hu⟩
    exact exp_stage_ne_one ht (congrArg Prod.snd hu)

/-! ### What a triangle step needs of the copies -/

/-- The basepoint is off the two circles and the two copies. -/
theorem basept_notMem :
    (basept ∉ Manifold3.circleSet lowerCircle ∧ basept ∉ Manifold3.circleSet upperCircle) ∧
      basept ∉ Manifold3.circleSet lowerCopy ∧ basept ∉ Manifold3.circleSet upperCopy :=
  ⟨⟨fun h => copyAngle_ne.2.2 ((mem_meridian (c := Circle.exp π) (q := basept)).1 h).symm,
    fun h => copyAngle_ne.2.2 ((mem_longitude (c := Circle.exp π) (q := basept)).1 h).symm⟩,
    fun h => copyAngle_ne.2.1 (mem_meridian.1 h).symm,
    fun h => copyAngle_ne.2.1 (mem_longitude.1 h).symm⟩

/-- A meridian and a longitude, and either circle alone, have connected complement. -/
theorem isPreconnected_compl (a b : Circle) :
    IsPreconnected (univ \ (Manifold3.circleSet (meridianCurve a) ∪
      Manifold3.circleSet (longitudeCurve b)) : Set AngleTorus) ∧
    IsPreconnected (univ \ Manifold3.circleSet (meridianCurve a) : Set AngleTorus) ∧
    IsPreconnected (univ \ Manifold3.circleSet (longitudeCurve b) : Set AngleTorus) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (univ \ (Manifold3.circleSet (meridianCurve a) ∪
      Manifold3.circleSet (longitudeCurve b)) : Set AngleTorus) =
        ({b}ᶜ : Set Circle) ×ˢ ({a}ᶜ : Set Circle) from Set.ext fun q =>
      ⟨fun h => ⟨fun e => h.2 (Or.inr (mem_longitude.2 e)),
        fun e => h.2 (Or.inl (mem_meridian.2 e))⟩,
      fun h => ⟨trivial, fun e => e.elim (fun e => h.2 (mem_meridian.1 e))
        fun e => h.1 (mem_longitude.1 e)⟩⟩]
    exact (isPreconnected_circle_compl _).prod (isPreconnected_circle_compl _)
  · rw [show (univ \ Manifold3.circleSet (meridianCurve a) : Set AngleTorus) =
      (univ : Set Circle) ×ˢ ({a}ᶜ : Set Circle) from Set.ext fun q =>
        ⟨fun h => ⟨trivial, fun e => h.2 (mem_meridian.2 e)⟩,
          fun h => ⟨trivial, fun e => h.2 (mem_meridian.1 e)⟩⟩]
    exact isPreconnected_univ.prod (isPreconnected_circle_compl _)
  · rw [show (univ \ Manifold3.circleSet (longitudeCurve b) : Set AngleTorus) =
      ({b}ᶜ : Set Circle) ×ˢ (univ : Set Circle) from Set.ext fun q =>
        ⟨fun h => ⟨fun e => h.2 (mem_longitude.2 e), trivial⟩,
          fun h => ⟨trivial, fun e => h.1 (mem_longitude.1 e)⟩⟩]
    exact (isPreconnected_circle_compl _).prod isPreconnected_univ

/-- The copy of the upper circle with the two standard circles: no triple point, crossings with
the lower circle only, connected complement. -/
theorem upperCopy_triple :
    (∀ i j s t, upperCircle i s = upperCopy j t →
      ((starRingEnd ℂ) (velocity (upperCircle i) s) * velocity (upperCopy j) t).im ≠ 0) ∧
    (∀ i j l, range (lowerCircle i) ∩ range (upperCircle j) ∩ range (upperCopy l) = ∅) ∧
    ∀ p ∉ ⋃ i, range (upperCopy i),
      basept ∈ connectedComponentIn (⋃ i, range (upperCopy i))ᶜ p := by
  refine ⟨fun i j s t h => absurd (congrArg Prod.fst h) copyAngle_ne.1.symm, fun i j l => ?_,
    fun p hp => mem_compl_longitude copyAngle_ne.2.1.symm fun e => hp (mem_longitude.2 e)⟩
  refine eq_empty_of_forall_notMem ?_
  rintro q ⟨⟨-, ⟨b, hb⟩⟩, ⟨t, ht⟩⟩
  exact copyAngle_ne.1 (congrArg Prod.fst (ht.trans hb.symm))

/-- The same for the copy of the lower circle. -/
theorem lowerCopy_triple :
    (∀ i j s t, lowerCircle i s = lowerCopy j t →
      ((starRingEnd ℂ) (velocity (lowerCircle i) s) * velocity (lowerCopy j) t).im ≠ 0) ∧
    (∀ i j s t, upperCircle i s = lowerCopy j t →
      ((starRingEnd ℂ) (velocity (upperCircle i) s) * velocity (lowerCopy j) t).im ≠ 0) ∧
    (∀ i j l, range (lowerCircle i) ∩ range (upperCircle j) ∩ range (lowerCopy l) = ∅) ∧
    ∀ p ∉ ⋃ i, range (lowerCopy i),
      basept ∈ connectedComponentIn (⋃ i, range (lowerCopy i))ᶜ p := by
  refine ⟨fun i j s t h => absurd (congrArg Prod.snd h) copyAngle_ne.1.symm,
    fun i j s t _ => ?_, fun i j l => ?_,
    fun p hp => mem_compl_meridian copyAngle_ne.2.1.symm fun e => hp (mem_meridian.2 e)⟩
  · rw [velocity_meridianCurve,
      show velocity (upperCircle i) s = Complex.I from AngleTorus.deriv_chartAt_snd _ s]
    simp
  · refine eq_empty_of_forall_notMem ?_
    rintro q ⟨⟨⟨a, ha⟩, -⟩, ⟨t, ht⟩⟩
    exact copyAngle_ne.1 (congrArg Prod.snd (ht.trans ha.symm))

/-! ### The annuli -/

/-- One where both coordinates of one pair are negative. -/
def quadrant (i j : Fin 4) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) : ℤ :=
  if (x : EuclideanSpace ℝ (Fin 4)) i < 0 ∧ (x : EuclideanSpace ℝ (Fin 4)) j < 0 then 1 else 0

/-- The annulus between the upper circle and its copy. -/
def upperAnnulus : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℤ := quadrant 0 1

/-- The annulus between the lower circle and its copy. -/
def lowerAnnulus : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℤ := quadrant 2 3

/-- A quadrant whose edges are disjoint circles is a periodic domain. -/
theorem isPeriodicDomain_quadrant (i j : Fin 4)
    {S A B b : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)} (hAB : Disjoint A B)
    (hb : ∀ y ∈ b, quadrant i j y = 0)
    (hcov : ∀ x ∈ S \ (A ∪ B), ((x : EuclideanSpace ℝ (Fin 4)) i < 0 ∧
        (x : EuclideanSpace ℝ (Fin 4)) j < 0) ∨
      0 < (x : EuclideanSpace ℝ (Fin 4)) i ∨ 0 < (x : EuclideanSpace ℝ (Fin 4)) j) :
    Manifold3.IsPeriodicDomain S A B b (quadrant i j) := by
  refine ⟨fun x hx y hy => ?_, hb, fun p hp => (hAB.notMem_of_mem_left hp.1 hp.2).elim⟩
  have hc : ∀ k : Fin 4, Continuous fun z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (z : EuclideanSpace ℝ (Fin 4)) k := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_subtype_val
  let U := {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    (z : EuclideanSpace ℝ (Fin 4)) i < 0 ∧ (z : EuclideanSpace ℝ (Fin 4)) j < 0}
  let V := {z : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 |
    0 < (z : EuclideanSpace ℝ (Fin 4)) i ∨ 0 < (z : EuclideanSpace ℝ (Fin 4)) j}
  have hU : IsOpen U :=
    (isOpen_lt (hc i) continuous_const).inter (isOpen_lt (hc j) continuous_const)
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (hc i)).union (isOpen_lt continuous_const (hc j))
  have hUV : Disjoint U V := disjoint_left.2 fun z h h' =>
    h'.elim (fun e => (lt_trans h.1 e).false) fun e => (lt_trans h.2 e).false
  have hsub : connectedComponentIn (S \ (A ∪ B)) x ⊆ U ∪ V := fun z hz =>
    hcov z (connectedComponentIn_subset _ _ hz)
  rcases isPreconnected_connectedComponentIn.subset_or_subset hU hV hUV hsub with h | h
  · simp only [quadrant]
    exact (if_pos (show _ ∧ _ from h hy)).trans
      (if_pos (show _ ∧ _ from h (mem_connectedComponentIn hx))).symm
  · simp only [quadrant]
    exact (if_neg fun e => hUV.notMem_of_mem_left (show y ∈ U from e) (h hy)).trans
      (if_neg fun e => hUV.notMem_of_mem_left (show x ∈ U from e)
        (h (mem_connectedComponentIn hx))).symm

/-- A point of the circle off the two angles has both coordinates negative or one positive. -/
theorem signs_of_ne {u : Circle} (h : u ≠ Circle.exp π) (h' : u ≠ Circle.exp π * rightAngle) :
    (u : ℂ).re < 0 ∧ (u : ℂ).im < 0 ∨ 0 < (u : ℂ).re ∨ 0 < (u : ℂ).im := by
  by_contra hne
  simp only [not_or, not_and_or, not_lt] at hne
  obtain ⟨hs, hr, hi⟩ := hne
  have hsq := Circle.normSq_coe u
  rw [Complex.normSq_apply] at hsq
  rcases hs with hs | hs
  · have hre : (u : ℂ).re = 0 := le_antisymm hr hs
    refine h' (Circle.ext (Complex.ext ?_ ?_))
    · simpa [Circle.coe_exp, Complex.exp_re, Complex.exp_im] using hre
    · rw [hre] at hsq
      have : (u : ℂ).im = -1 := by nlinarith
      simpa [Circle.coe_exp, Complex.exp_re, Complex.exp_im] using this
  · have him : (u : ℂ).im = 0 := le_antisymm hi hs
    refine h (Circle.ext (Complex.ext ?_ ?_))
    · rw [him] at hsq
      have : (u : ℂ).re = -1 := by nlinarith
      simpa [Circle.coe_exp, Complex.exp_re, Complex.exp_im] using this
    · simpa [Circle.coe_exp, Complex.exp_re, Complex.exp_im] using him

/-- The surface of the standard diagram is the torus. -/
theorem range_torusEmbed : range torusEmbed = lowerTorus ∩ upperTorus :=
  base.isDiagram.complexStructure.range_eq

/-- The annulus of the upper circle and its copy is a periodic domain off the basepoint. -/
theorem isPeriodicDomain_upperAnnulus :
    Manifold3.IsPeriodicDomain (lowerTorus ∩ upperTorus)
      (Manifold3.circleSet fun i => torusEmbed ∘ upperCircle i)
      (Manifold3.circleSet fun i => torusEmbed ∘ upperCopy i) {torusEmbed basept} upperAnnulus := by
  refine isPeriodicDomain_quadrant 0 1 ?_ ?_ ?_
  · rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp]
    refine (disjoint_image_iff base.isDiagram.complexStructure.isEmbedding.injective).2 ?_
    exact disjoint_left.2 fun q h h' => copyAngle_ne.1
      ((mem_longitude.1 h').symm.trans ((mem_longitude (c := Circle.exp π)).1 h))
  · rintro y rfl
    simp [quadrant, coe_torusEmbed]
  · rw [← range_torusEmbed]
    rintro x ⟨⟨q, rfl⟩, hx⟩
    obtain ⟨u, v, rfl⟩ : ∃ u v, q = AngleTorus.mk u v := ⟨q.1, q.2, rfl⟩
    simp only [Manifold3.circleSet_comp, mem_union, not_or] at hx
    have := signs_of_ne (u := u)
      (fun e => hx.1 (mem_image_of_mem _ ((mem_longitude (c := Circle.exp π)).2 e)))
      (fun e => hx.2 (mem_image_of_mem _ (mem_longitude.2 e)))
    simpa [coe_torusEmbed, div_neg_iff, Real.sqrt_pos, (Real.sqrt_nonneg (2 : ℝ)).not_gt] using this

/-- The annulus of the lower circle and its copy is a periodic domain off the basepoint. -/
theorem isPeriodicDomain_lowerAnnulus :
    Manifold3.IsPeriodicDomain (lowerTorus ∩ upperTorus)
      (Manifold3.circleSet fun i => torusEmbed ∘ lowerCopy i)
      (Manifold3.circleSet fun i => torusEmbed ∘ lowerCircle i) {torusEmbed basept}
      lowerAnnulus := by
  refine isPeriodicDomain_quadrant 2 3 ?_ ?_ ?_
  · rw [Manifold3.circleSet_comp, Manifold3.circleSet_comp]
    refine (disjoint_image_iff base.isDiagram.complexStructure.isEmbedding.injective).2 ?_
    exact disjoint_left.2 fun q h' h => copyAngle_ne.1
      ((mem_meridian.1 h').symm.trans ((mem_meridian (c := Circle.exp π)).1 h))
  · rintro y rfl
    simp [quadrant, coe_torusEmbed]
  · rw [← range_torusEmbed]
    rintro x ⟨⟨q, rfl⟩, hx⟩
    obtain ⟨u, v, rfl⟩ : ∃ u v, q = AngleTorus.mk u v := ⟨q.1, q.2, rfl⟩
    simp only [Manifold3.circleSet_comp, mem_union, not_or] at hx
    have := signs_of_ne (u := v)
      (fun e => hx.2 (mem_image_of_mem _ ((mem_meridian (c := Circle.exp π)).2 e)))
      (fun e => hx.1 (mem_image_of_mem _ (mem_meridian.2 e)))
    simpa [coe_torusEmbed, div_neg_iff, Real.sqrt_pos, (Real.sqrt_nonneg (2 : ℝ)).not_gt] using this

/-- The annuli have no negative multiplicity. -/
theorem annuli_nonneg (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    0 ≤ upperAnnulus x ∧ 0 ≤ lowerAnnulus x := by
  refine ⟨?_, ?_⟩ <;>
  · simp only [upperAnnulus, lowerAnnulus, quadrant]
    split_ifs <;> norm_num

/-- Each annulus is one at a point of the surface off all three circles. -/
theorem exists_annulus_one :
    (∃ p ∈ (lowerTorus ∩ upperTorus) \ ((Manifold3.circleSet fun i => torusEmbed ∘ lowerCircle i) ∪
      (Manifold3.circleSet fun i => torusEmbed ∘ upperCircle i) ∪
        Manifold3.circleSet fun i => torusEmbed ∘ upperCopy i), upperAnnulus p = 1) ∧
    ∃ p ∈ (lowerTorus ∩ upperTorus) \ ((Manifold3.circleSet fun i => torusEmbed ∘ lowerCopy i) ∪
      (Manifold3.circleSet fun i => torusEmbed ∘ lowerCircle i) ∪
        Manifold3.circleSet fun i => torusEmbed ∘ upperCircle i), lowerAnnulus p = 1 := by
  have hinj := base.isDiagram.complexStructure.isEmbedding.injective
  obtain ⟨w, hw1, hw2⟩ : ∃ w : Circle, (w : ℂ).re < 0 ∧ (w : ℂ).im < 0 := by
    refine ⟨Circle.exp (π + π / 4), ?_, ?_⟩ <;>
      simp [Circle.coe_exp, Complex.exp_re, Complex.exp_im, Real.cos_add, Real.sin_add]
  have hw3 : w ≠ Circle.exp π := fun h => by simp [h, Circle.coe_exp] at hw2
  have hw4 : w ≠ Circle.exp π * rightAngle := fun h => by
    simp [h, rightAngle, Circle.coe_exp] at hw1
  have hne := copyAngle_ne.2.2.symm
  rw [← range_torusEmbed]
  simp only [Manifold3.circleSet_comp]
  refine ⟨⟨torusEmbed (AngleTorus.mk w 1), ⟨mem_range_self _, fun h => ?_⟩, ?_⟩,
    ⟨torusEmbed (AngleTorus.mk 1 w), ⟨mem_range_self _, fun h => ?_⟩, ?_⟩⟩
  · rcases h with (h | h) | h <;> have := hinj.mem_set_image.1 h
    · exact hne ((mem_meridian (c := Circle.exp π)).1 this)
    · exact hw3 ((mem_longitude (c := Circle.exp π)).1 this)
    · exact hw4 (mem_longitude.1 this)
  · simp [upperAnnulus, quadrant, coe_torusEmbed, div_neg_iff, hw1, hw2]
  · rcases h with (h | h) | h <;> have := hinj.mem_set_image.1 h
    · exact hw4 (mem_meridian.1 this)
    · exact hw3 ((mem_meridian (c := Circle.exp π)).1 this)
    · exact hne ((mem_longitude (c := Circle.exp π)).1 this)
  · simp [lowerAnnulus, quadrant, coe_torusEmbed, div_neg_iff, hw1, hw2]

end FloerTheory.ParallelCopies

end
