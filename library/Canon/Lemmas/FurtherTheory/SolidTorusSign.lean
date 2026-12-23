/-
The sign of a solid torus embedded in an oriented 3-manifold.
-/
import Canon.Lemmas.Manifold.Orientation.LocalSign
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The sign of an embedded solid torus

An embedding `T` of the solid torus `D² × S¹` in an oriented 3-manifold, with or without boundary,
is read in the coordinates `(Re z, Im z, t)`, `w = exp (i t)`.  It has a local sign at each point
of the open solid torus, the same at all of them, and the conjugation of the disc or of the circle
changes this sign.

## Main results

* `FurtherTheory.SolidTorus.exists_chart_iff_hasLocalSign`: the sign from a positive chart.
* `FurtherTheory.SolidTorus.IsCoordinateMap.hasLocalSign`: the sign does not depend on the point.
* `FurtherTheory.SolidTorus.IsCoordinateMap.hasLocalSign_neg_orientation_iff`: exactly one of the
  two orientations gives the sign `1`.
-/

open scoped Manifold Topology
open Module Set Metric

namespace FurtherTheory.SolidTorus

variable {M : Type*} {T T' : closedBall (0 : ℂ) 1 × Circle → M}
  {f g : EuclideanSpace ℝ (Fin 3) → M}

/-- The point of the plane with the first two coordinates of a point of space. -/
def planePart (y : EuclideanSpace ℝ (Fin 3)) : ℂ := (y 0 : ℂ) + (y 1 : ℂ) * Complex.I

theorem continuous_planePart : Continuous planePart := by
  unfold planePart
  fun_prop

/-- The map `f` is the map `T` of the solid torus in the coordinates `(Re z, Im z, t)`. -/
def IsCoordinateMap (T : closedBall (0 : ℂ) 1 × Circle → M) (f : EuclideanSpace ℝ (Fin 3) → M) :
    Prop :=
  ∀ (y : EuclideanSpace ℝ (Fin 3)) (h : planePart y ∈ closedBall (0 : ℂ) 1),
    f y = T (⟨planePart y, h⟩, Circle.exp (y 2))

/-- Every map of the solid torus has a coordinate map. -/
theorem exists_isCoordinateMap (T : closedBall (0 : ℂ) 1 × Circle → M) :
    ∃ f, IsCoordinateMap T f := by
  classical
  exact ⟨fun y => if h : planePart y ∈ closedBall (0 : ℂ) 1 then
    T (⟨planePart y, h⟩, Circle.exp (y 2)) else T (⟨0, mem_closedBall_self zero_le_one⟩, 1),
    fun y h => dif_pos h⟩

/-- The origin of space lies over the centre of the disc. -/
theorem norm_planePart_zero : ‖planePart 0‖ < 1 := by simp [planePart]

/-- The coordinate map starts at the point `(0, 1)` of the core. -/
theorem IsCoordinateMap.apply_zero (hf : IsCoordinateMap T f) :
    f 0 = T (⟨0, mem_closedBall_self zero_le_one⟩, 1) := by
  rw [hf 0 (mem_closedBall_zero_iff.2 norm_planePart_zero.le)]
  simp [planePart]

variable [TopologicalSpace M]

/-- The coordinate map of an embedding is continuous and injective near each point of the open
solid cylinder. -/
theorem IsCoordinateMap.exists_injOn (hf : IsCoordinateMap T f) (hT : Topology.IsClosedEmbedding T)
    {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖planePart p‖ < 1) :
    ∃ U : Set (EuclideanSpace ℝ (Fin 3)), IsOpen U ∧ p ∈ U ∧ (∀ y ∈ U, ‖planePart y‖ < 1) ∧
      ContinuousOn f U ∧ InjOn f U := by
  have h2 : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 2 - p 2 := by fun_prop
  let U : Set (EuclideanSpace ℝ (Fin 3)) := {y | ‖planePart y‖ < 1} ∩ {y | |y 2 - p 2| < Real.pi}
  have hU : ∀ y : U, f y = T (⟨planePart y, mem_closedBall_zero_iff.2 y.2.1.le⟩,
      Circle.exp ((y : EuclideanSpace ℝ (Fin 3)) 2)) := fun y => hf _ _
  refine ⟨U, (isOpen_lt continuous_planePart.norm continuous_const).inter
    (isOpen_lt h2.abs continuous_const), ⟨hp, by simp [Real.pi_pos]⟩, fun y hy => hy.1, ?_,
    fun x hx y hy h => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hc : Continuous fun y : U => ((⟨planePart y, mem_closedBall_zero_iff.2 y.2.1.le⟩,
        Circle.exp ((y : EuclideanSpace ℝ (Fin 3)) 2)) : closedBall (0 : ℂ) 1 × Circle) :=
      ((continuous_planePart.comp continuous_subtype_val).subtype_mk _).prodMk
        (Circle.exp.continuous.comp (by fun_prop))
    exact (hT.continuous.comp hc).congr fun y => (hU y).symm
  · have h' := hT.injective ((hU ⟨x, hx⟩).symm.trans (h.trans (hU ⟨y, hy⟩)))
    have h1 : planePart x = planePart y := congrArg (fun q => (q.1 : ℂ)) h'
    have h3 : Circle.exp (x 2) = Circle.exp (y 2) := congrArg (fun q => q.2) h'
    have hre := congrArg Complex.re h1
    have him := congrArg Complex.im h1
    have h4 : Circle.exp (x 2 - p 2) = Circle.exp (y 2 - p 2) := by
      rw [Circle.exp_sub, Circle.exp_sub, h3]
    have harg := congrArg (fun w : Circle => Complex.arg w) h4
    simp only [Circle.arg_exp (abs_lt.1 hx.2).1 (abs_lt.1 hx.2).2.le,
      Circle.arg_exp (abs_lt.1 hy.2).1 (abs_lt.1 hy.2).2.le] at harg
    simp only [planePart, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
      Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Complex.add_im, Complex.mul_im,
      zero_add] at hre him
    ext i
    fin_cases i
    exacts [hre, him, by simpa using harg]

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [ChartedSpace H M] [IsManifold I 1 M] {o : Manifold.Orientation I M} {s : ℤ}

/-- Reversing the orientation changes the local sign. -/
theorem hasLocalSign_neg_iff {y : EuclideanSpace ℝ (Fin 3)} :
    (-o).HasLocalSign f y s ↔ o.HasLocalSign f y (-s) := by
  refine exists_congr fun A => and_congr_left fun _ => ?_
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inr ⟨rfl, h⟩
    · exact Or.inl ⟨neg_neg 1, h.trans (_root_.neg_neg (o.toFun (f y)))⟩
  · rintro (⟨h', h⟩ | ⟨h', h⟩)
    · exact Or.inr ⟨neg_eq_iff_eq_neg.1 h', h.trans (_root_.neg_neg (o.toFun (f y))).symm⟩
    · exact Or.inl ⟨neg_inj.1 h', h⟩

/-- The local sign is `1` at the point `(0, 1)` of the core exactly when `T`, read in the chart
there with a positive basis of the tangent space, has local degree one. -/
theorem exists_chart_iff_hasLocalSign (hf : IsCoordinateMap T f) :
    (∃ (e : Basis (Fin 3) ℝ
        (TangentSpace I (T (⟨0, mem_closedBall_self zero_le_one⟩, 1))))
      (G : (Fin 3 → ℝ) → Fin 3 → ℝ),
      (e.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation =
          o.toFun (T (⟨0, mem_closedBall_self zero_le_one⟩, 1)) ∧
        (∀ y h, G y = e.equivFun (extChartAt I (T (⟨0, mem_closedBall_self zero_le_one⟩, 1))
          (T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2))))) ∧
        IsOrientationPreservingAt G 0) ↔ o.HasLocalSign f 0 1 := by
  let c : M := T (⟨0, mem_closedBall_self zero_le_one⟩, 1)
  let L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (Fin 3 → ℝ) := EuclideanSpace.equiv (Fin 3) ℝ
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have h0 : f 0 = c := hf.apply_zero
  have hmap : ∀ A : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3),
      ((b.map A).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).orientation =
        _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) A
          ((Manifold.Orientation.euclidean 3).toFun 0) := fun A => by
    have h : (b.map A).reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm) =
        (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).map A := by
      ext i; simp
    rw [h, Basis.orientation_map, Basis.orientation_reindex]
    rfl
  constructor
  · rintro ⟨e, G, he, hG, hG'⟩
    let e' : Basis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)) := e
    have hev : G =ᶠ[𝓝 0] fun y => e'.equivFun (extChartAt I c (f (L.symm y))) := by
      have hc : Continuous fun y => planePart (L.symm y) :=
        continuous_planePart.comp L.symm.continuous
      filter_upwards [(isOpen_lt hc.norm continuous_const).mem_nhds
        (show (0 : Fin 3 → ℝ) ∈ {y | ‖planePart (L.symm y)‖ < 1} by simp [planePart])] with y hy
      rw [hf _ (mem_closedBall_zero_iff.2 hy.le)]
      exact hG y (mem_closedBall_zero_iff.2 hy.le)
    refine ⟨L.toLinearEquiv.trans e'.equivFun.symm, Or.inl ⟨rfl, ?_⟩, ?_⟩
    · rw [h0, ← hmap]
      have h : b.map (L.toLinearEquiv.trans e'.equivFun.symm) = e' := by
        ext1 i
        simp [L, b]
      rw [h]
      exact he
    · rw [h0]
      have h1 := (hG'.congr hev).conj L.symm
      rw [map_zero] at h1
      refine h1.congr (.of_forall fun y => ?_)
      simp only [Function.comp_apply, ContinuousLinearEquiv.symm_symm,
        ContinuousLinearEquiv.symm_apply_apply]
      rfl
  · rintro ⟨A, ⟨-, hA⟩ | ⟨h, -⟩, hop⟩
    · rw [h0, ← hmap] at hA
      rw [h0] at hop
      let e : Basis (Fin 3) ℝ (TangentSpace I c) := b.map A
      refine ⟨e, _, hA, fun y h => ?_, hop.conj L⟩
      have hy : f (L.symm y) =
        T (⟨(y 0 : ℂ) + (y 1 : ℂ) * Complex.I, h⟩, Circle.exp (y 2)) := hf (L.symm y) h
      rw [← hy]
      rfl
    · norm_num at h

/-- At a point of the open solid cylinder the embedding has exactly one of the signs `1`, `-1`. -/
theorem IsCoordinateMap.hasLocalSign_neg_one_iff (hf : IsCoordinateMap T f)
    (hT : Topology.IsClosedEmbedding T) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖planePart p‖ < 1) :
    o.HasLocalSign f p (-1) ↔ ¬o.HasLocalSign f p 1 := by
  obtain ⟨U, hU, hpU, -, hc, hi⟩ := hf.exists_injOn hT hp
  obtain ⟨s, hs⟩ := o.exists_hasLocalSign (by norm_num) hU hc hi hpU
  constructor
  · intro h h'
    have := h.unique hU hc hi hpU h'
    norm_num at this
  · intro h
    rcases hs.eq_one_or_neg_one with rfl | rfl
    · exact absurd hs h
    · exact hs

/-- Exactly one of the two orientations gives an embedded solid torus the sign `1`. -/
theorem IsCoordinateMap.hasLocalSign_neg_orientation_iff (hf : IsCoordinateMap T f)
    (hT : Topology.IsClosedEmbedding T) {p : EuclideanSpace ℝ (Fin 3)} (hp : ‖planePart p‖ < 1) :
    (-o).HasLocalSign f p 1 ↔ ¬o.HasLocalSign f p 1 :=
  hasLocalSign_neg_iff.trans (hf.hasLocalSign_neg_one_iff hT hp)

/-- The local sign is the same at all points of the open solid cylinder. -/
theorem IsCoordinateMap.hasLocalSign (hf : IsCoordinateMap T f) (hT : Topology.IsClosedEmbedding T)
    {p q : EuclideanSpace ℝ (Fin 3)} (hp : ‖planePart p‖ < 1) (hq : ‖planePart q‖ < 1)
    (h : o.HasLocalSign f p 1) : o.HasLocalSign f q 1 := by
  have hopen : ∀ s : ℤ, IsOpen {y | ‖planePart y‖ < 1 ∧ o.HasLocalSign f y s} := fun s =>
    isOpen_iff_mem_nhds.2 fun y hy => by
      obtain ⟨U, hU, hyU, hU1, hc, hi⟩ := hf.exists_injOn hT hy.1
      filter_upwards [hU.mem_nhds hyU, hy.2.eventually hU hc hi hyU] with z hz hz'
      exact ⟨hU1 z hz, hz'⟩
  have hS : IsPreconnected {y : EuclideanSpace ℝ (Fin 3) | ‖planePart y‖ < 1} := by
    refine Convex.isPreconnected fun x hx y hy a b ha hb hab => ?_
    have h : planePart (a • x + b • y) = a • planePart x + b • planePart y := by
      simp [planePart]
      ring
    rw [mem_ofPred_eq, h]
    exact mem_ball_zero_iff.1 (convex_ball (0 : ℂ) 1 (mem_ball_zero_iff.2 hx)
      (mem_ball_zero_iff.2 hy) ha hb hab)
  rcases isPreconnected_iff_subset_of_disjoint.1 hS _ _ (hopen 1) (hopen (-1))
    (fun y hy => (em _).imp (And.intro hy) fun h => ⟨hy, (hf.hasLocalSign_neg_one_iff hT hy).2 h⟩)
    (eq_empty_of_forall_notMem fun y hy =>
      (hf.hasLocalSign_neg_one_iff hT hy.1).1 hy.2.2.2 hy.2.1.2) with h' | h'
  · exact (h' hq).2
  · exact absurd h ((hf.hasLocalSign_neg_one_iff hT hp).1 (h' hp).2)

/-- The reflection of space that changes the sign of the coordinate `i`. -/
theorem exists_reflection (i : Fin 3) :
    ∃ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ y j, L y j = if j = i then -y j else y j) ∧
        LinearMap.det L.toLinearEquiv.toLinearMap < 0 := by
  let v : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single i 1
  have hv : v ≠ 0 := fun h => by simpa [v] using congrArg (fun y => y i) h
  refine ⟨(ℝ ∙ v)ᗮ.reflection.toContinuousLinearEquiv, fun y j => ?_, ?_⟩
  · have h : (ℝ ∙ v)ᗮ.reflection y = y - (2 * y i) • v := by
      rw [Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
      simp [v, EuclideanSpace.inner_single_left, two_smul, two_mul, add_smul]
    refine (congrArg (fun y => y j) h).trans ?_
    by_cases hj : j = i
    · subst hj
      simp [v]
      ring
    · simp [v, hj]
  · have h : LinearMap.det ((ℝ ∙ v)ᗮ.reflection.toLinearEquiv :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) = -1 :=
      SphereDegree.det_reflection_orthogonal_singleton hv
    exact h.trans_lt (by norm_num)

/-- If `T'` is `T` with the sign of one coordinate changed, exactly one of the two is positive. -/
theorem IsCoordinateMap.hasLocalSign_reflection_iff {i : Fin 3} (hf : IsCoordinateMap T f)
    (hT : Topology.IsClosedEmbedding T) (hg : IsCoordinateMap T' g)
    (hT' : Topology.IsClosedEmbedding T')
    (hW : ∀ L : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] EuclideanSpace ℝ (Fin 3),
      (∀ y j, L y j = if j = i then -y j else y j) → IsCoordinateMap T' (f ∘ L)) :
    o.HasLocalSign g 0 1 ↔ ¬o.HasLocalSign f 0 1 := by
  obtain ⟨L, hL, hdet⟩ := exists_reflection i
  have h1 : ∀ s, o.HasLocalSign f 0 s → o.HasLocalSign (f ∘ L) 0 (-s) := fun s h => by
    have h' := Manifold.Orientation.HasLocalSign.comp_linear_add (y := 0) L 0 (Or.inr ⟨rfl, hdet⟩)
      (show o.HasLocalSign f (L 0 + 0) s by rwa [map_zero, add_zero])
    simp only [add_zero, neg_one_mul] at h'
    exact h'
  have hgf : g =ᶠ[𝓝 0] f ∘ L := by
    filter_upwards [(isOpen_lt continuous_planePart.norm continuous_const).mem_nhds
      norm_planePart_zero] with y hy
    rw [hg y (mem_closedBall_zero_iff.2 hy.le), hW L hL y (mem_closedBall_zero_iff.2 hy.le)]
  constructor
  · intro h hV
    exact (hg.hasLocalSign_neg_one_iff hT' norm_planePart_zero).1 ((h1 1 hV).congr hgf.symm) h
  · intro h
    have h2 := h1 _ ((hf.hasLocalSign_neg_one_iff hT norm_planePart_zero).2 h)
    rw [neg_neg] at h2
    exact h2.congr hgf.symm

/-- The conjugation of the disc changes the sign. -/
theorem IsCoordinateMap.hasLocalSign_conj_iff (hf : IsCoordinateMap T f)
    (hT : Topology.IsClosedEmbedding T) (hg : IsCoordinateMap T' g)
    (hT' : Topology.IsClosedEmbedding T')
    (h : ∀ x y, (y.1 : ℂ) = (starRingEnd ℂ) x.1 → y.2 = x.2 → T' x = T y) :
    o.HasLocalSign g 0 1 ↔ ¬o.HasLocalSign f 0 1 := by
  refine hf.hasLocalSign_reflection_iff (i := 1) hT hg hT' fun L hL y hy => ?_
  have hp : planePart (L y) = (starRingEnd ℂ) (planePart y) := by
    simp [planePart, hL]
  have hm : planePart (L y) ∈ closedBall (0 : ℂ) 1 := by
    rw [hp, mem_closedBall_zero_iff, Complex.norm_conj]
    exact mem_closedBall_zero_iff.1 hy
  rw [Function.comp_apply, hf _ hm]
  exact (h _ _ hp (by simp [hL])).symm

/-- Running through the circle in the other direction changes the sign. -/
theorem IsCoordinateMap.hasLocalSign_inv_iff (hf : IsCoordinateMap T f)
    (hT : Topology.IsClosedEmbedding T) (hg : IsCoordinateMap T' g)
    (hT' : Topology.IsClosedEmbedding T') (h : ∀ x, T' x = T (x.1, x.2⁻¹)) :
    o.HasLocalSign g 0 1 ↔ ¬o.HasLocalSign f 0 1 := by
  refine hf.hasLocalSign_reflection_iff (i := 2) hT hg hT' fun L hL y hy => ?_
  have hp : planePart (L y) = planePart y := by simp [planePart, hL]
  have hm : planePart (L y) ∈ closedBall (0 : ℂ) 1 := hp ▸ hy
  rw [Function.comp_apply, hf _ hm, h]
  exact congrArg T (Prod.ext (Subtype.ext hp) (by simp [hL, Circle.exp_neg]))

end FurtherTheory.SolidTorus
