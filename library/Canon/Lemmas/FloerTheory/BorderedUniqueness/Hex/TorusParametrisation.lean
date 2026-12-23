/-
The parametrised boundary torus of a bordered manifold read on the surface of the torus circle.
-/
import Canon.BorderedFloer.BorderedDiagram
import Canon.Lemmas.BorderedFloer.DiagramExistence.BoundarySign
import Canon.Lemmas.BorderedFloer.TorusDiagrams
import Canon.Lemmas.BorderedFloer.TorusSurface
import Canon.Lemmas.Manifold.BoundaryLevelSet

/-!
# The boundary torus and the surface of the torus circle

A parametrisation of the boundary of a three-manifold by the plane modulo the lattice is read on
the polygon of the pointed matched circle of the torus.  The centre goes to the image of the
lattice, the middle of the first side to that of `(0, -1/2)` and the middle of the second side to
that of `(1/2, 0)`: so the core of the first handle runs along the vertical axis backwards, that of
the second along the horizontal axis forwards, the base point lies in the quadrant between the two
negative half axes, and the orientation of the polygon is that of the plane.  With the orientation
of the manifold for which this is the boundary orientation, a bordered structure becomes a
bordered manifold.

## Main definitions

* `FloerTheory.BorderedUniqueness.torusParametrisation`: the parametrisation read on the surface.

## Main results

* `FloerTheory.BorderedUniqueness.isEmbedding_torusParametrisation`,
  `FloerTheory.BorderedUniqueness.range_torusParametrisation`: it is a homeomorphism onto the
  boundary.
* `FloerTheory.BorderedUniqueness.exists_isBorderedManifold`: the bordered manifold.
-/

open scoped Manifold ContDiff Real ComplexConjugate
open Set Metric Module Topology BorderedFloer BorderedFloer.PointedMatchedCircle
  BorderedFloer.TorusSurface
open BorderedFloer.AnalyticDiagramTest (torusCircle)

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- The point of the plane under a point of the polygon of the torus circle. -/
def torusCoord (z : ℂ) : ℝ × ℝ := (-(squareCoord z).2, -(squareCoord z).1)

/-- A parametrisation by the plane modulo the lattice, read on the surface of the torus circle:
the value at any point of the polygon over the given one. -/
def torusParametrisation {M : Type*} (φ : ℝ × ℝ → M) (x : torusCircle.Surface) : M :=
  φ (torusCoord ((Quot.out x : closedBall (0 : ℂ) 1) : ℂ))

theorem continuous_torusCoord : Continuous torusCoord := by
  have hre := Complex.continuous_re.comp continuous_toSquare
  have him := Complex.continuous_im.comp continuous_toSquare
  exact ((hre.sub him).div_const 2).neg.prodMk ((hre.add him).div_const 2).neg

/-- The point of the plane is in the square of side `‖z‖`. -/
theorem max_abs_torusCoord (z : ℂ) :
    max |(torusCoord z).1| |(torusCoord z).2| = ‖z‖ / 2 := by
  rw [torusCoord, abs_neg, abs_neg, max_comm, abs_squareCoord]

/-- Every point of the plane is, up to a translation of the lattice, over a point of the
polygon. -/
theorem exists_torusCoord_eq (p : ℝ × ℝ) :
    ∃ z : ℂ, ‖z‖ ≤ 1 ∧ ∃ i j : ℤ, p = torusCoord z + ((i : ℝ), (j : ℝ)) := by
  have key : ∀ a : ℝ, |Int.fract (a + 1 / 2) - 1 / 2| ≤ 1 / 2 ∧
      a = Int.fract (a + 1 / 2) - 1 / 2 + (⌊a + 1 / 2⌋ : ℝ) := fun a =>
    ⟨abs_le.2 ⟨by linarith [Int.fract_nonneg (a + 1 / 2)],
      by linarith [Int.fract_lt_one (a + 1 / 2)]⟩,
      by linarith [Int.floor_add_fract (a + 1 / 2)]⟩
  obtain ⟨hx, ex⟩ := key p.1
  obtain ⟨hy, ey⟩ := key p.2
  set x := Int.fract (p.1 + 1 / 2) - 1 / 2
  set y := Int.fract (p.2 + 1 / 2) - 1 / 2
  obtain ⟨z, hz⟩ := toSquare_surjective ⟨-x - y, x - y⟩
  have hxy : torusCoord z = (x, y) := by
    simp only [torusCoord, squareCoord, hz]
    ext <;> ring
  refine ⟨z, ?_, ⌊p.1 + 1 / 2⌋, ⌊p.2 + 1 / 2⌋, Prod.ext ?_ ?_⟩
  · have := max_abs_torusCoord z
    rw [hxy] at this
    linarith [max_le hx hy]
  · rw [hxy]; exact ex
  · rw [hxy]; exact ey

section Parametrisation

variable {M : Type*} [TopologicalSpace M] {bd : Set M} {φ : ℝ × ℝ → M}

/-- Points of the plane have one image exactly when the points of the polygon over them have one
image in the torus. -/
theorem apply_torusCoord_eq_iff (hφ : IsBorderedStructure bd φ) (x y : closedBall (0 : ℂ) 1) :
    φ (torusCoord x) = φ (torusCoord y) ↔ TorusSurface.torusMap x = TorusSurface.torusMap y := by
  have key : ∀ a b : ℝ, (a : UnitAddCircle) = b ↔ ∃ m : ℤ, -a = -b + m := fun a b => by
    rw [QuotientAddGroup.eq_iff_sub_mem]
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hm
      push_cast
      linarith
    · rintro ⟨m, hm⟩
      refine ⟨-m, ?_⟩
      simp only [zsmul_eq_mul, mul_one, Int.cast_neg]
      linarith
  rw [hφ.apply_eq_iff, TorusSurface.torusMap, TorusSurface.torusMap, Prod.mk.injEq, key, key]
  simp only [torusCoord, Prod.ext_iff, Prod.mk_add_mk]
  exact ⟨fun ⟨i, j, h, h'⟩ => ⟨⟨j, h'⟩, ⟨i, h⟩⟩, fun ⟨⟨j, h'⟩, ⟨i, h⟩⟩ => ⟨i, j, h, h'⟩⟩

/-- The value at the class of a point of the polygon. -/
theorem torusParametrisation_mk (hφ : IsBorderedStructure bd φ) (x : closedBall (0 : ℂ) 1) :
    torusParametrisation φ (Surface.mk x) = φ (torusCoord x) := by
  have h : ∀ a b, torusCircle.IsGlued a b → φ (torusCoord a) = φ (torusCoord b) := fun a b hab =>
    (apply_torusCoord_eq_iff hφ a b).2 (torusMap_glued (by decide) a b hab)
  exact congrArg (Quot.lift (fun a : closedBall (0 : ℂ) 1 => φ (torusCoord a)) h)
    (Quot.out_eq (Surface.mk x))

/-- The value at a point of the plane over the closed disc. -/
theorem torusParametrisation_planePoint (hφ : IsBorderedStructure bd φ) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    torusParametrisation φ (torusCircle.planePoint z) = φ (torusCoord z) := by
  rw [torusCircle.planePoint_of_le hz, torusParametrisation_mk hφ]

/-- The parametrisation read on the surface covers the boundary. -/
theorem range_torusParametrisation (hφ : IsBorderedStructure bd φ) :
    range (torusParametrisation φ) = bd := by
  rw [← hφ.range_eq]
  refine (range_subset_iff.2 fun x => ?_).antisymm (range_subset_iff.2 fun p => ?_)
  · exact mem_range_self (f := φ) _
  · obtain ⟨z, hz, i, j, h⟩ := exists_torusCoord_eq p
    exact ⟨torusCircle.planePoint z, (torusParametrisation_planePoint hφ hz).trans
      ((hφ.apply_eq_iff _ _).2 ⟨i, j, h⟩).symm⟩

/-- The parametrisation read on the surface is a homeomorphism onto its image. -/
theorem isEmbedding_torusParametrisation [T2Space M] (hφ : IsBorderedStructure bd φ) :
    IsEmbedding (torusParametrisation φ) := by
  have hc : Continuous (torusParametrisation φ) :=
    isQuotientMap_quot_mk.continuous_iff.2
      ((hφ.continuous.comp (continuous_torusCoord.comp continuous_subtype_val)).congr fun x =>
        (torusParametrisation_mk hφ x).symm)
  have hi : Function.Injective (torusParametrisation φ) := by
    intro a b
    induction a using Quot.ind with
    | mk x =>
      induction b using Quot.ind with
      | mk y =>
        intro e
        refine mk_eq_of_torusMap (by decide) ((apply_torusCoord_eq_iff hφ x y).1 ?_)
        rwa [← torusParametrisation_mk hφ, ← torusParametrisation_mk hφ]
  have : CompactSpace torusCircle.Surface := Quot.compactSpace
  exact (hc.isClosedEmbedding hi).isEmbedding

end Parametrisation

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M}

omit [T2Space M] in
/-- Read in the boundary coordinates of the chart at the centre, the parametrisation makes one
turn around it, in one of the two senses. -/
theorem exists_winding (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ (ε : ℤˣ), ∃ δ > 0, ∀ r ∈ Ioo (0 : ℝ) δ,
      let y₀ := torusParametrisation φ (Surface.polar torusCircle 0 0)
      (∀ t, torusParametrisation φ (Surface.polar torusCircle r t) ∈
        (extChartAt (𝓡∂ 3) y₀).source) ∧
      ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 1 - θ 0 = ((ε : ℤ) : ℝ) * (2 * π) ∧
        ∀ t ∈ Icc (0 : ℝ) 1,
          let v := extChartAt (𝓡∂ 3) y₀ (torusParametrisation φ (Surface.polar torusCircle r t)) -
            extChartAt (𝓡∂ 3) y₀ y₀
          (⟨v 1, v 2⟩ : ℂ) ≠ 0 ∧
            (⟨v 1, v 2⟩ : ℂ) = (‖(⟨v 1, v 2⟩ : ℂ)‖ : ℂ) * Complex.exp ((θ t : ℂ) * Complex.I) := by
  set y₀ := torusParametrisation φ (Surface.polar torusCircle 0 0) with hy₀
  have hy : y₀ = φ (torusCoord 0) := by
    rw [hy₀, torusCircle.polar_eq_planePoint ⟨le_rfl, zero_le_one⟩]
    simp [torusParametrisation_planePoint hφ]
  set χ := extChartAt (𝓡∂ 3) y₀
  set f : ℂ → M := fun z => φ (torusCoord z)
  have hf : Continuous f := hφ.continuous.comp continuous_torusCoord
  set U := ball (0 : ℂ) 1 ∩ f ⁻¹' χ.source
  have hU : IsOpen U := isOpen_ball.inter ((isOpen_extChartAt_source y₀).preimage hf)
  have h0 : (0 : ℂ) ∈ U :=
    ⟨mem_ball_self one_pos, by rw [mem_preimage, show f 0 = y₀ from hy.symm]
                               exact mem_extChartAt_source y₀⟩
  set g : ℂ → ℂ := fun z => ⟨χ (f z) 1, χ (f z) 2⟩
  have hg : ContinuousOn g U := by
    have h : ContinuousOn (fun z => χ (f z)) U :=
      (continuousOn_extChartAt y₀).comp hf.continuousOn fun z hz => hz.2
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp_continuousOn h).prodMk
        ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn h))
  have hbd : ∀ z ∈ U, χ (f z) 0 = 0 := fun z hz => by
    refine (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero ?_).1 ?_
    · simpa [extChartAt_source, χ] using hz.2
    · exact hφ.range_eq.subset (mem_range_self (torusCoord z))
  have hgi : InjOn g U := by
    intro a ha b hb e
    have h : f a = f b := χ.injOn ha.2 hb.2 (PiLp.ext fun i => by
      fin_cases i
      exacts [(hbd a ha).trans (hbd b hb).symm, congrArg Complex.re e, congrArg Complex.im e])
    obtain ⟨i, j, hij⟩ := (hφ.apply_eq_iff _ _).1 h
    have ha1 := mem_ball_zero_iff.1 ha.1
    have hb1 := mem_ball_zero_iff.1 hb.1
    have ha2 := max_abs_torusCoord a
    have hb2 := max_abs_torusCoord b
    have key : ∀ (m : ℤ) (c d : ℝ), |c| < 1 / 2 → |d| < 1 / 2 → c = d + m → c = d := by
      intro m c d hc hd e
      have : |(m : ℝ)| < 1 := by
        rw [show (m : ℝ) = c - d by linarith]
        exact (abs_sub _ _).trans_lt (by linarith)
      have hm : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [hm] at e
      simpa using e
    have h1 := key i _ _
      (by linarith [le_max_left |(torusCoord a).1| |(torusCoord a).2|])
      (by linarith [le_max_left |(torusCoord b).1| |(torusCoord b).2|]) (congrArg Prod.fst hij)
    have h2 := key j _ _
      (by linarith [le_max_right |(torusCoord a).1| |(torusCoord a).2|])
      (by linarith [le_max_right |(torusCoord b).1| |(torusCoord b).2|]) (congrArg Prod.snd hij)
    simp only [torusCoord, neg_inj] at h1 h2
    exact squareCoord_injective (Prod.ext h2 h1)
  obtain ⟨ρ, hρ, hρU⟩ := Metric.isOpen_iff.1 hU 0 h0
  have hU1 : ∀ r ∈ Ioo (0 : ℝ) (min ρ 1), ∀ t : ℝ,
      (r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I) ∈ U ∧
        torusParametrisation φ (Surface.polar torusCircle r t) =
          f ((r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)) := fun r hr t => by
    have hn : ‖(r : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr.1.le]
    refine ⟨hρU (by rw [mem_ball_zero_iff, hn]; exact hr.2.trans_le (min_le_left _ _)), ?_⟩
    have hr1 : r ≤ 1 := (hr.2.trans_le (min_le_right _ _)).le
    rw [torusCircle.polar_eq_planePoint ⟨hr.1.le, hr1⟩,
      torusParametrisation_planePoint hφ (hn.le.trans hr1)]
  have hcoord : ∀ z ∈ U, (⟨(χ (f z) - χ y₀) 1, (χ (f z) - χ y₀) 2⟩ : ℂ) = g z - g 0 :=
    fun z _ => by
      rw [hy]
      exact Complex.ext rfl rfl
  rcases Complex.isOrientationPreservingAt_or_conj hU hg hgi h0 with h | h
  · obtain ⟨δ, hδ, hw⟩ := (isOrientationPreservingAt_iff_exists_winding hU hg hgi h0).1 h
    refine ⟨1, min δ (min ρ 1), by positivity, fun r hr => ?_⟩
    have hr' : r ∈ Ioo (0 : ℝ) (min ρ 1) := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    refine ⟨fun t => by rw [(hU1 r hr' t).2]; exact (hU1 r hr' t).1.2, ?_⟩
    obtain ⟨θ, hθ, hθ1, hv⟩ := hw r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    refine ⟨θ, hθ, by simpa using hθ1, fun t ht => ?_⟩
    simp only [(hU1 r hr' t).2]
    erw [hcoord _ (hU1 r hr' t).1]
    exact hv t ht
  · have hci : InjOn (fun z => conj (g z)) U := fun a ha b hb e =>
      hgi ha hb ((starRingEnd ℂ).injective e)
    obtain ⟨δ, hδ, hw⟩ := (isOrientationPreservingAt_iff_exists_winding hU
      (Complex.continuous_conj.comp_continuousOn hg) hci h0).1 h
    refine ⟨-1, min δ (min ρ 1), by positivity, fun r hr => ?_⟩
    have hr' : r ∈ Ioo (0 : ℝ) (min ρ 1) := ⟨hr.1, hr.2.trans_le (min_le_right _ _)⟩
    refine ⟨fun t => by rw [(hU1 r hr' t).2]; exact (hU1 r hr' t).1.2, ?_⟩
    obtain ⟨θ, hθ, hθ1, hv⟩ := hw r ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩
    refine ⟨fun t => -θ t, hθ.neg, by simp; linarith, fun t ht => ?_⟩
    simp only [(hU1 r hr' t).2]
    erw [hcoord _ (hU1 r hr' t).1]
    obtain ⟨hne, he⟩ := hv t ht
    simp only [Function.comp_apply, ← map_sub, Complex.norm_conj] at hne he
    refine ⟨fun h => hne (by rw [h, map_zero]), ?_⟩
    have he' := congrArg conj he
    rw [Complex.conj_conj, map_mul, Complex.conj_ofReal, ← Complex.exp_conj] at he'
    conv_lhs => rw [he']
    simp

/-- **A bordered structure on an orientable manifold is a bordered manifold**, for the orientation
whose boundary orientation the parametrisation carries from the plane. -/
theorem exists_isBorderedManifold (ho : Nonempty (Manifold.Orientation (𝓡∂ 3) M))
    (hφ : IsBorderedStructure ((𝓡∂ 3).boundary M) φ) :
    ∃ o, IsBorderedManifold torusCircle o (torusParametrisation φ) := by
  obtain ⟨o₀⟩ := ho
  obtain ⟨ε, δ, hδ, hw⟩ := exists_winding hφ
  set y₀ := torusParametrisation φ (Surface.polar torusCircle 0 0)
  obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ
      (EuclideanSpace ℝ (Fin 3)), ∀ i : Fin 3, b (i.cast finrank_euclideanSpace_fin.symm) =
        EuclideanSpace.single i (if i = 0 then -1 else 1) := by
    refine ⟨((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.unitsSMul
      fun i => if i = 0 then -1 else 1).reindex (finCongr finrank_euclideanSpace_fin.symm),
      fun i => ?_⟩
    fin_cases i <;>
      simp [Basis.unitsSMul_apply, EuclideanSpace.basisFun_apply, Units.smul_def,
        ← PiLp.single_neg]
  let b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) y₀) := b
  obtain ⟨o, ho⟩ : ∃ o : Manifold.Orientation (𝓡∂ 3) M,
      ε = 1 ↔ b'.orientation = o.toFun y₀ := by
    let u : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) := o₀.toFun y₀
    have hne : u ≠ -u := Module.Ray.ne_neg_self u
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      rcases b.orientation.eq_or_eq_neg u (Fintype.card_fin _) with h | h
    · exact ⟨o₀, iff_of_true rfl h⟩
    · exact ⟨-o₀, iff_of_true rfl h⟩
    · exact ⟨-o₀, iff_of_false (by decide) fun e => hne (h.symm.trans e)⟩
    · exact ⟨o₀, iff_of_false (by decide) fun e => hne (e.symm.trans h)⟩
  exact ⟨o, hφ.compactSpace, hφ.connectedSpace,
    ⟨isEmbedding_torusParametrisation hφ, range_torusParametrisation hφ⟩,
    b', ε, hb, ho, δ, hδ, hw⟩

end FloerTheory.BorderedUniqueness
