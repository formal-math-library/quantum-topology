/-
The orientation of a surface that ends on the marked circle.
-/
import Canon.BorderedFloer.BorderedManifold
import Canon.Lemmas.BorderedFloer.DiagramExistence.BoundarySign
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Analytic.Proofs.ChartSign
import Canon.Lemmas.Manifold.Orientation.BoundaryFixed
import Canon.Lemmas.Topology.OrientationPreservingProd
import Canon.Lemmas.Topology.PlanarLocalDegree
import Canon.Lemmas.TopManifold.BoundaryCollar

/-!
# The orientation at the end of a surface on the marked circle

In a bordered manifold a piece `B` contains the marked disc and meets the other piece `A` in a
surface whose end is parametrised by the turn of the marked circle and a height.  A collar of the
boundary of `B` joins the two sides of the circle, so the sign of a collar of the surface, read
in turn and height and positive into `B`, is that of the marked disc: it is one, as the
parametrisation of the boundary preserves orientation, outward normal first.

## Main results

* `FloerTheory.BorderedUniqueness.hasLocalSign_endCollar`: the sign is one.
-/

open scoped Manifold ContDiff Topology Real ComplexConjugate
open Set Filter Metric Module BorderedFloer BorderedFloer.PointedMatchedCircle

noncomputable section

namespace FloerTheory.BorderedUniqueness

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k : ℕ} {Z : PointedMatchedCircle k} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  {o : Manifold.Orientation (𝓡∂ 3) M} {φ : Z.Surface → M}

/-- The turn as imaginary and the height as real part. -/
private def turnHeight : E3 ≃L[ℝ] ℂ × ℝ :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => (⟨v 1, v 0⟩, v 2)
      map_add' := fun v w => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      map_smul' := fun c v => Prod.ext (Complex.ext (by simp) (by simp)) (by simp)
      invFun := fun z => !₂[z.1.im, z.1.re, z.2]
      left_inv := fun v => by ext i; fin_cases i <;> simp
      right_inv := fun z => Prod.ext (Complex.ext (by simp) (by simp)) (by simp) }

private theorem turnHeight_apply (v : E3) : turnHeight v = (⟨v 1, v 0⟩, v 2) := rfl

private theorem turnHeight_symm_apply (z : ℂ × ℝ) :
    turnHeight.symm z = !₂[z.1.im, z.1.re, z.2] := rfl

/-- The turn goes to the second boundary coordinate with the sign `-s`, the height to the first,
the third coordinate to the inward one. -/
private def sideFlip (s : ℝ) (hs : s = 1 ∨ s = -1) : E3 ≃L[ℝ] E3 :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => !₂[v 2, v 1, -s * v 0]
      map_add' := fun v w => by ext i; fin_cases i <;> simp; ring
      map_smul' := fun c v => by ext i; fin_cases i <;> simp; ring
      invFun := fun v => !₂[-s * v 2, v 1, v 0]
      left_inv := fun v => by ext i; fin_cases i <;> rcases hs with rfl | rfl <;> simp
      right_inv := fun v => by ext i; fin_cases i <;> rcases hs with rfl | rfl <;> simp }

private theorem sideFlip_apply {s : ℝ} (hs : s = 1 ∨ s = -1) (v : E3) :
    sideFlip s hs v = !₂[v 2, v 1, -s * v 0] := rfl

private theorem det_sideFlip {s : ℝ} (hs : s = 1 ∨ s = -1) :
    LinearMap.det (sideFlip s hs).toLinearEquiv.toLinearMap = s := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, sideFlip_apply]

omit [T2Space M] in
/-- In a chart, a point is inside exactly if its inward coordinate is positive, which is never
negative. -/
private theorem interior_iff_pos (y₀ : M) {y : M} (hy : y ∈ (extChartAt (𝓡∂ 3) y₀).source) :
    ((𝓡∂ 3).IsInteriorPoint y ↔ 0 < extChartAt (𝓡∂ 3) y₀ y 0) ∧
      0 ≤ extChartAt (𝓡∂ 3) y₀ y 0 := by
  have hy' : y ∈ (chartAt (EuclideanHalfSpace 3) y₀).source := by
    rwa [← extChartAt_source (I := 𝓡∂ 3)]
  refine ⟨?_, ?_⟩
  · rw [(𝓡∂ 3).isInteriorPoint_iff_of_mem_atlas (n := (∞ : WithTop ℕ∞)) (by simp)
      (chart_mem_atlas _ y₀) hy']
    constructor
    · intro h
      have := OpenPartialHomeomorph.interior_extend_target_subset_interior_range _ h
      rwa [interior_range_modelWithCornersEuclideanHalfSpace] at this
    · intro hpos
      refine OpenPartialHomeomorph.mem_interior_extend_target _
        ((chartAt _ y₀).map_source hy') ?_
      rw [interior_range_modelWithCornersEuclideanHalfSpace]
      exact hpos
  · have := extChartAt_target_subset_range (I := 𝓡∂ 3) y₀
      ((extChartAt (𝓡∂ 3) y₀).map_source hy)
    rwa [range_modelWithCornersEuclideanHalfSpace] at this

/-- The parametrised boundary has inward coordinate zero. -/
private theorem chart_zero (ho : IsBorderedManifold Z o φ) (y₀ : M) {z : Z.Surface}
    (hz : φ z ∈ (extChartAt (𝓡∂ 3) y₀).source) : extChartAt (𝓡∂ 3) y₀ (φ z) 0 = 0 := by
  obtain ⟨h, hnn⟩ := interior_iff_pos y₀ hz
  refine le_antisymm (not_lt.1 fun hpos => ?_) hnn
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
    (ho.isEmbedding_boundary.2 ▸ mem_range_self z : φ z ∈ (𝓡∂ 3).boundary M) (h.2 hpos)

/-- **The plane at the centre of the marked disc.**  Read in the chart at the image of the centre,
with the second coordinate turned by the sign of the chart, the parametrisation preserves the
orientation. -/
private theorem exists_centre_plane (ho : IsBorderedManifold Z o φ) :
    ∃ (s : ℤ) (r : ℝ), (s = 1 ∨ s = -1) ∧ 0 < r ∧ r ≤ 1 / 2 ∧
      (∀ᶠ y in 𝓝 (φ (Z.planePoint 0)), (𝓡∂ 3).IsInteriorPoint y →
        o.HasLocalSign (extChartAt (𝓡∂ 3) (φ (Z.planePoint 0))).symm
          (extChartAt (𝓡∂ 3) (φ (Z.planePoint 0)) y) s) ∧
      ContinuousOn (fun w => φ (Z.planePoint w)) (closedBall 0 1) ∧
      (∀ w ∈ ball (0 : ℂ) r, φ (Z.planePoint w) ∈
        (extChartAt (𝓡∂ 3) (φ (Z.planePoint 0))).source) ∧
      ∀ w ∈ ball (0 : ℂ) r, IsOrientationPreservingAt (fun w =>
        (⟨(extChartAt (𝓡∂ 3) (φ (Z.planePoint 0)) (φ (Z.planePoint w))) 1,
          -(s : ℝ) * (extChartAt (𝓡∂ 3) (φ (Z.planePoint 0)) (φ (Z.planePoint w))) 2⟩ : ℂ)) w := by
  have hy₀ : φ (Surface.polar Z 0 0) = φ (Z.planePoint 0) := by
    rw [Z.polar_eq_planePoint (by simp)]
    simp
  obtain ⟨b, ε, hb, hε, δ, hδ, hwind⟩ := ho.orientation
  rw [hy₀] at hwind
  set y₀ := φ (Z.planePoint 0) with hy₀def
  set c := extChartAt (𝓡∂ 3) y₀
  obtain ⟨s, hs, hs1, hsign⟩ := exists_sign_extChartAt_symm o y₀
  -- the boundary sign is opposite to that of the chart
  have hεs : ((ε : ℤ) : ℝ) = -(s : ℝ) := by
    let e : Basis (Fin (finrank ℝ E3)) ℝ E3 := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
    let b' : Basis (Fin (finrank ℝ E3)) ℝ E3 := b
    have hbe : b' = e.unitsSMul
        (Function.update 1 (Fin.cast finrank_euclideanSpace_fin.symm (0 : Fin 3)) (-1)) := by
      refine Basis.eq_of_apply_eq fun i => ?_
      obtain ⟨i, rfl⟩ := (finCongr finrank_euclideanSpace_fin.symm).surjective i
      refine (hb i).trans ?_
      fin_cases i <;>
        simp [e, Basis.unitsSMul_apply, ← PiLp.single_neg, Units.smul_def]
          <;> rfl
    let std : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) :=
      (Manifold.Orientation.euclidean 3).toFun (0 : E3)
    let oy : _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) := o.toFun y₀
    let F : M → _root_.Orientation ℝ E3 (Fin (finrank ℝ E3)) := fun y => o.toFun y
    have hoy : F (φ (Surface.polar Z 0 0)) = oy := congrArg F hy₀
    have hbo : b'.orientation = -std := by
      rw [hbe, Basis.orientation_neg_single]
      exact congrArg Neg.neg (Basis.orientation_reindex _ _)
    have hε' : ε = 1 ↔ b'.orientation = oy :=
      ⟨fun h => (hε.1 h).trans hoy, fun h => hε.2 (h.trans hoy.symm)⟩
    have hs' : s = 1 ↔ std = oy := hs1
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases hs with rfl | rfl <;>
      simp only [hbo, Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, neg_neg]
        at hε' hs' ⊢
    · exact absurd (hs'.1 trivial) fun h =>
        Module.Ray.ne_neg_self std (h.trans (hε'.1 trivial).symm)
    · rcases _root_.Orientation.eq_or_eq_neg std oy (Fintype.card_fin _) with h | h
      · exact absurd (hs'.2 h) (by norm_num)
      · exact absurd (hε'.2 ((congrArg Neg.neg h).trans (_root_.neg_neg oy))) (by decide)
  -- the plane map near the centre
  have hgc₀ : ContinuousOn (fun w => φ (Z.planePoint w)) (closedBall 0 1) :=
    ho.isEmbedding_boundary.1.continuous.comp_continuousOn Z.continuousOn_planePoint
  have hgat : ContinuousAt (fun w => φ (Z.planePoint w)) 0 :=
    hgc₀.continuousAt (closedBall_mem_nhds _ one_pos)
  obtain ⟨r₀, hr₀, hsrc⟩ := Metric.mem_nhds_iff.1 (hgat.preimage_mem_nhds
    ((isOpen_extChartAt_source (I := 𝓡∂ 3) y₀).mem_nhds (mem_extChartAt_source y₀)))
  set r := min r₀ (1 / 2)
  have hr : 0 < r := lt_min hr₀ (by norm_num)
  have hrsrc : ∀ w ∈ ball (0 : ℂ) r, φ (Z.planePoint w) ∈ c.source := fun w hw =>
    hsrc (ball_subset_ball (min_le_left _ _) hw)
  have hbd : ∀ w ∈ ball (0 : ℂ) r, c (φ (Z.planePoint w)) 0 = 0 := fun w hw =>
    chart_zero ho y₀ (hrsrc w hw)
  set g : ℂ → ℂ := fun w =>
    ⟨c (φ (Z.planePoint w)) 1, -(s : ℝ) * c (φ (Z.planePoint w)) 2⟩ with hg
  have hgc : ContinuousOn g (ball 0 r) := by
    have h : ContinuousOn (fun w => c (φ (Z.planePoint w))) (ball 0 r) :=
      (continuousOn_extChartAt y₀).comp (hgc₀.mono (ball_subset_closedBall.trans
        (closedBall_subset_closedBall ((min_le_right _ _).trans (by norm_num))))) hrsrc
    have h1 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 1).comp_continuousOn h
    have h2 := (PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).comp_continuousOn h
    exact Complex.equivRealProdCLM.symm.continuous.comp_continuousOn
      (h1.prodMk (continuousOn_const.mul h2))
  have hgi : InjOn g (ball 0 r) := fun a ha b hb e => by
    have h1 := congrArg Complex.re e
    have h2 := congrArg Complex.im e
    simp only [hg] at h1 h2
    have hs0 : -(s : ℝ) ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
    have he : c (φ (Z.planePoint a)) = c (φ (Z.planePoint b)) := by
      ext i
      fin_cases i
      exacts [(hbd a ha).trans (hbd b hb).symm, h1, mul_left_cancel₀ hs0 h2]
    have hlt : ∀ w ∈ ball (0 : ℂ) r, ‖w‖ < 1 := fun w hw =>
      (mem_ball_zero_iff.1 hw).trans_le ((min_le_right _ _).trans (by norm_num))
    exact Z.eq_of_planePoint_eq (hlt a ha) (hlt b hb).le
      (ho.isEmbedding_boundary.1.injective (c.injOn (hrsrc a ha) (hrsrc b hb) he))
  have h0 : IsOrientationPreservingAt g 0 := by
    refine (isOrientationPreservingAt_iff_exists_winding isOpen_ball hgc hgi (mem_ball_self hr)).2
      ⟨min δ r, lt_min hδ hr, fun ρ hρ => ?_⟩
    obtain ⟨-, θ, hθ, hθt, hθv⟩ := hwind ρ ⟨hρ.1, hρ.2.trans_le (min_le_left _ _)⟩
    refine ⟨fun t => ((ε : ℤ) : ℝ) * θ t, by fun_prop, ?_, fun t ht => ?_⟩
    · rw [← mul_sub, hθt, ← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp
    have hρ1 : ρ ∈ Icc (0 : ℝ) 1 :=
      ⟨hρ.1.le, hρ.2.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (by norm_num)))⟩
    obtain ⟨hv, he⟩ := hθv t ht
    simp only [Z.polar_eq_planePoint hρ1] at hv he
    set v : ℂ := ⟨(c (φ (Z.planePoint ((ρ : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)))) -
      c y₀) 1, (c (φ (Z.planePoint ((ρ : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)))) -
      c y₀) 2⟩ with hvdef
    have hgv : g ((ρ : ℂ) * Complex.exp ((2 * π * t : ℝ) * Complex.I)) - g 0 =
        ⟨v.re, ((ε : ℤ) : ℝ) * v.im⟩ := by
      rw [hεs]
      refine Complex.ext ?_ ?_ <;> simp [hg, hvdef] <;> ring
    rw [hgv]
    rcases Int.units_eq_one_or ε with rfl | rfl <;>
      simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, neg_one_mul]
    · exact ⟨hv, he⟩
    · rw [show (⟨v.re, -v.im⟩ : ℂ) = conj v from Complex.ext (by simp) (by simp),
        Complex.norm_conj]
      refine ⟨(map_ne_zero _).2 hv, ?_⟩
      conv_lhs => rw [he]
      rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
      simp
  exact ⟨s, r, hs, hr, min_le_right _ _, hsign, hgc₀, hrsrc, fun w hw =>
    LocalDegree.isOrientationPreservingAt_of_isPreconnected (by simp) isOpen_ball hgc hgi
      (convex_ball 0 r).isPreconnected Subset.rfl (mem_ball_self hr) hw h0⟩

/-- The point of the marked disc with the turn as imaginary and the height, at most zero, as real
part. -/
private def discCoord (ζ : ℂ) : ℂ := 1 / 2 * Complex.exp (2 * π * ζ)

private theorem norm_discCoord (ζ : ℂ) : ‖discCoord ζ‖ = Real.exp (2 * π * ζ.re) / 2 := by
  rw [discCoord, norm_mul, Complex.norm_exp]
  simp
  ring

private theorem norm_discCoord_le {ζ : ℂ} (h : ζ.re ≤ 0) : ‖discCoord ζ‖ ≤ 1 / 2 := by
  rw [norm_discCoord]
  gcongr
  exact Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos])

private theorem eq_of_discCoord_eq {ζ ζ' : ℂ} (h : ζ.im ∈ Ioo (0 : ℝ) 1)
    (h' : ζ'.im ∈ Ioo (0 : ℝ) 1) (e : discCoord ζ = discCoord ζ') : ζ = ζ' := by
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) e)
  have hpi : (2 * π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  have h1 : ζ = ζ' + (m : ℂ) * Complex.I := mul_left_cancel₀ hpi (by rw [hm]; ring)
  have h2 : ζ.im = ζ'.im + m := by rw [h1]; simp
  have h3 : m = 0 := by
    have a1 : (m : ℝ) < 1 := by linarith [h.2, h'.1]
    have a2 : -1 < (m : ℝ) := by linarith [h.1, h'.2]
    have b1 : m < 1 := by exact_mod_cast a1
    have b2 : -1 < m := by exact_mod_cast a2
    omega
  rw [h1, h3]
  simp

/-- **The sign of a collar at the end of a surface on the marked circle.**  The piece `B` is a
manifold whose boundary is its meeting with `A` and with the boundary of the manifold, and it
contains the marked disc; `E` runs from the marked circle into the surface, in turn and height,
and `G` is a collar of the surface over it, nonnegative exactly in `B`.  Its sign is one. -/
theorem hasLocalSign_endCollar (ho : IsBorderedManifold Z o φ) {A B : Set M} [CompactSpace B]
    (hB : TopManifold.IsTopologicalManifold 3 B)
    (hbB : ∀ x : B, x ∈ TopManifold.boundary 3 B ↔
      (x : M) ∈ A ∨ ¬ (𝓡∂ 3).IsInteriorPoint (x : M))
    (hdisc : φ '' Surface.markedDisc Z ⊆ B) {E : ℝ × ℝ → M}
    (hE : ContinuousOn E (Icc 0 1 ×ˢ Ico 0 1))
    (hE0 : ∀ t ∈ Ioo (0 : ℝ) 1, E (t, 0) = φ (Surface.markedCircle Z t))
    {G : EuclideanSpace ℝ (Fin 3) → M}
    (hGc : ContinuousOn G {v | v 0 ∈ Ioo (0 : ℝ) 1 ∧ v 1 ∈ Ioo (0 : ℝ) 1})
    (hGi : InjOn G {v | v 0 ∈ Ioo (0 : ℝ) 1 ∧ v 1 ∈ Ioo (0 : ℝ) 1})
    (hGint : ∀ v, v 0 ∈ Ioo (0 : ℝ) 1 → v 1 ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 3).IsInteriorPoint (G v))
    (hGA : ∀ v, v 0 ∈ Ioo (0 : ℝ) 1 → v 1 ∈ Ioo (0 : ℝ) 1 → (G v ∈ A ↔ v 2 ≤ 0))
    (hGB : ∀ v, v 0 ∈ Ioo (0 : ℝ) 1 → v 1 ∈ Ioo (0 : ℝ) 1 → (G v ∈ B ↔ 0 ≤ v 2))
    (hG0 : ∀ v, v 0 ∈ Ioo (0 : ℝ) 1 → v 1 ∈ Ioo (0 : ℝ) 1 → v 2 = 0 → G v = E (v 0, v 1))
    {v : EuclideanSpace ℝ (Fin 3)} (hv0 : v 0 ∈ Ioo (0 : ℝ) 1) (hv1 : v 1 ∈ Ioo (0 : ℝ) 1) :
    o.HasLocalSign G v 1 := by
  classical
  obtain ⟨s, r', hs, hr', hr'2, hsign, hgc₀, hrsrc', hgpres'⟩ := exists_centre_plane ho
  set y₀ := φ (Z.planePoint 0)
  set c := extChartAt (𝓡∂ 3) y₀
  obtain ⟨O, hOsign, hO, hy₀O⟩ := mem_nhds_iff.1 hsign
  obtain ⟨r₁, hr₁, hrO'⟩ := Metric.mem_nhds_iff.1
    ((hgc₀.continuousAt (closedBall_mem_nhds _ one_pos)).preimage_mem_nhds (hO.mem_nhds hy₀O))
  obtain ⟨r, hr, hr2, hrsrc, hgpres, hrO⟩ : ∃ r, 0 < r ∧ r ≤ 1 / 2 ∧
      (∀ w ∈ ball (0 : ℂ) r, φ (Z.planePoint w) ∈ c.source) ∧
      (∀ w ∈ ball (0 : ℂ) r, IsOrientationPreservingAt (fun w =>
        (⟨c (φ (Z.planePoint w)) 1, -(s : ℝ) * c (φ (Z.planePoint w)) 2⟩ : ℂ)) w) ∧
      ∀ w ∈ ball (0 : ℂ) r, φ (Z.planePoint w) ∈ O :=
    ⟨min r' r₁, lt_min hr' hr₁, (min_le_left _ _).trans hr'2,
      fun w hw => hrsrc' w (ball_subset_ball (min_le_left _ _) hw),
      fun w hw => hgpres' w (ball_subset_ball (min_le_left _ _) hw),
      fun w hw => hrO' (ball_subset_ball (min_le_right _ _) hw)⟩
  have hsR : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by rcases hs with rfl | rfl <;> simp
  obtain ⟨k, hk, hk0, hkb, -⟩ := TopManifold.exists_boundaryCollar hB
  have hc01 : ∀ i : Fin 3, Continuous fun v : E3 => v i := fun i => by fun_prop
  have hdc : Continuous discCoord := by unfold discCoord; fun_prop
  have hζc : Continuous fun v : E3 => (turnHeight v).1 :=
    continuous_fst.comp turnHeight.continuous
  -- the boundary of the piece across the marked circle
  let P : E3 → M := fun v =>
    if v 1 ≤ 0 then φ (Z.planePoint (discCoord (turnHeight v).1)) else E (v 0, v 1)
  set W : Set E3 := {v | v 0 ∈ Ioo (0 : ℝ) 1 ∧ v 1 < 1} with hWdef
  have hW : IsOpen W := (isOpen_Ioo.preimage (hc01 0)).inter (isOpen_lt (hc01 1) continuous_const)
  have hnorm : ∀ v : E3, v 1 ≤ 0 → ‖discCoord (turnHeight v).1‖ ≤ 1 / 2 := fun v hv =>
    norm_discCoord_le (ζ := (turnHeight v).1) hv
  have hcirc : ∀ v : E3, v 1 = 0 →
      φ (Z.planePoint (discCoord (turnHeight v).1)) = φ (Surface.markedCircle Z (v 0)) :=
    fun v hv => by
      rw [Surface.markedCircle, Z.polar_eq_planePoint ⟨by norm_num, by norm_num⟩]
      congr 2
      rw [discCoord, turnHeight_apply, hv,
        show ((⟨0, v 0⟩ : ℂ)) = (v 0 : ℂ) * Complex.I from Complex.ext (by simp) (by simp)]
      push_cast
      ring_nf
  have hPneg : ∀ v : E3, v 1 ≤ 0 → P v = φ (Z.planePoint (discCoord (turnHeight v).1)) :=
    fun v hv => if_pos hv
  have hPpos : ∀ v : E3, 0 < v 1 → P v = E (v 0, v 1) := fun v hv => if_neg (not_le.2 hv)
  have hPG : ∀ v : E3, v 0 ∈ Ioo (0 : ℝ) 1 → v 1 ∈ Ioo (0 : ℝ) 1 →
      P v = G (!₂[v 0, v 1, 0] : E3) := fun v h0 h1 => by
    rw [hPpos v h1.1, hG0 _ (by simpa using h0) (by simpa using h1) (by simp)]
    simp
  have hPc : ContinuousOn P W := by
    refine ContinuousOn.if (fun v hv => ?_) ?_ ?_
    · have h0 : v 1 = 0 := frontier_le_subset_eq (hc01 1) continuous_const hv.2
      rw [hcirc v h0, h0, hE0 _ hv.1.1]
    · refine hgc₀.comp ?_ fun v hv => ?_
      · exact (hdc.comp hζc).continuousOn
      · rw [(isClosed_le (hc01 1) continuous_const).closure_eq] at hv
        exact mem_closedBall_zero_iff.2 ((hnorm v hv.2).trans (by norm_num))
    · refine hE.comp ((hc01 0).prodMk (hc01 1)).continuousOn fun v hv => ?_
      have h0 : 0 ≤ v 1 := closure_lt_subset_le continuous_const (hc01 1)
        (by simpa only [not_le] using hv.2)
      exact ⟨Ioo_subset_Icc_self hv.1.1, h0, hv.1.2⟩
  have hPint : ∀ v : E3, v ∈ W → ((𝓡∂ 3).IsInteriorPoint (P v) ↔ 0 < v 1) := fun v hv => by
    refine ⟨fun h => not_le.1 fun hle => ?_, fun hpos => ?_⟩
    · rw [hPneg v hle] at h
      exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1
        (ho.isEmbedding_boundary.2 ▸ mem_range_self _ :
          φ (Z.planePoint (discCoord (turnHeight v).1)) ∈ (𝓡∂ 3).boundary M) h
    · rw [hPG v hv.1 ⟨hpos, hv.2⟩]
      exact hGint _ (by simpa using hv.1) (by simpa using And.intro hpos hv.2)
  have hPB : ∀ v : E3, v ∈ W → ∃ hB' : P v ∈ B, (⟨P v, hB'⟩ : B) ∈ TopManifold.boundary 3 B := by
    intro v hv
    rcases le_or_gt (v 1) 0 with h | h
    · have hmem : P v ∈ B := by
        rw [hPneg v h]
        refine hdisc ⟨_, ⟨‖discCoord (turnHeight v).1‖, v 0, ⟨norm_nonneg _, hnorm v h⟩, ?_⟩, rfl⟩
        rw [Z.polar_eq_planePoint ⟨norm_nonneg _, (hnorm v h).trans (by norm_num)⟩]
        congr 1
        rw [norm_discCoord, discCoord, turnHeight_apply,
          show ((⟨v 1, v 0⟩ : ℂ)) = (v 1 : ℂ) + (v 0 : ℂ) * Complex.I from
            Complex.ext (by simp) (by simp), mul_add, Complex.exp_add]
        simp
        ring_nf
      exact ⟨hmem, (hbB _).2 (Or.inr fun hi => not_lt.2 h ((hPint v hv).1 hi))⟩
    · have hG1 : (!₂[v 0, v 1, 0] : E3) 0 ∈ Ioo (0 : ℝ) 1 := by simpa using hv.1
      have hG2 : (!₂[v 0, v 1, 0] : E3) 1 ∈ Ioo (0 : ℝ) 1 := by simpa using And.intro h hv.2
      have hmem : P v ∈ B := by
        rw [hPG v hv.1 ⟨h, hv.2⟩]; exact (hGB _ hG1 hG2).2 (by simp)
      exact ⟨hmem, (hbB _).2 (Or.inl (by
        show P v ∈ A
        rw [hPG v hv.1 ⟨h, hv.2⟩]; exact (hGA _ hG1 hG2).2 (by simp)))⟩
  have hPi : ∀ v ∈ W, ∀ w ∈ W, P v = P w → v 0 = w 0 ∧ v 1 = w 1 := by
    intro v hv w hw e
    rcases le_or_gt (v 1) 0 with h | h <;> rcases le_or_gt (w 1) 0 with h' | h'
    · rw [hPneg v h, hPneg w h'] at e
      have e' := eq_of_discCoord_eq (ζ := (turnHeight v).1) (ζ' := (turnHeight w).1) hv.1 hw.1
        (Z.eq_of_planePoint_eq ((hnorm v h).trans_lt (by norm_num))
          ((hnorm w h').trans (by norm_num)) (ho.isEmbedding_boundary.1.injective e))
      exact ⟨congrArg Complex.im e', congrArg Complex.re e'⟩
    · exact absurd ((hPint v hv).1 (e ▸ (hPint w hw).2 h')) (not_lt.2 h)
    · exact absurd ((hPint w hw).1 (e ▸ (hPint v hv).2 h)) (not_lt.2 h')
    · rw [hPG v hv.1 ⟨h, hv.2⟩, hPG w hw.1 ⟨h', hw.2⟩] at e
      have := hGi ⟨by simpa using hv.1, by simpa using And.intro h hv.2⟩
        ⟨by simpa using hw.1, by simpa using And.intro h' hw.2⟩ e
      exact ⟨by simpa using congrFun (congrArg WithLp.ofLp this) 0,
        by simpa using congrFun (congrArg WithLp.ofLp this) 1⟩
  -- pushed into the piece
  let Φ : E3 → M := fun v =>
    if h : ∃ hB' : P v ∈ B, (⟨P v, hB'⟩ : B) ∈ TopManifold.boundary 3 B then
      (k (⟨⟨P v, h.1⟩, h.2⟩, projIcc 0 1 zero_le_one (v 2)) : M) else P v
  have hΦ : ∀ v (hv : v ∈ W), Φ v =
      (k (⟨⟨P v, (hPB v hv).1⟩, (hPB v hv).2⟩, projIcc 0 1 zero_le_one (v 2)) : M) :=
    fun v hv => dif_pos (hPB v hv)
  have hΦc : ContinuousOn Φ W := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hP' : Continuous fun v : W => P v := hPc.domRestrict
    refine Continuous.congr ?_ fun v : W => (hΦ v v.2).symm
    exact continuous_subtype_val.comp (k.continuous.comp (((hP'.subtype_mk _).subtype_mk _).prodMk
      (continuous_projIcc.comp ((hc01 2).comp continuous_subtype_val))))
  have hΦ0 : ∀ v ∈ W, v 2 = 0 → Φ v = P v := fun v hv h => by
    rw [hΦ v hv, h, projIcc_of_le_left _ le_rfl]
    exact congrArg Subtype.val (hk0 _)
  have hΦB : ∀ v ∈ W, Φ v ∈ B := fun v hv => by rw [hΦ v hv]; exact Subtype.prop _
  have hΦpos : ∀ v ∈ W, v 2 ∈ Ioo (0 : ℝ) 1 → (𝓡∂ 3).IsInteriorPoint (Φ v) := by
    intro v hv hτ
    rw [hΦ v hv]
    by_contra h
    have h' := hkb _ _ ((hbB _).2 (Or.inr h))
    rw [projIcc_of_mem _ (Ioo_subset_Icc_self hτ)] at h'
    exact hτ.1.ne' (congrArg Subtype.val h')
  have hΦi : InjOn Φ (W ∩ {v | v 2 ∈ Icc (0 : ℝ) 1}) := by
    rintro v ⟨hv, hv2⟩ w ⟨hw, hw2⟩ e
    rw [hΦ v hv, hΦ w hw] at e
    obtain ⟨e1, e2⟩ := Prod.ext_iff.1 (hk.injective (Subtype.ext e))
    rw [projIcc_of_mem _ hv2, projIcc_of_mem _ hw2] at e2
    obtain ⟨h0, h1⟩ := hPi v hv w hw
      (congrArg (fun y : TopManifold.boundary 3 B => (y.1 : M)) e1)
    ext i
    fin_cases i
    exacts [h0, h1, congrArg Subtype.val e2]
  -- a small box about a point near the centre
  set h₀ : ℝ := Real.log r / (2 * π) - 1 with hh₀
  have hh₀neg : h₀ < 0 := by
    have : Real.log r ≤ 0 := Real.log_nonpos hr.le (hr2.trans (by norm_num))
    have := div_nonpos_of_nonpos_of_nonneg this Real.two_pi_pos.le
    linarith
  set v₀ : E3 := !₂[1 / 2, h₀, 0] with hv₀
  have hv₀W : v₀ ∈ W := ⟨by norm_num [hv₀], by simpa [hv₀] using hh₀neg.trans zero_lt_one⟩
  have hv₀r : discCoord (turnHeight v₀).1 ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff, norm_discCoord]
    show Real.exp (2 * π * h₀) / 2 < r
    rw [show 2 * π * h₀ = Real.log r + -(2 * π) by rw [hh₀]; field_simp; ring, Real.exp_add,
      Real.exp_log hr]
    have : Real.exp (-(2 * π)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [Real.pi_pos])
    nlinarith [Real.exp_pos (-(2 * π))]
  have hnbhd : ∀ᶠ u in 𝓝 v₀, u ∈ W ∧ u 1 < 0 ∧ u 2 ∈ Ioo (-1 : ℝ) 1 ∧
      discCoord (turnHeight u).1 ∈ ball (0 : ℂ) r ∧ Φ u ∈ c.source ∧ Φ u ∈ O := by
    have h1 : ∀ᶠ u : E3 in 𝓝 v₀, u 1 < 0 :=
      (isOpen_lt (hc01 1) continuous_const).mem_nhds (show v₀ 1 < 0 by simpa [hv₀] using hh₀neg)
    have h2 : ∀ᶠ u : E3 in 𝓝 v₀, u 2 ∈ Ioo (-1 : ℝ) 1 :=
      (isOpen_Ioo.preimage (hc01 2)).mem_nhds (show v₀ 2 ∈ Ioo (-1 : ℝ) 1 by simp [hv₀])
    have h3 : ∀ᶠ u : E3 in 𝓝 v₀, discCoord (turnHeight u).1 ∈ ball (0 : ℂ) r := by
      exact (isOpen_ball.preimage (hdc.comp hζc)).mem_nhds hv₀r
    have h4 : ∀ᶠ u in 𝓝 v₀, Φ u ∈ c.source := by
      refine (hΦc.continuousAt (hW.mem_nhds hv₀W)).eventually
        ((isOpen_extChartAt_source y₀).mem_nhds ?_)
      rw [hΦ0 v₀ hv₀W (by simp [hv₀]), hPneg v₀ (by simpa [hv₀] using hh₀neg.le)]
      exact hrsrc _ hv₀r
    have h5 : ∀ᶠ u in 𝓝 v₀, Φ u ∈ O := by
      refine (hΦc.continuousAt (hW.mem_nhds hv₀W)).eventually (hO.mem_nhds ?_)
      rw [hΦ0 v₀ hv₀W (by simp [hv₀]), hPneg v₀ (by simpa [hv₀] using hh₀neg.le)]
      exact hrO _ hv₀r
    filter_upwards [hW.mem_nhds hv₀W, h1, h2, h3, h4, h5] with u a b d e f i using
      ⟨a, b, d, e, f, i⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnbhd
  -- read in the chart, below zero by the plane at the centre
  set g : ℂ → ℂ := fun w =>
    ⟨c (φ (Z.planePoint w)) 1, -(s : ℝ) * c (φ (Z.planePoint w)) 2⟩ with hg
  set L := sideFlip (s : ℝ) hsR
  set η : ℂ → ℂ := fun ζ => g (discCoord ζ)
  let K : E3 → E3 := fun u => turnHeight.symm (η (turnHeight u).1, (turnHeight u).2)
  let K' : E3 → E3 := fun u => if 0 ≤ u 2 then L.symm (c (Φ u)) else K u
  have hKP : ∀ u ∈ ball v₀ ρ, u 2 = 0 → L.symm (c (Φ u)) = K u := fun u hu h2 => by
    obtain ⟨huW, hu1, -, hud, -⟩ := hball u hu
    apply L.injective
    rw [L.apply_symm_apply, hΦ0 u huW h2, hPneg u hu1.le, sideFlip_apply]
    ext i
    fin_cases i
    · simp [K, turnHeight_symm_apply, turnHeight_apply u, h2]
      exact chart_zero ho y₀ (hrsrc _ (by simpa [turnHeight_apply] using hud))
    · simp [K, η, hg, turnHeight_symm_apply]
    · simp only [K, η, hg, turnHeight_symm_apply]
      rcases hsR with hs' | hs' <;> simp [hs']
  have hηc : ∀ u ∈ ball v₀ ρ, ContinuousAt K u := fun u hu => by
    obtain ⟨-, -, -, hud, -, -⟩ := hball u hu
    have h1 : ContinuousAt η (turnHeight u).1 := by
      have hgw : ContinuousAt g (discCoord (turnHeight u).1) :=
        (hgpres _ hud).eventually_continuousAt.self_of_nhds
      exact hgw.comp hdc.continuousAt
    exact turnHeight.symm.continuous.continuousAt.comp
      ((h1.comp (f := fun u => (turnHeight u).1) hζc.continuousAt).prodMk
        (continuous_snd.comp turnHeight.continuous).continuousAt)
  have hK'c : ContinuousOn K' (ball v₀ ρ) := by
    refine ContinuousOn.if (fun u hu => ?_) ?_ ?_
    · exact hKP u hu.1 (frontier_le_subset_eq continuous_const (hc01 2) hu.2).symm
    · refine L.symm.continuous.comp_continuousOn ((continuousOn_extChartAt y₀).comp
        (hΦc.mono fun u hu => (hball u hu.1).1) fun u hu => (hball u hu.1).2.2.2.2.1)
    · exact fun u hu => (hηc u hu.1).continuousWithinAt
  have hK'i : InjOn K' (ball v₀ ρ) := by
    intro u hu w hw e
    obtain ⟨huW, hu1, hu2, hud, hus, -⟩ := hball u hu
    obtain ⟨hwW, hw1, hw2, hwd, hws, -⟩ := hball w hw
    have hlow : ∀ u : E3, (K u) 2 = u 2 := fun u => by
      simp [K, turnHeight_symm_apply, turnHeight_apply]
    have hup : ∀ u ∈ ball v₀ ρ, 0 ≤ (L.symm (c (Φ u))) 2 := fun u hu => by
      obtain ⟨-, -, -, -, hus, -⟩ := hball u hu
      have h := (interior_iff_pos y₀ hus).2
      rw [← L.apply_symm_apply (c (Φ u)), sideFlip_apply] at h
      simpa using h
    simp only [K'] at e
    split_ifs at e with h h'
    · exact hΦi ⟨huW, h, hu2.2.le⟩ ⟨hwW, h', hw2.2.le⟩ (c.injOn hus hws (L.symm.injective e))
    · exact absurd ((hup u hu).trans_eq (by rw [e, hlow])) h'
    · exact absurd ((hup w hw).trans_eq (by rw [← e, hlow])) h
    · have e2 := congrArg (fun x : E3 => x 2) e
      have e1 := (Prod.ext_iff.1 (turnHeight.symm.injective e)).1
      have hre := congrArg Complex.re e1
      have him := congrArg Complex.im e1
      simp only [η, hg] at hre him
      have hce : c (φ (Z.planePoint (discCoord (turnHeight u).1))) =
          c (φ (Z.planePoint (discCoord (turnHeight w).1))) := by
        ext i
        fin_cases i
        · exact (chart_zero ho y₀ (hrsrc _ hud)).trans (chart_zero ho y₀ (hrsrc _ hwd)).symm
        · exact hre
        · exact mul_left_cancel₀ (by rcases hsR with h | h <;> rw [h] <;> norm_num) him
      have hP := c.injOn (hrsrc _ hud) (hrsrc _ hwd) hce
      rw [← hPneg u hu1.le, ← hPneg w hw1.le] at hP
      obtain ⟨a, b⟩ := hPi u huW w hwW hP
      ext i
      fin_cases i
      exacts [a, b, by simpa [hlow] using e2]
  set e₂ : E3 := EuclideanSpace.single 2 1
  have hmem : ∀ τ : ℝ, |τ| < ρ → v₀ + τ • e₂ ∈ ball v₀ ρ ∧ (v₀ + τ • e₂) 2 = τ := fun τ hτ =>
    ⟨by simpa [mem_ball, dist_eq_norm, e₂, norm_smul] using hτ, by simp [e₂, hv₀]⟩
  have habs : |ρ / 2| < ρ := by rw [abs_of_pos (half_pos hρ)]; linarith
  obtain ⟨hq, hq2⟩ := hmem (-(ρ / 2)) (by rwa [abs_neg])
  obtain ⟨hp, hp2⟩ := hmem (ρ / 2) habs
  set q := v₀ + (-(ρ / 2)) • e₂
  set p := v₀ + (ρ / 2) • e₂
  have hKq : IsOrientationPreservingAt K' q := by
    have hη : IsOrientationPreservingAt η (turnHeight q).1 := by
      refine IsOrientationPreservingAt.comp (g := discCoord) (hgpres _ (hball q hq).2.2.2.1) ?_
      refine Complex.isOrientationPreservingAt_of_hasDerivAt
        (c := 1 / 2 * (Complex.exp (2 * π * (turnHeight q).1) * (2 * π))) ?_ ?_
        (Eventually.of_forall fun y => hdc.continuousAt)
      · have := (((hasDerivAt_id (turnHeight q).1).const_mul (2 * π : ℂ)).cexp).const_mul
          (1 / 2 : ℂ)
        rw [show discCoord = fun y => 1 / 2 * Complex.exp (2 * π * y) from rfl]
        simpa using this
      · simp [Real.pi_ne_zero]
    have h := (hη.prodMap_id (turnHeight q).2).conj turnHeight.symm
    rw [turnHeight.symm_apply_apply] at h
    refine h.congr ?_
    filter_upwards [(isOpen_lt (hc01 2) continuous_const).mem_nhds
      (show q 2 < 0 by rw [hq2]; linarith)] with u hu
    show _ = K' u
    simp only [K', if_neg (not_le.2 hu)]
    rfl
  have hKp : IsOrientationPreservingAt K' p :=
    LocalDegree.isOrientationPreservingAt_of_isPreconnected (by simp) isOpen_ball hK'c hK'i
      (convex_ball v₀ ρ).isPreconnected Subset.rfl hq hp hKq
  -- the sign on the disc side
  set V : Set E3 := W ∩ {u | u 2 ∈ Ioo (0 : ℝ) 1} with hVdef
  have hV : IsOpen V := hW.inter (isOpen_Ioo.preimage (hc01 2))
  have hlin : ∀ i : Fin 3, IsLinearMap ℝ fun u : E3 => u i := fun i =>
    ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have hVpre : IsPreconnected V := by
    refine Convex.isPreconnected (Convex.inter (Convex.inter (s := {u : E3 | u 0 ∈ Ioo (0 : ℝ) 1})
      (t := {u : E3 | u 1 < 1}) ?_ (convex_halfSpace_lt (hlin 1) 1)) ?_)
    · exact (convex_Ioo 0 1).is_linear_preimage (hlin 0)
    · exact (convex_Ioo 0 1).is_linear_preimage (hlin 2)
  have hΦiV : InjOn Φ V := fun u hu w hw e =>
    hΦi ⟨hu.1, Ioo_subset_Icc_self hu.2⟩ ⟨hw.1, Ioo_subset_Icc_self hw.2⟩ e
  have hΦcV : ContinuousOn Φ V := hΦc.mono inter_subset_left
  obtain ⟨hpW, -, hp2', hpd, hps, hpO⟩ := hball p hp
  have hp0 : p 2 ∈ Ioo (0 : ℝ) 1 := ⟨by rw [hp2]; linarith, hp2'.2⟩
  have hsp : o.HasLocalSign Φ p 1 := by
    have hf := hOsign hpO (hΦpos p hpW hp0)
    have hLK : L (K' p) = c (Φ p) := by
      simp only [K', if_pos hp0.1.le, L.apply_symm_apply]
    have hd : s = 1 ∧ 0 < LinearMap.det L.toLinearEquiv.toLinearMap ∨
        s = -1 ∧ LinearMap.det L.toLinearEquiv.toLinearMap < 0 := by
      rw [det_sideFlip hsR]
      rcases hs with rfl | rfl <;> simp
    have h1 := (show o.HasLocalSign c.symm (L (K' p) + 0) s by rw [add_zero, hLK]; exact hf)
      |>.comp_linear_add L 0 hd
    rw [show s * s = 1 by rcases hs with rfl | rfl <;> norm_num] at h1
    refine (h1.comp_isOrientationPreservingAt hKp).congr ?_
    filter_upwards [(isOpen_lt continuous_const (hc01 2)).mem_nhds hp0.1,
      isOpen_ball.mem_nhds hp] with u hu2 hu
    simp only [Function.comp_apply, add_zero, K', if_pos (show (0 : ℝ) ≤ u 2 from hu2.le),
      L.apply_symm_apply]
    exact c.left_inv (hball u hu).2.2.2.2.1
  -- across the surface
  set U : Set E3 := {u | u 0 ∈ Ioo (0 : ℝ) 1 ∧ u 1 ∈ Ioo (0 : ℝ) 1} with hUdef
  have hU : IsOpen U := (isOpen_Ioo.preimage (hc01 0)).inter (isOpen_Ioo.preimage (hc01 1))
  have hUpre : IsPreconnected U := by
    refine Convex.isPreconnected (Convex.inter ?_ ?_)
    · exact (convex_Ioo 0 1).is_linear_preimage (hlin 0)
    · exact (convex_Ioo 0 1).is_linear_preimage (hlin 1)
  set U₁ : Set E3 := U ∩ {u | u 2 ∈ Ioo (-1 : ℝ) 1} with hU₁def
  have hU₁ : IsOpen U₁ := hU.inter (isOpen_Ioo.preimage (hc01 2))
  have hU₁W : ∀ u ∈ U₁, u ∈ W := fun u hu => ⟨hu.1.1, hu.1.2.2⟩
  let Ψ : E3 → M := fun u => if 0 ≤ u 2 then Φ u else G u
  have hΨc : ContinuousOn Ψ U₁ := by
    refine ContinuousOn.if (fun u hu => ?_) (hΦc.mono fun u hu => hU₁W u hu.1)
      (hGc.mono fun u hu => hu.1.1)
    have h0 : u 2 = 0 := (frontier_le_subset_eq continuous_const (hc01 2) hu.2).symm
    rw [hΦ0 u (hU₁W u hu.1) h0, hPpos u hu.1.1.2.1, hG0 u hu.1.1.1 hu.1.1.2 h0]
  have hΨi : InjOn Ψ U₁ := by
    intro u hu w hw e
    simp only [Ψ] at e
    split_ifs at e with h h'
    · exact hΦi ⟨hU₁W u hu, h, hu.2.2.le⟩ ⟨hU₁W w hw, h', hw.2.2.le⟩ e
    · exact absurd ((hGB w hw.1.1 hw.1.2).1 (e ▸ hΦB u (hU₁W u hu))) h'
    · exact absurd ((hGB u hu.1.1 hu.1.2).1 (e ▸ hΦB w (hU₁W w hw))) h
    · exact hGi hu.1 hw.1 e
  have hU₁pre : IsPreconnected U₁ :=
    ((((convex_Ioo 0 1).is_linear_preimage (hlin 0)).inter
      ((convex_Ioo 0 1).is_linear_preimage (hlin 1))).inter
      ((convex_Ioo (-1) 1).is_linear_preimage (hlin 2))).isPreconnected
  set a : E3 := !₂[1 / 2, 1 / 2, 1 / 2] with ha
  set b : E3 := !₂[1 / 2, 1 / 2, -(1 / 2)] with hb
  have haV : a ∈ V := by constructor <;> [constructor; skip] <;> simp [ha] <;> norm_num
  have haU : a ∈ U₁ := by constructor <;> [constructor; skip] <;> simp [ha] <;> norm_num
  have hbU : b ∈ U₁ := by constructor <;> [constructor; skip] <;> simp [hb] <;> norm_num
  have hsa : o.HasLocalSign Φ a 1 :=
    hsp.of_isPreconnected (by norm_num) hV hΦcV hΦiV hVpre Subset.rfl ⟨hpW, hp0⟩ haV
  have hsΨ : o.HasLocalSign Ψ a 1 := by
    refine hsa.congr ?_
    filter_upwards [(isOpen_lt continuous_const (hc01 2)).mem_nhds
      (show 0 < a 2 by simp [ha])] with u hu
    exact (if_pos hu.le).symm
  have hsb : o.HasLocalSign G b 1 := by
    refine (hsΨ.of_isPreconnected (by norm_num) hU₁ hΨc hΨi hU₁pre Subset.rfl haU hbU).congr ?_
    filter_upwards [(isOpen_lt (hc01 2) continuous_const).mem_nhds
      (show b 2 < 0 by simp [hb])] with u hu
    exact if_neg (not_le.2 hu)
  exact hsb.of_isPreconnected (by norm_num) hU hGc hGi hUpre Subset.rfl hbU.1 ⟨hv0, hv1⟩

end FloerTheory.BorderedUniqueness

end
