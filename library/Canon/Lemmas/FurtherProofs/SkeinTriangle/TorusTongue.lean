/-
The place of the changes of a crossing in the quotient of the three-torus.
-/
import Batteries.Tactic.OpenPrivate
import Canon.Lemmas.Manifold.ComplementCurvesBalls
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.TongueEnd
import Canon.Lemmas.FurtherProofs.SkeinTriangle.TorusRingTube
import Canon.Lemmas.Knot.SaddleCobordism.TurnedBall

/-!
# The place of the changes near the four fibres

A tongue joins a solid torus round the fourth fibre to the ball which shows the picture of a
crossing.

## Main result

* `FurtherProofs.SkeinTriangle.exists_torusTongue`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Filter Metric

noncomputable section

namespace FurtherProofs.SkeinTriangle

open Orbifold
open SingularCube (IsTongueEnd exists_isTongueEnd mem_longArcs_iff place tonguePoint)

/-- An arc from the fourth fibre to the equator of the sphere. -/
private def ringArc : Set CircleSphere :=
  {y | y.1 = 1 ∧ y.2.1 2 = 0 ∧ y.2.1 0 ≤ y.2.1 1 ∧ y.2.1 1 ≤ 0}

private theorem isClosed_ringArc : IsClosed ringArc := by
  have h (i : Fin 3) : Continuous fun y : CircleSphere => y.2.1 i :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp contMDiff_coe_snd.continuous
  have h1 : Continuous fun y : CircleSphere => y.1 :=
    (contMDiff_fst.comp (Remodel.diffeomorph productChange _).contMDiff).continuous
  exact (isClosed_eq h1 continuous_const).inter ((isClosed_eq (h 2) continuous_const).inter
    ((isClosed_le (h 0) (h 1)).inter (isClosed_le (h 1) continuous_const)))

/-- Near the fourth fibre the arc is a ray. -/
private theorem mem_ringArc_iff {y : CircleSphere} (hy : y ∈ lastQuarter) :
    y ∈ ringArc ↔ y.1 = 1 ∧ ∃ r : ℝ, 0 ≤ r ∧ torusEquation y = r := by
  have h0 : y.2.1 0 < 0 := hy.1
  have h1 : y.2.1 1 < 0 := hy.2
  refine and_congr_right fun _ => ⟨fun ⟨h2, h3, _⟩ => ⟨y.2.1 0 ^ 2 - y.2.1 1 ^ 2, by nlinarith, ?_⟩,
    fun ⟨r, hr, h⟩ => ?_⟩
  · simp [torusEquation, h2]
  · have h2 := congrArg Complex.im h
    have h3 := congrArg Complex.re h
    simp [torusEquation, sq] at h2 h3
    have h4 : y.2.1 2 = 0 :=
      (mul_eq_zero.1 (by linarith : y.2.1 0 * y.2.1 2 = 0)).resolve_left h0.ne
    rw [h4] at h3
    exact ⟨h4, by nlinarith, h1.le⟩

/-- The curve on which the arc lies. -/
private def ringCurve (t : ℝ) : CircleSphere := (1, direction !₂[-1, t, 0])

private theorem contMDiff_ringCurve : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ ringCurve := by
  have h1 : ContDiff ℝ ∞ fun t : ℝ => (!₂[-1, t, 0] : EuclideanSpace ℝ (Fin 3)) := by
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    exacts [contDiff_const, contDiff_id, contDiff_const]
  refine (Remodel.diffeomorph productChange _).symm.contMDiff.comp
    (contMDiff_const.prodMk fun t => (contMDiffAt_direction fun h => ?_).comp t (h1.contMDiff t))
  exact neg_ne_zero.2 one_ne_zero (congrFun (congrArg WithLp.ofLp h) 0)

private theorem ringArc_subset : ringArc ⊆ range ringCurve := by
  rintro y ⟨h1, h2, h3, h4⟩
  have h5 := sum_sq_eq_one y.2
  have h6 : y.2.1 0 < 0 := (h3.trans h4).lt_of_ne fun h => by
    have h7 : y.2.1 1 = 0 := le_antisymm h4 (h ▸ h3)
    simp [h, h7, h2] at h5
  refine ⟨-(y.2.1 1 / y.2.1 0), Prod.ext h1.symm (Subtype.ext ?_)⟩
  have h7 : (!₂[-1, -(y.2.1 1 / y.2.1 0), 0] : EuclideanSpace ℝ (Fin 3)) =
      (-y.2.1 0)⁻¹ • y.2.1 := by
    ext i
    fin_cases i
    · simp [h6.ne, inv_neg]
    · simp
      ring
    · simp [h2]
  show (direction _ : EuclideanSpace ℝ (Fin 3)) = _
  have h8 : 0 < (-y.2.1 0)⁻¹ := inv_pos.2 (neg_pos.2 h6)
  have h9 : ‖y.2.1‖ = 1 := norm_eq_of_mem_sphere y.2
  rw [h7, coe_direction (smul_ne_zero h8.ne' (norm_ne_zero_iff.1 (h9.trans_ne one_ne_zero))),
    norm_smul, h9, mul_one, Real.norm_of_nonneg h8.le, inv_smul_smul₀ h8.ne']

/-- The fibres over the corners. -/
private def fibreCurve (i : Fin 4) (t : ℝ) : CircleSphere := (Circle.exp t, corner i)

private theorem contMDiff_fibreCurve (i : Fin 4) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (fibreCurve i) :=
  (Remodel.diffeomorph productChange _).symm.contMDiff.comp
    (contMDiff_circleExp.prodMk contMDiff_const)

private theorem exists_fibreCurve {y : CircleSphere} (hy : torusEquation y = 0) :
    ∃ i t, fibreCurve i t = y := by
  obtain ⟨i, hi⟩ := (torusEquation_eq_zero_iff y).1 hy
  obtain ⟨t, ht⟩ := Circle.exp_surjective y.1
  exact ⟨i, t, Prod.ext ht hi⟩

open private gather in SingularCube.pictureHeight
open private spread deriv_spread_pos surjective_spread in gather

private theorem bend_le_zero {s : ℝ} (hs : s ≤ 0) : InstantonFloer.CubeExample.bend s ≤ 0 := by
  unfold InstantonFloer.CubeExample.bend
  exact mul_nonpos_iff.2 (Or.inr ⟨hs, Real.smoothTransition.nonneg _⟩)

private theorem le_spread {y : ℝ} (hy : 2 ≤ y) : 2 * y / 3 ≤ spread y := by
  unfold spread
  linarith [bend_le_zero (s := 2 - y) (by linarith)]

/-- Outside the unit ball the long arcs are not steep. -/
private theorem pictureHeight_sq_le {t : ℝ}
    (ht : 1 ≤ 2 * t ^ 2 + SingularCube.pictureHeight t ^ 2) :
    SingularCube.pictureHeight t ^ 2 ≤ 2 * t ^ 2 := by
  have key : gather (3 * t ^ 2) ≤ 2 ∨ gather (3 * t ^ 2) ≤ 3 * (3 * t ^ 2) := by
    have h1 : spread (gather (3 * t ^ 2)) = 2 * (3 * t ^ 2) :=
      (MonotoneInterpolation.homeomorph spread deriv_spread_pos
        surjective_spread).apply_symm_apply (2 * (3 * t ^ 2))
    rcases le_total (gather (3 * t ^ 2)) 2 with h | h
    · exact Or.inl h
    · have h2 := le_spread h
      rw [h1] at h2
      exact Or.inr (by linarith)
  unfold SingularCube.pictureHeight at ht ⊢
  rw [mul_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)] at ht ⊢
  rcases le_total 0 (gather (3 * t ^ 2) - 3 * t ^ 2) with h | h
  · rw [Real.sq_sqrt h] at ht ⊢
    rcases key with k | k <;> linarith
  · rw [Real.sqrt_eq_zero_of_nonpos h]
    nlinarith [sq_nonneg t]

/-- The turns of a crossing turn an oriented ball. -/
private theorem isOrientedBall_comp_saddleTurn {B : EuclideanSpace ℝ (Fin 3) → CircleSphere}
    (h : Skein.IsOrientedBall torusOrientation B) (c : ZMod 3) :
    Skein.IsOrientedBall torusOrientation (B ∘ Knot.saddleTurn c) := by
  obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by revert c; decide
  · have h0 : ⇑(Knot.saddleTurn 0) = Knot.thirdTurn ∘ Knot.thirdTurn :=
      LinearIsometryEquiv.coe_trans _ _
    rw [h0, ← Function.comp_assoc]
    exact h.comp_thirdTurn.comp_thirdTurn
  · exact h.comp_thirdTurn
  · exact h

/-- **The place of the changes** in the ball `B`, which may be turned, and a solid torus round the
fourth fibre. -/
theorem exists_torusTongue {B : EuclideanSpace ℝ (Fin 3) → CircleSphere} (hB : IsTorusBall B)
    (c : ZMod 3) {m : ℝ} (hm : 5 ≤ m) : ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ (Ψ : Circle × ℂ → CircleSphere) (r : EuclideanSpace ℝ (Fin 3) → ℝ) (σ : ℂ →ₐ[ℝ] ℂ),
        IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ Ψ ∧ Injective Ψ ∧
        ((Orientation.euclidean 3).Preserves torusOrientation fun p => Ψ (tonguePoint 1 p)) ∧
        IsTongueEnd (B ∘ Knot.saddleTurn c) ε m Ψ r ∧ (∀ x ∈ place ε m, torusEquation (Ψ x) = 0 →
          x.2 = 0 ∨ x ∈ tonguePoint ε '' closedBall 0 m) ∧
        ∀ᶠ x in 𝓝ˢ {x | ‖x.2‖ ≤ 1}, Ψ x ∈ lastQuarter ∧ ((Ψ x).1 : ℂ) = σ x.1 ∧
          (2 : ℝ) • torusEquation (Ψ x) = x.2 := by
  obtain ⟨τ, σ, hτ, hτi, hτo, hτE, hτ2⟩ := exists_ringTube
  have hτ0 (x : Circle × ℂ) : torusEquation (τ x) = 0 ↔ x.2 = 0 := by
    obtain ⟨-, -, r, hr, h⟩ := hτE x
    rw [h, smul_eq_zero_iff_right hr.ne']
  have hBc := isOrientedBall_comp_saddleTurn hB.isOrientedBall c
  refine (exists_isTongueEnd torusOrientation (Γ := {y | torusEquation y = 0})
    (isClosed_eq contMDiff_torusEquation.continuous continuous_const) (fun _ => isOpen_univ)
    (fun i => (contMDiff_fibreCurve i).contMDiffOn) (fun y hy => ?_) isClosed_ringArc hτ hτi hτo hτ0
    (fun x => ?_) (hBc.2.1.isLocalDiffeomorph hBc.1)
    (hB.injective.comp (Knot.saddleTurn c).injective).injOn hBc.2.1 ?_ ?_ (fun q hq1 _ hq => ?_) ?_
    hm).imp fun ε₀ ⟨hε₀, H⟩ => ⟨hε₀, fun ε hε hε' => ?_⟩
  rotate_right
  · obtain ⟨Ψ, r, hΨ, hΨi, hΨo, hΨτ, -, hr, hΨ0⟩ := H ε hε hε'
    refine ⟨Ψ, r, σ, hΨ, hΨi, hΨo, hr, hΨ0, ?_⟩
    have h1 : {x : Circle × ℂ | ‖x.2‖ < 3 / 2} ∈ 𝓝ˢ {x : Circle × ℂ | ‖x.2‖ ≤ 1} :=
      (isOpen_lt continuous_snd.norm continuous_const).mem_nhdsSet.2 fun x hx =>
        show ‖x.2‖ < 3 / 2 from lt_of_le_of_lt hx (by norm_num)
    filter_upwards [hΨτ, h1] with x hx hx1
    rw [hx]
    exact ⟨(hτE x).1, (hτE x).2.1, hτ2 x (le_of_lt hx1)⟩
  · obtain ⟨i, t, h⟩ := exists_fibreCurve hy
    exact mem_iUnion.2 ⟨i, t, mem_univ t, h⟩
  · obtain ⟨h1, h2, r, hr, h⟩ := hτE x
    rw [mem_ringArc_iff h1, h]
    refine and_congr ?_ ⟨fun ⟨s, hs, h3⟩ => ⟨r⁻¹ * s, by positivity, ?_⟩,
      fun ⟨s, hs, h3⟩ => ⟨r * s, by positivity, ?_⟩⟩
    · rw [← Circle.coe_eq_one, h2, map_eq_one_iff σ σ.toRingHom.injective, Circle.coe_eq_one]
    · rw [Complex.ofReal_mul, ← h3, ← Complex.real_smul, inv_smul_smul₀ hr.ne']
    · rw [h3, Complex.real_smul, Complex.ofReal_mul]
  · rw [disjoint_left]
    rintro _ ⟨q, -, rfl⟩ h
    exact (hB.pos _).not_ge h.2.2.2
  · rw [disjoint_left]
    rintro _ ⟨q, -, rfl⟩ ⟨x, hx⟩
    exact (hB.pos _).not_gt
      ((congrArg (fun y : CircleSphere => y.2.1 1) hx).symm.trans_lt (hτE x).1.2)
  · have h1 := (hB.torusEquation_eq_zero_iff (Knot.saddleTurn c q)).1 hq
    have h5 : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    have h6 : 1 ≤ q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 := by
      rw [← h5]
      exact one_le_pow₀ hq1
    have h0 : ∀ c : ZMod 3, c = 0 ∨ c = 1 ∨ c = 2 := by decide
    obtain rfl | rfl | rfl := h0 c
    · rcases (mem_longArcs_iff (Knot.thirdTurn (Knot.thirdTurn q))).1 h1 with ⟨h, -⟩ | ⟨h, -⟩
      · simp [Knot.thirdTurn] at h
        rw [h]
        exact le_add_of_nonneg_right (sq_nonneg _)
      · simp [Knot.thirdTurn] at h
        rw [h, neg_sq]
        exact le_add_of_nonneg_right (sq_nonneg _)
    · rcases (mem_longArcs_iff (Knot.thirdTurn q)).1 h1 with ⟨h, h3⟩ | ⟨h, h3⟩
      · simp [Knot.thirdTurn] at h h3
        rw [h, h3] at h6 ⊢
        linarith [pictureHeight_sq_le (t := q 0) (by linarith)]
      · simp [Knot.thirdTurn] at h h3
        rw [h, h3, neg_sq, neg_sq] at h6 ⊢
        linarith [pictureHeight_sq_le (t := q 0) (by linarith)]
    · rcases (mem_longArcs_iff q).1 h1 with ⟨h, -⟩ | ⟨h, -⟩
      · rw [h]
        exact le_add_of_nonneg_left (sq_nonneg _)
      · rw [h, neg_sq]
        exact le_add_of_nonneg_left (sq_nonneg _)
  · have h1 : ringArc ∪ range (fun a => τ (a, 0)) ⊆
        ⋃ i : Option (Fin 4), i.elim ringCurve fibreCurve '' univ := by
      rintro y (hy | ⟨a, rfl⟩)
      · obtain ⟨t, ht⟩ := ringArc_subset hy
        exact mem_iUnion.2 ⟨none, t, mem_univ t, ht⟩
      · obtain ⟨i, t, h⟩ := exists_fibreCurve ((hτ0 (a, 0)).2 rfl)
        exact mem_iUnion.2 ⟨some i, t, mem_univ t, h⟩
    have h2 : ConnectedSpace (FlatTorus 3) :=
      inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 3)))
    have h3 : ConnectedSpace CircleSphere :=
      surjective_torusFold.connectedSpace contMDiff_torusFold.continuous
    have h4 (i : Option (Fin 4)) :
        ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (i.elim ringCurve fibreCurve) := by
      cases i
      exacts [contMDiff_ringCurve, contMDiff_fibreCurve _]
    have h5 := isPreconnected_compl_curves_balls (fun _ => isOpen_univ)
      (fun i => (h4 i).contMDiffOn) h1 (B := fun k : Empty => k.elim) (fun k => k.elim)
      (fun k => k.elim) (fun k => k.elim) one_lt_two
    rwa [iUnion_of_empty, union_empty] at h5

end FurtherProofs.SkeinTriangle
