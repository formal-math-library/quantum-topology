/-
A cover of the part of a closed three-manifold outside the middle of a tube, with paths to the base
point and lifts of the angles near the tube.
-/
import Canon.Lemmas.FundamentalGroup.TorusLoop
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeCoordinates
import Canon.Lemmas.Manifold.LocalRightInverse
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Frame covers of knot exteriors

Let `T` be a tube of a knot in a closed three-manifold `Y`, `x₀ = T 0 (0, 1)` and `r` the radial
retraction of the complement of the knot to the exterior.  A frame cover consists of finitely
many open sets of the complement, a partition of unity on the points outside the tube of radius
`1 / 2`, and paths from `x₀` to the retracted points, coherent inside each set.  The sets are of
two kinds.  An inner one lies in the punctured open tube, has smooth lifts of the two angles in
turns, and its paths run on the boundary torus along these lifts; the weight of an outer one
vanishes on the tube of radius `4 / 5`.

## Main definitions and results

* `Gauge.torusPoint`: the boundary torus as the image of the plane, the meridian and the reversed
  parallel having unit period.
* `Gauge.FrameCover`: frame covers.
* `Gauge.FrameCover.loop_mul`, `Gauge.FrameCover.exists_loop_eq`,
  `Gauge.FrameCover.eventually_loop_eq`: the loops of two sets.
* `Gauge.nonempty_frameCover`: frame covers exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter unitInterval

namespace Gauge

noncomputable section

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {K : Knot.Link (𝓡 3) Y 1}

/-- The boundary torus of a tube as the image of the plane: the meridian runs in the first
coordinate and the reversed parallel in the second, both with period `1`. -/
def torusPoint (T : Knot.Tube K) (p : ℝ × ℝ) : T.exterior :=
  ⟨T 0 (-(2 * Real.pi * p.2), Complex.exp (2 * Real.pi * p.1 * Complex.I)),
    T.apply_mem_exterior_iff.2 (le_of_eq (by
      rw [show (2 * Real.pi * p.1 * Complex.I : ℂ) = ((2 * Real.pi * p.1 : ℝ) : ℂ) * Complex.I by
        push_cast; ring, Complex.norm_exp_ofReal_mul_I]))⟩

omit [T2Space Y] in
theorem continuous_torusPoint (T : Knot.Tube K) : Continuous (torusPoint T) :=
  Continuous.subtype_mk ((T.continuous 0).comp (by fun_prop)) _

omit [T2Space Y] in
theorem torusPoint_add_one_left (T : Knot.Tube K) (u v : ℝ) :
    torusPoint T (u + 1, v) = torusPoint T (u, v) := by
  refine Subtype.ext (congrArg (T 0) (Prod.ext rfl ?_))
  show Complex.exp (2 * Real.pi * ((u + 1 : ℝ) : ℂ) * Complex.I) = _
  rw [Complex.ofReal_add, Complex.ofReal_one, mul_add, add_mul, Complex.exp_add, mul_one,
    Complex.exp_two_pi_mul_I, mul_one]

omit [T2Space Y] in
theorem torusPoint_add_one_right (T : Knot.Tube K) (u v : ℝ) :
    torusPoint T (u, v + 1) = torusPoint T (u, v) := by
  refine Subtype.ext ?_
  show T 0 (-(2 * Real.pi * (v + 1)), _) = T 0 (-(2 * Real.pi * v), _)
  rw [← T.periodic 0 (-(2 * Real.pi * (v + 1)))]
  congr 2
  ring

omit [T2Space Y] in
theorem torusPoint_eq_iff (T : Knot.Tube K) {p q : ℝ × ℝ} :
    torusPoint T p = torusPoint T q ↔ ∃ k n : ℤ, q.1 = p.1 + k ∧ q.2 = p.2 + n := by
  constructor
  · intro h
    obtain ⟨-, hw, n, hn⟩ := T.injective (congrArg Subtype.val h)
    obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.1 hw
    refine ⟨-k, n, ?_, ?_⟩
    · have h2 : ((p.1 - q.1 - k : ℝ) : ℂ) * (2 * Real.pi * Complex.I) = 0 := by
        push_cast
        linear_combination hk
      have h3 := (mul_eq_zero.1 h2).resolve_right Complex.two_pi_I_ne_zero
      rw [Complex.ofReal_eq_zero] at h3
      push_cast
      linarith
    · nlinarith [Real.pi_pos]
  · rintro ⟨k, n, h1, h2⟩
    have h := FundamentalGroup.plane_apply_add_int (torusPoint_add_one_left T)
      (torusPoint_add_one_right T) p k n
    rw [show p + ((k : ℝ), (n : ℝ)) = q from Prod.ext h1.symm h2.symm] at h
    exact h.symm

/-- A frame cover of the tube `T` with base point `x₀`. -/
structure FrameCover (T : Knot.Tube K) (x₀ : T.exterior) where
  /-- The number of sets. -/
  size : ℕ
  /-- The sets. -/
  set : Fin size → Set Y
  /-- The sets are open. -/
  isOpen_set : ∀ i, IsOpen (set i)
  /-- The sets lie in the complement of the knot. -/
  subset_complement : ∀ i, set i ⊆ K.complement
  /-- The weights. -/
  weight : Fin size → Y → ℝ
  /-- The weights are smooth. -/
  contMDiff_weight : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (weight i)
  /-- The weights are not negative. -/
  weight_nonneg : ∀ i y, 0 ≤ weight i y
  /-- Each weight lives in its set. -/
  tsupport_subset : ∀ i, tsupport (weight i) ⊆ set i
  /-- The weights sum to one outside the tube of radius `1 / 2`. -/
  sum_weight : ∀ y, (∀ s w, T 0 (s, w) = y → 1 / 2 ≤ ‖w‖) → ∑ i, weight i y = 1
  /-- Whether a set is inner. -/
  inner : Fin size → Bool
  /-- The lifts of the angles on an inner set. -/
  lift : Fin size → Y → ℝ × ℝ
  /-- The lifts are smooth. -/
  contMDiffAt_lift : ∀ i, inner i → ∀ y ∈ set i, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ (lift i) y
  /-- An inner set lies in the punctured open tube, at the lifted angles. -/
  apply_lift : ∀ i, inner i → ∀ y ∈ set i, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
    T 0 (-(2 * Real.pi * (lift i y).2),
      (ρ : ℂ) * Complex.exp (2 * Real.pi * (lift i y).1 * Complex.I)) = y
  /-- An outer weight vanishes on the tube of radius `4 / 5`. -/
  weight_eq_zero : ∀ i, inner i = false → ∀ s w, ‖w‖ ≤ 4 / 5 → weight i (T 0 (s, w)) = 0
  /-- The paths to the retracted points. -/
  path : Fin size → ∀ y : K.complement, Path x₀ (T.exteriorRetraction y)
  /-- The paths are coherent inside each set. -/
  path_coherent : ∀ i (a b : K.complement) (δ : Path a b), (∀ t, (δ t : Y) ∈ set i) →
    ((path i a).trans (δ.map T.exteriorRetraction.continuous)).Homotopic (path i b)
  /-- The paths of an inner set run on the torus along the lifts. -/
  path_inner : ∀ i, inner i → ∀ y : K.complement, (y : Y) ∈ set i →
    ∀ t : I, path i y t = torusPoint T ((t : ℝ) • lift i y)

namespace FrameCover

variable {T : Knot.Tube K} {x₀ : T.exterior} (C : FrameCover T x₀)

/-- The loop out along the path of `j` and back along that of `i`. -/
def loop (i j : Fin C.size) (y : K.complement) : FundamentalGroup T.exterior x₀ :=
  FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk ((C.path j y).trans (C.path i y).symm))

/-- The loops form a cocycle. -/
theorem loop_mul (i j k : Fin C.size) (y : K.complement) :
    C.loop k i y * C.loop i j y = C.loop k j y := by
  rw [loop, loop, loop, FundamentalGroup.mul_def]
  show (Path.Homotopic.Quotient.mk _).trans (Path.Homotopic.Quotient.mk _) = _
  rw [← Path.Homotopic.Quotient.mk_trans]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk (C.path i y)).symm,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

/-- The loop of two inner sets is the loop of the torus that winds by the difference of their
lifts. -/
theorem exists_loop_eq {i j : Fin C.size} (hi : C.inner i) (hj : C.inner j) {y : K.complement}
    (hyi : (y : Y) ∈ C.set i) (hyj : (y : Y) ∈ C.set j) (h0 : torusPoint T (0, 0) = x₀) :
    ∃ k n : ℤ, (C.lift j y).1 = (C.lift i y).1 + k ∧ (C.lift j y).2 = (C.lift i y).2 + n ∧
      C.loop i j y = FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        (FundamentalGroup.gridLoop (continuous_torusPoint T) (torusPoint_add_one_left T)
          (torusPoint_add_one_right T) h0 k n)) := by
  set a := C.lift i y
  set b := C.lift j y
  have ha : torusPoint T a = T.exteriorRetraction y := by
    rw [← (C.path i y).target, C.path_inner i hi y hyi]
    simp [a]
  have hb : torusPoint T b = T.exteriorRetraction y := by
    rw [← (C.path j y).target, C.path_inner j hj y hyj]
    simp [b]
  obtain ⟨k, n, h1, h2⟩ := (torusPoint_eq_iff T).1 (ha.trans hb.symm)
  refine ⟨k, n, h1, h2, ?_⟩
  -- the second path, translated, runs back to the base point
  set e : ℝ × ℝ := ((k : ℝ), (n : ℝ))
  have he : torusPoint T e = x₀ := by
    rw [← h0, show e = (0, 0) + ((k : ℝ), (n : ℝ)) by ext <;> simp [e],
      FundamentalGroup.plane_apply_add_int (torusPoint_add_one_left T)
        (torusPoint_add_one_right T)]
  have hpj : C.path j y =
      FundamentalGroup.planePath (continuous_torusPoint T)
        (FundamentalGroup.planeSegment (0, 0) b) h0 hb := by
    ext t
    rw [C.path_inner j hj y hyj]
    refine congrArg (fun p => (torusPoint T p : Y)) ?_
    ext <;> simp [b]
  have hpi : (C.path i y).symm =
      FundamentalGroup.planePath (continuous_torusPoint T)
        (FundamentalGroup.planeSegment b e) hb he := by
    ext t
    show (C.path i y (σ t) : Y) = _
    rw [C.path_inner i hi y hyi]
    refine (congrArg Subtype.val ((torusPoint_eq_iff T).2 ⟨k, n, ?_, ?_⟩) : _)
    · simp [h1, a, b, e, unitInterval.coe_symm_eq]
      ring
    · simp [h2, a, b, e, unitInterval.coe_symm_eq]
      ring
  rw [loop, hpj, hpi, ← FundamentalGroup.planePath_trans]
  refine congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ?_)
  rw [show FundamentalGroup.gridLoop (continuous_torusPoint T) (torusPoint_add_one_left T)
      (torusPoint_add_one_right T) h0 k n = FundamentalGroup.planePath (continuous_torusPoint T)
        (FundamentalGroup.planeSegment (0, 0) e) h0 he by
    ext t
    rw [FundamentalGroup.gridLoop_apply]
    simp [e]]
  exact FundamentalGroup.planePath_homotopic _ _ _ _ _

/-- The loop of two sets is locally constant on their common part. -/
theorem eventually_loop_eq (i j : Fin C.size) {y : K.complement} (hi : (y : Y) ∈ C.set i)
    (hj : (y : Y) ∈ C.set j) : ∀ᶠ z in 𝓝 y, C.loop i j z = C.loop i j y := by
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : LocallyPathConnectedSpace ↥K.complement := K.complement.isOpen.locallyPathConnectedSpace
  have hW : IsOpen ((Subtype.val : K.complement → Y) ⁻¹' (C.set i ∩ C.set j)) :=
    ((C.isOpen_set i).inter (C.isOpen_set j)).preimage continuous_subtype_val
  filter_upwards [(hW.pathComponentIn y).mem_nhds (mem_pathComponentIn_self ⟨hi, hj⟩)] with z hz
  obtain ⟨δ, hδ⟩ := hz
  have ei := C.path_coherent i y z δ fun t => (hδ t).1
  have ej := C.path_coherent j y z δ fun t => (hδ t).2
  rw [loop, loop]
  refine congrArg FundamentalGroup.fromPath ?_
  rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.mk_symm,
    ← Path.Homotopic.Quotient.eq.2 ei, ← Path.Homotopic.Quotient.eq.2 ej,
    ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
    Path.Homotopic.Quotient.trans_assoc]
  congr 1
  rw [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.refl_trans]

end FrameCover

/-- The data of one set of a frame cover at a point of the region outside the tube of radius
`1 / 2`. -/
theorem exists_framePiece [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [ConnectedSpace Y]
    (T : Knot.Tube K) (x₀ : T.exterior) (h0 : torusPoint T (0, 0) = x₀) (y : Y)
    (hy : ∀ s w, T 0 (s, w) = y → 1 / 2 ≤ ‖w‖) :
    ∃ (b : Bool) (U : Set Y) (l : Y → ℝ × ℝ)
      (P : ∀ z : K.complement, Path x₀ (T.exteriorRetraction z)),
      IsOpen U ∧ y ∈ U ∧ U ⊆ K.complement ∧
      (b → ∀ z ∈ U, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℝ) ∞ l z) ∧
      (b → ∀ z ∈ U, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        T 0 (-(2 * Real.pi * (l z).2),
          (ρ : ℂ) * Complex.exp (2 * Real.pi * (l z).1 * Complex.I)) = z) ∧
      (b = false → ∀ s w, ‖w‖ ≤ 4 / 5 → T 0 (s, w) ∉ U) ∧
      (∀ (a c : K.complement) (δ : Path a c), (∀ t, (δ t : Y) ∈ U) →
        ((P a).trans (δ.map T.exteriorRetraction.continuous)).Homotopic (P c)) ∧
      (b → ∀ z : K.complement, (z : Y) ∈ U →
        ∀ t : I, P z t = torusPoint T ((t : ℝ) • l z)) := by
  classical
  have : LocallyPathConnectedSpace Y :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
  have : PathConnectedSpace Y := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  have hKpc : PathConnectedSpace ↥K.complement := by
    have h := T.isPathConnected_compl_range 0
    rw [← Knot.Tube.coe_complement_knot K] at h
    exact isPathConnected_iff_pathConnectedSpace.1 h
  have : PathConnectedSpace ↥T.exterior :=
    Function.Surjective.pathConnectedSpace
      (fun y => ⟨T.exteriorInclusion y, T.exteriorRetraction_exteriorInclusion y⟩)
      T.exteriorRetraction.continuous
  let P₀ : ∀ z : K.complement, Path x₀ (T.exteriorRetraction z) :=
    fun z => PathConnectedSpace.somePath x₀ (T.exteriorRetraction z)
  have hcore : y ∈ K.complement := (K.mem_complement y).2 fun i s h => by
    have h1 := hy s 0 (by rw [T.core]; exact (Subsingleton.elim i 0 ▸ h))
    rw [norm_zero] at h1
    linarith
  by_cases hin : ∃ p : ℝ × ℂ, T 0 p = y ∧ ‖p.2‖ < 9 / 10
  · -- an inner set
    obtain ⟨⟨s₀, w₀⟩, hp, hw⟩ := hin
    have hw₀ : w₀ ≠ 0 := fun h => by
      have := hy s₀ w₀ hp
      rw [h, norm_zero] at this
      linarith
    obtain ⟨V, A, hV, hwV, hV0, hA, hAarg, -⟩ := Complex.exists_contDiffOn_arg_branch hw₀
    let B : Set (ℝ × ℂ) := Ioo (s₀ - Real.pi) (s₀ + Real.pi) ×ˢ (V ∩ Metric.ball 0 1)
    have hB : IsOpen B := isOpen_Ioo.prod (hV.inter Metric.isOpen_ball)
    have hinj : InjOn (T 0) B := by
      rintro ⟨s, w⟩ hs ⟨s', w'⟩ hs' h
      obtain ⟨-, rfl, k, hk⟩ := T.injective h
      have h2 : |(k : ℝ)| < 1 := by
        have h3 : |s - s'| < 2 * Real.pi :=
          abs_lt.2 ⟨by linarith [hs.1.1, hs'.1.2], by linarith [hs.1.2, hs'.1.1]⟩
        rw [hk, abs_mul, abs_of_pos Real.two_pi_pos] at h3
        exact (mul_lt_iff_lt_one_left Real.two_pi_pos).1 h3
      have h4 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
      rw [h4, Int.cast_zero, zero_mul, sub_eq_zero] at hk
      rw [hk]
    set κ : Y → ℝ × ℂ := Function.invFunOn (T 0) B
    have hκ : ∀ q ∈ B, κ (T 0 q) = q := fun q hq => hinj.leftInvOn_invFunOn hq
    set l : Y → ℝ × ℝ := fun z => (A (κ z).2 / (2 * Real.pi), -(κ z).1 / (2 * Real.pi))
    have hsm : ∀ z ∈ T 0 '' B, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ κ z := by
      rintro _ ⟨q, hq, rfl⟩
      have hT : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (T 0) := by
        have h := T.contMDiff 0
        rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      have hTi : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q) := by
        have h := T.mfderiv_injective 0 q
        rwa [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
      have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
        simp [Complex.finrank_real_complex]
      set D : (ℝ × ℂ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T 0) q
      obtain ⟨g, hgq, hg, hge⟩ := Manifold.exists_contMDiffAt_rightInverse (n := ∞) (by simp)
        (hT q) ⟨hTi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
          (f := (D : (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))) hfin).1 hTi⟩
      refine hg.congr_of_eventuallyEq ?_
      filter_upwards [hge, hg.continuousAt.preimage_mem_nhds (hB.mem_nhds (hgq.symm ▸ hq))]
        with z hz hzB
      conv_lhs => rw [← hz]
      exact hκ _ hzB
    have hlift : ∀ z ∈ T 0 '' B, ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
        T 0 (-(2 * Real.pi * (l z).2),
          (ρ : ℂ) * Complex.exp (2 * Real.pi * (l z).1 * Complex.I)) = z := by
      rintro _ ⟨⟨s, w⟩, hq, rfl⟩
      refine ⟨‖w‖, norm_pos_iff.2 (hV0 w hq.2.1), by simpa using hq.2.2, ?_⟩
      simp only [l, hκ _ hq]
      obtain ⟨k, hk⟩ := hAarg w hq.2.1
      congr 2
      · field_simp
      · have e : (2 * Real.pi * ((A w / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) =
            (Complex.arg w : ℂ) * Complex.I + k * (2 * Real.pi * Complex.I) := by
          rw [show A w = Complex.arg w + 2 * Real.pi * k by linarith]
          push_cast
          field_simp
        rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one,
          Complex.norm_mul_exp_arg_mul_I]
    -- the retracted point on the torus
    have hr : ∀ z : K.complement, (z : Y) ∈ T 0 '' B →
        T.exteriorRetraction z = torusPoint T (l z) := by
      intro z hz
      obtain ⟨ρ, hρ, hρ1, he⟩ := hlift z hz
      refine Subtype.ext ?_
      show T.shrink 1 (z : Y) = _
      conv_lhs => rw [← he]
      rw [T.shrink_apply]
      refine congrArg (T 0) (Prod.ext rfl ?_)
      have hn : ‖(ρ : ℂ) * Complex.exp (2 * Real.pi * (l z).1 * Complex.I)‖ = ρ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ.le,
          show (2 * Real.pi * (l z).1 * Complex.I : ℂ) =
            ((2 * Real.pi * (l z).1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      show (max _ (1 : ℝ) / _) • _ = _
      rw [hn, max_eq_right hρ1.le, Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        one_div, inv_mul_cancel₀ hρ.ne', Complex.ofReal_one, one_mul]
    let P : ∀ z : K.complement, Path x₀ (T.exteriorRetraction z) := fun z =>
      if hz : (z : Y) ∈ T 0 '' B then
        FundamentalGroup.planePath (continuous_torusPoint T)
          (FundamentalGroup.planeSegment (0, 0) (l z)) h0 (hr z hz).symm
      else P₀ z
    refine ⟨true, T 0 '' B, l, P, T.isOpenMap 0 _ hB, ⟨(s₀, w₀), ?_, hp⟩, ?_, fun _ z hz => ?_,
      fun _ => hlift, fun h => absurd h (by simp), fun a c δ hδ => ?_, fun _ z hz t => ?_⟩
    · exact ⟨⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩, hwV,
        mem_ball_zero_iff.2 (lt_trans hw (by norm_num))⟩
    · rintro _ ⟨⟨s, w⟩, hq, rfl⟩
      exact T.mem_complement 0 s (hV0 w hq.2.1)
    · obtain ⟨q, hq, rfl⟩ := hz
      have hAκ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℝ) ∞
          (fun q : ℝ × ℂ => (A q.2 / (2 * Real.pi), -q.1 / (2 * Real.pi))) (κ (T 0 q)) := by
        rw [hκ q hq, contMDiffAt_iff_contDiffAt]
        exact (((hA.contDiffAt (hV.mem_nhds hq.2.1)).comp q contDiffAt_snd).div_const _).prodMk
          (contDiffAt_fst.neg.div_const _)
      exact hAκ.comp _ (hsm _ ⟨q, hq, rfl⟩)
    · have ha : (a : Y) ∈ T 0 '' B := δ.source ▸ hδ 0
      have hc : (c : Y) ∈ T 0 '' B := δ.target ▸ hδ 1
      have hlc : Continuous fun t => l (δ t : Y) := by
        refine continuous_iff_continuousAt.2 fun t => ?_
        have h1 : ContinuousAt l (δ t : Y) := by
          obtain ⟨q, hq, hqe⟩ := hδ t
          have h2 : ContinuousAt (fun q : ℝ × ℂ => (A q.2 / (2 * Real.pi), -q.1 / (2 * Real.pi)))
              (κ (δ t : Y)) := by
            rw [← hqe, hκ q hq]
            exact ((((hA.contDiffAt (hV.mem_nhds hq.2.1)).continuousAt.comp
              continuousAt_snd).div_const _).prodMk (continuousAt_fst.neg.div_const _))
          exact h2.comp (hsm _ (hδ t)).continuousAt
        exact ContinuousAt.comp (g := l) (f := fun t => (δ t : Y)) h1
          (continuous_subtype_val.comp δ.continuous).continuousAt
      let d : Path (l (a : Y)) (l (c : Y)) :=
        ⟨⟨fun t => l (δ t : Y), hlc⟩, by simp, by simp⟩
      have e : δ.map T.exteriorRetraction.continuous = FundamentalGroup.planePath
          (continuous_torusPoint T) d (hr a ha).symm (hr c hc).symm := by
        ext t
        exact congrArg Subtype.val (hr (δ t) (hδ t))
      simp only [P, dif_pos ha, dif_pos hc]
      rw [e, ← FundamentalGroup.planePath_trans]
      exact FundamentalGroup.planePath_homotopic _ _ _ _ _
    · simp only [P, dif_pos hz]
      show torusPoint T ((0, 0) + (t : ℝ) • (l z - (0, 0))) = _
      congr 1
      ext <;> simp
  · -- an outer set
    let J : Set Y := T 0 '' (univ ×ˢ Metric.closedBall (0 : ℂ) (4 / 5))
    have hJ : IsClosed J := (T.isCompact_image_closedBall 0 _).isClosed
    have hyJ : y ∉ J := by
      rintro ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩
      exact hin ⟨(s, w), he, lt_of_le_of_lt (mem_closedBall_zero_iff.1 hw) (by norm_num)⟩
    have hN : (Subtype.val : K.complement → Y) ⁻¹' Jᶜ ∈ 𝓝 (⟨y, hcore⟩ : K.complement) :=
      (hJ.isOpen_compl.preimage continuous_subtype_val).mem_nhds hyJ
    have : LocallyPathConnectedSpace ↥K.complement :=
      K.complement.isOpen.locallyPathConnectedSpace
    obtain ⟨U', hU', hyU', hU'N, hU'p, hU's⟩ := SemilocallySimplyConnected.exists_isOpen_isPathConnected
      (ChartedSpace.semilocallySimplyConnected (EuclideanSpace ℝ (Fin 3)) ↥K.complement) hN
    let y' : K.complement := ⟨y, hcore⟩
    let P : ∀ z : K.complement, Path x₀ (T.exteriorRetraction z) := fun z =>
      if hz : z ∈ U' then
        (P₀ y').trans (((hU'p.joinedIn y' hyU' z hz).somePath).map T.exteriorRetraction.continuous)
      else P₀ z
    refine ⟨false, Subtype.val '' U', fun _ => 0, P,
      K.complement.isOpen.isOpenMap_subtype_val _ hU', ⟨y', hyU', rfl⟩,
      image_subset_iff.2 fun z _ => z.2, by simp, by simp, fun _ s w hw => ?_,
      fun a c δ hδ => ?_, by simp⟩
    · rintro ⟨z, hz, he⟩
      exact hU'N hz (he ▸ ⟨(s, w), ⟨mem_univ _, mem_closedBall_zero_iff.2 hw⟩, rfl⟩)
    · have hmem : ∀ t, δ t ∈ U' := fun t => by
        obtain ⟨z, hz, he⟩ := hδ t
        exact Subtype.val_injective he ▸ hz
      have ha : a ∈ U' := δ.source ▸ hmem 0
      have hc : c ∈ U' := δ.target ▸ hmem 1
      simp only [P, dif_pos ha, dif_pos hc]
      set pa := (hU'p.joinedIn y' hyU' a ha)
      set pc := (hU'p.joinedIn y' hyU' c hc)
      rw [← Path.Homotopic.Quotient.eq, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans]
      exact congrArg _ (Path.Homotopic.Quotient.eq.2 ((hU's _ _
        (Path.trans_mem pa.somePath_mem hmem) pc.somePath_mem).map T.exteriorRetraction))

/-- Frame covers exist. -/
theorem nonempty_frameCover [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [ConnectedSpace Y]
    (T : Knot.Tube K) (x₀ : T.exterior) (h0 : torusPoint T (0, 0) = x₀) :
    Nonempty (FrameCover T x₀) := by
  classical
  let R : Set Y := (T 0 '' (univ ×ˢ Metric.ball (0 : ℂ) (1 / 2)))ᶜ
  have hR : IsClosed R := (T.isOpenMap 0 _ (isOpen_univ.prod Metric.isOpen_ball)).isClosed_compl
  have hmem : ∀ {y}, y ∈ R ↔ ∀ s w, T 0 (s, w) = y → 1 / 2 ≤ ‖w‖ := fun {y} => by
    refine ⟨fun h s w he => not_lt.1 fun hw => h ⟨(s, w), ⟨trivial, mem_ball_zero_iff.2 hw⟩, he⟩,
      ?_⟩
    rintro h ⟨⟨s, w⟩, ⟨-, hw⟩, he⟩
    exact not_lt.2 (h s w he) (mem_ball_zero_iff.1 hw)
  choose b U l P hU hyU hUc hl hlift hout hcoh hinner using
    fun y : R => exists_framePiece T x₀ h0 y (hmem.1 y.2)
  obtain ⟨S, hS⟩ := hR.isCompact.elim_finite_subcover U hU
    fun y hy => mem_iUnion.2 ⟨⟨y, hy⟩, hyU _⟩
  let e : Fin S.card ≃ S := S.equivFin.symm
  obtain ⟨φ, hφ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (𝓡 3) hR (fun k => U (e k))
    (fun k => hU _) fun y hy => by
      obtain ⟨z, hz, hyz⟩ := mem_iUnion₂.1 (hS hy)
      exact mem_iUnion.2 ⟨e.symm ⟨z, hz⟩, by simpa using hyz⟩
  exact ⟨{
    size := S.card
    set := fun k => U (e k)
    isOpen_set := fun k => hU _
    subset_complement := fun k => hUc _
    weight := fun k => φ k
    contMDiff_weight := fun k => (φ k).contMDiff
    weight_nonneg := fun k y => φ.nonneg k y
    tsupport_subset := hφ
    sum_weight := fun y hy => by
      rw [← finsum_eq_sum_of_fintype]
      exact φ.sum_eq_one (hmem.2 hy)
    inner := fun k => b (e k)
    lift := fun k => l (e k)
    contMDiffAt_lift := fun k => hl _
    apply_lift := fun k => hlift _
    weight_eq_zero := fun k hk s w hw =>
      image_eq_zero_of_notMem_tsupport fun h => hout _ hk s w hw (hφ k h)
    path := fun k => P (e k)
    path_coherent := fun k => hcoh _
    path_inner := fun k => hinner _ }⟩

end

end Gauge
