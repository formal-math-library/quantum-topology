/-
A group of isometries of the plane with finite area is geometrically finite on the line.
-/
import Canon.Lemmas.Kleinian.FiniteArea.CompactCusps
import Canon.Lemmas.Kleinian.GeometricallyFinite.BoundedParabolic
import Canon.Lemmas.Kleinian.Gluing.ShortCurves
import Canon.Lemmas.Kleinian.Uniformisation.JordanSphere

/-!
# Geometric finiteness on the completed line

A discrete subgroup of `SL(2, ℝ)` with a set of finite area meeting all orbits is, as a group of
transformations of the sphere, geometrically finite on the completed real line: a ray to a
boundary point is near the orbit of `i` arbitrarily far out, and then the point is radial, or it
stays in one horodisc, and then the point is the centre of a cusp.

## Main results

* `Kleinian.FiniteArea.isGeometricallyFiniteOn_realCircle`: the statement.
-/

open Matrix Filter Topology UpperHalfPlane MeasureTheory Set
open Hyperbolic (moebiusAtInfinity moebiusAtInfinity_mul moebiusAtInfinity_inv_apply)
open Kleinian.Gluing (complexify planeToSpace)
open Kleinian.Uniformisation (realCircle coe_mem_realCircle infty_mem_realCircle)
open scoped MatrixGroups OnePoint

noncomputable section

namespace Kleinian.FiniteArea

/-- The entries of a complexified matrix. -/
theorem complexify_apply (g : SL(2, ℝ)) (i j : Fin 2) : complexify g i j = (g i j : ℂ) :=
  rfl

/-- Real matrices preserve the completed line. -/
theorem mapsTo_realCircle (g : SL(2, ℝ)) :
    MapsTo (moebiusAtInfinity (complexify g)) realCircle realCircle := by
  intro x hx
  induction x using OnePoint.rec with
  | infty =>
    rw [moebiusAtInfinity, toGL_smul_infty]
    split_ifs
    · exact infty_mem_realCircle
    · rw [coe_mem_realCircle, complexify_apply, complexify_apply, ← Complex.ofReal_div,
        Complex.ofReal_im]
  | coe z =>
    rw [coe_mem_realCircle] at hx
    rw [moebiusAtInfinity, toGL_smul_coe]
    split_ifs
    · exact infty_mem_realCircle
    · rw [show z = ((z.re : ℝ) : ℂ) from Complex.ext rfl (by simpa using hx), coe_mem_realCircle]
      simp only [complexify_apply, ← Complex.ofReal_mul, ← Complex.ofReal_add,
        ← Complex.ofReal_div, Complex.ofReal_im]

/-- Every point of the completed line is the image of `0` under a real matrix. -/
theorem exists_apply_zero_eq {y : OnePoint ℂ} (hy : y ∈ realCircle) :
    ∃ g : SL(2, ℝ), moebiusAtInfinity (complexify g) ((0 : ℂ) : OnePoint ℂ) = y := by
  induction y using OnePoint.rec with
  | infty =>
    refine ⟨slHalfTurn, ?_⟩
    rw [moebiusAtInfinity, toGL_smul_coe]
    simp [show slHalfTurn.val = !![0, -1; 1, 0] from rfl]
  | coe z =>
    refine ⟨slTranslation z.re, ?_⟩
    rw [coe_mem_realCircle] at hy
    rw [moebiusAtInfinity, toGL_smul_coe]
    simp [complexify_apply, val_slTranslation]
    exact Complex.ext (by simp) (by simp [hy])

/-- The translations of a chart by even integers are in the group. -/
theorem HasUnitTranslation.two_mul_int_mem {Γ : Subgroup SL(2, ℝ)} (h : HasUnitTranslation Γ)
    (n : ℤ) : slTranslation (2 * n) ∈ Γ := by
  have hadd : ∀ a b : ℝ, slTranslation (a + b) = slTranslation a * slTranslation b := fun a b => by
    refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_slTranslation, Matrix.mul_apply, add_comm]
  have e : ∀ k : ℤ, slTranslation (2 * k) = slTranslation 2 ^ k := fun k => by
    have h0 : slTranslation (2 * ((0 : ℤ) : ℝ)) = 1 := by
      refine sl_ext ?_ ?_ ?_ ?_ <;> simp [val_slTranslation]
    induction k with
    | zero => rw [h0, zpow_zero]
    | succ i ih => rw [_root_.zpow_add_one, ← ih, ← hadd]; push_cast; ring_nf
    | pred i ih =>
      rw [_root_.zpow_sub_one, ← ih, eq_mul_inv_iff_mul_eq, ← hadd]
      push_cast
      ring_nf
  exact e n ▸ Subgroup.zpow_mem Γ h.two_mem n

/-- The centre of the cusp of a chart is bounded parabolic on the completed line. -/
theorem IsCuspChart.isBoundedParabolicPoint {Γ : Subgroup SL(2, ℝ)} {g : SL(2, ℝ)}
    (h : IsCuspChart Γ g) :
    IsBoundedParabolicPoint (Γ.map complexify) realCircle
      (moebiusAtInfinity (complexify g) ∞) := by
  have hfix : ∀ b : ℝ, moebiusAtInfinity (complexify (g * slTranslation b * g⁻¹))
      (moebiusAtInfinity (complexify g) ∞) = moebiusAtInfinity (complexify g) ∞ := fun b => by
    rw [← moebiusAtInfinity_mul, ← map_mul, inv_mul_cancel_right, map_mul, moebiusAtInfinity_mul,
      (moebiusAtInfinity_infty_iff (complexify (slTranslation b))).2
        (by simp [complexify_apply, val_slTranslation])]
  refine ⟨⟨complexify (g * slTranslation 2 * g⁻¹),
    Subgroup.mem_map_of_mem _ (mem_inCoords.1 h.two_mem), ?_, hfix 2⟩,
    moebiusAtInfinity (complexify g) '' ((fun r : ℝ => ((r : ℂ) : OnePoint ℂ)) '' Icc 0 2),
    (isCompact_Icc.image (OnePoint.continuous_coe.comp Complex.continuous_ofReal)).image
      (OnePoint.continuous_gl_smul _), ?_, ?_⟩
  · rw [← isParabolic_conj_iff' (complexify g), ← map_inv, ← map_mul, ← map_mul,
      show g⁻¹ * (g * slTranslation 2 * g⁻¹) * g = slTranslation 2 by group,
      Matrix.isParabolic_iff_of_upperTriangular (by simp [complexify_apply, val_slTranslation])]
    simp [complexify_apply, val_slTranslation]
  · rintro ⟨_, ⟨r, -, rfl⟩, he⟩
    exact OnePoint.coe_ne_infty _
      (MulAction.injective (SpecialLinearGroup.toGL (complexify g)) he)
  · intro y hy hne
    obtain ⟨r, hr⟩ : ∃ r : ℝ,
        moebiusAtInfinity (complexify g⁻¹) y = ((r : ℂ) : OnePoint ℂ) := by
      have hmem := mapsTo_realCircle g⁻¹ hy
      generalize hw : moebiusAtInfinity (complexify g⁻¹) y = w at hmem
      induction w using OnePoint.rec with
      | infty =>
        refine absurd ?_ hne
        rw [← hw, ← moebiusAtInfinity_mul, ← map_mul, mul_inv_cancel, map_one,
          Hyperbolic.moebiusAtInfinity_one]
      | coe z =>
        rw [coe_mem_realCircle] at hmem
        exact ⟨z.re, congrArg _ (Complex.ext (by simp) (by simp [hmem]))⟩
    set n := ⌊r / 2⌋
    refine ⟨complexify (g * slTranslation (2 * ((-n : ℤ) : ℝ)) * g⁻¹),
      Subgroup.mem_map_of_mem _ (mem_inCoords.1 (h.two_mul_int_mem (-n))), hfix _,
      _, ⟨r - 2 * n, ⟨?_, ?_⟩, rfl⟩, ?_⟩
    · linarith [Int.floor_le (r / 2)]
    · linarith [Int.lt_floor_add_one (r / 2)]
    · rw [map_mul, map_mul, moebiusAtInfinity_mul, moebiusAtInfinity_mul, hr]
      congr 1
      rw [moebiusAtInfinity, toGL_smul_coe]
      simp [complexify_apply, val_slTranslation]
      ring

/-- **Finite area gives geometric finiteness on the completed line.** -/
theorem isGeometricallyFiniteOn_realCircle (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] {D : Set ℍ}
    (hD : MeasurableSet D) (hfin : volume D ≠ ⊤) (hmeet : ∀ z, ∃ γ ∈ Γ, γ • z ∈ D) :
    ∃ X ⊆ realCircle, IsGeometricallyFiniteOn (Γ.map complexify) realCircle X := by
  obtain ⟨T, hT, hTall⟩ := exists_finset_isCuspChart Γ hD hfin hmeet
  refine ⟨(fun g => moebiusAtInfinity (complexify g) ∞) '' (T : Set SL(2, ℝ)), ?_,
    T.finite_toSet.image _, ?_, ?_⟩
  · rintro _ ⟨g, -, rfl⟩
    exact mapsTo_realCircle g infty_mem_realCircle
  · rintro _ ⟨g, hg, rfl⟩
    exact (hT g hg).isBoundedParabolicPoint
  intro y hy
  obtain ⟨g, rfl⟩ := exists_apply_zero_eq hy
  obtain ⟨C, hC⟩ := exists_dist_le_or_mem_horodisc Γ hD hfin hmeet
  by_cases hnear : ∀ ε > 0, ∃ t, 0 < t ∧ t < ε ∧
      ∃ γ ∈ Γ, dist (γ • I) (g • imAxis (Real.log t)) ≤ C
  · refine Or.inl (isRadialPoint_of_dist_axis (C := C) fun ε hε => ?_)
    obtain ⟨t, ht, htε, γ, hγ, hd⟩ := hnear ε hε
    refine ⟨t, ht, htε, complexify γ, Subgroup.mem_map_of_mem _ hγ, ?_⟩
    have hbase : Hyperbolic.UpperHalfSpace.basePoint = planeToSpace I :=
      Hyperbolic.UpperHalfSpace.ext (by simp [Gluing.planeToSpace_z, Hyperbolic.UpperHalfSpace.basePoint_z])
        (by simp [Gluing.planeToSpace_t, Hyperbolic.UpperHalfSpace.basePoint_t])
    have hax : Hyperbolic.UpperHalfSpace.mk 0 t ht = planeToSpace (imAxis (Real.log t)) :=
      Hyperbolic.UpperHalfSpace.ext (by simp [Gluing.planeToSpace_z])
        (by simp [Gluing.planeToSpace_t, Real.exp_log ht])
    rwa [hbase, hax, Gluing.smul_planeToSpace, Gluing.smul_planeToSpace,
      Gluing.dist_planeToSpace]
  push Not at hnear
  obtain ⟨ε, hε, hfar⟩ := hnear
  set s₀ := Real.log ε
  have hcusp : ∀ s < s₀, ∃ h, IsCuspChart Γ h ∧ g • imAxis s ∈ horodisc h := by
    intro s hs
    refine (hC _).resolve_left fun ⟨γ, hγ, hd⟩ => ?_
    have := hfar (Real.exp s) (Real.exp_pos s)
      ((Real.exp_lt_exp.2 hs).trans_eq (Real.exp_log hε)) γ hγ
    rw [Real.log_exp] at this
    linarith
  obtain ⟨h, hh, hhs⟩ := hcusp (s₀ - 1) (by linarith)
  have hopen : ∀ k : SL(2, ℝ), IsOpen {s : ℝ | g • imAxis s ∈ horodisc k} := fun k =>
    isOpen_lt continuous_const (UpperHalfPlane.continuous_im.comp
      ((continuous_const_smul _).comp ((continuous_const_smul g).comp
        isometry_imAxis.continuous)))
  -- the ray stays in one horodisc
  have hsub : Iio s₀ ⊆ {s : ℝ | g • imAxis s ∈ horodisc h} := by
    refine isPreconnected_Iio.subset_left_of_subset_union (hopen h)
      (isOpen_biUnion (s := {k | IsCuspChart Γ k ∧ (h⁻¹ * k) 1 0 ≠ 0}) fun k _ => hopen k)
      ?_ (fun s hs => ?_) ⟨s₀ - 1, show s₀ - 1 < s₀ by linarith, hhs⟩
    · refine Set.disjoint_left.2 fun s hs hs' => ?_
      obtain ⟨k, ⟨hk, hk'⟩, hsk⟩ := mem_iUnion₂.1 hs'
      exact hk' (hh.apply_one_zero_eq_zero hk hs hsk)
    · obtain ⟨k, hk, hsk⟩ := hcusp s hs
      by_cases hc : (h⁻¹ * k) 1 0 = 0
      · exact Or.inl (show g • imAxis s ∈ horodisc h by rw [hh.horodisc_eq hk hc]; exact hsk)
      · exact Or.inr (mem_iUnion₂.2 ⟨k, ⟨hk, hc⟩, hsk⟩)
  set m := h⁻¹ * g
  have h11 : m 1 1 = 0 := by
    by_contra hne
    have hpos : 0 < 2 * m 1 1 ^ 2 := by positivity
    obtain ⟨s, hs1, hs2⟩ := ((eventually_lt_atBot s₀).and
      (Real.tendsto_exp_atBot.eventually (eventually_lt_nhds hpos))).exists
    have hmem : 2 < (h⁻¹ • g • imAxis s).im := hsub hs1
    rw [← mul_smul, im_smul_sl, re_imAxis, im_imAxis, mul_zero, zero_add,
      lt_div_iff₀ (by positivity)] at hmem
    nlinarith [sq_nonneg (m 1 0 * Real.exp s)]
  have hctr : moebiusAtInfinity (complexify g) ((0 : ℂ) : OnePoint ℂ) =
      moebiusAtInfinity (complexify h) ∞ := by
    have : moebiusAtInfinity (complexify m) ((0 : ℂ) : OnePoint ℂ) = ∞ := by
      rw [moebiusAtInfinity, toGL_smul_coe]
      simp [complexify_apply, h11]
    rw [← this, ← moebiusAtInfinity_mul, ← map_mul, mul_inv_cancel_left]
  obtain ⟨k, hk, γ, hγ, hc⟩ := hTall h hh
  refine Or.inr ⟨_, ⟨k, hk, rfl⟩, complexify γ, Subgroup.mem_map_of_mem _ hγ, ?_⟩
  rw [hctr, ← moebiusAtInfinity_mul, ← map_mul]
  have := (moebiusAtInfinity_infty_iff (complexify ((γ * k)⁻¹ * h))).2
    (by rw [complexify_apply, hc, Complex.ofReal_zero])
  conv_lhs => rw [← this]
  rw [← moebiusAtInfinity_mul, ← map_mul, mul_inv_cancel_left]

end Kleinian.FiniteArea
