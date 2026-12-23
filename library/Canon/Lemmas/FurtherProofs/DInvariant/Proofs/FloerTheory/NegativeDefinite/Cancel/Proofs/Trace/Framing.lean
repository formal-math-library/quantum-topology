import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Twist
import Canon.Lemmas.FloerTheory.NegativeDefinite.SpinC.Square.CirclePeriod
import Canon.Lemmas.Knot.ExteriorRetraction
import Canon.Lemmas.Knot.TubeScale
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.SpinC.Square.Cylinder
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Third.Count

/-!
# The framings of the twists

In a rational homology sphere there is a number `a` such that the tube twisted `n` times has the
rational framing `a - n` at every radius.  So for `n < a` the framings are positive, and for
`n ≠ a` the surgery along the twisted tube is a rational homology sphere.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.exists_twistFraming`: the framings.
* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.isRationalHomologySphere_of_twist`:
  the surgeries. -/

open scoped Manifold ContDiff

open Set Function AddSubgroup FurtherProofs.DInvariant.AddSubgroup Manifold3
  FurtherProofs.DInvariant.Manifold3 AlgebraicTopology SingularCochain SingularSimplex

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open _root_.FloerTheory.NegativeDefinite _root_.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A closed cochain of the complement has the same value on two loops of the tube joined by a
family of such loops. -/
theorem map_tubeLoop_eq {A : Type} [AddCommGroup A]
    {φ : singularCochain ↥K.complement A 1} (hφ : φ ∈ oneCocycles ↥K.complement A)
    (θ : C(ℝ × ℝ, ℝ)) (W : C(ℝ × ℝ, ℂ)) (hW : ∀ p, W p ≠ 0)
    (hper : ∀ s, T 0 (θ (s, 0), W (s, 0)) = T 0 (θ (s, 1), W (s, 1)))
    {y y' : ↥K.complement} (l : Path y y) (l' : Path y' y')
    (hl : ∀ t : unitInterval, (l t : M) = T 0 (θ (0, t), W (0, t)))
    (hl' : ∀ t : unitInterval, (l' t : M) = T 0 (θ (1, t), W (1, t))) :
    φ (ofPath l) = φ (ofPath l') := by
  let G : C(ℝ × ℝ, ↥K.complement) := ⟨fun p => ⟨T 0 (θ p, W p), T.mem_complement 0 _ (hW p)⟩,
    Continuous.subtype_mk ((T.contMDiff 0).continuous.comp
      (θ.continuous.prodMk W.continuous)) _⟩
  rw [← seg_eq_ofPath G ((0 : ℝ), (0 : ℝ)) (0, 1) l fun t => Subtype.ext (by simp [G, hl]),
    ← seg_eq_ofPath G ((1 : ℝ), (0 : ℝ)) (1, 1) l' fun t => Subtype.ext (by simp [G, hl'])]
  exact TraceSquare.map_seg_eq_of_homotopy hφ G fun s _ => Subtype.ext (hper s)

omit [IsManifold (𝓡 3) ∞ M] in
/-- The value of a closed cochain of the complement on the loops of the twisted tube, of radius
`ρ`, is that on the loops of the tube. -/
theorem map_twistLoop_eq {φ : singularCochain ↥K.complement ℚ 1}
    (hφ : φ ∈ oneCocycles ↥K.complement ℚ) (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ) {y : ↥K.complement}
    (l m : Path y y)
    (hl : ∀ t : unitInterval, (l t : M) = twist T n 0 (2 * Real.pi * t, (ρ : ℂ)))
    (hm : ∀ t : unitInterval, (m t : M) =
      twist T n 0 (0, (ρ : ℂ) * Complex.exp (-(2 * Real.pi * t) * Complex.I))) :
    φ (ofPath l) = φ (ofPath (T.torusLoop 0 n 1)) ∧
      φ (ofPath m) = φ (ofPath (T.torusLoop 0 (-1) 0)) := by
  have hv : ∀ s : ℝ, 0 < (1 - (clampI s : ℝ)) * ρ + clampI s := fun s => by
    rcases eq_or_lt_of_le (clampI s).2.1 with h | h
    · rw [← h]; simpa using hρ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (unitInterval.one_minus_nonneg _) hρ.le) h
  have hc : Continuous fun p : ℝ × ℝ => (clampI p.1 : ℝ) :=
    continuous_subtype_val.comp (clampI.continuous.comp continuous_fst)
  have h0 : lateAngle 0 = 0 := lateAngle_of_abs_le (by norm_num)
  have h2π : lateAngle (2 * Real.pi) = 2 * Real.pi := by
    have := lateAngle_add_two_pi 0
    rwa [zero_add, h0, zero_add] at this
  have hrad : Continuous fun p : ℝ × ℝ => (((1 - (clampI p.1 : ℝ)) * ρ + clampI p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((continuous_const.sub hc).mul continuous_const).add hc)
  have hlate : Continuous fun p : ℝ × ℝ => lateAngle (2 * Real.pi * p.2) :=
    contDiff_lateAngle.continuous.comp (continuous_const.mul continuous_snd)
  constructor
  · refine map_tubeLoop_eq (T := T) hφ ⟨fun p => 2 * Real.pi * p.2, continuous_const.mul continuous_snd⟩
      ⟨fun p => (((1 - (clampI p.1 : ℝ)) * ρ + clampI p.1 : ℝ) : ℂ) *
        Complex.exp ((((1 - (clampI p.1 : ℝ)) * (n * lateAngle (2 * Real.pi * p.2)) +
          clampI p.1 * (n * (2 * Real.pi * p.2)) : ℝ) : ℂ) * Complex.I),
        hrad.mul ((Complex.continuous_ofReal.comp (((continuous_const.sub hc).mul
          (continuous_const.mul hlate)).add (hc.mul (continuous_const.mul
            (continuous_const.mul continuous_snd))))).mul continuous_const).cexp⟩
      (fun p => mul_ne_zero (Complex.ofReal_ne_zero.2 (hv _).ne') (Complex.exp_ne_zero _))
      (fun s => ?_) l _ (fun t => ?_) fun t => ?_
    · show T 0 (2 * Real.pi * 0, _ * Complex.exp _) = T 0 (2 * Real.pi * 1, _ * Complex.exp _)
      simp only [mul_zero, mul_one, h0, h2π, add_zero, Complex.ofReal_zero, zero_mul,
        Complex.exp_zero]
      rw [← sub_add_cancel (1 : ℝ) (clampI s : ℝ), add_sub_cancel_right, ← add_mul,
        sub_add_cancel, one_mul, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
      push_cast
      rw [Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simpa using (T.periodic 0 0 _).symm
    · rw [hl]
      show T 0 (2 * Real.pi * t, Complex.exp _ * (ρ : ℂ)) = _
      simp [clampI_zero, mul_comm (ρ : ℂ)]
    · rw [T.coe_torusLoop]
      simp [clampI_one, mul_assoc]
  · refine map_tubeLoop_eq (T := T) hφ (ContinuousMap.const _ 0)
      ⟨fun p => (((1 - (clampI p.1 : ℝ)) * ρ + clampI p.1 : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * p.2) * Complex.I),
        hrad.mul ((((continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd))).neg).mul
          continuous_const).cexp⟩
      (fun p => mul_ne_zero (Complex.ofReal_ne_zero.2 (hv _).ne') (Complex.exp_ne_zero _))
      (fun s => ?_) m _ (fun t => ?_) fun t => ?_
    · show T 0 (0, _ * Complex.exp _) = T 0 (0, _ * Complex.exp _)
      congr 3
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      push_cast
      ring
    · rw [hm, twist_apply_of_abs_le T n 0 (by norm_num)]
      simp [clampI_zero]
    · rw [T.coe_torusLoop]
      simp [clampI_one]

/-- **The framings of the twists.**  There is a number `a` such that a closed rational cochain of
the complement has, on the parallel of radius `ρ` of the tube twisted `n` times, `a - n` times
its value on the clockwise meridian of that radius. -/
theorem exists_twistFraming {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsRationalHomologySphere (𝓡 3) M) (hT : T.PreservesOrientation oM) :
    ∃ a : ℚ, ∀ (n : ℤ) (ρ : ℝ), 0 < ρ → ∀ φ ∈ oneCocycles ↥K.complement ℚ,
      ∀ (y : ↥K.complement) (l m : Path y y),
        (∀ t : unitInterval, (l t : M) = twist T n 0 (2 * Real.pi * t, (ρ : ℂ))) →
        (∀ t : unitInterval, (m t : M) =
          twist T n 0 (0, (ρ : ℂ) * Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
        φ (ofPath l) = (a - n) * φ (ofPath m) := by
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  have eM : firstHomologyOrder M = (zmultiples (torusClass T 1 0)).index :=
    T.firstHomologyOrder_eq_index hT (T.torusLoop 0 1 0) fun t => by
      rw [T.coe_torusLoop]
      simp
  have hk : (zmultiples (torusClass T 1 0)).index ≠ 0 := by
    rw [← eM, firstHomologyOrder]
    exact Nat.card_ne_zero.2 ⟨⟨0⟩, hM.2.2.2.2.2⟩
  obtain ⟨j, hj⟩ := mem_zmultiples_iff.1
    (nsmul_index_mem (zmultiples (torusClass T 1 0)) (torusClass T 0 1))
  set k := (zmultiples (torusClass T 1 0)).index
  have hk' : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hk
  refine ⟨-(j : ℚ) / k, fun n ρ hρ φ hφ y l m hl hm => ?_⟩
  obtain ⟨el, em⟩ := map_twistLoop_eq hφ n hρ l m hl hm
  let f : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℚ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight (loopHom (T.basePoint 0) ⟨φ, hφ⟩)))
  have hf : ∀ p q : ℤ, f (torusClass T p q) = φ (ofPath (T.torusLoop 0 p q)) := fun p q =>
    loopHom_apply _ ⟨φ, hφ⟩ _
  have hadd : ∀ p q : ℤ, torusClass T p q = p • torusClass T 1 0 + q • torusClass T 0 1 :=
    fun p q => by
      rw [torusClass, T.fromPath_torusLoop 0 p q, map_mul, map_zpow, map_zpow, ofMul_mul,
        ofMul_zpow, ofMul_zpow]
  have hrel : (k : ℚ) * f (torusClass T 0 1) = j * f (torusClass T 1 0) := by
    simpa using (congrArg f hj).symm
  rw [el, em, ← hf, ← hf, hadd n, hadd (-1), map_add, map_add, map_zsmul, map_zsmul, map_zsmul,
    map_zsmul]
  simp only [zsmul_eq_mul, Int.cast_one, Int.cast_neg, Int.cast_zero, zero_mul, one_mul, add_zero,
    neg_mul]
  field_simp
  linear_combination hrel

omit [IsManifold (𝓡 3) ∞ M] in
/-- A framing is read in the exterior of any radius of the twisted tube. -/
theorem apply_longitude_eq_of_twist {a : ℚ} {n : ℤ} {ρ : ℝ}
    (ha : ∀ φ ∈ oneCocycles ↥K.complement ℚ, ∀ (y : ↥K.complement) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = twist T n 0 (2 * Real.pi * t, (ρ : ℂ))) →
      (∀ t : unitInterval, (m t : M) =
        twist T n 0 (0, (ρ : ℂ) * Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      φ (ofPath l) = a * φ (ofPath m))
    (hρ : ρ ≠ 0) {g : singularCochain ↥((twist T n).scale ρ hρ).exterior ℚ 1}
    (hg : g ∈ oneCocycles ↥((twist T n).scale ρ hρ).exterior ℚ)
    {y : ↥((twist T n).scale ρ hρ).exterior} (l m : Path y y)
    (hl : ∀ t : unitInterval, (l t : M) = (twist T n).scale ρ hρ 0 (2 * Real.pi * t, 1))
    (hm : ∀ t : unitInterval, (m t : M) =
      (twist T n).scale ρ hρ 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) :
    g (ofPath l) = a * g (ofPath m) := by
  let T' := (twist T n).scale ρ hρ
  have hc : g ∈ singularCocyclesB ℚ ↥T'.exterior ℚ 1 := by rwa [singularCocycles_one_eq]
  have hφ : singularCochainMap ℚ ℚ 1 T'.exteriorRetraction g ∈ oneCocycles ↥K.complement ℚ :=
    TraceSquare.mem_oneCocycles_comap (R := ℚ) (Z := univ) T'.exteriorRetraction
      (fun _ => mem_univ _) fun σ _ => congrFun (mem_singularCocycles_iff.1 hc) σ
  have hback : ∀ p : Path y y, singularCochainMap ℚ ℚ 1 T'.exteriorRetraction g
      (ofPath (p.map T'.exteriorInclusion.continuous)) = g (ofPath p) := fun p => by
    rw [singularCochainMap_apply]
    exact congrArg g (ext_toMap fun t => by
      show T'.exteriorRetraction (T'.exteriorInclusion (toMap (ofPath p) t)) = _
      exact T'.exteriorRetraction_exteriorInclusion _)
  rw [← hback l, ← hback m]
  refine ha _ hφ _ _ _ (fun t => ?_) fun t => ?_
  · exact (hl t).trans (by simp [Knot.Tube.scale_apply])
  · exact (hm t).trans (by simp [Knot.Tube.scale_apply])

/-- **The surgeries.**  When the framing of a twisted tube is not zero, the surgery along it is a
rational homology sphere. -/
theorem isRationalHomologySphere_of_twist {oM : Manifold.Orientation (𝓡 3) M} [CompactSpace M]
    (hM : IsRationalHomologySphere (𝓡 3) M) (hT : T.PreservesOrientation oM) {a : ℚ} {n : ℤ}
    (ha : ∀ φ ∈ oneCocycles ↥K.complement ℚ, ∀ (y : ↥K.complement) (l m : Path y y),
      (∀ t : unitInterval, (l t : M) = twist T n 0 (2 * Real.pi * t, ((1 : ℝ) : ℂ))) →
      (∀ t : unitInterval, (m t : M) =
        twist T n 0 (0, ((1 : ℝ) : ℂ) * Complex.exp (-(2 * Real.pi * t) * Complex.I))) →
      φ (ofPath l) = a * φ (ofPath m))
    (h0 : a ≠ 0) {N : Type} [TopologicalSpace N] [CompactSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
    {oN : Manifold.Orientation (𝓡 3) N}
    (hN : IsOrientedDehnSurgery oM (twist T n) (fun _ => 0) (fun _ => 1) oN) :
    IsRationalHomologySphere (𝓡 3) N := by
  have := hM.2.2.2.2.1
  have := ChartedSpace.pathConnectedSpace_of_modelWithCorners (𝓡 3) M
  have := hN.1
  have := hN.pathConnectedSpace
  have : PathConnectedSpace K.complement :=
    isPathConnected_iff_pathConnectedSpace.1 (isPathConnected_complement_of_tube T)
  set T' := twist T n
  have : Infinite
      (Additive (Abelianization (FundamentalGroup K.complement (T'.basePoint 0)))) := by
    let h : K.complement ≃ₜ ↥(Set.range (K 0))ᶜ :=
      Homeomorph.setCongr (Knot.Tube.coe_complement_knot K)
    have := T'.infinite_abelianization_compl_range hM oM 0 (h (T'.basePoint 0))
    exact Additive.toMul.infinite_iff.2 ((MulEquiv.abelianizationCongr (MulEquiv.ofBijective
      (FundamentalGroup.map (h : C(K.complement, ↥(Set.range (K 0))ᶜ)) (T'.basePoint 0))
      (FundamentalGroup.map_homeomorph_bijective h _))).toEquiv.infinite_iff.2 this)
  have eM : firstHomologyOrder M = (zmultiples (torusClass T' 1 0)).index :=
    T'.firstHomologyOrder_eq_index (preservesOrientation_twist hT n) (T'.torusLoop 0 1 0)
      fun t => by
        rw [T'.coe_torusLoop]
        simp
  have eN : firstHomologyOrder N = (zmultiples (torusClass T' 0 1)).index :=
    hN.firstHomologyOrder_eq_index (T'.torusLoop 0 0 1) fun t => T'.coe_torusLoop 0 0 1 t
  have hm0 : (zmultiples (torusClass T' 1 0)).index ≠ 0 := by
    rw [← eM, firstHomologyOrder]
    exact Nat.card_ne_zero.2 ⟨⟨0⟩, hM.2.2.2.2.2⟩
  obtain ⟨π, hπ, hfin, hπm⟩ := exists_addMonoidHom_int hm0
  let f : Additive (FundamentalGroup K.complement (T'.basePoint 0)) →+ ℚ :=
    ((Int.castAddHom ℚ).comp π).comp (MonoidHom.toAdditive Abelianization.of)
  have hval : ∀ p q : ℤ, homCochain (T'.basePoint 0) f (ofPath (T'.torusLoop 0 p q)) =
      (π (torusClass T' p q) : ℚ) := fun p q =>
    (homCochain_ofPath _ f _).trans (conjValue_loop _ f _)
  have key := ha _ (homCochain_mem_oneCocycles _ f) _ (T'.torusLoop 0 0 1) (T'.torusLoop 0 (-1) 0)
    (fun t => by rw [T'.coe_torusLoop]; simp [T'])
    fun t => by rw [T'.coe_torusLoop]; simp [T', neg_mul]
  have hneg : torusClass T' (-1) 0 = -torusClass T' 1 0 := by
    rw [torusClass, T'.fromPath_torusLoop 0 (-1) 0, zpow_zero, mul_one, zpow_neg_one, map_inv,
      ofMul_inv]
  rw [hval, hval, hneg, map_neg, Int.cast_neg] at key
  have hπl : π (torusClass T' 0 1) ≠ 0 := fun h => by
    rw [h, Int.cast_zero, eq_comm, mul_eq_zero, neg_eq_zero, Int.cast_eq_zero] at key
    exact key.elim h0 hπm
  refine ⟨finrank_euclideanSpace_fin, inferInstance, inferInstance, inferInstance,
    inferInstance, Nat.finite_of_card_ne_zero ?_⟩
  show firstHomologyOrder N ≠ 0
  rw [eN, index_zmultiples_of_finite_ker hπ hπl]
  exact Nat.mul_ne_zero Nat.card_pos.ne' (Int.natAbs_ne_zero.2 hπl)

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
