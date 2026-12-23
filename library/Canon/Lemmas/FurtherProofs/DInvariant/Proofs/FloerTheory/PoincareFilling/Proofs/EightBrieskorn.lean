import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.PoincareFilling.Proofs.EightCoordinates

/-!
# The link of the resolution is `Σ(2, 3, 5)`

The map `(x, y, z) ↦ (i x, y, z)` of the resolution, scaled to the unit sphere, is a bijection of
the link with the Brieskorn manifold, and on every piece it is positive.

## Main results

* `FurtherProofs.DInvariant.Manifold3.EightResolution.Stage.eq_of_val_eq`: off the spheres a point
  is given by `(x, y, z)`.
*
  `FurtherProofs.DInvariant.Manifold3.EightResolution.Resolution.exists_diffeomorph_of_isBrieskornManifold`:
  the diffeomorphism. -/

open scoped Manifold ContDiff Topology

open Module Set Filter Function Complex

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

open FurtherProofs.DInvariant

namespace EightResolution

open _root_.Manifold3.EightResolution

/-- The line followed by three-space, by bases. -/
theorem prod_line_standard (hn : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4) :
    _root_.Orientation.prod
      (((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (_root_.Orientation.reindex ℝ (EuclideanSpace ℝ (Fin 3))
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)).symm)
        (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.orientation) =
      ((((Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
        finSumFinEquiv).reindex (finCongr hn.symm)).orientation := by
  rw [← Basis.orientation_reindex, _root_.Orientation.prod_basis_orientation]
  refine congrArg Basis.orientation (Basis.eq_of_apply_eq fun k => ?_)
  obtain ⟨l, rfl⟩ :=
    (_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 3))).surjective k
  have key : finSumFinEquiv.symm ((finCongr hn.symm).symm
      (_root_.Orientation.finSumFinrankEquiv ℝ ℝ (EuclideanSpace ℝ (Fin 3)) l) : Fin (1 + 3)) =
      Sum.map (Fin.cast (finrank_self ℝ)) (Fin.cast finrank_euclideanSpace_fin) l := by
    rw [Equiv.symm_apply_eq]
    ext
    rcases l with a | a
    · have := a.isLt
      simp [_root_.Orientation.finSumFinrankEquiv, finSumFinEquiv] at this ⊢
      omega
    · simp [_root_.Orientation.finSumFinrankEquiv, finSumFinEquiv]
  simp only [Basis.reindex_apply, Equiv.symm_apply_apply, key]
  rcases l with a | a <;> simp

/-- The orientation of `(c, θ)`-space is the standard one. -/
theorem sectionOrientation_eq_euclidean :
    sectionOrientation = Manifold.Orientation.euclidean 3 := by
  rcases Manifold.Orientation.eq_euclidean_or_eq_neg sectionOrientation with h | h
  · exact h
  exfalso
  have hpos : (Manifold.lineOrientation.prod (Manifold.Orientation.euclidean 3)).PreservesAt
      Plane.orientation (planeParam 0) (0 : ℝ × EuclideanSpace ℝ (Fin 3)) := by
    refine Manifold.Orientation.PreservesAt.of_comp_left (g := Plane.coe) (Plane.preserves_coe _) ?_
      ((Plane.contMDiff_coe _).mdifferentiableAt (by simp))
      ((contMDiff_planeParam 0 _).mdifferentiableAt (by simp))
    have hn : finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 3)) = 4 := by simp [Module.finrank_prod]
    have hn' : finrank ℝ (ℂ × ℂ) = 4 := by simp [Module.finrank_prod, Complex.finrank_real_complex]
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn'
      ((((Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
        finSumFinEquiv) : Basis (Fin 4) ℝ (ℝ × EuclideanSpace ℝ (Fin 3)))
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map coordinates.symm.toLinearEquiv) ?_ rfl ?_
    · exact prod_line_standard hn
    · have hsum : ∀ i : Fin 4, (finSumFinEquiv (m := 1) (n := 3)).symm i =
          (![Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inr 2] : Fin 4 → Fin 1 ⊕ Fin 3) i := fun i => by
        rw [Equiv.symm_apply_eq]
        fin_cases i <;> rfl
      rw [show (Plane.coe ∘ planeParam 0) = endParam 0 from rfl,
        (hasMFDerivAt_endParam 0 _).mfderiv]
      have key : (0 : ℝ) < ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.map
          coordinates.symm.toLinearEquiv).det fun i => endParamDeriv 0 0
            ((((Basis.singleton (Fin 1) ℝ).prod (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis).reindex
              finSumFinEquiv) i) := by
        rw [Basis.det_apply, Matrix.det_succ_row_zero]
        simp [Fin.sum_univ_succ, Matrix.det_fin_three, Basis.toMatrix_apply, Fin.succAbove,
          endParamDeriv, logCoord_apply, planeCoord_apply, coordinates_apply, hsum]
      exact key
  have h1 := preserves_endParam 0 (0 : ℝ × EuclideanSpace ℝ (Fin 3))
  rw [h, Manifold.Orientation.prod_neg] at h1
  exact hpos.not_neg (Manifold.Orientation.preservesAt_neg_left_iff.1 h1)

/-- The angle and the plane coordinate. -/
def angleCoord : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℂ :=
  (EuclideanSpace.proj (2 : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).prod planeCoord

/-- The angle and the plane coordinate are a positive chart. -/
theorem preservesAt_angleCoord (v : EuclideanSpace ℝ (Fin 3)) :
    sectionOrientation.PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) angleCoord v := by
  rw [sectionOrientation_eq_euclidean]
  refine Manifold.Orientation.preservesAt_of_basis_det_pos finrank_euclideanSpace_fin
    finrank_real_prod_complex (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis realComplexBasis
    (Basis.orientation_reindex _ _).symm stdOrientationRealComplex_eq ?_
  have key : (0 : ℝ) <
      realComplexBasis.det fun i => angleCoord ((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis i) := by
    rw [Basis.det_apply, Matrix.det_fin_three]
    simp [Basis.toMatrix_apply, angleCoord, planeCoord_apply, realComplexBasis_repr_zero,
      realComplexBasis_repr_one, realComplexBasis_repr_two]
  rw [mfderiv_eq_fderiv, angleCoord.fderiv]
  exact key

/-- Two numbers with equal coprime powers, one of them not zero, agree. -/
theorem eq_of_pow_eq_of_coprime {a b : ℂ} {m n : ℕ} (ha : a ≠ 0) (hmn : Nat.Coprime m n)
    (hm : a ^ m = b ^ m) (hn : a ^ n = b ^ n) : a = b := by
  have h1 : (b / a) ^ m = 1 := by rw [div_pow, ← hm, div_self (pow_ne_zero _ ha)]
  have h2 : (b / a) ^ n = 1 := by rw [div_pow, ← hn, div_self (pow_ne_zero _ ha)]
  have h := pow_gcd_eq_one.2 ⟨h1, h2⟩
  rw [hmn, pow_one, div_eq_one_iff_eq ha] at h
  exact h.symm

/-- At the last lengths `x`, `y`, `z` vanish on an axis point in the order of the arms. -/
theorem Stage.val_axis (S : Stage) (hS : S.m = bound) (i j : Fin 3) (b : ℂ) :
    S.val (S.arm i (0, b)) j = (![![0, -b ^ 5, b ^ 3], ![b ^ 5, 0, b ^ 2],
      ![b ^ 3, b ^ 2, 0]] : Fin 3 → Fin 3 → ℂ) i j := by
  rw [S.val_arm, hS]
  fin_cases i <;> fin_cases j <;>
    simp [transverse, unit, order, fstExp, sndExp, weight, bound] <;> ring

/-- **Off the spheres a point is given by its values.** -/
theorem Stage.eq_of_val_eq (S : Stage) (hS : S.m = bound) {x x' : S.carrier} (hx : 0 < S.rho x)
    (hx' : 0 < S.rho x') (h : S.val x = S.val x') : x = x' := by
  have hfree : ∀ p ∈ centralFree, ∀ j, S.val (S.freePoint p) j ≠ 0 := fun p hp j => by
    rw [Stage.freePoint, S.val_free]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hp.1) (pow_ne_zero _ hp.2.1))
      (pow_ne_zero _ (sub_ne_zero.2 hp.2.2))
  have haxis : ∀ i b, S.val (S.arm i (0, b)) i = 0 := fun i b => by
    rw [S.val_axis hS]
    fin_cases i <;> rfl
  rcases (Stage.rho_pos_iff hS).1 hx with ⟨p, hp, rfl⟩ | ⟨i, b, hb, rfl⟩ <;>
    rcases (Stage.rho_pos_iff hS).1 hx' with ⟨p', hp', rfl⟩ | ⟨i', b', hb', rfl⟩
  · refine congrArg S.freePoint ?_
    obtain ⟨s, t⟩ := p
    obtain ⟨s', t'⟩ := p'
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [Stage.freePoint, S.val_free, weight, order, Matrix.cons_val] at h0 h1 h2
    have hx0 : s' ^ 15 * t' ^ 8 * (t' - 1) ^ 10 ≠ 0 := mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ hp'.1) (pow_ne_zero _ hp'.2.1))
      (pow_ne_zero _ (sub_ne_zero.2 hp'.2.2))
    -- `y³ t = x² (t - 1)` finds `t` and `x s (t - 1) = y z` finds `s`
    have ht : t = t' := by
      have e : (s ^ 10 * t ^ 5 * (t - 1) ^ 7) ^ 3 * t =
          (s ^ 15 * t ^ 8 * (t - 1) ^ 10) ^ 2 * (t - 1) := by ring
      rw [h0, h1] at e
      refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ :
        s' ^ 30 * t' ^ 15 * (t' - 1) ^ 20 * (t - t') = 0)).resolve_left (mul_ne_zero
          (mul_ne_zero (pow_ne_zero _ hp'.1) (pow_ne_zero _ hp'.2.1))
          (pow_ne_zero _ (sub_ne_zero.2 hp'.2.2))))
      linear_combination (-1 : ℂ) * e
    subst ht
    have hs : s = s' := by
      have e : s ^ 15 * t ^ 8 * (t - 1) ^ 10 * (s * (t - 1)) =
          (s ^ 10 * t ^ 5 * (t - 1) ^ 7) * (s ^ 6 * t ^ 3 * (t - 1) ^ 4) := by ring
      rw [h0, h1, h2] at e
      exact mul_right_cancel₀ (sub_ne_zero.2 hp'.2.2) (mul_left_cancel₀ hx0 (e.trans (by ring)))
    rw [hs]
  · exact absurd ((congrFun h i').trans (haxis i' b')) (hfree p hp i')
  · exact absurd ((congrFun h i).symm.trans (haxis i b)) (hfree p' hp' i)
  · have hi := (congrFun h i).symm.trans (haxis i b)
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    simp only [S.val_axis hS] at hi h0 h1 h2
    have hii : i' = i := by fin_cases i <;> fin_cases i' <;> simp [hb'] at hi ⊢
    subst hii
    refine congrArg (fun b => S.arm i' (0, b)) ?_
    fin_cases i' <;> simp at h0 h1 h2
    · exact eq_of_pow_eq_of_coprime hb (by norm_num : Nat.Coprime 5 3) h1 h2
    · exact eq_of_pow_eq_of_coprime hb (by norm_num : Nat.Coprime 5 2) h0 h2
    · exact eq_of_pow_eq_of_coprime hb (by norm_num : Nat.Coprime 3 2) h0 h1

/-- The flow is the weighted scaling of the coordinates. -/
theorem Stage.surfaceCoord_val_flow (S : Stage) (u : ℝ) (x : S.carrier) :
    surfaceCoord (S.val (S.flow u x)) =
      weightScale (brieskornWeight ![2, 3, 5]) (u : ℂ) (surfaceCoord (S.val x)) := by
  rw [brieskornWeight_two_three_five]
  ext j
  fin_cases j <;> simp [surfaceCoord, S.val_flow, weight, Complex.ofReal_exp]
  ring

namespace Resolution

open _root_.Manifold3.EightResolution.Resolution

variable (T : Resolution)

/-- The coordinates of a point of the link are on the surface. -/
theorem surfaceCoord_mem (x : T.Link) :
    surfaceCoord (T.stage.val x.1) ∈ surfaceCone ![2, 3, 5] := by
  obtain ⟨z, rfl⟩ := T.surjective_param x
  change surfaceCoord (T.stage.val (T.stage.project (T.piece (pieceIndex z) (0, z)))) ∈ _
  rw [Stage.project, Stage.surfaceCoord_val_flow, T.surfaceCoord_val_piece]
  exact weightScale_mem_surfaceCone _ (pieceFamily_mem (inPiece_pieceIndex z).2)

/-- **The link is `Σ(2, 3, 5)`, with its orientation.** -/
theorem exists_diffeomorph_of_isBrieskornManifold {P : Type} [TopologicalSpace P] [T2Space P]
    [ConnectedSpace P] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) P] [IsManifold (𝓡 3) ∞ P]
    {o : Manifold.Orientation (𝓡 3) P} (hP : IsBrieskornManifold ![2, 3, 5] P o) :
    ∃ Φ : T.Link ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ P, T.linkOrientation.Preserves o Φ := by
  obtain ⟨hp1, F, hF, hrange, hor⟩ := hP
  have hp : ∀ i, 0 < (![2, 3, 5] : Fin 3 → ℕ) i := hp1
  let f : T.Link → P := fun x => brieskornLift ![2, 3, 5] F (surfaceCoord (T.stage.val x.1))
  let g : Option (Fin 3) → ℝ × ℂ → P := fun k y =>
    brieskornLift ![2, 3, 5] F (pieceFamily k y)
  have heq : ∀ z : slab, f (T.param z) = g (pieceIndex z) (angleCoord z.1) := fun z => by
    change brieskornLift ![2, 3, 5] F (surfaceCoord (T.stage.val (T.stage.flow _ _))) = _
    rw [Stage.surfaceCoord_val_flow, T.surfaceCoord_val_piece, brieskornLift,
      weightNormalize_weightScale (brieskornWeight_pos hp) _
        (pieceFamily_mem (inPiece_pieceIndex z).2).1]
    rfl
  have hcomp : ∀ z : slab, ContMDiffAt (𝓡 3) (𝓡 3) ∞ (f ∘ T.param) z ∧
      slabOrientation.PreservesAt o (f ∘ T.param) z := fun z => by
    set k := pieceIndex z
    have hz : angleCoord z.1 ∈ familyDomain k := (inPiece_pieceIndex z).2
    have hg := contMDiffAt_brieskornLift hp hrange hF (isOpen_familyDomain k)
      (fun y _ => (contDiff_pieceFamily k).contDiffAt) (fun y hy => pieceFamily_mem hy) hz
    have hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ angleCoord := angleCoord.contMDiff
    have hval : ContMDiff (𝓡 3) (𝓡 3) ∞ (Subtype.val : slab → EuclideanSpace ℝ (Fin 3)) :=
      contMDiff_subtype_val
    have hev : f ∘ T.param =ᶠ[𝓝 z] g k ∘ (angleCoord ∘ Subtype.val) := by
      filter_upwards [eventually_pieceIndex_eq z] with w hw
      simp only [comp_apply, heq, hw, k]
    refine ⟨(hg.comp z ((hα.comp hval) z)).congr_of_eventuallyEq hev,
      Manifold.Orientation.PreservesAt.congr_of_eventuallyEq ?_ hev.symm⟩
    exact Manifold.Orientation.PreservesAt.comp (preservesAt_pieceFamily hF hrange hor hz)
      (Manifold.Orientation.PreservesAt.comp (preservesAt_angleCoord z.1)
        (Manifold.Orientation.preserves_comap sectionOrientation Subtype.val _ _ z)
        ((hα _).mdifferentiableAt (by simp)) ((hval z).mdifferentiableAt (by simp)))
      (hg.mdifferentiableAt (by simp)) (((hα.comp hval) z).mdifferentiableAt (by simp))
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ f := fun x => by
    obtain ⟨z, rfl⟩ := T.surjective_param x
    obtain ⟨A, hA, -⟩ := (hcomp z).2
    exact Manifold.isLocalDiffeomorphAt_of_comp_right (T.isLocalDiffeomorph_param z)
      (Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun w => (hcomp w).1)
        ((funext hA : ⇑A = _) ▸ A.bijective))
  have hinj : Injective f := by
    intro x x' h
    obtain ⟨r, hr⟩ := (brieskornLift_eq_iff hp hrange (T.surfaceCoord_mem x)
      (T.surfaceCoord_mem x')).1 h
    rw [← Stage.surfaceCoord_val_flow] at hr
    have hv : T.stage.val x'.1 = T.stage.val (T.stage.flow r x.1) := by
      funext j
      have := congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v j) hr
      fin_cases j <;> simpa [surfaceCoord] using this
    have hρ : T.stage.rho (T.stage.flow r x.1) = T.stage.rho x'.1 := by
      simp only [Stage.rho, hv]
    have h1 := hρ
    rw [Stage.rho_flow, x.2, x'.2, mul_one, Real.exp_eq_one_iff] at h1
    have hr0 : r = 0 := by linarith
    rw [hr0, T.stage.flow_zero] at hv
    exact Subtype.ext (T.stage.eq_of_val_eq T.m_eq (by rw [x.2]; exact one_pos)
      (by rw [x'.2]; exact one_pos) hv.symm)
  have hsurj : Surjective f := by
    have hclopen : IsClopen (range f) :=
      ⟨(isCompact_range hloc.contMDiff.continuous).isClosed, hloc.isOpen_range⟩
    exact range_eq_univ.1 (hclopen.eq_univ (range_nonempty f))
  refine ⟨hloc.diffeomorphOfBijective ⟨hinj, hsurj⟩, fun x => ?_⟩
  obtain ⟨z, rfl⟩ := T.surjective_param x
  change T.linkOrientation.PreservesAt o f (T.param z)
  exact Manifold.Orientation.PreservesAt.of_comp_right (T.preserves_param z) (hcomp z).2
    ((hloc _).contMDiffAt.mdifferentiableAt (by simp))
    ((T.isLocalDiffeomorph_param z).contMDiffAt.mdifferentiableAt (by simp))

end Resolution

end EightResolution

end FurtherProofs.DInvariant.Manifold3

end
