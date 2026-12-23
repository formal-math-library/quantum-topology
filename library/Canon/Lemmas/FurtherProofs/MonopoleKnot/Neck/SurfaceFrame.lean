/-
The frame of the product of a closed surface and a circle.
-/
import Canon.Lemmas.Manifold.CircleExp
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.ImmersedSurface
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.StandardField
import Canon.Lemmas.Surface.SmoothClassification

/-!
# The frame of the product of a closed surface and a circle

An oriented three-manifold which is the product of a closed surface of genus `g` and a circle has a
positive frame in which the direction of the circle is a parallel unit field.  The degree of the
opposite field against the projection to the circle is `g - 1`, and against the maps that factor
through the surface it is zero.

## Main results

* `FurtherProofs.MonopoleKnot.exists_parallel_frame`: the statement.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix
open Set Manifold Manifold.FrameHodge MeasureTheory SeibergWitten Function Surface

noncomputable section

namespace FurtherProofs.MonopoleKnot

open PropertyP (IsCircleMap)
open StandardField

/-- The differential of the restriction of a map of space to the standard surface. -/
theorem mfderiv_comp_standard_val {g : ℕ} {Φ : EuclideanSpace ℝ (Fin 3) → Fin 3 → ℝ}
    (hΦ : ContDiff ℝ ∞ Φ) (p : standard g) (v : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) (fun p : standard g => Φ p) p v =
      fderiv ℝ Φ p (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p v) := by
  rw [← mfderiv_eq_fderiv]
  exact DFunLike.congr_fun (mfderiv_comp p (hΦ.contMDiff.mdifferentiableAt (by simp))
    ((contMDiff_standard_val g).mdifferentiableAt (by simp))) v

/-- The differential of the coordinates of the standard surface. -/
theorem mfderiv_coordinates {g : ℕ} (p : standard g) (v : TangentSpace (𝓡 2) p) :
    mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) (fun p : standard g => EuclideanSpace.equiv (Fin 3) ℝ p) p v =
      EuclideanSpace.equiv (Fin 3) ℝ
        (mfderiv (𝓡 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) Subtype.val p v) :=
  (mfderiv_comp_standard_val (EuclideanSpace.equiv (Fin 3) ℝ).contDiff p v).trans (by
    rw [ContinuousLinearEquiv.fderiv]
    rfl)

/-- The coordinates of the standard surface and its unit normals. -/
theorem exists_isUnitNormal_standard (g : ℕ) : ∃ m : standard g → Fin 3 → ℝ,
    IsUnitNormal (fun p : standard g => EuclideanSpace.equiv (Fin 3) ℝ p) m ∧
      ∀ p, m p ⬝ᵥ tangentField g p = 0 := by
  let D : standard g → Fin 3 → ℝ := fun p k =>
    fderiv ℝ (StandardModel.defect g) p (EuclideanSpace.single k 1)
  have hD : ContMDiff (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ) ∞ D := contMDiff_pi_space.2 fun k =>
    (((contDiff_defect g).fderiv_right (m := ∞) (by simp)).clm_apply
      contDiff_const).contMDiff.comp (contMDiff_standard_val g)
  have hDv : ∀ (p : standard g) (v : EuclideanSpace ℝ (Fin 3)),
      D p ⬝ᵥ EuclideanSpace.equiv (Fin 3) ℝ v = fderiv ℝ (StandardModel.defect g) p v :=
    fun p v => by
      have h : v = ∑ k, v k • EuclideanSpace.single k (1 : ℝ) := by
        ext l
        fin_cases l <;> simp [Fin.sum_univ_three]
      conv_rhs => rw [h]
      rw [map_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [map_smul, smul_eq_mul, mul_comm]; rfl
  have hD0 : ∀ p, 0 < D p ⬝ᵥ D p := fun p =>
    lt_of_le_of_ne (by simpa using dotProduct_self_star_nonneg (D p)) fun h0 =>
      StandardModel.fderiv_defect_ne_zero p.2 (ContinuousLinearMap.ext fun v => by
        rw [← hDv, dotProduct_self_eq_zero.1 h0.symm, zero_dotProduct]
        rfl)
  have hX := mfderiv_coordinates (g := g)
  refine ⟨fun p => (√(D p ⬝ᵥ D p))⁻¹ • D p, ⟨?_, ?_, fun p => ?_, fun p v => ?_, fun p => ?_⟩,
    fun p => ?_⟩
  · exact (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.contMDiff.comp (contMDiff_standard_val g)
  · intro p
    have h1 : ContDiffAt ℝ ∞ (fun s => (√s)⁻¹) (D p ⬝ᵥ D p) :=
      (Real.contDiffAt_sqrt (hD0 p).ne').inv (Real.sqrt_pos.2 (hD0 p)).ne'
    have h2 : ContMDiffAt (𝓡 2) 𝓘(ℝ) ∞ (fun y => (√(D y ⬝ᵥ D y))⁻¹) p :=
      h1.comp_contMDiffAt (f := fun y => D y ⬝ᵥ D y) (contMDiff_dotProduct hD hD p)
    exact h2.smul (hD p)
  · simp [Real.mul_self_sqrt (hD0 p).le, ← mul_assoc, ← mul_inv, (hD0 p).ne']
  · rw [hX]
    exact (smul_dotProduct _ (D p) _).trans ((congrArg (_ • ·) ((hDv p _).trans
      (fderiv_defect_mfderiv_standard_val g p v))).trans (smul_zero _))
  · exact fun v v' h => injective_mfderiv_standard_val g p
      ((EuclideanSpace.equiv (Fin 3) ℝ).injective ((hX p v).symm.trans (h.trans (hX p v'))))
  · obtain ⟨R, hR, hRg, -⟩ := exists_profile_eq g none
    rw [smul_dotProduct, smul_eq_zero]
    right
    have h2 : D p 2 = 2 * (p : EuclideanSpace ℝ (Fin 3)) 2 := by
      have h3 : ∀ q, fderiv ℝ R q (0, 0) = 0 := fun q => map_zero _
      simp [D, fderiv_defect_eq hR hRg, h3]
    simp only [dotProduct, Fin.sum_univ_three, h2, tangentField, Matrix.cons_val, mul_zero]
    ring

/-- The frame for the standard surface. -/
theorem exists_parallel_frame_standard {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ} {η : Y → ℂ} {f : standard g × ℝ → Y}
    (hη : IsCircleMap η) (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f)
    (hper : ∀ p t, f (p, t + 1) = f (p, t)) (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) :
    ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (N : Y → ℍ[ℝ]),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      IsParallelUnit he N ∧ (∀ x k, angularForm (𝓡 3) η x (fun _ => e k x) = -imCoord k (N x)) ∧
      IsTuraevClass.degree o he η (fieldOf e N) = g - 1 ∧
      ∀ θ : Y → ℂ, IsCircleMap θ → (∀ p t, θ (f (p, t)) = θ (f (p, 0))) →
        IsTuraevClass.degree o he θ (fieldOf e N) = 0 := by
  obtain ⟨P, hP, hPf⟩ := exists_projection hf hper hbij
  have hs : Surjective f := fun y => let ⟨q, _, hq⟩ := hbij.surjOn (mem_univ y); ⟨q, hq⟩
  have : PathConnectedSpace (standard g) :=
    isPathConnected_iff_pathConnectedSpace.1 (StandardModel.isPathConnected_carrier g)
  have : ConnectedSpace Y := hs.connectedSpace hf.contMDiff.continuous
  obtain ⟨m, hm, hmV⟩ := exists_isUnitNormal_standard g
  obtain ⟨m', hm', e, he, ho, hN, hang, hcoeff⟩ := hm.exists_positive_frame o hη hf hηf hs hP hPf
  have hn : IsUnitNormal (fun p : standard g => EuclideanSpace.equiv (Fin 3) ℝ p) m' := by
    rcases hm' with rfl | rfl
    exacts [hm, hm.neg]
  have hV : ∀ p, m' p ⬝ᵥ tangentField g p = 0 := by
    rcases hm' with rfl | rfl
    exacts [hmV, fun p => by rw [Pi.neg_apply, neg_dotProduct, hmV, neg_zero]]
  choose R hR hRg hR0 using exists_profile_eq g
  let c : Option (Fin g) × Bool → ℝ := fun i =>
    4 * R i.1 ((circlePoint g i : EuclideanSpace ℝ (Fin 3)) 0,
      (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 1)
  have hz : ∀ i, (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 0 = circleCentre g i.1 ∧
      (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 = circleRadius g i.1 ^ 2 ∧
      (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 2 = 0 := fun i => by
    have h1 : (cond i.2 1 (-1) : ℝ) ^ 2 = 1 := by cases i.2 <;> simp
    simp [circlePoint, mul_pow, h1]
  have hc : ∀ i, circleIndex i.1 * c i < 0 := fun i => by
    have h1 := hR0 i.1 _ _ (show ((circlePoint g i : EuclideanSpace ℝ (Fin 3)) 0 -
      circleCentre g i.1) ^ 2 + (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 1 ^ 2 -
        circleRadius g i.1 ^ 2 = 0 by rw [(hz i).1, (hz i).2.1]; ring)
    rw [mul_left_comm]
    exact mul_neg_of_pos_of_neg four_pos h1
  have hcross : ∀ i (v w : EuclideanSpace ℝ (Fin 3)),
      fderiv ℝ (StandardModel.defect g) (circlePoint g i) v = 0 →
      fderiv ℝ (StandardModel.defect g) (circlePoint g i) w = 0 →
      fderiv ℝ (tangentField g) (circlePoint g i) v ⨯₃
        fderiv ℝ (tangentField g) (circlePoint g i) w =
        -c i • (EuclideanSpace.equiv (Fin 3) ℝ v ⨯₃ EuclideanSpace.equiv (Fin 3) ℝ w) := by
    intro i v w hv hw
    obtain ⟨h0, h1, h2⟩ := hz i
    have h3 : ∀ v : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ (StandardModel.defect g) (circlePoint g i) v = 0 → v 1 = 0 := fun v hv => by
      have hq : (circlePoint g i : EuclideanSpace ℝ (Fin 3)) 1 ≠ 0 := fun h => by
        rw [h, zero_pow two_ne_zero] at h1
        exact (pow_pos (circleRadius_pos i.1) 2).ne h1
      have hR' := right_ne_zero_of_mul (right_ne_zero_of_mul (hc i).ne)
      rw [h0] at hR'
      rw [fderiv_defect_eq (hR i.1) (hRg i.1), h1, h2] at hv
      simpa [h0, hq, hR'] using hv
    rw [fderiv_tangentField (hR i.1) (hRg i.1) h0 h1 (h3 v hv),
      fderiv_tangentField (hR i.1) (hRg i.1) h0 h1 (h3 w hw)]
    funext k
    fin_cases k <;> simp [cross_apply, h3 v hv, h3 w hw, c]
    ring
  have h := hn.two_mul_degree_eq hη hf hper hηf hs hP hPf ho hN hcoeff
    (V := fun p => tangentField g p)
    ((contDiff_tangentField g).contMDiff.comp (contMDiff_standard_val g)) hV
    (injective_circlePoint g) tangentField_eq_zero_iff (c := c)
    (fun i => right_ne_zero_of_mul (hc i).ne) (fun i a b => by
      have h1 := mfderiv_comp_standard_val (contDiff_tangentField g) (circlePoint g i)
      have h2 := mfderiv_coordinates (circlePoint g i)
      exact (congrArg₂ (fun u v : Fin 3 → ℝ => u ⨯₃ v) (h1 a) (h1 b)).trans
        ((hcross i _ _ (fderiv_defect_mfderiv_standard_val g _ a)
          (fderiv_defect_mfderiv_standard_val g _ b)).trans (congrArg (-c i • ·)
            (congrArg₂ (fun u v : Fin 3 → ℝ => u ⨯₃ v) (h2 a) (h2 b))).symm))
  have hcoord : ∀ x k, imCoord k (imQ (-m' (P x))) = -m' (P x) k := fun x k => by
    fin_cases k <;> simp [imCoord_apply, imQ_imI, imQ_imJ, imQ_imK]
  refine ⟨e, he, fun x => imQ (-m' (P x)), ho, hN, fun x k => ?_, ?_, fun θ hθ hθf =>
    hN.degree_eq_zero ho hθ.contMDiff hθ.norm_eq_one fun x => ?_⟩
  · rw [hang, hcoord, neg_neg]
  · have h1 : ∀ i, ((SignType.sign (c i) : SignType) : ℝ) = -circleIndex i.1 := fun i => by
      have h2 := hc i
      rcases i with ⟨_ | j, s⟩
      · rw [sign_neg (by simpa [circleIndex] using h2)]
        simp [circleIndex]
      · rw [sign_pos (by simpa [circleIndex] using h2)]
        simp [circleIndex]
    have h1 : ∑ i, ((SignType.sign (c i) : SignType) : ℝ) = 2 * (g - 1) := by
      simp only [h1, Fintype.sum_prod_type, Fintype.sum_option]
      simp [circleIndex]
      ring
    rw [h1] at h
    exact mul_left_cancel₀ two_ne_zero h
  · obtain ⟨q, rfl⟩ := hs x
    -- the parallel field is opposite to the direction of the circle
    let w : TangentSpace ((𝓡 2).prod 𝓘(ℝ, ℝ)) q := ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ)
    have h1 : fieldOf e (fun x => imQ (-m' (P x))) (f q) =
        -mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w := by
      rw [he.coeff_sum_eq (fun _ => mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) f q w) (mem_univ _),
        fieldOf, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h2 := congrFun (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, Fin 3 → ℝ)
        (fun p : standard g => EuclideanSpace.equiv (Fin 3) ℝ p) q.1)) k
      rw [hcoord, hPf, neg_smul, show he.coeff k (f q) _ = m' q.1 k from
        (hcoeff q w k).trans ((congrArg₂ (· + ·) h2 (one_mul _)).trans (zero_add _))]
    have h2 : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun p => θ (f (p, 0)) :=
      hθ.contMDiff.comp (hf.contMDiff.comp (contMDiff_id.prodMk contMDiff_const))
    have h3 := mfderiv_comp q (hθ.contMDiff.mdifferentiableAt (x := f q) (by simp))
      ((hf q).mdifferentiableAt (by simp))
    have h4 := mfderiv_comp (I := (𝓡 2).prod 𝓘(ℝ, ℝ)) q (h2.mdifferentiableAt (x := q.1) (by simp))
      mdifferentiableAt_fst
    rw [show θ ∘ f = (fun p => θ (f (p, 0))) ∘ Prod.fst from funext fun q => hθf q.1 q.2, h4,
      mfderiv_fst] at h3
    rw [h1, map_neg, neg_eq_zero]
    exact (DFunLike.congr_fun h3 w).symm.trans
      (map_zero (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) (fun p => θ (f (p, 0))) q.1))

/-- **The frame of the product of a closed surface and a circle.** -/
theorem exists_parallel_frame {S Y : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) ∞ S] [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y]
    (o : Manifold.Orientation (𝓡 3) Y) {g : ℕ} (hS : Surface.IsOfType S g 0 0)
    {η : Y → ℂ} {f : S × ℝ → Y} (hη : IsCircleMap η)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f) (hper : ∀ p t, f (p, t + 1) = f (p, t))
    (hbij : BijOn f (univ ×ˢ Ico 0 1) univ)
    (hηf : ∀ p t, η (f (p, t)) = Complex.exp (2 * Real.pi * t * .I)) :
    ∃ (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (N : Y → ℍ[ℝ]),
      (∀ x, ((he.toBasisAt (mem_univ x)).reindex
        (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x) ∧
      IsParallelUnit he N ∧ (∀ x k, angularForm (𝓡 3) η x (fun _ => e k x) = -imCoord k (N x)) ∧
      IsTuraevClass.degree o he η (fieldOf e N) = g - 1 ∧
      ∀ θ : Y → ℂ, IsCircleMap θ → (∀ p t, θ (f (p, t)) = θ (f (p, 0))) →
        IsTuraevClass.degree o he θ (fieldOf e N) = 0 := by
  -- the surface is orientable
  let F : ℝ × S → Y := f ∘ Prod.swap
  have hF : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 2)) (𝓡 3) ∞ F := fun p =>
    ((Diffeomorph.prodComm 𝓘(ℝ) (𝓡 2) ℝ S ∞).isLocalDiffeomorph p).comp (𝓡 3) Y (hf _)
  obtain ⟨oS, -⟩ := Manifold.Orientation.exists_eq_prod_right Manifold.lineOrientation 0
    (o.comap F (hF.contMDiff.of_le (by simp)) fun p =>
      ((hF p).mfderivToContinuousLinearEquiv (by simp)).bijective)
  obtain ⟨ψ, -⟩ := exists_diffeomorph_standard_of_isOfType hS oS
  have h1 : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (f ∘ Prod.map ψ.symm id) := fun p =>
    ((ψ.symm.isLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ) ℝ ∞).isLocalDiffeomorph) p).comp _ _
      (hf _)
  obtain ⟨e, he, N, ho, hN, hNη, hd, h0⟩ := exists_parallel_frame_standard o hη h1
    (fun p t => hper _ t) (hbij.comp
      ⟨fun p hp => ⟨mem_univ _, hp.2⟩, (ψ.symm.injective.prodMap injective_id).injOn,
        fun p hp => ⟨(ψ p.1, p.2), ⟨mem_univ _, hp.2⟩, by simp⟩⟩) fun p t => hηf _ t
  exact ⟨e, he, N, ho, hN, hNη, hd, fun θ hθ hθf => h0 θ hθ fun p t => hθf _ t⟩

end FurtherProofs.MonopoleKnot
