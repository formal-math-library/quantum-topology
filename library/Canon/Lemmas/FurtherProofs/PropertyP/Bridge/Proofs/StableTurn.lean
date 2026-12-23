/-
Stable frames of a closed surface up to turns about the normal.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.ProductCollar
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.TurnedNeck
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.AxisLift
import Canon.Lemmas.SeibergWitten.Reduction.PolarFrame

/-!
# Stable frames of a closed surface

Two stable frames of a closed surface with the same orientation give the same spin structure and the
same complex structure of the product of the surface and the plane, up to a turn of one of them
about its normal.  Indeed the matrix of one in the other is a positive definite matrix times a
rotation which carries one normal to the other, and the rotation lifts to the unit quaternions after
such a turn.

## Main results

* `FurtherProofs.PropertyP.SurfaceNeck.exists_turned`
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-! ### Polar decomposition -/

section Polar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A smooth family of matrices of positive determinant consists of positive definite matrices and
rotations. -/
private theorem exists_polar {A : M → Matrix (Fin 4) (Fin 4) ℝ}
    (hA : ∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => A x i j) (hdet : ∀ x, 0 < (A x).det) :
    ∃ P O : M → Matrix (Fin 4) (Fin 4) ℝ, (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => P x i j) ∧
      (∀ i j, ContMDiff I 𝓘(ℝ) ∞ fun x => O x i j) ∧ ∀ x, (P x).PosDef ∧
        O x ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ ∧ P x * O x = A x ∧
          P x * P x = A x * (A x)ᵀ := by
  obtain ⟨P, hP, h⟩ := SeibergWitten.exists_contMDiff_polarFactor (A := fun x => (A x)ᵀ)
    (fun i j => hA j i) fun x => by simpa using (hdet x).ne'.isUnit
  simp only [Matrix.transpose_transpose] at h
  refine ⟨P, fun x => (P x)⁻¹ * A x, hP, fun i j x => contMDiffAt_mul_apply (contMDiffAt_inv_apply
    (fun i j => hP i j x) (h x).1.det_pos.ne') (fun i j => hA i j x) i j, fun x => ?_⟩
  obtain ⟨h1, h2⟩ := h x
  have h3 : IsUnit (P x).det := h1.det_pos.ne'.isUnit
  have h4 : (P x)ᵀ = P x := by simpa using h1.isHermitian.eq
  have h5 : (P x)⁻¹ * A x * ((P x)⁻¹ * A x)ᵀ = 1 := by
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, h4, mul_assoc, ← mul_assoc (A x), ← h2,
      mul_assoc, Matrix.mul_nonsing_inv _ h3, mul_one, Matrix.nonsing_inv_mul _ h3]
  refine ⟨h1, Matrix.mem_specialOrthogonalGroup_iff.2
    ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 h5, ?_⟩, ?_, h2⟩
  · have h6 := congrArg Matrix.det h5
    have h7 : 0 < ((P x)⁻¹ * A x).det := by
      rw [Matrix.det_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact mul_pos (inv_pos.2 h1.det_pos) (hdet x)
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h6
    nlinarith
  · rw [← mul_assoc, Matrix.mul_nonsing_inv _ h3, one_mul]

end Polar

/-- The rotation of a matrix carries `y` to `z` if the matrix and its transpose do so. -/
private theorem mulVec_of_polar {P O A : Matrix (Fin 4) (Fin 4) ℝ} (hP : P.PosDef)
    (hPO : P * O = A) (hPP : P * P = A * Aᵀ) {y z : Fin 4 → ℝ} (h1 : A *ᵥ y = z)
    (h2 : Aᵀ *ᵥ z = y) : O *ᵥ y = z := by
  have h3 : (P + 1) *ᵥ (P *ᵥ z - z) = (P + 1) *ᵥ 0 := by
    rw [Matrix.mulVec_sub, Matrix.add_mulVec, Matrix.add_mulVec, Matrix.mulVec_mulVec, hPP,
      ← Matrix.mulVec_mulVec, h2, h1, Matrix.one_mulVec, Matrix.one_mulVec, Matrix.mulVec_zero]
    abel
  refine Matrix.mulVec_injective_iff_isUnit.2 hP.isUnit ?_
  rw [Matrix.mulVec_mulVec, hPO, h1]
  exact (sub_eq_zero.1 (Matrix.mulVec_injective_iff_isUnit.2 (hP.add .one).isUnit h3)).symm

/-! ### Frames of the product -/

/-- The sum of the identity of a line and a matrix. -/
private def lineMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of (Fin.cons (Fin.cons 1 0) fun i => Fin.cons 0 (M i))

private theorem det_lineMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) : (lineMatrix M).det = M.det := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  simp [lineMatrix, Matrix.submatrix]
  rfl

private theorem lineMatrix_mulVec (M : Matrix (Fin 3) (Fin 3) ℝ) (t : ℝ) (x : Fin 3 → ℝ) :
    lineMatrix M *ᵥ Fin.cons t x = Fin.cons t (M *ᵥ x) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i <;>
    simp [lineMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_succ]

private theorem transpose_lineMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) :
    (lineMatrix M)ᵀ = lineMatrix Mᵀ := by
  ext i j
  refine Fin.cases (Fin.cases ?_ (fun j => ?_) j) (fun i => Fin.cases ?_ (fun j => ?_) j) i <;>
    simp [lineMatrix]

section Frames

variable {R : Type} [TopologicalSpace R] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) R]
  {n k : Fin 3 → R → ℝ} {u t : Fin 3 → (r : R) → TangentSpace (𝓡 2) r}

/-- The frame of the product for combinations of the fields. -/
private theorem stableFrame_eq_sum {M : Matrix (Fin 3) (Fin 3) ℝ} {w : ℂ × R}
    (h : ∀ i, n i w.2 = ∑ j, M i j * k j w.2 ∧ u i w.2 = ∑ j, M i j • t j w.2) (i : Fin 4) :
    stableFrame planeFrame n u i w = ∑ j, lineMatrix M i j • stableFrame planeFrame k t j w := by
  rw [sum_smul_stableFrame]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h4 : ∑ _i : Fin 3, (0 : EuclideanSpace ℝ (Fin 2)) = 0 := Finset.sum_const_zero
    simp only [lineMatrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_smul,
      zero_mul, Finset.sum_const_zero, one_smul, add_zero]
    exact Prod.ext rfl h4.symm
  · simp only [lineMatrix, Matrix.of_apply, Fin.cons_zero, Fin.cons_succ, ← (h i).1, zero_smul,
      zero_add]
    exact Prod.ext rfl (h i).2

/-- The frame of the product, turned about the normal. -/
private theorem sum_axisTurn_smul_stableFrame [IsManifold (𝓡 2) ∞ R] (hn : IsStableFrame (𝓡 2) n u)
    (ψ : R → ℂ) (i : Fin 4) (w : ℂ × R) :
    ∑ j, axisTurn (ψ w.2) (normalField n w.2) i j • stableFrame planeFrame n u j w =
      stableFrame planeFrame n (turnedTangent n u ψ) i w := by
  have h1 := hn.sum_mul_self w.2
  rw [sum_smul_stableFrame, normalField]
  refine Fin.cases ?_ (fun i => ?_) i
  · have h2 : axisTurn (ψ w.2) ⟨0, n 0 w.2, n 1 w.2, n 2 w.2⟩ 0 = Fin.cons 1 0 := by
      rw [axisTurn_eq (ψ w.2) (x := fun i => n i w.2) h1]
      funext j
      fin_cases j <;> rfl
    have h4 : ∑ _i : Fin 3, (0 : EuclideanSpace ℝ (Fin 2)) = 0 := Finset.sum_const_zero
    simp only [h2, Fin.cons_zero, Fin.cons_succ, Pi.zero_apply, zero_smul, zero_mul,
      Finset.sum_const_zero, one_smul, add_zero]
    exact Prod.ext rfl h4
  · obtain ⟨h2, h3, h4⟩ := sum_axisTurn (ψ w.2) (x := fun i => n i w.2) h1 (hn.sum_smul w.2) i
    refine Prod.ext ?_ h4
    simp only [h2, h3, zero_smul, zero_add]
    rfl

end Frames

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  {n k : Fin 3 → S → ℝ} {u t : Fin 3 → (r : S) → TangentSpace (𝓡 2) r}

/-- **Stable frames of a closed surface** are the same up to a homotopy, a smooth family of unit
quaternions, and turns about the normal. -/
theorem exists_turnedTangent (o : Manifold.Orientation (𝓡 2) S) (hn : IsStableFrame (𝓡 2) n u)
    (hk : IsStableFrame (𝓡 2) k t) (h : ∀ s, ∃ M : Matrix (Fin 3) (Fin 3) ℝ, 0 < M.det ∧
      ∀ i, n i s = ∑ j, M i j * k j s ∧ u i s = ∑ j, M i j • t j s) :
    ∃ (ψ : S → ℂ) (v : S → ℍ[ℝ]) (P : S → Matrix (Fin 4) (Fin 4) ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ ∧ (∀ s, ‖ψ s‖ = 1) ∧ ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ v ∧
        (∀ s, ‖v s‖ = 1) ∧ (∀ i j, ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun s => P s i j) ∧
        (∀ s, (P s).PosDef) ∧ (∀ s, normalField k s = star (v s) * normalField n s * v s) ∧
        ∀ i (w : ℂ × S), stableFrame planeFrame n u i w =
          ∑ j, (P w.2 * pairTurn (v w.2) (v w.2)) i j •
            stableFrame planeFrame k (turnedTangent k t ψ) j w := by
  obtain ⟨g, hS⟩ := exists_isOfType o
  choose M hM hM' using h
  have hek := isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hk
  have hen := isLocalFrameOn_stableFrame isLocalFrameOn_planeFrame hn
  have hA (i j) : ContMDiff (𝓡 2) 𝓘(ℝ) ∞ fun s => lineMatrix (M s) i j := by
    have h1 := (contMDiff_frameMatrix hek hen i j).comp
      ((contMDiff_const (c := (0 : ℂ))).prodMk (contMDiff_id (I := 𝓡 2) (M := S)))
    refine h1.congr fun s => ?_
    exact congrFun (congrFun (frameMatrix_eq hek (stableFrame_eq_sum (hM' s))).symm i) j
  obtain ⟨P, O, hP, hO, h⟩ := exists_polar hA fun s => by rw [det_lineMatrix]; exact hM s
  obtain ⟨d, v', v, hd, -, hv, -, hv1, h'⟩ := exists_pairTurn_mul_axisTurn hS hO
    (fun s => (h s).2.1) hk.contMDiff_normalField hk.normal_mul_self
  have hline (s) (t : ℝ) {x y : Fin 3 → ℝ} (h1 : M s *ᵥ x = y) (h2 : (M s)ᵀ *ᵥ y = x) :
      O s *ᵥ Fin.cons t x = Fin.cons t y :=
    mulVec_of_polar (h s).1 (h s).2.2.1 (h s).2.2.2 (by rw [lineMatrix_mulVec, h1])
      (by rw [transpose_lineMatrix, lineMatrix_mulVec, h2])
  -- the rotation on the quaternions which commute with the normal
  have hO' (s) (x y : ℍ[ℝ]) (hx : normalField k s * x = x * normalField k s)
      (hxy : O s *ᵥ Quaternion.equivTuple ℝ x = Quaternion.equivTuple ℝ y) :
      v' s * x * star (v s) = y := by
    rw [← h' s, ← Matrix.mulVec_mulVec, axisTurn_mulVec (hk.normal_mul_self s) hx,
      pairTurn_mulVec] at hxy
    exact (Quaternion.equivTuple ℝ).injective hxy
  have hvv (s) : v' s = v s := by
    have h1 : Quaternion.equivTuple ℝ 1 = Fin.cons 1 (0 : Fin 3 → ℝ) := by
      funext i
      fin_cases i <;> rfl
    have h2 := hO' s 1 1 (by rw [mul_one, one_mul]) (by
      rw [h1, hline s 1 (Matrix.mulVec_zero _) (Matrix.mulVec_zero _)])
    rw [mul_one] at h2
    rw [← mul_one (v' s), ← star_mul_self_of_norm_eq_one (hv1 s), ← mul_assoc, h2, one_mul]
  have hnk (s) : O s *ᵥ Quaternion.equivTuple ℝ (normalField k s) =
      Quaternion.equivTuple ℝ (normalField n s) := by
    have h1 : M s *ᵥ (fun i => k i s) = fun i => n i s := funext fun i => (hM' s i).1.symm
    have h2 : (M s)ᵀ *ᵥ (fun i => n i s) = fun i => k i s := by
      refine sub_eq_zero.1 (hk.eq_zero s _ ?_ ?_)
      · have h3 : ((M s)ᵀ *ᵥ (fun i => n i s)) ⬝ᵥ (fun i => k i s) = 1 := by
          rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, h1]
          exact hn.sum_mul_self s
        simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, hk.sum_mul_self]
        exact sub_eq_zero.2 h3
      · have h4 : ∑ j, ((M s)ᵀ *ᵥ fun i => n i s) j • t j s = ∑ i, n i s • u i s := by
          simp only [(hM' s _).2, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
            Finset.sum_smul, Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          simp only [mul_comm]
        simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hk.sum_smul, h4, hn.sum_smul,
          sub_zero]
    have h3 (m : Fin 3 → S → ℝ) : Quaternion.equivTuple ℝ (normalField m s) =
        Fin.cons 0 fun i => m i s := by
      funext i
      fin_cases i <;> rfl
    rw [h3, h3, hline s 0 h1 h2]
  refine ⟨fun s => d s, v, P, hd, fun s => Circle.norm_coe _, hv, hv1, hP, fun s => (h s).1,
    fun s => ?_, fun i w => ?_⟩
  · have h1 := star_mul_self_of_norm_eq_one (hv1 s)
    rw [← hO' s _ _ rfl (hnk s), hvv, mul_assoc, mul_assoc, mul_assoc, h1, mul_one, ← mul_assoc, h1,
      one_mul]
  · have h1 := h' w.2
    rw [hvv] at h1
    rw [stableFrame_eq_sum (hM' w.2)]
    simp only [← sum_axisTurn_smul_stableFrame hk]
    rw [sum_smul_sum_smul, mul_assoc, h1, (h w.2).2.2.1]

end Surface

/-- **Necks with two stable frames**: up to a turn of one of them about its normal, the coverings of
the product of the surface and a disc with holes are the same. -/
theorem SurfaceNeck.exists_turned (K : SurfaceNeck) {m : ℕ} {c : Fin m → ℝ} {n : Fin 3 → K → ℝ}
    {u : Fin 3 → (s : K) → TangentSpace (𝓡 2) s} (h : IsStableFrame (𝓡 2) n u)
    (hM : ∀ s, ∃ M : Matrix (Fin 3) (Fin 3) ℝ, 0 < M.det ∧
      ∀ i, n i s = ∑ j, M i j * K.normal j s ∧ u i s = ∑ j, M i j • K.tangent j s) :
    ∃ (ψ : K → ℂ) (hψ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ ψ) (hψ1 : ∀ s, ‖ψ s‖ = 1)
      (f : (K.reframe h).disc c → (K.reframe (K.isStableFrame.turned hψ hψ1)).disc c),
      Piece.IsPart f ∧ Piece.CarriesField f
        (fun x => normalField n ((K.reframe h).discBase c x).2)
        (fun x => normalField K.normal
          ((K.reframe (K.isStableFrame.turned hψ hψ1)).discBase c x).2) ∧
      ∀ x, (K.reframe (K.isStableFrame.turned hψ hψ1)).discBase c (f x) =
        (K.reframe h).discBase c x := by
  obtain ⟨o, -⟩ := K.exists_odd
  obtain ⟨ψ, v, P, hψ, hψ1, hv, hv1, hP, hP0, hnk, hframe⟩ :=
    exists_turnedTangent o h K.isStableFrame hM
  have hg : MapsTo (id : ℂ × K → ℂ × K) (K.discRegion c) (K.discRegion c) := mapsTo_id _
  have hr (i : Fin 2) : ∀ w ∈ K.discRegion c, K.discLabel c i (id w) = 1 ^ 2 * K.discLabel c i w :=
    fun w _ => by rw [one_pow, one_mul, id]
  have hid (i : Fin 4) (w : ℂ × K) : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) id w
      (stableFrame planeFrame n u i w) = ∑ j, (P w.2 * pairTurn (v w.2) (v w.2)) i j •
        stableFrame planeFrame K.normal (turnedTangent K.normal K.tangent ψ) j w := by
    rw [mfderiv_id, ← hframe]
    rfl
  have hdet (s : K) : 0 < (P s * pairTurn (v s) (v s)).det := by
    rw [Matrix.det_mul, det_pairTurn, hv1]
    simpa using (hP0 s).det_pos
  -- the homotopy
  let β := Real.smoothTransition
  let Q (p : ℝ × ℂ × K) : Matrix (Fin 4) (Fin 4) ℝ := (1 - β p.1) • 1 + β p.1 • P p.2.2
  have hQ (i j : Fin 4) :
      ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ) ∞ fun p => Q p i j := by
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓘(ℝ, ℂ).prod (𝓡 2))) 𝓘(ℝ) ∞ fun p : ℝ × ℂ × K => β p.1 :=
      Real.smoothTransition.contDiff.contMDiff.comp contMDiff_fst
    exact ((contMDiff_const.sub h2).mul contMDiff_const).add
      (h2.mul ((hP i j).comp (contMDiff_snd.comp contMDiff_snd)))
  have hQ0 (p : ℝ × ℂ × K) : (Q p).det ≠ 0 := by
    refine (Matrix.PosDef.det_pos ?_).ne'
    rcases (Real.smoothTransition.nonneg p.1).eq_or_lt with h1 | h1
    · simp only [Q, β, ← h1, sub_zero, one_smul, zero_smul, add_zero]
      exact .one
    · exact .posSemidef_add (Matrix.PosSemidef.one.smul
        (sub_nonneg.2 (Real.smoothTransition.le_one p.1))) ((hP0 p.2.2).smul h1)
  have hzero (w : ℂ × K) : Q (0, w) = 1 := by simp [Q, β, Real.smoothTransition.zero]
  have hone (i : Fin 4) (w : ℂ × K) : mfderiv (𝓘(ℝ, ℂ).prod (𝓡 2)) (𝓘(ℝ, ℂ).prod (𝓡 2)) id w
      (stableFrame planeFrame n u i w) = ∑ j, (Q (1, w) * pairTurn (v w.2) (v w.2)) i j •
        stableFrame planeFrame K.normal (turnedTangent K.normal K.tangent ψ) j w := by
    rw [hid, show Q (1, w) = P w.2 by simp [Q, β, Real.smoothTransition.one]]
  have hv' : ContMDiffOn (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun w : ℂ × K => v w.2)
      (K.discRegion c) := (hv.comp contMDiff_snd).contMDiffOn
  let K₁ := K.reframe h
  let K₂ := K.reframe (K.isStableFrame.turned hψ hψ1)
  refine ⟨ψ, hψ, hψ1, IsLabelling.map (K₁.isLabelling_disc c) finrank_neck K₁.isLocalFrameOn
    (K₂.isLabelling_disc c) finrank_neck K₂.isLocalFrameOn (r := fun _ _ => 1) hg hr, ?_, ?_,
      fun x => IsLabelling.base_map _ _ x⟩
  · exact IsLabelling.isPart_map (hA := K₁.isLabelling_disc c) (he := K₁.isLocalFrameOn)
      (hA' := K₂.isLabelling_disc c) (he' := K₂.isLocalFrameOn) hg hr contMDiffOn_id
      (fun i => continuousOn_const) (injOn_id _)
      fun w _ => ⟨P w.2 * pairTurn (v w.2) (v w.2), hdet w.2, fun i => hid i w⟩
  · exact IsLabelling.carriesField_map (hA := K₁.isLabelling_disc c) (he := K₁.isLocalFrameOn)
      (hA' := K₂.isLabelling_disc c) (he' := K₂.isLocalFrameOn) hg hr contMDiffOn_id
      (fun i => continuousOn_const) (s := fun w => normalField n w.2)
      (s' := fun w => normalField K.normal w.2) (u := fun w => v w.2) (v := fun w => v w.2) (P := Q)
      hv' hv' (fun i j => (hQ i j).contMDiffOn) (fun w _ => hv1 w.2) (fun w _ => hv1 w.2)
      (fun t w _ => hQ0 (t, w)) (fun w _ => hzero w) (fun i w _ => hone i w) fun w _ => hnk w.2

end FurtherProofs.PropertyP
