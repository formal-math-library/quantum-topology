/-
Linear coordinates in which a quadratic form increases along a linear field.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Stability.AdaptedChart
import Canon.Other.Proofs.Lemmas.Topology.MatrixPath
import Canon.Other.Proofs.Lemmas.Manifold.GraphSplitting.Connect
import Mathlib.Analysis.CStarAlgebra.Matrix

/-!
# Definite linear coordinates for the linear field of an index

Coordinates `B` are definite for a symmetric form `H` and the index `i` when
`H (B v) (B (linField i v)) > 0` for all `v ≠ 0`.  Any two such coordinates are joined, up to
signs of the axes, by a smooth path of such coordinates: the part of the change which does not
commute with the field is scaled away, and what commutes is joined to signs blockwise.

## Main definitions

* `HandleCalculus.ChartPath.IsDefinite H i B`.
* `HandleCalculus.ChartPath.signMap σ`: the axes scaled by `σ`.

## Main results

* `HandleCalculus.ChartPath.exists_path_isDefinite`.
-/

noncomputable section

open Set Filter Metric Canon
open scoped ContDiff Topology Matrix

namespace HandleCalculus.ChartPath

variable {n : ℕ}

/-- The axes scaled by `σ`. -/
def signMap (σ : Fin n → ℝ) : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (Matrix.diagonal σ)

@[simp]
theorem signMap_apply (σ : Fin n → ℝ) (v : EuclideanSpace ℝ (Fin n)) (l : Fin n) :
    signMap σ v l = σ l * v l := by
  show (Matrix.diagonal σ *ᵥ v.ofLp) l = _
  rw [Matrix.mulVec_diagonal]

theorem linFieldCLM_linFieldCLM (i : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    linFieldCLM i (linFieldCLM i v) = v := by
  ext l
  simp only [linFieldCLM_apply, linField_apply]
  rcases morseSign_eq_or i l with h | h <;> simp [h]

/-- The coordinates `B` are definite for the form `H` and the index `i`. -/
def IsDefinite (H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (i : ℕ)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) : Prop :=
  ∀ v, v ≠ 0 → 0 < H (B v) (B (linFieldCLM i v))

variable {H : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} {i : ℕ}
  {B B' : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}

/-- Definite coordinates are bijective. -/
theorem IsDefinite.bijective (hB : IsDefinite H i B) : Function.Bijective B := by
  have hi : Function.Injective B := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h
    simpa [hv] using hB v h
  exact ⟨hi, (LinearMap.injective_iff_surjective (f := B.toLinearMap)).1 hi⟩

/-- Definite coordinates form an open set. -/
theorem isOpen_setOf_isDefinite : IsOpen {B | IsDefinite H i B} := by
  refine isOpen_iff_mem_nhds.2 fun B hB => ?_
  have hc : Continuous fun q : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) ×
      EuclideanSpace ℝ (Fin n) => H (q.1 q.2) (q.1 (linFieldCLM i q.2)) := by fun_prop
  filter_upwards [(isCompact_sphere (0 : EuclideanSpace ℝ (Fin n)) 1).eventually_forall_of_forall_eventually
    (P := fun B' v => 0 < H (B' v) (B' (linFieldCLM i v))) fun v hv =>
      (hc.tendsto (B, v)).eventually (eventually_gt_nhds (hB v (by
        rintro rfl; simp at hv)))] with B' hB' v hv
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv
  have h := hB' (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [map_smul, smul_apply, smul_eq_mul] at h
  exact pos_of_mul_pos_right (pos_of_mul_pos_right h (inv_nonneg.2 hn.le)) (inv_nonneg.2 hn.le)

/-- A bijective map which commutes with the field keeps definiteness. -/
theorem IsDefinite.comp_commute (hB : IsDefinite H i B)
    {C : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)} (hC : Function.Injective C)
    (hcomm : ∀ v, C (linFieldCLM i v) = linFieldCLM i (C v)) : IsDefinite H i (B.comp C) := fun v hv => by
  simp only [ContinuousLinearMap.comp_apply, hcomm]
  exact hB _ ((map_ne_zero_iff _ hC).2 hv)

/-- A map commutes with the field exactly when its matrix vanishes between the two blocks. -/
theorem toEuclideanCLM_commute {M : Matrix (Fin n) (Fin n) ℝ}
    (hM : ∀ a b, morseSign i a ≠ morseSign i b → M a b = 0) (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) M (linFieldCLM i v) =
      linFieldCLM i (Matrix.toEuclideanCLM (𝕜 := ℝ) M v) := by
  ext a
  simp only [linFieldCLM_apply, linField_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : morseSign i a = morseSign i b
  · rw [h]; ring
  · rw [hM a b h]; ring

/-- An invertible matrix is joined to signs of the axes by invertible matrices. -/
theorem exists_joinedIn_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℝ}
    (hM : M.det ≠ 0) : ∃ σ : ι → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
      JoinedIn (invertibleMatrices ι) M (Matrix.diagonal σ) := by
  rcases hM.lt_or_gt with h | h
  · rcases isEmpty_or_nonempty ι with he | ⟨⟨k₀⟩⟩
    · exact absurd h (by simp [Matrix.det_isEmpty])
    · refine ⟨Function.update 1 k₀ (-1), fun k => ?_, ?_⟩
      · rcases eq_or_ne k k₀ with rfl | hk <;> simp [*]
      · have h1 : 0 < (M * diagonalEntry k₀ (-1)).det := by
          rw [Matrix.det_mul, det_diagonalEntry]; linarith
        have h2 := joinedIn_det_ne_zero_mul (joinedIn_det_ne_zero_one h1)
          (JoinedIn.refl (F := invertibleMatrices ι) (x := diagonalEntry k₀ (-1))
            (by simp [det_diagonalEntry]))
        rw [mul_assoc, diagonalEntry_mul, one_mul] at h2
        simpa [diagonalEntry, Function.update_eq_self_iff.2 (Pi.one_apply k₀).symm] using h2
  · exact ⟨1, fun k => .inl rfl, by simpa using joinedIn_det_ne_zero_one h⟩

/-- An invertible matrix without entries between the two blocks is joined to signs of the axes
by such matrices. -/
theorem exists_joinedIn_blocks {M : Matrix (Fin n) (Fin n) ℝ} (hdet : M.det ≠ 0)
    (hM : ∀ a b, morseSign i a ≠ morseSign i b → M a b = 0) :
    ∃ σ : Fin n → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
      JoinedIn {N : Matrix (Fin n) (Fin n) ℝ |
        N.det ≠ 0 ∧ ∀ a b, morseSign i a ≠ morseSign i b → N a b = 0} M (Matrix.diagonal σ) := by
  classical
  set e := Equiv.sumCompl fun l : Fin n => (l : ℕ) < i
  have hsign : ∀ x y, morseSign i (e x) ≠ morseSign i (e y) ↔ x.isLeft ≠ y.isLeft := by
    rintro (⟨x, hx⟩ | ⟨x, hx⟩) (⟨y, hy⟩ | ⟨y, hy⟩) <;> simp [e, morseSign, hx, hy]
    all_goals norm_num
  set A := (M.submatrix e e).toBlocks₁₁
  set D := (M.submatrix e e).toBlocks₂₂
  have hblocks : M.submatrix e e = Matrix.fromBlocks A 0 0 D := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks (M.submatrix e e)]
    congr 1 <;> ext x y <;> exact hM _ _ ((hsign _ _).2 (by simp))
  have hAD : A.det * D.det ≠ 0 := by
    rw [← Matrix.det_fromBlocks_zero₂₁, ← hblocks, Matrix.det_submatrix_equiv_self]
    exact hdet
  obtain ⟨σA, hσA, hA⟩ := exists_joinedIn_diagonal (left_ne_zero_of_mul hAD)
  obtain ⟨σD, hσD, hD⟩ := exists_joinedIn_diagonal (right_ne_zero_of_mul hAD)
  refine ⟨Sum.elim σA σD ∘ e.symm, fun k => ?_, ?_⟩
  · rcases h : e.symm k with x | x
    exacts [by simpa [h] using hσA x, by simpa [h] using hσD x]
  let γ : unitInterval → Matrix (Fin n) (Fin n) ℝ := fun t =>
    (Matrix.fromBlocks (hA.somePath t) 0 0 (hD.somePath t)).submatrix e.symm e.symm
  refine ⟨⟨⟨γ, ?_⟩, ?_, ?_⟩, fun t => ⟨?_, fun a b hab => ?_⟩⟩
  · exact (Continuous.matrix_fromBlocks hA.somePath.continuous continuous_const continuous_const
      hD.somePath.continuous).matrix_submatrix _ _
  · simp [γ, ← hblocks, Matrix.submatrix_submatrix]
  · simp [γ, Matrix.fromBlocks_diagonal, Matrix.submatrix_diagonal_equiv]
  · show (γ t).det ≠ 0
    simp only [γ, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero (hA.somePath_mem t) (hD.somePath_mem t)
  · rw [← e.apply_symm_apply a, ← e.apply_symm_apply b, hsign] at hab
    show γ t a b = 0
    simp only [γ, Matrix.submatrix_apply]
    rcases ha : e.symm a with x | x <;> rcases hb : e.symm b with y | y <;>
      simp [ha, hb] at hab ⊢

/-- Scaling away the part of a change of definite coordinates which does not commute with the
field keeps definiteness. -/
theorem isDefinite_interpolation (hs : ∀ u v, H u v = H v u)
    {w : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)}
    (h1 : IsDefinite H i (ContinuousLinearMap.id ℝ _)) (hw : IsDefinite H i w) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    IsDefinite H i (((1 + u) / 2) • w +
      ((1 - u) / 2) • ((linFieldCLM i).comp (w.comp (linFieldCLM i)))) := by
  intro v hv
  set J := linFieldCLM (n := n) i
  have hJ : ∀ z, J (J z) = z := linFieldCLM_linFieldCLM (n := n) i
  set W := ((1 + u) / 2) • w + ((1 - u) / 2) • (J.comp (w.comp J))
  -- eigenvectors
  have key : ∀ ε : ℝ, (ε = 1 ∨ ε = -1) → ∀ x, x ≠ 0 → J x = ε • x → 0 < ε * H (W x) (W x) := by
    intro ε hε x hx hJx
    have hεε : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    set P := (1 / 2 : ℝ) • (w x + ε • J (w x))
    set R := (1 / 2 : ℝ) • (w x - ε • J (w x))
    have hW : W x = P + u • R := by
      have hwx : W x = ((1 + u) / 2) • w x + ((1 - u) / 2) • (ε • J (w x)) := by
        simp [W, hJx]
      rw [hwx]
      simp only [P, R]
      module
    have hP : J P = ε • P := by
      simp only [P, map_smul, map_add, hJ]
      rw [smul_comm ε (1 / 2 : ℝ)]
      congr 1
      rw [smul_add, smul_smul, hεε, one_smul, add_comm]
    have hR : J R = (-ε) • R := by
      simp only [R, map_smul, map_sub, hJ]
      rw [smul_comm (-ε) (1 / 2 : ℝ)]
      congr 1
      rw [smul_sub, smul_smul, neg_mul, hεε]
      module
    have hfull : 0 < ε * H (P + R) (P + R) := by
      have : P + R = w x := by simp only [P, R]; module
      rw [this]
      have h := hw x hx
      rw [show linFieldCLM i x = ε • x from hJx] at h
      simpa using h
    have hR0 : ε * H R R ≤ 0 := by
      rcases eq_or_ne R 0 with h | h
      · simp [h]
      · have := h1 R h
        rw [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hR, map_smul,
          smul_eq_mul] at this
        linarith
    have hPpos : 0 < ε * H P P := by
      rcases eq_or_ne P 0 with h | h
      · simp only [h, zero_add] at hfull
        linarith
      · have := h1 P h
        rwa [ContinuousLinearMap.id_apply, ContinuousLinearMap.id_apply, hP, map_smul,
          smul_eq_mul] at this
    rw [hW]
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hs R P] at hfull ⊢
    rcases hu.1.eq_or_lt with h0 | h0
    · subst h0
      linarith
    · nlinarith [mul_pos h0 hfull, mul_nonneg (sub_nonneg.2 hu.2) hPpos.le,
        mul_nonneg (mul_nonneg hu.1 (sub_nonneg.2 hu.2)) (neg_nonneg.2 hR0)]
  set x := (1 / 2 : ℝ) • (v - J v)
  set y := (1 / 2 : ℝ) • (v + J v)
  have hx : J x = (-1 : ℝ) • x := by simp only [x, map_smul, map_sub, hJ]; module
  have hy : J y = (1 : ℝ) • y := by simp only [y, map_smul, map_add, hJ]; module
  have hvxy : v = x + y := by simp only [x, y]; module
  have hJv : J v = -x + y := by rw [hvxy, map_add, hx, hy]; module
  have hsum : H (W v) (W (J v)) = -H (W x) (W x) + H (W y) (W y) := by
    rw [hJv]
    conv_lhs => rw [hvxy]
    simp only [map_add, map_neg, add_apply, hs (W y) (W x)]
    ring
  show 0 < H (W v) (W (J v))
  rw [hsum]
  rcases eq_or_ne x 0 with hx0 | hx0
  · have hy0 : y ≠ 0 := fun h => hv (by rw [hvxy, hx0, h, add_zero])
    have := key 1 (.inl rfl) y hy0 hy
    simp [hx0]
    linarith
  · have h₁ := key (-1) (.inr rfl) x hx0 hx
    rcases eq_or_ne y 0 with hy0 | hy0
    · simp [hy0]
      linarith
    · have h₂ := key 1 (.inl rfl) y hy0 hy
      linarith

/-- Two definite coordinate systems are joined, up to signs of the axes, by a smooth path of
definite ones. -/
theorem exists_path_isDefinite (hs : ∀ u v, H u v = H v u) (hB : IsDefinite H i B)
    (hB' : IsDefinite H i B') :
    ∃ σ : Fin n → ℝ, (∀ k, σ k = 1 ∨ σ k = -1) ∧
      ∃ γ : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n), ContDiff ℝ ∞ γ ∧
        (∀ u ≤ 0, γ u = B) ∧ (∀ u, 1 ≤ u → γ u = B'.comp (signMap σ)) ∧
        ∀ u, IsDefinite H i (γ u) := by
  set Be := (LinearEquiv.ofBijective B.toLinearMap hB.bijective).toContinuousLinearEquiv
  set K := H.bilinearComp B B
  have hK : ∀ u v, K u v = K v u := fun u v => hs _ _
  set w := (Be.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)).comp B'
  have hBw : ∀ v, B (w v) = B' v := fun v => Be.apply_symm_apply (B' v)
  have hKiff : ∀ C, IsDefinite K i C ↔ IsDefinite H i (B.comp C) := fun C => Iff.rfl
  have h1 : IsDefinite K i (ContinuousLinearMap.id ℝ _) := hB
  have hw : IsDefinite K i w := fun v hv => by
    simpa [K, hBw] using hB' v hv
  let W : ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) := fun u =>
    ((1 + u) / 2) • w + ((1 - u) / 2) • ((linFieldCLM i).comp (w.comp (linFieldCLM i)))
  have hW : ∀ u ∈ Icc (0 : ℝ) 1, IsDefinite K i (W u) := fun u hu =>
    isDefinite_interpolation hK h1 hw hu
  have hW0c : ∀ v, W 0 (linFieldCLM i v) = linFieldCLM i (W 0 v) := fun v => by
    simp [W, linFieldCLM_linFieldCLM]
    abel
  set M := (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).symm (W 0)
  have hM : Matrix.toEuclideanCLM (𝕜 := ℝ) M = W 0 := StarAlgEquiv.apply_symm_apply _ _
  have hMb : ∀ a b, morseSign i a ≠ morseSign i b → M a b = 0 := fun a b hab => by
    have h := congrArg (fun z : EuclideanSpace ℝ (Fin n) => z a)
      (hW0c (EuclideanSpace.single b 1))
    rw [← hM] at h
    simp only [linFieldCLM_apply, linField_apply, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct] at h
    simp [Finset.sum_ite_eq'] at h
    exact (mul_eq_zero.1 (by linarith : (morseSign i b - morseSign i a) * M a b = 0)).resolve_left
      (sub_ne_zero.2 hab.symm)
  have hinj0 : Function.Injective (W 0) := (hW 0 ⟨le_rfl, zero_le_one⟩).bijective.1
  have hdet : M.det ≠ 0 := by
    rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    intro v v' h
    have hM' : ∀ z, W 0 (WithLp.toLp 2 z) = WithLp.toLp 2 (M *ᵥ z) := fun z => by
      rw [← hM]; exact Matrix.toEuclideanCLM_toLp M z
    exact congrArg WithLp.ofLp (hinj0 (a₁ := WithLp.toLp 2 v) (a₂ := WithLp.toLp 2 v')
      (by rw [hM', hM', h]))
  obtain ⟨σ, hσ, hpath⟩ := exists_joinedIn_blocks hdet hMb
  set O := {C | IsDefinite H i C}
  have hσσ : ∀ v, signMap σ (signMap σ v) = v := fun v => by
    ext l
    rcases hσ l with h | h <;> simp [h]
  have hσc : ∀ v, signMap σ (linFieldCLM i v) = linFieldCLM i (signMap σ v) := fun v => by
    ext l
    simp [linFieldCLM_apply, linField_apply]
    ring
  have hpost : ∀ {C}, IsDefinite H i C → IsDefinite H i (C.comp (signMap σ)) := fun {C} hC =>
    hC.comp_commute (Function.LeftInverse.injective hσσ) hσc
  have hjoin : JoinedIn O B (B'.comp (signMap σ)) := by
    let F : Matrix (Fin n) (Fin n) ℝ → EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      fun N => (B.comp (Matrix.toEuclideanCLM (𝕜 := ℝ) N)).comp (signMap σ)
    have hF : Continuous F := by
      have : Continuous (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)) :=
        (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)).toAlgEquiv.toLinearMap
          |>.continuous_of_finiteDimensional
      fun_prop
    have h₁ : JoinedIn O (F (Matrix.diagonal σ)) (F M) :=
      ⟨hpath.somePath.symm.map hF, fun t => hpost ((hKiff _).1
        (h1.comp_commute (C := Matrix.toEuclideanCLM (𝕜 := ℝ) (hpath.somePath.symm t)) ?_
          (toEuclideanCLM_commute (hpath.somePath_mem _).2)))⟩
    · have h₂ : JoinedIn O ((B.comp (W 0)).comp (signMap σ))
          ((B.comp (W 1)).comp (signMap σ)) :=
        ⟨⟨⟨fun t => (B.comp (W t)).comp (signMap σ), by simp only [W]; fun_prop⟩,
          by simp, by simp⟩, fun t => hpost ((hKiff _).1 (hW t t.2))⟩
      have e0 : F (Matrix.diagonal σ) = B := by
        ext v : 1
        exact congrArg B (hσσ v)
      have e1 : (B.comp (W 1)).comp (signMap σ) = B'.comp (signMap σ) := by
        ext v : 1
        have : W 1 = w := ContinuousLinearMap.ext fun z => by simp [W]
        simp [this, hBw]
      have eM : F M = (B.comp (W 0)).comp (signMap σ) := by simp [F, hM]
      exact e0 ▸ e1 ▸ (eM ▸ h₁).trans h₂
    · have h := (hpath.somePath_mem (unitInterval.symm t)).1
      rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
        ← Matrix.mulVec_injective_iff_isUnit] at h
      intro v v' hvv
      exact WithLp.ofLp_injective 2 (h (congrArg WithLp.ofLp hvv))
  obtain ⟨γ, hγ, h0, h1', hmem⟩ := Canon.GraphSplitting.exists_contDiff_path
    (O := connectedComponentIn O B) (isOpen_setOf_isDefinite.connectedComponentIn)
    isPreconnected_connectedComponentIn (mem_connectedComponentIn hB)
    (by
      have hr := (isPreconnected_range hjoin.somePath.continuous).subset_connectedComponentIn
        ⟨0, hjoin.somePath.source⟩ (range_subset_iff.2 hjoin.somePath_mem)
      exact hr ⟨1, hjoin.somePath.target⟩)
  exact ⟨σ, hσ, γ, hγ, h0, h1', fun u => connectedComponentIn_subset O B (hmem u)⟩

end HandleCalculus.ChartPath

end
