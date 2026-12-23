/-
The sign of an intersection with the rays of a vector field.
-/
import Canon.KnotContact.Conormal
import Canon.Lemmas.FurtherTheory.IntersectionNumber
import Canon.Manifold.Orientation.Euclidean
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Signs of intersections with rays

Let a map `f` of the plane meet the rays of a vector field `w` in the covector `eᵗ w(q)` at `q`.
The sign of the intersection is the opposite of that of the determinant of the derivatives of
`p - eᵗ w(q)` along `f = (q, p)` and of `w`.

## Main result

* `KnotContact.intersectionSign_rays`
-/

noncomputable section

namespace KnotContact

open scoped Manifold
open Manifold Module

/-- The basis of the line. -/
def lineBasis : Basis (Fin (finrank ℝ ℝ)) ℝ ℝ :=
  (Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)

/-- The standard basis of three-space. -/
def spaceBasis : Basis (Fin (finrank ℝ Space)) ℝ Space :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)

theorem orientation_spaceBasis :
    spaceBasis.orientation = (Manifold.Orientation.euclidean 3).toFun 0 :=
  Basis.orientation_reindex _ _

/-- The indices of a basis of phase space. -/
def phaseIndex : Fin 3 ⊕ Fin 3 ≃ Fin (finrank ℝ Phase) :=
  ((finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm).sumCongr
    (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).trans
      (_root_.Orientation.finSumFinrankEquiv ℝ Space Space)

/-- The basis of the plane. -/
def planeBasis : Basis (Fin (finrank ℝ (ℝ × ℝ))) ℝ (ℝ × ℝ) :=
  (lineBasis.prod lineBasis).reindex (_root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ)

/-- The basis of the product of a line and three-space. -/
def rayBasis : Basis (Fin (finrank ℝ (ℝ × Space))) ℝ (ℝ × Space) :=
  (lineBasis.prod spaceBasis).reindex (_root_.Orientation.finSumFinrankEquiv ℝ ℝ Space)

/-- The basis of phase space. -/
def phaseBasis : Basis (Fin (finrank ℝ Phase)) ℝ Phase :=
  (spaceBasis.prod spaceBasis).reindex (_root_.Orientation.finSumFinrankEquiv ℝ Space Space)

theorem finrank_add : finrank ℝ (ℝ × ℝ) + finrank ℝ (ℝ × Space) = finrank ℝ Phase := by
  simp [finrank_prod]

theorem finrank_prod_prod : finrank ℝ ((ℝ × ℝ) × (ℝ × Space)) = finrank ℝ Phase := by
  rw [finrank_prod, finrank_add]

/-- The vectors of the bases of the plane and of the product, in the order of the indices. -/
def frameVectors : Fin 3 ⊕ Fin 3 → (ℝ × ℝ) × (ℝ × Space) :=
  Sum.elim ![((1, 0), 0), ((0, 1), 0), (0, (1, 0))] fun j => (0, (0, EuclideanSpace.single j 1))

section Index

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E] [AddCommGroup F]
  [Module ℝ F] [FiniteDimensional ℝ F]

theorem val_inl (i : Fin (finrank ℝ E)) :
    (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inl i) : ℕ) = i := by
  simp [_root_.Orientation.finSumFinrankEquiv]

theorem val_inr (i : Fin (finrank ℝ F)) :
    (_root_.Orientation.finSumFinrankEquiv ℝ E F (Sum.inr i) : ℕ) = finrank ℝ E + i := by
  simp [_root_.Orientation.finSumFinrankEquiv]

end Index

theorem val_phaseIndex (j : Fin 3) :
    (phaseIndex (Sum.inl j) : ℕ) = j ∧ (phaseIndex (Sum.inr j) : ℕ) = 3 + j := by
  constructor
  · exact val_inl (F := Space) _
  · exact (val_inr (E := Space) _).trans (by simp)

theorem prodBasis_apply (j : Fin 3 ⊕ Fin 3) :
    ((planeBasis.prod rayBasis).reindex
      (_root_.Orientation.finSumFinrankEquiv ℝ (ℝ × ℝ) (ℝ × Space)))
        ((phaseIndex j).cast finrank_prod_prod.symm) = frameVectors j := by
  have h1 : finrank ℝ ℝ = 1 := finrank_self ℝ
  have h2 : finrank ℝ (ℝ × ℝ) = 2 := by simp [finrank_prod]
  have key (k : Fin (finrank ℝ (ℝ × ℝ)) ⊕ Fin (finrank ℝ (ℝ × Space)))
      (hk : (_root_.Orientation.finSumFinrankEquiv ℝ (ℝ × ℝ) (ℝ × Space) k : ℕ) = phaseIndex j) :
      ((planeBasis.prod rayBasis).reindex
        (_root_.Orientation.finSumFinrankEquiv ℝ (ℝ × ℝ) (ℝ × Space)))
          ((phaseIndex j).cast finrank_prod_prod.symm) = (planeBasis.prod rayBasis) k := by
    rw [Basis.reindex_apply]
    congr 1
    exact (Equiv.symm_apply_eq _).2 (Fin.ext hk.symm)
  have keyP (k : Fin (finrank ℝ ℝ) ⊕ Fin (finrank ℝ ℝ)) :
      planeBasis (_root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ k) =
        (lineBasis.prod lineBasis) k := by
    rw [planeBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  have keyR (k : Fin (finrank ℝ ℝ) ⊕ Fin (finrank ℝ Space)) :
      rayBasis (_root_.Orientation.finSumFinrankEquiv ℝ ℝ Space k) =
        (lineBasis.prod spaceBasis) k := by
    rw [rayBasis, Basis.reindex_apply, Equiv.symm_apply_apply]
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin (finrank ℝ ℝ), (i : ℕ) = 0 := ⟨⟨0, by simp⟩, rfl⟩
  have hl : lineBasis i₀ = 1 := by simp [lineBasis]
  rcases j with j | j
  · fin_cases j
    · rw [key (Sum.inl (_root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ (Sum.inl i₀)))
        (by rw [val_inl, val_inl, (val_phaseIndex _).1, hi₀]), Basis.prod_apply]
      simp [keyP, hl, frameVectors]
    · rw [key (Sum.inl (_root_.Orientation.finSumFinrankEquiv ℝ ℝ ℝ (Sum.inr i₀)))
        (by rw [val_inl, val_inr, (val_phaseIndex _).1, hi₀, h1]), Basis.prod_apply]
      simp [keyP, hl, frameVectors]
    · rw [key (Sum.inr (_root_.Orientation.finSumFinrankEquiv ℝ ℝ Space (Sum.inl i₀)))
        (by rw [val_inr, val_inl, (val_phaseIndex _).1, hi₀, h2]), Basis.prod_apply]
      simp [keyR, hl, frameVectors]
  · rw [key (Sum.inr (_root_.Orientation.finSumFinrankEquiv ℝ ℝ Space (Sum.inr
      (finCongr finrank_euclideanSpace_fin.symm j)))) (by
        rw [val_inr, val_inr, (val_phaseIndex _).2, h1, h2]; simp; ring), Basis.prod_apply]
    simp [keyR, frameVectors, spaceBasis]

theorem repr_phaseBasis (x : Phase) (i : Fin 3) :
    phaseBasis.repr x (phaseIndex (Sum.inl i)) = x.1 i ∧
      phaseBasis.repr x (phaseIndex (Sum.inr i)) = x.2 i := by
  constructor <;> simp [phaseBasis, phaseIndex, spaceBasis]

theorem orientation_planeBasis :
    planeBasis.orientation = lineBasis.orientation.prod lineBasis.orientation :=
  (_root_.Orientation.prod_basis_orientation lineBasis lineBasis).symm

theorem orientation_rayBasis :
    rayBasis.orientation = lineBasis.orientation.prod spaceBasis.orientation :=
  (_root_.Orientation.prod_basis_orientation lineBasis spaceBasis).symm

theorem orientation_phaseBasis :
    phaseBasis.orientation = spaceBasis.orientation.prod spaceBasis.orientation :=
  (_root_.Orientation.prod_basis_orientation spaceBasis spaceBasis).symm

/-- The determinant of a matrix of blocks with a unit block off the diagonal. -/
theorem det_fromBlocks_one (X Y D : Matrix (Fin 3) (Fin 3) ℝ) :
    (Matrix.fromBlocks X (1 : Matrix (Fin 3) (Fin 3) ℝ) Y D).det = -(Y - D * X).det := by
  set T : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks 1 0 (-X) 1 with hT
  have h1 : Matrix.fromBlocks X 1 Y D * T =
      Matrix.fromBlocks 0 (1 : Matrix (Fin 3) (Fin 3) ℝ) (Y - D * X) D := by
    simp [hT, Matrix.fromBlocks_multiply, sub_eq_add_neg]
  set S : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ := Matrix.fromBlocks 0 1 1 0 with hS
  have h2 : Matrix.fromBlocks 0 1 (Y - D * X) D * S =
      Matrix.fromBlocks (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 D (Y - D * X) := by
    simp [hS, Matrix.fromBlocks_multiply]
  have h3 : S.det = -1 := by
    have h : S = (1 : Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ).submatrix
        (Equiv.sumComm (Fin 3) (Fin 3)) id := by
      ext (i | i) (j | j) <;> simp [hS, Matrix.one_apply]
    rw [h, Matrix.det_permute, Matrix.det_one,
      show Equiv.Perm.sign (Equiv.sumComm (Fin 3) (Fin 3)) = -1 by decide]
    simp
  have h4 := congrArg Matrix.det h1
  have h5 := congrArg Matrix.det h2
  rw [Matrix.det_mul, hT, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, mul_one, mul_one] at h4
  rw [Matrix.det_mul, h3, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul] at h5
  rw [h4]
  linarith

/-- The sign of an intersection with rays, where `o` is the orientation of three-space. -/
theorem intersectionSign_rays {f : ℝ × ℝ → Phase} {f' : ℝ × ℝ →L[ℝ] Phase} {w : Space → Space}
    {w' : Space →L[ℝ] Space} {a : ℝ × ℝ} {b : ℝ × Space} (hf : HasFDerivAt f f' a)
    (hw : HasFDerivAt w w' b.2) (h : f a = (b.2, Real.exp b.1 • w b.2))
    {o : _root_.Orientation ℝ Space (Fin (finrank ℝ Space))}
    (ho : o = (Manifold.Orientation.euclidean 3).toFun 0) :
    intersectionSign
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℝ)
          (lineBasis.orientation.prod lineBasis.orientation))
        (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × Space) (lineBasis.orientation.prod o))
        (Manifold.Orientation.ofModel 𝓘(ℝ, Phase) (o.prod o))
        f (fun b => (b.2, Real.exp b.1 • w b.2)) a b =
      -SignType.sign (Matrix.det (Matrix.of
        ![⇑((f' (1, 0)).2 - Real.exp b.1 • w' (f' (1, 0)).1),
          ⇑((f' (0, 1)).2 - Real.exp b.1 • w' (f' (0, 1)).1), ⇑(w b.2)])) := by
  rw [← orientation_spaceBasis] at ho
  subst ho
  set g : ℝ × Space → Phase := fun b => (b.2, Real.exp b.1 • w b.2)
  have hr : HasFDerivAt g ((ContinuousLinearMap.snd ℝ ℝ Space).prod
      (Real.exp b.1 • w'.comp (ContinuousLinearMap.snd ℝ ℝ Space) +
        (Real.exp b.1 • ContinuousLinearMap.fst ℝ ℝ Space).smulRight (w b.2))) b :=
    hasFDerivAt_snd.prodMk ((HasFDerivAt.exp hasFDerivAt_fst).smul (hw.comp b hasFDerivAt_snd))
  rw [FurtherTheory.intersectionSign_eq_sign_det _ _ _ finrank_add (show f a = g b from h)
    (bA := planeBasis) (bB := rayBasis) (bN := phaseBasis) orientation_planeBasis
    orientation_rayBasis orientation_phaseBasis, ← Matrix.det_submatrix_equiv_self phaseIndex]
  set X : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j =>
    (![(f' (1, 0)).1, (f' (0, 1)).1, 0] j : Space) i
  set Y : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j =>
    (![(f' (1, 0)).2, (f' (0, 1)).2, Real.exp b.1 • w b.2] j : Space) i
  set D : Matrix (Fin 3) (Fin 3) ℝ := .of fun i j =>
    (Real.exp b.1 • w' (EuclideanSpace.single j 1)) i
  have key : (phaseBasis.toMatrix (FurtherTheory.imageFamily 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × Space)
      𝓘(ℝ, Phase) finrank_add f g a b planeBasis rayBasis)).submatrix phaseIndex phaseIndex =
        Matrix.fromBlocks X 1 Y D := by
    have h1 (i j : Fin 3 ⊕ Fin 3) : phaseBasis.toMatrix (FurtherTheory.imageFamily 𝓘(ℝ, ℝ × ℝ)
        𝓘(ℝ, ℝ × Space) 𝓘(ℝ, Phase) finrank_add f g a b planeBasis rayBasis) (phaseIndex i)
          (phaseIndex j) = phaseBasis.repr (f' (frameVectors j).1 + ((frameVectors j).2.2,
            Real.exp b.1 • w' (frameVectors j).2.2 + (Real.exp b.1 * (frameVectors j).2.1) • w b.2))
              (phaseIndex i) := by
      rw [Basis.toMatrix_apply, FurtherTheory.imageFamily_eq, prodBasis_apply, sumDeriv_model hf hr]
      rfl
    ext i j
    rw [Matrix.submatrix_apply, h1]
    rcases i with i | i
    · rw [(repr_phaseBasis _ i).1]
      rcases j with j | j
      · fin_cases j <;> simp [frameVectors, X]
      · simp [frameVectors, Matrix.one_apply]
    · rw [(repr_phaseBasis _ i).2]
      rcases j with j | j
      · fin_cases j <;> simp [frameVectors, Y]
      · simp [frameVectors, D]
  have hD (x : Space) (i : Fin 3) : ∑ k, D i k * x k = (Real.exp b.1 • w' x) i := by
    have hx : x = ∑ k, x k • EuclideanSpace.single k 1 := by
      ext j
      simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hx]
    simp [D, Finset.mul_sum, mul_comm, mul_left_comm]
  have hY : Y - D * X = (Matrix.of ![⇑((f' (1, 0)).2 - Real.exp b.1 • w' (f' (1, 0)).1),
      ⇑((f' (0, 1)).2 - Real.exp b.1 • w' (f' (0, 1)).1), Real.exp b.1 • ⇑(w b.2)]).transpose := by
    ext i j
    rw [Matrix.sub_apply, Matrix.mul_apply]
    fin_cases j
    · simpa [Y, X] using hD _ i
    · simpa [Y, X] using hD _ i
    · simp [Y, X]
  rw [key, det_fromBlocks_one, hY, Matrix.det_transpose, Left.sign_neg]
  have he : (Matrix.of ![⇑((f' (1, 0)).2 - Real.exp b.1 • w' (f' (1, 0)).1),
      ⇑((f' (0, 1)).2 - Real.exp b.1 • w' (f' (0, 1)).1), Real.exp b.1 • ⇑(w b.2)]).det =
      Real.exp b.1 * (Matrix.of ![⇑((f' (1, 0)).2 - Real.exp b.1 • w' (f' (1, 0)).1),
        ⇑((f' (0, 1)).2 - Real.exp b.1 • w' (f' (0, 1)).1), ⇑(w b.2)]).det := by
    simp [Matrix.det_fin_three]
    ring
  rw [he, sign_mul, sign_pos (Real.exp_pos _), one_mul]
  simp

end KnotContact
