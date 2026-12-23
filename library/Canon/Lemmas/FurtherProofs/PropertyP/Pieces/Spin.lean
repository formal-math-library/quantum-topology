/-
Maps of framed four-manifolds which respect spin structures and complex structures.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Place
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Imaginary
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.TurnedLeft

/-!
# Spin structures of frames

Two frames of a four-manifold belong to the same spin structure if one of them is, up to a homotopy,
the other one turned by the rotations `x ↦ u * x * star v` with functions `u` and `v` with values in
the unit quaternions.  For pieces the functions are invariant under the group, so that the spin
structures are those of the quotient.

Left multiplication by a function `s` with `s x * s x = -1` is a complex structure in a frame.
Since a homotopy of such functions is a turn of the frame by a null homotopic function, the changes
of the frame also compare complex structures up to a homotopy.

## Main definitions

* `FurtherProofs.PropertyP.pairTurn u v`: the matrix of `x ↦ u * x * star v`.
* `FurtherProofs.PropertyP.SpinTurn X`: the changes of the frame of `X` within its spin structure.
* `FurtherProofs.PropertyP.SpinTurn.IsTurn T f`: the map `f` changes the frame in this way.
* `FurtherProofs.PropertyP.SpinTurn.IsReflAt T x`: the change does nothing at the point `x`.
* `FurtherProofs.PropertyP.Piece.IsSpin f`: the map `f` respects the spin structures.
* `FurtherProofs.PropertyP.Piece.CarriesField f s s'`: the map `f` respects the spin structures
  and the complex structures given by `s` and `s'`.
-/

open scoped Manifold ContDiff Quaternion Matrix
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The matrix of `x ↦ x * star u`. -/
def rightMatrix (u : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![u.re, u.imI, u.imJ, u.imK; -u.imI, u.re, -u.imK, u.imJ; -u.imJ, u.imK, u.re, -u.imI;
    -u.imK, -u.imJ, u.imI, u.re]

/-- The matrix of `x ↦ u * x * star v`. -/
def pairTurn (u v : ℍ[ℝ]) : Matrix (Fin 4) (Fin 4) ℝ := leftMatrix u * rightMatrix v

theorem rightMatrix_mul (u v : ℍ[ℝ]) : rightMatrix (u * v) = rightMatrix u * rightMatrix v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem rightMatrix_mul_leftMatrix (u v : ℍ[ℝ]) :
    rightMatrix u * leftMatrix v = leftMatrix v * rightMatrix u := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rightMatrix, leftMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem pairTurn_mul (u v u' v' : ℍ[ℝ]) :
    pairTurn (u * u') (v * v') = pairTurn u v * pairTurn u' v' := by
  rw [pairTurn, leftMatrix_mul, rightMatrix_mul, mul_assoc, ← mul_assoc (leftMatrix u'),
    ← rightMatrix_mul_leftMatrix]
  simp only [pairTurn, mul_assoc]

@[simp] theorem pairTurn_one : pairTurn 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pairTurn, rightMatrix, leftMatrix, Matrix.mul_apply, Fin.sum_univ_four]

theorem transpose_pairTurn (u v : ℍ[ℝ]) : (pairTurn u v)ᵀ = pairTurn (star u) (star v) := by
  have h1 : (leftMatrix u)ᵀ = leftMatrix (star u) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [leftMatrix]
  have h2 : (rightMatrix v)ᵀ = rightMatrix (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rightMatrix]
  rw [pairTurn, Matrix.transpose_mul, h1, h2, rightMatrix_mul_leftMatrix, pairTurn]

theorem det_pairTurn (u v : ℍ[ℝ]) : (pairTurn u v).det = ‖u‖ ^ 4 * ‖v‖ ^ 4 := by
  have h : ∀ u : ℍ[ℝ], ‖u‖ ^ 4 = (u.re ^ 2 + u.imI ^ 2 + u.imJ ^ 2 + u.imK ^ 2) ^ 2 := fun u => by
    rw [show ‖u‖ ^ 4 = (‖u‖ * ‖u‖) ^ 2 by ring, ← Quaternion.normSq_eq_norm_mul_self,
      Quaternion.normSq_def']
  have h1 : (leftMatrix u).det = ‖u‖ ^ 4 := by
    rw [h]
    simp [leftMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  have h2 : (rightMatrix v).det = ‖v‖ ^ 4 := by
    rw [h]
    simp [rightMatrix, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  rw [pairTurn, Matrix.det_mul, h1, h2]

theorem star_mul_self_of_norm_eq_one {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : star u * u = 1 := by
  rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hu]
  simp

theorem self_mul_star_of_norm_eq_one {u : ℍ[ℝ]} (hu : ‖u‖ = 1) : u * star u = 1 := by
  rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hu]
  simp

/-- A complex structure in another frame. -/
theorem conj_mul_self {u v : ℍ[ℝ]} (hu : ‖u‖ = 1) (hv : v * v = -1) :
    star u * v * u * (star u * v * u) = -1 := by
  calc star u * v * u * (star u * v * u) = star u * v * (u * star u) * v * u := by noncomm_ring
    _ = star u * (v * v) * u := by rw [self_mul_star_of_norm_eq_one hu, mul_one, mul_assoc (star u)]
    _ = -1 := by rw [hv, mul_neg_one, neg_mul, star_mul_self_of_norm_eq_one hu]

section Unit

variable {u v : ℍ[ℝ]} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
include hu hv

theorem pairTurn_star_mul : pairTurn (star u) (star v) * pairTurn u v = 1 := by
  rw [← pairTurn_mul, star_mul_self_of_norm_eq_one hu, star_mul_self_of_norm_eq_one hv,
    pairTurn_one]

theorem pairTurn_mul_star : pairTurn u v * pairTurn (star u) (star v) = 1 := by
  rw [← pairTurn_mul, self_mul_star_of_norm_eq_one hu, self_mul_star_of_norm_eq_one hv,
    pairTurn_one]

theorem pairTurn_mem : pairTurn u v ∈ Matrix.specialOrthogonalGroup (Fin 4) ℝ := by
  refine Matrix.mem_specialOrthogonalGroup_iff.2 ⟨(Matrix.mem_orthogonalGroup_iff _ _).2 ?_, ?_⟩
  · rw [transpose_pairTurn, pairTurn_mul_star hu hv]
  · rw [det_pairTurn, hu, hv, one_pow, one_mul]

/-- The rotation carries left multiplication by `s` to that by `u * s * star u`. -/
theorem quaternionTurn_pairTurn (s : ℍ[ℝ]) :
    quaternionTurn (pairTurn u v) s = u * s * star u := by
  have h1 := mul_leftMatrix (pairTurn_mem hu hv) s
  have h2 : pairTurn u v * leftMatrix s = leftMatrix (u * s * star u) * pairTurn u v := by
    rw [pairTurn, mul_assoc, rightMatrix_mul_leftMatrix, ← mul_assoc, ← mul_assoc,
      ← leftMatrix_mul, ← leftMatrix_mul, mul_assoc (u * s), star_mul_self_of_norm_eq_one hu,
      mul_one]
  have h3 := congrArg (fun T => T * pairTurn (star u) (star v)) (h1.symm.trans h2)
  simp only [mul_assoc, pairTurn_mul_star hu hv, mul_one] at h3
  have h4 (i) := congrFun (congrFun h3 i) 0
  simp only [← mul_assoc] at h4
  exact Quaternion.ext _ _ (h4 0) (h4 1) (h4 2) (h4 3)

end Unit

/-- The entries of the matrix are smooth. -/
theorem contDiff_pairTurn (i j : Fin 4) :
    ContDiff ℝ ∞ fun p : ℍ[ℝ] × ℍ[ℝ] => pairTurn p.1 p.2 i j := by
  have h1 : ∀ i k, ContDiff ℝ ∞ fun u : ℍ[ℝ] => leftMatrix u i k := fun i k =>
    (IsLinearMap.mk' (fun u : ℍ[ℝ] => leftMatrix u i k) ⟨fun u v => by
      fin_cases i <;> fin_cases k <;> simp [leftMatrix] <;> ring, fun c u => by
      fin_cases i <;> fin_cases k <;> simp [leftMatrix]⟩).toContinuousLinearMap.contDiff
  have h2 : ∀ k j, ContDiff ℝ ∞ fun u : ℍ[ℝ] => rightMatrix u k j := fun k j =>
    (IsLinearMap.mk' (fun u : ℍ[ℝ] => rightMatrix u k j) ⟨fun u v => by
      fin_cases k <;> fin_cases j <;> simp [rightMatrix] <;> ring, fun c u => by
      fin_cases k <;> fin_cases j <;> simp [rightMatrix]⟩).toContinuousLinearMap.contDiff
  simp only [pairTurn, Matrix.mul_apply]
  exact ContDiff.sum fun k _ => ((h1 i k).comp contDiff_fst).mul ((h2 k j).comp contDiff_snd)

/-- Combinations of combinations. -/
theorem sum_smul_sum_smul {V ι : Type*} [AddCommGroup V] [Module ℝ V] [Fintype ι]
    (A B : Matrix ι ι ℝ) (v : ι → V) (i : ι) :
    ∑ j, A i j • ∑ k, B j k • v k = ∑ k, (A * B) i k • v k := by
  simp only [Matrix.mul_apply, Finset.smul_sum, Finset.sum_smul, smul_smul]
  exact Finset.sum_comm

section Products

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Products of smooth matrices are smooth. -/
theorem contMDiffAt_mul_apply {A B : M → Matrix (Fin 4) (Fin 4) ℝ} {x : M}
    (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => A x i j) x)
    (hB : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => B x i j) x) (i j : Fin 4) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => (A x * B x) i j) x := by
  simp only [Matrix.mul_apply]
  exact ContMDiffAt.sum fun k _ => (hA i k).mul (hB k j)

/-- Inverses of smooth matrices are smooth. -/
theorem contMDiffAt_inv_apply {A : M → Matrix (Fin 4) (Fin 4) ℝ} {x : M}
    (hA : ∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => A x i j) x) (h : (A x).det ≠ 0) (i j : Fin 4) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => (A x)⁻¹ i j) x := by
  have h1 : ∀ B : M → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j, ContMDiffAt I 𝓘(ℝ) ∞ (fun x => B x i j) x) →
        ContMDiffAt I 𝓘(ℝ) ∞ (fun x => (B x).det) x := fun B hB => by
    simp only [Matrix.det_apply']
    exact ContMDiffAt.sum fun σ _ => contMDiffAt_const.mul
      (ContMDiffAt.prod fun i _ => hB (σ i) i)
  simp only [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((h1 A hA).inv₀ h).mul (h1 _ fun k l => ?_)
  by_cases hk : k = j
  · subst hk
    simp only [Matrix.updateRow_self]
    exact contMDiffAt_const
  · simp only [Matrix.updateRow_ne hk]
    exact hA k l

/-- Rotations by smooth unit functions are smooth. -/
theorem contMDiffAt_pairTurn {u v : M → ℍ[ℝ]} {x : M} (hu : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ u x)
    (hv : ContMDiffAt I 𝓘(ℝ, ℍ[ℝ]) ∞ v x) (i j : Fin 4) :
    ContMDiffAt I 𝓘(ℝ) ∞ (fun x => pairTurn (u x) (v x) i j) x :=
  (contDiff_pairTurn i j).contDiffAt.comp_contMDiffAt (f := fun x => (u x, v x))
    (hu.prodMk_space hv)

end Products

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X Y Z : Piece G q}

/-- A change of the frame of a piece within its spin structure: the rotations `x ↦ u * x * star v`
with invariant unit functions `u` and `v`, followed by a homotopy. -/
structure SpinTurn (X : Piece G q) where
  /-- The unit function on the left. -/
  left : X → ℍ[ℝ]
  /-- The unit function on the right. -/
  right : X → ℍ[ℝ]
  /-- The homotopy. -/
  path : ℝ × X → Matrix (Fin 4) (Fin 4) ℝ
  contMDiff_left : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ left
  contMDiff_right : ContMDiff (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) ∞ right
  contMDiff_path (i j : Fin 4) : ContMDiff (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ fun p => path p i j
  norm_left (x : X) : ‖left x‖ = 1
  norm_right (x : X) : ‖right x‖ = 1
  det_ne_zero (p : ℝ × X) : (path p).det ≠ 0
  left_smul (g : G) (x : X) : left (g • x) = left x
  right_smul (g : G) (x : X) : right (g • x) = right x
  path_smul (g : G) (t : ℝ) (x : X) : path (t, g • x) = path (t, x)
  path_zero (x : X) : path (0, x) = 1

namespace SpinTurn

/-- The matrix of the new frame in the old one. -/
def matrix (T : SpinTurn X) (x : X) : Matrix (Fin 4) (Fin 4) ℝ :=
  T.path (1, x) * pairTurn (T.left x) (T.right x)

theorem det_matrix_ne_zero (T : SpinTurn X) (x : X) : (T.matrix x).det ≠ 0 := by
  rw [matrix, Matrix.det_mul, det_pairTurn, T.norm_left, T.norm_right]
  simpa using T.det_ne_zero (1, x)

/-- The map `f` carries the frame of `X` to the frame of `Y`, changed by `T`. -/
def IsTurn (T : SpinTurn X) (f : X → Y) : Prop :=
  ∀ i x, mfderiv (𝓡 4) (𝓡 4) f x (X.frame i x) = ∑ j, T.matrix x i j • Y.frame j (f x)

/-- The frame stays as it is. -/
def refl (X : Piece G q) : SpinTurn X where
  left _ := 1
  right _ := 1
  path _ := 1
  contMDiff_left := contMDiff_const
  contMDiff_right := contMDiff_const
  contMDiff_path _ _ := contMDiff_const
  norm_left _ := norm_one
  norm_right _ := norm_one
  det_ne_zero _ := by simp
  left_smul _ _ := rfl
  right_smul _ _ := rfl
  path_smul _ _ _ := rfl
  path_zero _ := rfl

@[simp] theorem matrix_refl (x : X) : (refl X).matrix x = 1 := by simp [matrix, refl]

/-- The change `T` does nothing at the point `x`. -/
def IsReflAt (T : SpinTurn X) (x : X) : Prop :=
  T.left x = 1 ∧ T.right x = 1 ∧ ∀ t, T.path (t, x) = 1

theorem IsReflAt.matrix_eq_one {T : SpinTurn X} {x : X} (h : T.IsReflAt x) : T.matrix x = 1 := by
  rw [matrix, h.1, h.2.1, h.2.2, pairTurn_one, mul_one]

/-- Two changes one after the other. -/
def comp (S : SpinTurn Y) {f : X → Y} (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hfG : ∀ (g : G) x, f (g • x) = g • f x) (T : SpinTurn X) : SpinTurn X where
  left x := T.left x * S.left (f x)
  right x := T.right x * S.right (f x)
  path p := T.path p * (pairTurn (T.left p.2) (T.right p.2) * S.path (p.1, f p.2) *
    (pairTurn (T.left p.2) (T.right p.2))ᵀ)
  contMDiff_left := contDiff_mul.comp_contMDiff
    (T.contMDiff_left.prodMk_space (S.contMDiff_left.comp hf))
  contMDiff_right := contDiff_mul.comp_contMDiff
    (T.contMDiff_right.prodMk_space (S.contMDiff_right.comp hf))
  contMDiff_path i j p := by
    have h := contMDiffAt_pairTurn (I := 𝓘(ℝ).prod (𝓡 4)) (x := p)
      ((T.contMDiff_left p.2).comp p contMDiffAt_snd)
      ((T.contMDiff_right p.2).comp p contMDiffAt_snd)
    exact contMDiffAt_mul_apply (fun i j => T.contMDiff_path i j p) (contMDiffAt_mul_apply
      (contMDiffAt_mul_apply h fun i j => (S.contMDiff_path i j).comp
        (contMDiff_fst.prodMk (hf.comp contMDiff_snd)) p) fun i j => h j i) i j
  norm_left x := by rw [norm_mul, T.norm_left, S.norm_left, one_mul]
  norm_right x := by rw [norm_mul, T.norm_right, S.norm_right, one_mul]
  det_ne_zero p := by
    simp only [Matrix.det_mul, Matrix.det_transpose, det_pairTurn, T.norm_left, T.norm_right,
      one_pow, mul_one, one_mul]
    exact mul_ne_zero (T.det_ne_zero p) (S.det_ne_zero _)
  left_smul g x := by rw [T.left_smul, hfG, S.left_smul]
  right_smul g x := by rw [T.right_smul, hfG, S.right_smul]
  path_smul g t x := by simp only [T.path_smul, T.left_smul, T.right_smul, hfG, S.path_smul]
  path_zero x := by
    rw [T.path_zero, S.path_zero, mul_one, one_mul, transpose_pairTurn,
      pairTurn_mul_star (T.norm_left _) (T.norm_right _)]

theorem matrix_comp (S : SpinTurn Y) {f : X → Y} (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hfG : ∀ (g : G) x, f (g • x) = g • f x) (T : SpinTurn X) (x : X) :
    (S.comp hf hfG T).matrix x = T.matrix x * S.matrix (f x) := by
  have h := pairTurn_star_mul (T.norm_left x) (T.norm_right x)
  rw [← transpose_pairTurn] at h
  simp only [matrix, comp, pairTurn_mul, mul_assoc]
  rw [← mul_assoc (pairTurn (T.left x) (T.right x))ᵀ, h, one_mul]

theorem IsTurn.comp {S : SpinTurn Y} {T : SpinTurn X} {g : Y → Z} {f : X → Y} (hS : S.IsTurn g)
    (hT : T.IsTurn f) (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g) (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f)
    (hfG : ∀ (g : G) x, f (g • x) = g • f x) : (S.comp hf hfG T).IsTurn (g ∘ f) := fun i x => by
  rw [mfderiv_comp_apply x ((hg _).mdifferentiableAt (by simp))
    ((hf _).mdifferentiableAt (by simp)), hT, map_sum]
  simp only [_root_.map_smul, hS _ (f x), matrix_comp]
  exact sum_smul_sum_smul _ _ _ _

/-- The change of the frame by the inverse map. -/
def symm (T : SpinTurn X) {g : Y → X} (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g)
    (hgG : ∀ (a : G) y, g (a • y) = a • g y) : SpinTurn Y where
  left y := star (T.left (g y))
  right y := star (T.right (g y))
  path p := pairTurn (star (T.left (g p.2))) (star (T.right (g p.2))) * (T.path (p.1, g p.2))⁻¹ *
    pairTurn (T.left (g p.2)) (T.right (g p.2))
  contMDiff_left := conjugation.contDiff.comp_contMDiff (T.contMDiff_left.comp hg)
  contMDiff_right := conjugation.contDiff.comp_contMDiff (T.contMDiff_right.comp hg)
  contMDiff_path i j p := by
    have h1 : ContMDiffAt (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (fun p : ℝ × Y => g p.2) p :=
      (hg.comp contMDiff_snd) p
    have h2 := (T.contMDiff_left _).comp p h1
    have h3 := (T.contMDiff_right _).comp p h1
    refine contMDiffAt_mul_apply (contMDiffAt_mul_apply (contMDiffAt_pairTurn
      (conjugation.contDiff.contDiffAt.comp_contMDiffAt h2)
      (conjugation.contDiff.contDiffAt.comp_contMDiffAt h3)) (contMDiffAt_inv_apply (fun i j =>
        (T.contMDiff_path i j).comp (contMDiff_fst.prodMk (hg.comp contMDiff_snd)) p)
          (T.det_ne_zero _))) (contMDiffAt_pairTurn h2 h3) i j
  norm_left y := (norm_star _).trans (T.norm_left _)
  norm_right y := (norm_star _).trans (T.norm_right _)
  det_ne_zero p := by
    simp only [Matrix.det_mul, det_pairTurn, norm_star, T.norm_left, T.norm_right, one_pow, mul_one,
      one_mul, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact inv_ne_zero (T.det_ne_zero _)
  left_smul a y := by rw [hgG, T.left_smul]
  right_smul a y := by rw [hgG, T.right_smul]
  path_smul a t y := by simp only [hgG, T.left_smul, T.right_smul, T.path_smul]
  path_zero y := by
    rw [T.path_zero, inv_one, mul_one, pairTurn_star_mul (T.norm_left _) (T.norm_right _)]

theorem matrix_symm (T : SpinTurn X) {g : Y → X} (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g)
    (hgG : ∀ (a : G) y, g (a • y) = a • g y) (y : Y) :
    (T.symm hg hgG).matrix y = (T.matrix (g y))⁻¹ := by
  have h := pairTurn_mul_star (T.norm_left (g y)) (T.norm_right (g y))
  rw [matrix, matrix, Matrix.mul_inv_rev, Matrix.inv_eq_right_inv h]
  simp only [symm, mul_assoc, h, mul_one]

theorem IsTurn.symm {T : SpinTurn X} {f : X → Y} (hT : T.IsTurn f) {g : Y → X}
    (hg : ContMDiff (𝓡 4) (𝓡 4) ∞ g) (hgG : ∀ (a : G) y, g (a • y) = a • g y)
    (hf : ContMDiff (𝓡 4) (𝓡 4) ∞ f) (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) :
    (T.symm hg hgG).IsTurn g := fun i y => by
  have key : ∀ x y, f x = y → (mfderiv (𝓡 4) (𝓡 4) g y (Y.frame i y) : EuclideanSpace ℝ (Fin 4)) =
      ∑ j, (T.matrix x)⁻¹ i j • (X.frame j x : EuclideanSpace ℝ (Fin 4)) := by
    rintro x _ rfl
    have h1 (v : TangentSpace (𝓡 4) x) : (mfderiv (𝓡 4) (𝓡 4) g (f x)
        (mfderiv (𝓡 4) (𝓡 4) f x v) : EuclideanSpace ℝ (Fin 4)) = v := by
      refine (mfderiv_comp_apply x ((hg _).mdifferentiableAt (by simp))
        ((hf _).mdifferentiableAt (by simp)) v).symm.trans ?_
      rw [show g ∘ f = _root_.id from funext hgf, mfderiv_id]
      rfl
    have h2 : Y.frame i (f x) =
        ∑ j, (T.matrix x)⁻¹ i j • mfderiv (𝓡 4) (𝓡 4) f x (X.frame j x) := by
      simp only [hT _ x]
      rw [sum_smul_sum_smul, Matrix.nonsing_inv_mul _ (T.det_matrix_ne_zero x).isUnit]
      simp [Matrix.one_apply]
    rw [h2, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      rw [_root_.map_smul, h1]
      rfl
  rw [matrix_symm]
  exact key (g y) y (hfg y)

end SpinTurn

namespace Piece

variable {f : X → Y} {g : Y → Z} {s : X → ℍ[ℝ]} {s' : Y → ℍ[ℝ]} {s'' : Z → ℍ[ℝ]}

/-- The map `f` respects the spin structures of the frames. -/
def IsSpin (f : X → Y) : Prop := ∃ T : SpinTurn X, T.IsTurn f

/-- The map `f` respects the spin structures of the frames and, up to a homotopy, the complex
structures which are left multiplication by `s` and by `s'` in the frames. -/
def CarriesField (f : X → Y) (s : X → ℍ[ℝ]) (s' : Y → ℍ[ℝ]) : Prop :=
  ∃ T : SpinTurn X, T.IsTurn f ∧ ∀ x, s' (f x) = star (T.left x) * s x * T.left x

theorem CarriesField.isSpin (hf : CarriesField f s s') : IsSpin f := ⟨_, hf.choose_spec.1⟩

theorem IsEmbedding.carriesField (hf : IsEmbedding f) (h : ∀ x, s' (f x) = s x) :
    CarriesField f s s' :=
  ⟨SpinTurn.refl X, fun i x => by simp [hf.mfderiv_frame, Matrix.one_apply],
    fun x => by simp [SpinTurn.refl, h]⟩

theorem CarriesField.comp (hg : CarriesField g s' s'') (hf : CarriesField f s s')
    (hg' : IsPart g) (hf' : IsPart f) : CarriesField (g ∘ f) s s'' := by
  obtain ⟨S, hS, hS'⟩ := hg
  obtain ⟨T, hT, hT'⟩ := hf
  refine ⟨_, hS.comp hT hg'.contMDiff hf'.contMDiff hf'.map_smul, fun x => ?_⟩
  simp only [Function.comp_apply, hS', hT', SpinTurn.comp, star_mul, mul_assoc]

theorem CarriesField.symm (h : CarriesField f s s') (hf : IsPart f) {g : Y → X} (hg : IsPart g)
    (hgf : ∀ x, g (f x) = x) (hfg : ∀ y, f (g y) = y) : CarriesField g s' s := by
  obtain ⟨T, hT, hT'⟩ := h
  refine ⟨_, hT.symm hg.contMDiff hg.map_smul hf.contMDiff hgf hfg, fun y => ?_⟩
  have h1 := self_mul_star_of_norm_eq_one (T.norm_left (g y))
  have h2 := hT' (g y)
  rw [hfg] at h2
  simp only [SpinTurn.symm, star_star, h2]
  rw [← mul_assoc, ← mul_assoc, h1, one_mul, mul_assoc, h1, mul_one]

end Piece

end FurtherProofs.PropertyP
