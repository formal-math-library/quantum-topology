import Canon.Lemmas.Hyperbolic.FrameFlow.Representation

/-!
# The two Casimir operators of `SL(2, ℂ)` on smooth vectors

They are the real and imaginary parts of the complex Casimir element. Both commute with the group
and are symmetric; in horospherical coordinates they give the equations of the flow direction.
-/

noncomputable section

open Matrix Complex
open scoped RealInnerProductSpace

namespace Hyperbolic.FrameFlow.SmoothRep

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (S : SmoothRep E)

/-- The `ℂ`-balanced second-order expression of a pair of Lie algebra elements. -/
def pairOp (X Y : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) : S.dom :=
  S.deriv X (S.deriv Y v) - S.deriv (I • X) (S.deriv (I • Y) v)

/-- The Casimir operator of parameter `c`; `c = 1` and `c = I` give the two real ones. -/
def casimir (c : ℂ) (v : S.dom) : S.dom :=
  S.pairOp (c • hMat) hMat v +
    (1 / 2 : ℝ) • (S.pairOp (c • eMat) fMat v + S.pairOp (c • fMat) eMat v)

lemma pairOp_add_left (X X' Y : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) :
    S.pairOp (X + X') Y v = S.pairOp X Y v + S.pairOp X' Y v := by
  simp only [pairOp, smul_add, map_add, LinearMap.add_apply]; abel

lemma pairOp_add_right (X Y Y' : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) :
    S.pairOp X (Y + Y') v = S.pairOp X Y v + S.pairOp X Y' v := by
  simp only [pairOp, smul_add, map_add, LinearMap.add_apply]; abel

lemma pairOp_smul_right (X Y : Matrix (Fin 2) (Fin 2) ℂ) (z : ℂ) (v : S.dom) :
    S.pairOp X (z • Y) v = S.pairOp (z • X) Y v := by
  have hII : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, S.deriv (I • I • Z) = -S.deriv Z := fun Z => by
    rw [smul_smul, I_mul_I, neg_one_smul, map_neg]
  simp only [pairOp, smul_comm I z, deriv_smul S z, map_add, map_smul, hII, LinearMap.neg_apply,
    map_neg]
  module

/-- `pairOp` as a real linear function of a complex coefficient. -/
def pairCoeff (X Y : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) : ℂ →ₗ[ℝ] S.dom where
  toFun z := S.pairOp (z • X) Y v
  map_add' z w := by rw [add_smul, pairOp_add_left]
  map_smul' r z := by
    simp only [pairOp, RingHom.id_apply, smul_assoc, smul_comm I r, map_smul,
      LinearMap.smul_apply, smul_sub]

lemma pairOp_smul_smul (X Y : Matrix (Fin 2) (Fin 2) ℂ) (z w : ℂ) (v : S.dom) :
    S.pairOp (z • X) (w • Y) v = S.pairCoeff X Y v (z * w) := by
  rw [pairOp_smul_right, smul_smul, mul_comm]; rfl

lemma casimir_eq_pairCoeff (c : ℂ) (v : S.dom) :
    S.casimir c v = S.pairCoeff hMat hMat v c +
      (S.pairCoeff eMat fMat v (c / 2) + S.pairCoeff fMat eMat v (c / 2)) := by
  have h : c / 2 = (1 / 2 : ℝ) • c := by
    rw [Complex.real_smul]; push_cast; ring
  rw [h, map_smul, map_smul, ← smul_add]; rfl

lemma deriv_deriv_act (g : G) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) :
    S.deriv X (S.deriv Y (S.act g v)) =
      S.act g (S.deriv (conjMat g⁻¹ X) (S.deriv (conjMat g⁻¹ Y) v)) := by
  rw [deriv_act, deriv_act]

lemma conjMat_smul (g : G) (c : ℂ) (X : Matrix (Fin 2) (Fin 2) ℂ) :
    conjMat g (c • X) = c • conjMat g X := by
  simp [conjMat]

lemma pairOp_act (g : G) (X Y : Matrix (Fin 2) (Fin 2) ℂ) (v : S.dom) :
    S.pairOp X Y (S.act g v) = S.act g (S.pairOp (conjMat g⁻¹ X) (conjMat g⁻¹ Y) v) := by
  apply Subtype.ext
  simp [pairOp, deriv_deriv_act, conjMat_smul, map_sub]

lemma pairOp_expand (a b d a' b' d' : ℂ) (v : S.dom) :
    S.pairOp (a • hMat + b • eMat + d • fMat) (a' • hMat + b' • eMat + d' • fMat) v =
      S.pairCoeff hMat hMat v (a * a') + S.pairCoeff eMat fMat v (b * d') +
      S.pairCoeff fMat eMat v (d * b') + S.pairCoeff hMat eMat v (a * b') +
      S.pairCoeff eMat hMat v (b * a') + S.pairCoeff hMat fMat v (a * d') +
      S.pairCoeff fMat hMat v (d * a') + S.pairCoeff eMat eMat v (b * b') +
      S.pairCoeff fMat fMat v (d * d') := by
  simp only [pairOp_add_left, pairOp_add_right, pairOp_smul_smul]
  abel

/-- The adjoint action on the three basis elements. -/
lemma conjMat_inv_basis (g : G) :
    conjMat g⁻¹ hMat = (g.1 0 0 * g.1 1 1 + g.1 0 1 * g.1 1 0) • hMat +
        (g.1 0 1 * g.1 1 1) • eMat + (-(g.1 0 0 * g.1 1 0)) • fMat ∧
      conjMat g⁻¹ eMat = (2 * g.1 1 0 * g.1 1 1) • hMat +
        (g.1 1 1 ^ 2) • eMat + (-(g.1 1 0 ^ 2)) • fMat ∧
      conjMat g⁻¹ fMat = (-(2 * g.1 0 0 * g.1 0 1)) • hMat +
        (-(g.1 0 1 ^ 2)) • eMat + (g.1 0 0 ^ 2) • fMat := by
  simp only [conjMat, inv_inv, SpecialLinearGroup.coe_inv, adjugate_fin_two]
  refine ⟨?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [hMat, eMat, fMat, mul_apply, Fin.sum_univ_two] <;> ring

/-- The Casimir operators commute with the group. -/
lemma casimir_act (c : ℂ) (g : G) (v : S.dom) :
    S.casimir c (S.act g v) = S.act g (S.casimir c v) := by
  have hact : ∀ x y : S.dom, S.act g (x + y) = S.act g x + S.act g y := fun x y =>
    Subtype.ext (map_add (S.rep g) (x : E) y)
  have hsm : ∀ (r : ℝ) (x : S.dom), S.act g (r • x) = r • S.act g x := fun r x =>
    Subtype.ext (map_smul (S.rep g) r (x : E))
  conv_lhs => rw [casimir]; simp only [pairOp_act, ← hact, ← hsm]
  congr 1
  rw [casimir_eq_pairCoeff]
  obtain ⟨hh, he, hf⟩ := conjMat_inv_basis g
  have hdet := g.2
  rw [det_fin_two] at hdet
  set p := g.1 0 0
  set q := g.1 0 1
  set r := g.1 1 0
  set s := g.1 1 1
  simp only [conjMat_smul, hh, he, hf, smul_add, smul_smul, pairOp_expand]
  simp only [← map_smul, Complex.real_smul]
  set k := fun X Y => S.pairCoeff X Y v with hk
  have e1 : c * (p * s + q * r) * (p * s + q * r) + (↑(1 / 2 : ℝ) * (c * (2 * r * s) * -(2 * p * q))
      + ↑(1 / 2 : ℝ) * (c * -(2 * p * q) * (2 * r * s))) = c := by
    push_cast; linear_combination (c * (p * s - q * r + 1)) * hdet
  have e2 : c * (q * s) * -(p * r) + (↑(1 / 2 : ℝ) * (c * s ^ 2 * p ^ 2)
      + ↑(1 / 2 : ℝ) * (c * -q ^ 2 * -r ^ 2)) = c / 2 := by
    push_cast; linear_combination (c / 2 * (p * s - q * r + 1)) * hdet
  have e3 : c * -(p * r) * (q * s) + (↑(1 / 2 : ℝ) * (c * -r ^ 2 * -q ^ 2)
      + ↑(1 / 2 : ℝ) * (c * p ^ 2 * s ^ 2)) = c / 2 := by
    push_cast; linear_combination (c / 2 * (p * s - q * r + 1)) * hdet
  have e4 : c * (p * s + q * r) * (q * s) + (↑(1 / 2 : ℝ) * (c * (2 * r * s) * -q ^ 2)
      + ↑(1 / 2 : ℝ) * (c * -(2 * p * q) * s ^ 2)) = 0 := by push_cast; ring
  have e5 : c * (q * s) * (p * s + q * r) + (↑(1 / 2 : ℝ) * (c * s ^ 2 * -(2 * p * q))
      + ↑(1 / 2 : ℝ) * (c * -q ^ 2 * (2 * r * s))) = 0 := by push_cast; ring
  have e6 : c * (p * s + q * r) * -(p * r) + (↑(1 / 2 : ℝ) * (c * (2 * r * s) * p ^ 2)
      + ↑(1 / 2 : ℝ) * (c * -(2 * p * q) * -r ^ 2)) = 0 := by push_cast; ring
  have e7 : c * -(p * r) * (p * s + q * r) + (↑(1 / 2 : ℝ) * (c * -r ^ 2 * -(2 * p * q))
      + ↑(1 / 2 : ℝ) * (c * p ^ 2 * (2 * r * s))) = 0 := by push_cast; ring
  have e8 : c * (q * s) * (q * s) + (↑(1 / 2 : ℝ) * (c * s ^ 2 * -q ^ 2)
      + ↑(1 / 2 : ℝ) * (c * -q ^ 2 * s ^ 2)) = 0 := by push_cast; ring
  have e9 : c * -(p * r) * -(p * r) + (↑(1 / 2 : ℝ) * (c * -r ^ 2 * p ^ 2)
      + ↑(1 / 2 : ℝ) * (c * p ^ 2 * -r ^ 2)) = 0 := by push_cast; ring
  have h1 := congrArg (k hMat hMat) e1
  have h2 := congrArg (k eMat fMat) e2
  have h3 := congrArg (k fMat eMat) e3
  have h4 := congrArg (k hMat eMat) e4
  have h5 := congrArg (k eMat hMat) e5
  have h6 := congrArg (k hMat fMat) e6
  have h7 := congrArg (k fMat hMat) e7
  have h8 := congrArg (k eMat eMat) e8
  have h9 := congrArg (k fMat fMat) e9
  simp only [hk, map_add, map_zero, mul_assoc] at h1 h2 h3 h4 h5 h6 h7 h8 h9 ⊢
  linear_combination (norm := abel) h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9

lemma inner_pairOp {X Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hX : ∀ (z : ℂ) (a b : S.dom),
      ⟪(S.deriv (z • X) a : E), (b : E)⟫ = -⟪(a : E), (S.deriv (z • X) b : E)⟫)
    (hY : ∀ (z : ℂ) (a b : S.dom),
      ⟪(S.deriv (z • Y) a : E), (b : E)⟫ = -⟪(a : E), (S.deriv (z • Y) b : E)⟫)
    (c : ℂ) (v w : S.dom) :
    ⟪(S.pairOp (c • X) Y v : E), (w : E)⟫ = ⟪(v : E), (S.pairOp (c • Y) X w : E)⟫ := by
  rw [← pairOp_smul_right S Y X c w]
  have h : ∀ z z' : ℂ, ⟪(S.deriv (z • X) (S.deriv (z' • Y) v) : E), (w : E)⟫ =
      ⟪(v : E), (S.deriv (z' • Y) (S.deriv (z • X) w) : E)⟫ := fun z z' => by
    rw [hX, hY, neg_neg]
  have h1 := h c 1
  have h2 := h (I * c) I
  rw [one_smul] at h1
  rw [← smul_smul] at h2
  simp only [pairOp, Submodule.coe_sub, inner_sub_left, inner_sub_right, h1, h2]

/-- The Casimir operators are symmetric. -/
lemma inner_casimir (c : ℂ) (v w : S.dom) :
    ⟪(S.casimir c v : E), (w : E)⟫ = ⟪(v : E), (S.casimir c w : E)⟫ := by
  simp only [casimir, Submodule.coe_add, Submodule.coe_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, S.inner_pairOp S.deriv_skew_diag S.deriv_skew_diag,
    S.inner_pairOp S.deriv_skew_upper S.deriv_skew_lower,
    S.inner_pairOp S.deriv_skew_lower S.deriv_skew_upper]
  ring

/-- The real Casimir operator in horospherical coordinates. -/
lemma casimir_one (v : S.dom) :
    S.casimir 1 v = S.deriv hMat (S.deriv hMat v) -
      S.deriv (I • hMat) (S.deriv (I • hMat) v) + (2 : ℝ) • S.deriv hMat v +
      (S.deriv fMat (S.deriv eMat v) - S.deriv (I • fMat) (S.deriv (I • eMat) v)) := by
  have e1 : S.deriv eMat (S.deriv fMat v) =
      S.deriv fMat (S.deriv eMat v) + (2 : ℝ) • S.deriv hMat v := by
    rw [← sub_eq_iff_eq_add', deriv_lie, ← LinearMap.smul_apply, ← map_smul]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hMat, eMat, fMat, mul_apply, Fin.sum_univ_two]
  have e2 : S.deriv (I • eMat) (S.deriv (I • fMat) v) =
      S.deriv (I • fMat) (S.deriv (I • eMat) v) + (-2 : ℝ) • S.deriv hMat v := by
    rw [← sub_eq_iff_eq_add', deriv_lie, ← LinearMap.smul_apply, ← map_smul]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;> simp [hMat, eMat, fMat, mul_apply, Fin.sum_univ_two]
  simp only [casimir, pairOp, one_smul, e1, e2]
  module

/-- The imaginary Casimir operator in horospherical coordinates. -/
lemma casimir_I (v : S.dom) :
    S.casimir I v = (2 : ℝ) • S.deriv hMat (S.deriv (I • hMat) v) +
      (2 : ℝ) • S.deriv (I • hMat) v +
      (S.deriv (I • fMat) (S.deriv eMat v) + S.deriv fMat (S.deriv (I • eMat) v)) := by
  have hII : ∀ Z : Matrix (Fin 2) (Fin 2) ℂ, S.deriv (I • I • Z) = -S.deriv Z := fun Z => by
    rw [smul_smul, I_mul_I, neg_one_smul, map_neg]
  have e0 : S.deriv (I • hMat) (S.deriv hMat v) = S.deriv hMat (S.deriv (I • hMat) v) := by
    rw [← sub_eq_zero, deriv_lie]
    simp [smul_mul_assoc]
  have e1 : S.deriv (I • eMat) (S.deriv fMat v) =
      S.deriv fMat (S.deriv (I • eMat) v) + (2 : ℝ) • S.deriv (I • hMat) v := by
    rw [← sub_eq_iff_eq_add', deriv_lie, ← LinearMap.smul_apply, ← map_smul]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hMat, eMat, fMat, mul_apply, Fin.sum_univ_two] <;> ring
  have e2 : S.deriv eMat (S.deriv (I • fMat) v) =
      S.deriv (I • fMat) (S.deriv eMat v) + (2 : ℝ) • S.deriv (I • hMat) v := by
    rw [← sub_eq_iff_eq_add', deriv_lie, ← LinearMap.smul_apply, ← map_smul]
    congr 2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [hMat, eMat, fMat, mul_apply, Fin.sum_univ_two] <;> ring
  simp only [casimir, pairOp, hII, LinearMap.neg_apply, sub_neg_eq_add, e0, e1, e2]
  module

end Hyperbolic.FrameFlow.SmoothRep
