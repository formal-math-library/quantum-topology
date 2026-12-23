/-
Limits of diagonalising frames, and minors that grow under totally positive products.
-/
import Canon.Lemmas.GarsideBaxter.Anosov.TotalPositivity
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Order.Compact

/-!
# Limits of diagonalising frames

If matrices converge along an ultrafilter to an invertible one, and are diagonalisable with
moduli of eigenvalues falling by a factor that stays above one, then so is the limit, and the
diagonalising frames converge after a positive rescaling of their vectors: the unit eigenvectors
have limits by compactness, which are independent as their eigenvalues are distinct.

A minor of a totally positive unitriangular matrix does not decrease when the matrix is multiplied
on either side by another one, by the Cauchy-Binet formula.

## Main results

* `GarsideBaxter.HigherTeichmuller.exists_tendsto_frame_of_gap`: the limit of the frames.
* `GarsideBaxter.HigherTeichmuller.minor_le_minor_mul_left`,
  `GarsideBaxter.HigherTeichmuller.minor_le_minor_mul_right`: the minors grow.
* `GarsideBaxter.HigherTeichmuller.exists_tendsto_of_forall_abs_le`: bounded matrices converge
  along an ultrafilter.
-/

open Matrix Filter Topology
open GarsideBaxter.IsTotallyPositiveUpperTriangular (minor_nonneg)

namespace GarsideBaxter.HigherTeichmuller

variable {ι : Type*} {m : ℕ}

/-- An ultrafilter limit in a compact set. -/
private theorem exists_tendsto_of_mem {X : Type*} [TopologicalSpace X] {K : Set X}
    (hK : IsCompact K) (U : Ultrafilter ι) {f : ι → X} (hf : ∀ i, f i ∈ K) :
    ∃ x ∈ K, Tendsto f U (𝓝 x) :=
  hK.ultrafilter_le_nhds' (U.map f) (Ultrafilter.mem_map.2 (Filter.univ_mem' hf))

/-- Matrices with bounded entries converge along every ultrafilter. -/
theorem exists_tendsto_of_forall_abs_le {p q : Type*} (U : Ultrafilter ι)
    {u : ι → Matrix p q ℝ} {C : Matrix p q ℝ} (h : ∀ i a b, |u i a b| ≤ C a b) :
    ∃ u₀ : Matrix p q ℝ, (∀ a b, |u₀ a b| ≤ C a b) ∧ Tendsto u U (𝓝 u₀) := by
  choose x hx hlim using fun a b => exists_tendsto_of_mem isCompact_Icc U
    (f := fun i => u i a b) fun i => ⟨(abs_le.1 (h i a b)).1, (abs_le.1 (h i a b)).2⟩
  exact ⟨Matrix.of x, fun a b => abs_le.2 (hx a b),
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun b => hlim a b⟩

/-- An eigenvector of a scaled frame. -/
private theorem mulVec_column {A G : Matrix (Fin m) (Fin m) ℝ} {d : Fin m → ℝ}
    (h : A * G = G * diagonal d) (k : Fin m) : A *ᵥ G.col k = d k • G.col k := by
  ext a
  have := congrFun (congrFun h a) k
  rw [mul_diagonal] at this
  simpa [mulVec, dotProduct, mul_apply, mul_comm] using this

/-- **Limits of diagonalising frames.**  Let `A i → A₀` along an ultrafilter, `h i` conjugate
`A i` to `diagonal (d i)`, and let the moduli of the entries of `d i` fall by a factor `c > 1`
from each place to the next.  Then the entries converge to non-zero ones that fall by the same
factor, and for some positive diagonal `t i` the frames `t i * (h i)⁻¹` converge to a frame that
conjugates `A₀` to the limit diagonal. -/
theorem exists_tendsto_frame_of_gap (U : Ultrafilter ι) {A h : ι → GL (Fin m) ℝ}
    {A₀ : GL (Fin m) ℝ} (hA : Tendsto A U (𝓝 A₀)) {d : ι → Fin m → ℝ}
    (hdiag : ∀ i, (((h i)⁻¹ * A i * h i : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) =
      diagonal (d i))
    {c : ℝ} (hc : 1 < c)
    (hgap : ∀ i (k l : Fin m), (k : ℕ) + 1 = l → c * |d i l| ≤ |d i k|) :
    ∃ (t : ι → GL (Fin m) ℝ) (g : GL (Fin m) ℝ) (e : Fin m → ℝ),
      (∀ i, ∃ s : Fin m → ℝ, (∀ k, 0 < s k) ∧
        (t i : Matrix (Fin m) (Fin m) ℝ) = diagonal s) ∧
      Tendsto (fun i => t i * (h i)⁻¹) U (𝓝 g) ∧
      Tendsto d U (𝓝 e) ∧ (∀ k, e k ≠ 0) ∧
      (∀ k l : Fin m, (k : ℕ) + 1 = l → c * |e l| ≤ |e k|) ∧ StrictAnti (fun k => |e k|) ∧
      ((g * A₀ * g⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) = diagonal e := by
  classical
  have hA' : Tendsto (fun i => (A i : Matrix (Fin m) (Fin m) ℝ)) U (𝓝 A₀.1) :=
    (Units.continuous_val.tendsto _).comp hA
  have hcol : ∀ i k, (h i : Matrix (Fin m) (Fin m) ℝ).col k ≠ 0 := fun i k =>
    (linearIndependent_cols_iff_isUnit.2 (h i).isUnit).ne_zero k
  set s : ι → Fin m → ℝ := fun i k => ‖(h i : Matrix (Fin m) (Fin m) ℝ).col k‖
  have hs : ∀ i k, 0 < s i k := fun i k => norm_pos_iff.2 (hcol i k)
  -- the unit eigenvectors
  set G : ι → Matrix (Fin m) (Fin m) ℝ :=
    fun i => (h i : Matrix (Fin m) (Fin m) ℝ) * diagonal fun k => (s i k)⁻¹
  have heig : ∀ i k, (A i : Matrix (Fin m) (Fin m) ℝ) *ᵥ (G i).col k = d i k • (G i).col k := by
    refine fun i => mulVec_column ?_
    have hi : (A i : Matrix (Fin m) (Fin m) ℝ) * h i = h i * diagonal (d i) := by
      rw [← hdiag i, ← Units.val_mul, ← Units.val_mul]
      group
    rw [← Matrix.mul_assoc, hi, Matrix.mul_assoc, Matrix.mul_assoc, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    congr 1
    exact congrArg diagonal (funext fun k => mul_comm _ _)
  have hnorm : ∀ i k, ‖(G i).col k‖ = 1 := fun i k => by
    rw [show (G i).col k = (s i k)⁻¹ • (h i : Matrix (Fin m) (Fin m) ℝ).col k from
      funext fun a => by simp [G, mul_diagonal, mul_comm], norm_smul, norm_inv,
      Real.norm_of_nonneg (hs i k).le]
    exact inv_mul_cancel₀ (hs i k).ne'
  choose v hv hlim using fun k => exists_tendsto_of_mem
    (isCompact_sphere (0 : Fin m → ℝ) 1) U (f := fun i => (G i).col k) fun i => by
      simpa using hnorm i k
  have hv0 : ∀ k, v k ≠ 0 := fun k hk => by simpa [hk] using hv k
  have hvv : ∀ k, v k ⬝ᵥ v k ≠ 0 := fun k hk => hv0 k (dotProduct_self_eq_zero.1 hk)
  -- the eigenvalues converge
  have hAv : ∀ k, Tendsto (fun i => (A i : Matrix (Fin m) (Fin m) ℝ) *ᵥ (G i).col k) U
      (𝓝 (A₀.1 *ᵥ v k)) := fun k =>
    (((continuous_fst.matrix_mulVec continuous_snd).tendsto (A₀.1, v k)).comp
      (hA'.prodMk_nhds (hlim k)) :)
  set e : Fin m → ℝ := fun k => A₀.1 *ᵥ v k ⬝ᵥ v k / (v k ⬝ᵥ v k)
  have hdlim : ∀ k, Tendsto (fun i => d i k) U (𝓝 (e k)) := fun k => by
    have hdot : Continuous fun p : (Fin m → ℝ) × (Fin m → ℝ) => p.1 ⬝ᵥ p.2 :=
      continuous_fst.dotProduct continuous_snd
    have h1 : Tendsto (fun i => ((A i : Matrix (Fin m) (Fin m) ℝ) *ᵥ (G i).col k ⬝ᵥ (G i).col k) /
        ((G i).col k ⬝ᵥ (G i).col k)) U (𝓝 (e k)) :=
      ((hdot.tendsto _).comp ((hAv k).prodMk_nhds (hlim k))).div
        ((hdot.tendsto _).comp ((hlim k).prodMk_nhds (hlim k))) (hvv k)
    refine h1.congr fun i => ?_
    rw [heig, smul_dotProduct, smul_eq_mul, mul_div_cancel_right₀]
    exact fun h0 => by simpa [dotProduct_self_eq_zero.1 h0] using hnorm i k
  have heig₀ : ∀ k, A₀.1 *ᵥ v k = e k • v k := fun k =>
    tendsto_nhds_unique (hAv k) (((hdlim k).smul (hlim k)).congr fun i => (heig i k).symm)
  have he : ∀ k, e k ≠ 0 := fun k hk => hv0 k <|
    (mulVec_injective_iff_isUnit.2 A₀.isUnit) (by simp [heig₀, hk])
  have hegap : ∀ k l : Fin m, (k : ℕ) + 1 = l → c * |e l| ≤ |e k| := fun k l hkl =>
    le_of_tendsto_of_tendsto ((hdlim l).abs.const_mul c) (hdlim k).abs
      (Eventually.of_forall fun i => hgap i k l hkl)
  have hanti : StrictAnti fun k => |e k| := by
    cases m with
    | zero => exact fun k => k.elim0
    | succ n =>
      refine Fin.strictAnti_iff_succ_lt.2 fun k => ?_
      have := hegap k.castSucc k.succ (by simp)
      nlinarith [abs_pos.2 (he k.succ)]
  -- independence
  have hli : LinearIndependent ℝ v :=
    Module.End.eigenvectors_linearIndependent' (toLin' A₀.1) e
      (fun k l hkl => hanti.injective (congrArg abs hkl)) v
      fun k => ⟨Module.End.mem_eigenspace_iff.2 (heig₀ k), hv0 k⟩
  set V : Matrix (Fin m) (Fin m) ℝ := (Matrix.of v)ᵀ
  have hV : IsUnit V := linearIndependent_cols_iff_isUnit.1 hli
  have hG : Tendsto G U (𝓝 V) :=
    tendsto_pi_nhds.2 fun a => tendsto_pi_nhds.2 fun k => (tendsto_pi_nhds.1 (hlim k) a :)
  set t : ι → GL (Fin m) ℝ := fun i =>
    ⟨diagonal (s i), diagonal fun k => (s i k)⁻¹,
      by rw [diagonal_mul_diagonal, ← diagonal_one]
         exact congrArg diagonal (funext fun k => mul_inv_cancel₀ (hs i k).ne'),
      by rw [diagonal_mul_diagonal, ← diagonal_one]
         exact congrArg diagonal (funext fun k => inv_mul_cancel₀ (hs i k).ne')⟩
  refine ⟨t, hV.unit⁻¹, e, fun i => ⟨s i, hs i, rfl⟩, ?_, tendsto_pi_nhds.2 hdlim, he, hegap,
    hanti, ?_⟩
  · rw [Units.isInducing_embedProduct.tendsto_nhds_iff]
    simp only [Function.comp_def, Units.embedProduct_apply, inv_inv, _root_.mul_inv_rev]
    refine Tendsto.prodMk_nhds ?_ ((MulOpposite.continuous_op.tendsto _).comp ?_)
    · have hinv : Tendsto (fun i => (G i)⁻¹) U (𝓝 V⁻¹) :=
        ((continuousAt_matrix_inv V (continuousAt_inv₀
          ((Matrix.isUnit_iff_isUnit_det V).1 hV).ne_zero |>.congr
            (by simp [Ring.inverse_eq_inv']))).tendsto).comp hG
      rw [Matrix.coe_units_inv, IsUnit.unit_spec]
      refine hinv.congr fun i => ?_
      show (G i)⁻¹ = ((t i * (h i)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ)
      rw [show G i = ((h i * (t i)⁻¹ : GL (Fin m) ℝ) : Matrix (Fin m) (Fin m) ℝ) from rfl,
        ← Matrix.coe_units_inv, _root_.mul_inv_rev, inv_inv]
    · simpa [G, t] using hG
  · rw [inv_inv, Units.val_mul, Units.val_mul, Matrix.mul_assoc, Matrix.coe_units_inv,
      IsUnit.unit_spec]
    have : A₀.1 * V = V * diagonal e := by
      ext a k
      rw [mul_diagonal]
      simpa [V, mulVec, dotProduct, mul_apply, mul_comm] using congrFun (heig₀ k) a
    rw [this, ← Matrix.mul_assoc, nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det V).1 hV),
      Matrix.one_mul]

/-- A principal minor of an upper unitriangular matrix is one. -/
private theorem minor_self_eq_one {A : Matrix (Fin m) (Fin m) ℝ} (hA : A.IsUpperTriangular)
    (h1 : ∀ i, A i i = 1) {k : ℕ} {r : Fin k → Fin m} (hr : StrictMono r) :
    (A.submatrix r r).det = 1 := by
  rw [det_of_isUpperTriangular (M := A.submatrix r r) fun i j hij => hA (hr hij)]
  simp [h1]

/-- A minor of the right factor is at most the minor of the product, for totally positive
unitriangular matrices. -/
theorem minor_le_minor_mul_right {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsTotallyPositiveUpperTriangular) (h1 : ∀ i, A i i = 1)
    (hB : B.IsTotallyPositiveUpperTriangular) {k : ℕ} {r c : Fin k → Fin m} (hr : StrictMono r)
    (hc : StrictMono c) : (B.submatrix r c).det ≤ ((A * B).submatrix r c).det := by
  rw [det_submatrix_mul_eq_sum_orderEmbedding]
  refine le_trans ?_ (Finset.single_le_sum (f := fun s : Fin k ↪o Fin m =>
      (A.submatrix r s).det * (B.submatrix s c).det)
    (fun s _ => mul_nonneg (minor_nonneg hA hr s.strictMono) (minor_nonneg hB s.strictMono hc))
    (Finset.mem_univ (OrderEmbedding.ofStrictMono r hr)))
  simp [minor_self_eq_one hA.1 h1 hr]

/-- A minor of the left factor is at most the minor of the product, for totally positive
unitriangular matrices. -/
theorem minor_le_minor_mul_left {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsTotallyPositiveUpperTriangular) (hB : B.IsTotallyPositiveUpperTriangular)
    (h1 : ∀ i, B i i = 1) {k : ℕ} {r c : Fin k → Fin m} (hr : StrictMono r) (hc : StrictMono c) :
    (A.submatrix r c).det ≤ ((A * B).submatrix r c).det := by
  rw [det_submatrix_mul_eq_sum_orderEmbedding]
  refine le_trans ?_ (Finset.single_le_sum (f := fun s : Fin k ↪o Fin m =>
      (A.submatrix r s).det * (B.submatrix s c).det)
    (fun s _ => mul_nonneg (minor_nonneg hA hr s.strictMono) (minor_nonneg hB s.strictMono hc))
    (Finset.mem_univ (OrderEmbedding.ofStrictMono c hc)))
  simp [minor_self_eq_one hB.1 h1 hc]

/-- An entry of either factor is at most that entry of the product, for totally positive
unitriangular matrices. -/
theorem entry_le_mul {A B : Matrix (Fin m) (Fin m) ℝ}
    (hA : A.IsTotallyPositiveUpperTriangular) (hA1 : ∀ i, A i i = 1)
    (hB : B.IsTotallyPositiveUpperTriangular) (hB1 : ∀ i, B i i = 1) (a b : Fin m) :
    A a b ≤ (A * B) a b ∧ B a b ≤ (A * B) a b := by
  have hs : ∀ x : Fin m, StrictMono fun _ : Fin 1 => x := fun x i j hij =>
    absurd hij (by simp [Subsingleton.elim i j])
  exact ⟨by simpa using minor_le_minor_mul_left hA hB hB1 (hs a) (hs b),
    by simpa using minor_le_minor_mul_right hA hA1 hB (hs a) (hs b)⟩

end GarsideBaxter.HigherTeichmuller
