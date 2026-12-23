/-
A weight representation carrying the windows of all the representations of a matrix realisation.
-/
import Canon.LanglandsStatement.Satake.LoopPoint
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.BandClosed
import Canon.Lemmas.ClassicalLanglands.Schubert.Lattice.WindowSpan
import Canon.Lemmas.Hopf.AntipodeInvolutive
import Canon.Lemmas.Hopf.SubgroupPoints
import Mathlib.Data.Matrix.Block

/-!
# The windows of a matrix realisation in one weight representation

The sum of the representations of a realisation, their duals and a trivial line has a weight basis
for any torus.  A loop is bounded for the realisation exactly when its lattice there lies in the
band, and the window of that lattice consists, in suitable coordinates, of a window of the
realisation, its orthogonal and the window of the trivial lattice in every block.

## Main definitions

* `MatrixRealisation.ModelSlots`, `MatrixRealisation.modelWindow`: the coordinates and the window.

## Main results

* `MatrixRealisation.exists_windowModel`: the weight representation.
-/

noncomputable section

open Matrix
open LaurentSeries (degreeGE bound windowVec bandWindow InBand mem_degreeGE mulVec_mem_bound
  truncatedColumn)
open AlgebraicGeometry (LoopGroup)

universe u

namespace LanglandsStatement.MatrixRealisation

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- The basis of the sum of the representations, their duals and a trivial line. -/
abbrev ModelIndex : Type :=
  (Σ j : Fin ρ.count, Fin (ρ.size j) ⊕ Fin (ρ.size j)) ⊕ Unit

/-- The coordinates of the model window: those of each window twice and those of a line. -/
abbrev ModelSlots (N : ℕ) : Type u :=
  (Σ j : Fin ρ.count, ρ.Slots j N ⊕ ρ.Slots j N) ⊕ Fin (2 * N)

/-- In each block a window and its orthogonal, and on the line the degrees from `0` on. -/
def modelWindow (N : ℕ) (g : LoopGroup k H k) : Set (ρ.ModelSlots N → k) :=
  {y | (∀ j, (fun p => y (.inl ⟨j, .inl p⟩)) ∈ ρ.window N g j ∧
      ∀ w ∈ ρ.window N g j, ∑ p, w p * y (.inl ⟨j, .inr p⟩) = 0) ∧
    ∀ s : Fin (2 * N), (s : ℕ) < N → y (.inr s) = 0}

/-- The coefficients of the sum of the representations, their duals and a trivial line. -/
def modelCoeff : Matrix ρ.ModelIndex ρ.ModelIndex H :=
  Matrix.fromBlocks (Matrix.blockDiagonal' fun j => Matrix.fromBlocks (Matrix.of (ρ.coeff j)) 0 0
    (Matrix.of fun a b => HopfAlgebra.antipode k (ρ.coeff j b a))) 0 0 1

variable {R : Type*} [CommRing R]

theorem modelCoeff_map_mulVec_inl {F : Type*} [FunLike F H R] [RingHomClass F H R] (f : F)
    (v : ρ.ModelIndex → R) (j : Fin ρ.count) (a : Fin (ρ.size j)) :
    ((ρ.modelCoeff.map f) *ᵥ v) (.inl ⟨j, .inl a⟩) =
      ∑ b, f (ρ.coeff j a b) * v (.inl ⟨j, .inl b⟩) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
  · simp [modelCoeff]
  · simp [modelCoeff, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hi)]

theorem modelCoeff_map_mulVec_inr {F : Type*} [FunLike F H R] [RingHomClass F H R] (f : F)
    (v : ρ.ModelIndex → R) (j : Fin ρ.count) (a : Fin (ρ.size j)) :
    ((ρ.modelCoeff.map f) *ᵥ v) (.inl ⟨j, .inr a⟩) =
      ∑ b, f (HopfAlgebra.antipode k (ρ.coeff j b a)) * v (.inl ⟨j, .inr b⟩) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_sigma]
  rw [Finset.sum_eq_single j (fun i _ hi => ?_) (by simp)]
  · simp [modelCoeff]
  · simp [modelCoeff, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hi)]

theorem modelCoeff_map_mulVec_unit {F : Type*} [FunLike F H R] [RingHomClass F H R] (f : F)
    (v : ρ.ModelIndex → R) : ((ρ.modelCoeff.map f) *ᵥ v) (.inr ()) = v (.inr ()) := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, modelCoeff]

theorem isComatrix_modelCoeff {n : ℕ} (e : ρ.ModelIndex ≃ Fin n) :
    FDComod.IsComatrix (k := k) (fun p q => ρ.modelCoeff (e.symm p) (e.symm q)) := by
  refine ⟨fun p q => ?_, fun p q => ?_⟩
  · rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_sum_type, Fintype.sum_sigma]
    generalize e.symm p = p'
    generalize e.symm q = q'
    rcases p' with ⟨j, a⟩ | ⟨⟩ <;> rcases q' with ⟨j', b⟩ | ⟨⟩
    · rw [Finset.sum_eq_single j (fun i _ hi => by
        simp [modelCoeff, Matrix.blockDiagonal'_apply_ne _ _ _ (Ne.symm hi)]) (by simp)]
      rcases eq_or_ne j j' with rfl | hj
      · rcases a with a | a <;> rcases b with b | b <;>
          simp [modelCoeff, (ρ.isComatrix j).1, (ρ.isComatrix j).transpose_antipode.1]
      · rcases a with a | a <;> rcases b with b | b <;>
          simp [modelCoeff, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
    · simp [modelCoeff]
    · simp [modelCoeff]
    · simp [modelCoeff, Algebra.TensorProduct.one_def]
  · have h : p = q ↔ e.symm p = e.symm q := e.symm.injective.eq_iff.symm
    simp only [h]
    generalize e.symm p = p'
    generalize e.symm q = q'
    rcases p' with ⟨j, a⟩ | ⟨⟩ <;> rcases q' with ⟨j', b⟩ | ⟨⟩
    · rcases eq_or_ne j j' with rfl | hj
      · rcases a with a | a <;> rcases b with b | b <;>
          simp [modelCoeff, (ρ.isComatrix j).2, (ρ.isComatrix j).transpose_antipode.2]
      · simp [modelCoeff, Matrix.blockDiagonal'_apply_ne _ _ _ hj, hj]
    · simp [modelCoeff]
    · simp [modelCoeff]
    · simp [modelCoeff]

theorem adjoin_modelCoeff {n : ℕ} (e : ρ.ModelIndex ≃ Fin n) :
    Algebra.adjoin k (Set.range fun p : Fin n × Fin n =>
      ρ.modelCoeff (e.symm p.1) (e.symm p.2)) = ⊤ := by
  rw [eq_top_iff, ← ρ.generates]
  refine Algebra.adjoin_mono fun h hh => ?_
  simp only [Set.mem_iUnion, Set.mem_insert_iff, Set.mem_singleton_iff] at hh
  obtain ⟨j, a, b, rfl | rfl⟩ := hh
  · exact ⟨(e (.inl ⟨j, .inl a⟩), e (.inl ⟨j, .inl b⟩)), by simp [modelCoeff]⟩
  · exact ⟨(e (.inl ⟨j, .inr b⟩), e (.inl ⟨j, .inr a⟩)), by simp [modelCoeff]⟩

/-- The inverse of a loop evaluates the antipodes. -/
theorem inv_apply (g : LoopGroup k H k) (h : H) :
    g⁻¹.val.ofConv h = g.val.ofConv (HopfAlgebra.antipode k h) := by
  conv_lhs => rw [← HopfPoint.ofAlgHom_ofConv g]
  rfl

theorem matrix_inv_mul_matrix (g : LoopGroup k H k) (j : Fin ρ.count) :
    ρ.matrix g⁻¹ j * ρ.matrix g j = 1 ∧ ρ.matrix g j * ρ.matrix g⁻¹ j = 1 := by
  have hm : ∀ a b : LoopGroup k H k, ρ.matrix a j * ρ.matrix b j = ρ.matrix (a * b) j :=
    fun a b => (HopfAlgebra.map_comatrix_convMul (ρ.isComatrix j) a.val b.val).symm
  have h1 : ρ.matrix (1 : LoopGroup k H k) j = 1 :=
    HopfAlgebra.map_comatrix_convOne (ρ.isComatrix j)
  exact ⟨by rw [hm, inv_mul_cancel, h1], by rw [hm, mul_inv_cancel, h1]⟩

private theorem constant_mem (c : k) : algebraMap k (LaurentSeries k) c ∈ degreeGE 0 :=
  fun l hl => by
  rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hl.ne]

/-- Constant matrices do not create poles. -/
private theorem mul_map_mul_mem {n : ℕ} {m : ℤ} (P Q : Matrix (Fin n) (Fin n) k)
    {A : Matrix (Fin n) (Fin n) (LaurentSeries k)} (hA : ∀ i j, A i j ∈ degreeGE m) (i j : Fin n) :
    (P.map (algebraMap k (LaurentSeries k)) * A * Q.map (algebraMap k (LaurentSeries k))) i j ∈
      degreeGE m := by
  have hc := constant_mem (k := k)
  simp only [Matrix.mul_apply, Matrix.map_apply]
  refine sum_mem fun q _ => LaurentSeries.degreeGE_anti (by omega)
    (LaurentSeries.mul_mem_degreeGE (m := m) (n := 0) (sum_mem fun l _ => ?_) (hc _))
  exact LaurentSeries.degreeGE_anti (by omega)
    (LaurentSeries.mul_mem_degreeGE (m := 0) (n := m) (hc _) (hA _ _))

/-- Constants have no poles. -/
private theorem map_algebraMap_mem {n : ℕ} (P : Matrix (Fin n) (Fin n) k) (i j : Fin n) :
    P.map (algebraMap k (LaurentSeries k)) i j ∈ degreeGE 0 :=
  constant_mem _

section Conjugate

variable {X : Type*} [AddCommGroup X] {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ}
  (V : HopfAlgebra.WeightRep T n) (e : ρ.ModelIndex ≃ Fin n) {P Q : Matrix (Fin n) (Fin n) k}
  (hQP : Q * P = 1)
  (hB : Matrix.of (fun p q => ρ.modelCoeff (e.symm p) (e.symm q)) =
    P.map (algebraMap k H) * Matrix.of V.c * Q.map (algebraMap k H))
include hB

omit hQP in
theorem submatrix_modelCoeff_eq (g : LoopGroup k H k) :
    (ρ.modelCoeff.map g.val.ofConv).submatrix e.symm e.symm =
      P.map (algebraMap k (LaurentSeries k)) * V.mat g *
        Q.map (algebraMap k (LaurentSeries k)) := by
  have h := congrArg (fun M : Matrix _ _ H => M.map g.val.ofConv) hB
  simp only [Matrix.map_mul, Matrix.map_map] at h
  refine h.trans ?_
  congr 1
  · congr 1
    exact Matrix.ext fun i j => g.val.ofConv.commutes _
  · exact Matrix.ext fun i j => g.val.ofConv.commutes _

include hQP

theorem mat_eq_conjugate (g : LoopGroup k H k) :
    V.mat g = Q.map (algebraMap k (LaurentSeries k)) *
      (ρ.modelCoeff.map g.val.ofConv).submatrix e.symm e.symm *
        P.map (algebraMap k (LaurentSeries k)) := by
  have h : Q.map (algebraMap k (LaurentSeries k)) * P.map (algebraMap k (LaurentSeries k)) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  rw [ρ.submatrix_modelCoeff_eq V e hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.one_mul,
    Matrix.mul_assoc, h, Matrix.mul_one]

/-- A loop is bounded exactly when its lattice is in the band. -/
theorem inBand_lattice_iff_isBounded (N : ℕ) (g : LoopGroup k H k) :
    InBand N (V.lattice g) ↔ ρ.IsBounded N g := by
  classical
  rw [V.inBand_lattice_iff]
  constructor
  · intro h j a b m hm
    have h1 : ∀ p q, ρ.modelCoeff.map g.val.ofConv (e.symm p) (e.symm q) ∈
        degreeGE (-N : ℤ) := fun p q => by
      have h2 := mul_map_mul_mem P Q (fun i l => (h i l).1) p q
      rw [← ρ.submatrix_modelCoeff_eq V e hB] at h2
      exact h2
    refine ⟨?_, ?_⟩
    · simpa [modelCoeff] using
        mem_degreeGE.1 (h1 (e (.inl ⟨j, .inl a⟩)) (e (.inl ⟨j, .inl b⟩))) m hm
    · simpa [modelCoeff] using
        mem_degreeGE.1 (h1 (e (.inl ⟨j, .inr b⟩)) (e (.inl ⟨j, .inr a⟩))) m hm
  · intro h i l
    have h1 : ∀ f : H →ₐ[k] LaurentSeries k,
        (∀ j a b, f (ρ.coeff j a b) ∈ degreeGE (-N : ℤ) ∧
          f (HopfAlgebra.antipode k (ρ.coeff j a b)) ∈ degreeGE (-N : ℤ)) →
        ∀ p q, f (ρ.modelCoeff p q) ∈ degreeGE (-N : ℤ) := by
      intro f hf p q
      have h01 : f 1 ∈ degreeGE (-N : ℤ) := by
        rw [map_one]
        intro m hm
        exact HahnSeries.coeff_one.trans (if_neg (by omega))
      rcases p with ⟨j, a⟩ | ⟨⟩ <;> rcases q with ⟨j', b⟩ | ⟨⟩
      · rcases eq_or_ne j j' with rfl | hj
        · rcases a with a | a <;> rcases b with b | b <;> simp [modelCoeff] <;>
            first | exact (hf j a b).1 | exact (hf j b a).2
        · simp [modelCoeff, Matrix.blockDiagonal'_apply_ne _ _ _ hj]
      · simp [modelCoeff]
      · simp [modelCoeff]
      · simpa [modelCoeff] using h01
    rw [ρ.mat_eq_conjugate V e hQP hB, ρ.mat_eq_conjugate V e hQP hB]
    refine ⟨mul_map_mul_mem _ _ (fun p q => h1 _ (fun j a b => ?_) _ _) i l,
      mul_map_mul_mem _ _ (fun p q => h1 _ (fun j a b => ?_) _ _) i l⟩
    · exact ⟨fun m hm => (h j a b m hm).1, fun m hm => (h j a b m hm).2⟩
    · simp only [inv_apply, Hopf.antipode_antipode_of_comm]
      exact ⟨fun m hm => (h j a b m hm).2, fun m hm => (h j a b m hm).1⟩

variable {N : ℕ} {g : LoopGroup k H k} (x : Fin n × Fin (2 * N) → k)

/-- A vector is in the window exactly when, in the new basis, the matrix of the inverse loop takes
it to vectors without poles. -/
theorem mem_bandWindow_iff (z : Fin n × Fin (2 * N) → k)
    (hz : ∀ p, z p = ∑ q, P p.1 q * x (q, p.2)) :
    x ∈ bandWindow N (V.lattice g) ↔ ∀ i, ((ρ.modelCoeff.map g⁻¹.val.ofConv) *ᵥ
      (windowVec N z ∘ e)) i ∈ degreeGE 0 := by
  have hwv : P.map (algebraMap k (LaurentSeries k)) *ᵥ windowVec N x = windowVec N z := by
    funext i
    refine HahnSeries.ext (funext fun m => ?_)
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, windowVec, LinearMap.coe_mk,
      AddHom.coe_mk, LaurentSeries.algebraMap_apply, HahnSeries.C_mul_eq_smul,
      HahnSeries.coeff_sum, HahnSeries.coeff_smul, HahnSeries.coeff_single, smul_eq_mul, hz,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun s _ => by split_ifs <;> simp
  have h : Q.map (algebraMap k (LaurentSeries k)) * P.map (algebraMap k (LaurentSeries k)) = 1 := by
    rw [← Matrix.map_mul, hQP, Matrix.map_one _ (map_zero _) (map_one _)]
  have hinv : ∀ v : Fin n → LaurentSeries k, v ∈ bound 0 ↔
      P.map (algebraMap k (LaurentSeries k)) *ᵥ v ∈ bound 0 := by
    refine fun v => ⟨fun hv => mulVec_mem_bound (map_algebraMap_mem P) (by omega) hv,
      fun hv => ?_⟩
    have h' := mulVec_mem_bound (map_algebraMap_mem Q) (q := 0) (by omega) hv
    rwa [Matrix.mulVec_mulVec, h, Matrix.one_mulVec] at h'
  rw [bandWindow, Submodule.mem_comap, V.mem_lattice, hinv, Matrix.mulVec_mulVec,
    ρ.mat_eq_conjugate V e hQP hB, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    show P.map (algebraMap k (LaurentSeries k)) * Q.map (algebraMap k (LaurentSeries k)) = 1 by
      rw [← Matrix.map_mul, mul_eq_one_comm.1 hQP, Matrix.map_one _ (map_zero _) (map_one _)],
    Matrix.one_mul, ← Matrix.mulVec_mulVec, hwv, Matrix.submatrix_mulVec_equiv]
  exact ⟨fun h i => by simpa using h (e i), fun h i => h (e.symm i)⟩

/-- The window in the coordinates of the model. -/
theorem mem_bandWindow_iff_modelWindow (hg : ρ.IsBounded N g) (y : ρ.ModelSlots N → k)
    (hinl : ∀ j (p : ρ.Slots j N), y (.inl ⟨j, .inl p⟩) =
      ∑ q, P (e (.inl ⟨j, .inl p.down.1⟩)) q * x (q, p.down.2))
    (hinr : ∀ j (p : ρ.Slots j N), y (.inl ⟨j, .inr p⟩) =
      ∑ q, P (e (.inl ⟨j, .inr p.down.1⟩)) q * x (q, p.down.2.rev))
    (hunit : ∀ s, y (.inr s) = ∑ q, P (e (.inr ())) q * x (q, s)) :
    x ∈ bandWindow N (V.lattice g) ↔ y ∈ ρ.modelWindow N g := by
  set z : Fin n × Fin (2 * N) → k := fun p => ∑ q, P p.1 q * x (q, p.2) with hz
  rw [ρ.mem_bandWindow_iff V e hQP hB x z fun p => rfl]
  have hA : ∀ j a b, ρ.matrix g j a b ∈ degreeGE (-N : ℤ) ∧
      ρ.matrix g⁻¹ j a b ∈ degreeGE (-N : ℤ) := fun j a b => by
    refine ⟨fun m hm => (hg j a b m hm).1, fun m hm => ?_⟩
    simpa only [MatrixRealisation.matrix, Matrix.of_apply, inv_apply] using (hg j a b m hm).2
  have hspan : ∀ (j : Fin ρ.count) (w : ρ.Slots j N → k), w ∈ ρ.window N g j ↔
      (fun p => w (ULift.up p)) ∈
        Submodule.span k (Set.range (truncatedColumn N (ρ.matrix g j))) := by
    intro j w
    have h : ρ.window N g j = (Submodule.span k (Set.range (truncatedColumn N (ρ.matrix g j)))).map
        (LinearEquiv.funCongrLeft k k Equiv.ulift).toLinearMap := by
      rw [Submodule.map_span, ← Set.range_comp]
      rfl
    rw [h, Submodule.mem_map_equiv]
    rfl
  have hl : ∀ j, ((fun p => y (.inl ⟨j, .inl p⟩)) ∈ ρ.window N g j ↔
      ∀ a, ((ρ.modelCoeff.map g⁻¹.val.ofConv) *ᵥ (windowVec N z ∘ e)) (.inl ⟨j, .inl a⟩) ∈
        degreeGE 0) := fun j => by
    rw [hspan, LaurentSeries.mem_span_truncatedColumns_iff (ρ.matrix_inv_mul_matrix g j).2
      (ρ.matrix_inv_mul_matrix g j).1 (fun a b => (hA j a b).1) fun a b => (hA j a b).2]
    simp only [ρ.modelCoeff_map_mulVec_inl, hinl]
    rfl
  have hr : ∀ j, ((∀ w ∈ ρ.window N g j, ∑ p, w p * y (.inl ⟨j, .inr p⟩) = 0) ↔
      ∀ a, ((ρ.modelCoeff.map g⁻¹.val.ofConv) *ᵥ (windowVec N z ∘ e)) (.inl ⟨j, .inr a⟩) ∈
        degreeGE 0) := fun j => by
    have hgen : (∀ w ∈ ρ.window N g j, ∑ p, w p * y (.inl ⟨j, .inr p⟩) = 0) ↔
        ∀ bi, ∑ p, truncatedColumn N (ρ.matrix g j) bi p *
          z (e (.inl ⟨j, .inr p.1⟩), p.2.rev) = 0 := by
      have hbi : ∀ bi, ∑ p, truncatedColumn N (ρ.matrix g j) bi p *
            z (e (.inl ⟨j, .inr p.1⟩), p.2.rev) =
          ∑ p : ρ.Slots j N, truncatedColumn N (ρ.matrix g j) bi p.down *
            y (.inl ⟨j, .inr p⟩) := fun bi =>
        (Fintype.sum_equiv Equiv.ulift _ _ fun p => by rw [hinr]; rfl).symm
      simp only [hbi]
      refine ⟨fun h bi => h _ (Submodule.subset_span ⟨bi, rfl⟩), fun h w hw => ?_⟩
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨bi, rfl⟩ := hw
        exact h bi
      | zero => simp
      | add a b _ _ ha hb => simp [add_mul, Finset.sum_add_distrib, ha, hb]
      | smul c a _ ha => simp [mul_assoc, ← Finset.mul_sum, ha]
    rw [hgen, LaurentSeries.forall_dotProduct_truncatedColumns_iff
      (z := fun p => z (e (.inl ⟨j, .inr p.1⟩), p.2))]
    simp only [ρ.modelCoeff_map_mulVec_inr, inv_apply, Hopf.antipode_antipode_of_comm]
    rfl
  have hu : (∀ s : Fin (2 * N), (s : ℕ) < N → y (.inr s) = 0) ↔
      ((ρ.modelCoeff.map g⁻¹.val.ofConv) *ᵥ (windowVec N z ∘ e)) (.inr ()) ∈ degreeGE 0 := by
    have htr : ∀ s : Fin (2 * N), (windowVec N z (e (.inr ()))).coeff ((s : ℤ) - N) =
        y (.inr s) := fun s =>
      (congrFun (LaurentSeries.truncate_windowVec z) (e (.inr ()), s)).trans (hunit s).symm
    rw [ρ.modelCoeff_map_mulVec_unit]
    refine ⟨fun h m hm => ?_, fun h s hs => (htr s).symm.trans (h _ (by omega))⟩
    by_cases hlow : m < -N
    · exact LaurentSeries.coeff_windowVec_of_not_mem z _ (Or.inl hlow)
    · have h2 := htr ⟨(m + N).toNat, by omega⟩
      simp only [show ((m + N).toNat : ℤ) - N = m by omega] at h2
      exact h2.trans (h _ (show (m + N).toNat < N by omega))
  simp only [modelWindow, Set.mem_ofPred_eq, hl, hr, hu]
  exact ⟨fun h => ⟨fun j => ⟨fun a => h _, fun a => h _⟩, h _⟩,
    fun h i => match i with
      | .inl ⟨j, .inl a⟩ => (h.1 j).1 a
      | .inl ⟨j, .inr a⟩ => (h.1 j).2 a
      | .inr () => h.2⟩

end Conjugate

/-- **The model.**  Some weight representation with generating coefficients has the bounded loops
as the loops of lattice in the band, and their model windows as windows in some coordinates. -/
theorem exists_windowModel {X : Type*} [AddCommGroup X] (T : H →ₐc[k] AddMonoidAlgebra k X) :
    ∃ (n : ℕ) (_ : NeZero n) (V : HopfAlgebra.WeightRep T n),
      Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤ ∧
      (∀ N g, InBand N (V.lattice g) ↔ ρ.IsBounded N g) ∧
      ∀ N, ∃ L : (Fin n × Fin (2 * N) → k) ≃ₗ[k] (ρ.ModelSlots N → k),
        ∀ g, ρ.IsBounded N g → ∀ x, x ∈ bandWindow N (V.lattice g) ↔ L x ∈ ρ.modelWindow N g := by
  classical
  let e : ρ.ModelIndex ≃ Fin (Fintype.card ρ.ModelIndex) := Fintype.equivFin _
  obtain ⟨V, ⟨P, Q, hPQ, hQP⟩, hgen, hB⟩ := HopfAlgebra.exists_weightRep_conjugate T
    (ρ.isComatrix_modelCoeff e) (ρ.adjoin_modelCoeff e)
  refine ⟨_, ⟨Fintype.card_ne_zero⟩, V, hgen, fun N g =>
    ρ.inBand_lattice_iff_isBounded V e hQP hB N g, fun N => ?_⟩
  let σ : ρ.ModelSlots N ≃ Fin (Fintype.card ρ.ModelIndex) × Fin (2 * N) :=
    { toFun := Sum.elim (fun q => Sum.elim
          (fun p => (e (.inl ⟨q.1, .inl p.down.1⟩), p.down.2))
          (fun p => (e (.inl ⟨q.1, .inr p.down.1⟩), p.down.2.rev)) q.2)
        fun s => (e (.inr ()), s)
      invFun := fun x => Sum.elim (fun q => .inl ⟨q.1, Sum.elim
          (fun a => .inl (ULift.up (a, x.2))) (fun a => .inr (ULift.up (a, x.2.rev))) q.2⟩)
        (fun _ => .inr x.2) (e.symm x.1)
      left_inv := by rintro (⟨j, p | p⟩ | s) <;> simp
      right_inv := by
        rintro ⟨i, s⟩
        obtain ⟨i, rfl⟩ := e.surjective i
        rcases i with ⟨j, a | a⟩ | ⟨⟩ <;> simp }
  let rowEquiv : (Fin (Fintype.card ρ.ModelIndex) × Fin (2 * N) → k) ≃ₗ[k]
      (Fin (Fintype.card ρ.ModelIndex) × Fin (2 * N) → k) :=
    { toFun := fun x p => ∑ q, P p.1 q * x (q, p.2)
      map_add' := fun x y => funext fun p => by simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => funext fun p => by simp [Finset.mul_sum, mul_left_comm]
      invFun := fun x p => ∑ q, Q p.1 q * x (q, p.2)
      left_inv := fun x => funext fun p => by
        change (Q *ᵥ (P *ᵥ fun q => x (q, p.2))) p.1 = _
        rw [Matrix.mulVec_mulVec, hQP, Matrix.one_mulVec]
      right_inv := fun x => funext fun p => by
        change (P *ᵥ (Q *ᵥ fun q => x (q, p.2))) p.1 = _
        rw [Matrix.mulVec_mulVec, hPQ, Matrix.one_mulVec] }
  exact ⟨rowEquiv.trans (LinearEquiv.funCongrLeft k k σ), fun g hg x =>
    ρ.mem_bandWindow_iff_modelWindow V e hQP hB x hg _
      (fun j p => rfl) (fun j p => rfl) fun s => rfl⟩

end LanglandsStatement.MatrixRealisation

end
