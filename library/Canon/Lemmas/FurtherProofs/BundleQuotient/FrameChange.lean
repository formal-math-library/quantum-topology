import Canon.Lemmas.ClassicalLanglands.BunG.Universal.FrameLocus
import Canon.Lemmas.FurtherProofs.BundleQuotient.Blocks
import Canon.Lemmas.FurtherProofs.BundleQuotient.Theta
import Mathlib.LinearAlgebra.Matrix.Basis

/-!
# Changes of frames

Two frames of the sections of a twisted bundle differ by an invertible matrix over the parameters,
which is in blocks if the frames are. So whether a determinant is invertible does not depend on the
frame.

## Main results

* `BundleQuotient.Setting.exists_isUnit_matrix`: two frames in blocks differ by an invertible matrix
  in blocks.
* `BundleQuotient.Setting.IsThetaFrame.of_isFrame`: if one frame in blocks has an invertible
  determinant then all do.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)
open ClassicalLanglands.Picard (TwoChartCurve)
open ClassicalLanglands.BunG (TwoChartTorsor)

universe u

namespace ClassicalLanglands.BunG.TwoChartTorsor

attribute [local instance] AffineTorsor.rowsModule

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {n : ℕ} {c : Fin n → Fin n → H} {T : TwoChartTorsor H C R} {m : ℤ} {a : ℕ}

/-- A frame is a basis of the sections. -/
theorem IsFrame.exists_basis {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v) :
    ∃ b : Module.Basis (Fin a) R (LinearMap.ker (T.cechBase c m)), ∀ i, (b i).1 = v i := by
  obtain ⟨hinj, hrange⟩ := T.isFrame_iff.1 hv
  refine ⟨(Pi.basisFun R (Fin a)).map
    (LinearEquiv.ofInjective _ hinj ≪≫ₗ LinearEquiv.ofEq _ _ hrange), fun i ↦ ?_⟩
  simp [Fintype.linearCombination_apply_single]

/-- A frame stays one in another order. -/
theorem IsFrame.comp_equiv {a' : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v)
    (σ : Fin a' ≃ Fin a) : T.IsFrame c m (v ∘ σ) := by
  obtain ⟨b, hb⟩ := hv.exists_basis
  convert T.isFrame_of_basis (b.reindex σ.symm) using 2 with i
  simp [hb]

/-- The members of a basis of the sections are combinations of another one. -/
theorem sum_baseSMul_toMatrix {a' : ℕ} (b : Module.Basis (Fin a) R (LinearMap.ker (T.cechBase c m)))
    (b' : Module.Basis (Fin a') R (LinearMap.ker (T.cechBase c m))) (j : Fin a') :
    ∑ i, T.baseSMul c (b.toMatrix b' i j) (b i).1 = (b' j).1 := by
  rw [← b.sum_toMatrix_smul_self b' j, Submodule.coe_sum]
  rfl

/-- Two frames are combinations of each other with inverse matrices. -/
theorem IsFrame.exists_matrix {a' : ℕ} {v : Fin a → T.P₀.rows c × T.P₁.rows c}
    {w : Fin a' → T.P₀.rows c × T.P₁.rows c} (hv : T.IsFrame c m v) (hw : T.IsFrame c m w) :
    ∃ (M : Matrix (Fin a) (Fin a') R) (N : Matrix (Fin a') (Fin a) R), M * N = 1 ∧ N * M = 1 ∧
      (∀ j, ∑ i, T.baseSMul c (M i j) (v i) = w j) ∧
        ∀ j, ∑ i, T.baseSMul c (N i j) (w i) = v j := by
  obtain ⟨b, hb⟩ := hv.exists_basis
  obtain ⟨b', hb'⟩ := hw.exists_basis
  simp only [← hb, ← hb']
  exact ⟨_, _, b.toMatrix_mul_toMatrix_flip b', b'.toMatrix_mul_toMatrix_flip b,
    sum_baseSMul_toMatrix b b', sum_baseSMul_toMatrix b' b⟩

/-- Two frames differ by an invertible matrix. -/
theorem IsFrame.exists_isUnit_matrix {v w : Fin a → T.P₀.rows c × T.P₁.rows c}
    (hv : T.IsFrame c m v) (hw : T.IsFrame c m w) :
    ∃ M : Matrix (Fin a) (Fin a) R, IsUnit M ∧ ∀ j, ∑ i, T.baseSMul c (M i j) (v i) = w j := by
  obtain ⟨M, N, h, h', hM, -⟩ := hv.exists_matrix hw
  exact ⟨M, ⟨⟨M, N, h, h'⟩, rfl⟩, hM⟩

/-- The Gram matrices after a change of the sections. -/
theorem IsGram.mul_mul {σ : Equiv.Perm (Fin n)} {v w : Fin a → T.P₀.rows c × T.P₁.rows c} {G₀ G₁}
    (hG : T.IsGram σ v G₀ G₁) {M : Matrix (Fin a) (Fin a) R}
    (h : ∀ j, ∑ i, T.baseSMul c (M i j) (v i) = w j) :
    T.IsGram σ w (M.transpose.map (algebraMap R _) * G₀ * M.map (algebraMap R _))
      (M.transpose.map (algebraMap R _) * G₁ * M.map (algebraMap R _)) := by
  have key : ∀ {A : Type u} [CommRing A] [Algebra k A] {P : AffineTorsor k H (R ⊗[k] A)}
      {v w : Fin a → P.rows c} {G : Matrix (Fin a) (Fin a) (R ⊗[k] A)},
      (∀ i j, algebraMap (R ⊗[k] A) P (G i j) =
        ∑ l, (v i : Fin n → P) l * (v j : Fin n → P) (σ l)) →
      (∀ j, ∑ i, (M i j ⊗ₜ[k] (1 : A)) • v i = w j) → ∀ i j, algebraMap (R ⊗[k] A) P
        ((M.transpose.map (algebraMap R (R ⊗[k] A)) * G * M.map (algebraMap R (R ⊗[k] A)) :
          Matrix (Fin a) (Fin a) (R ⊗[k] A)) i j) =
          ∑ l, (w i : Fin n → P) l * (w j : Fin n → P) (σ l) := by
    intro A _ _ P v w G hG h i j
    have hw : ∀ j l, (w j : Fin n → P) l =
        ∑ i, algebraMap (R ⊗[k] A) P (algebraMap R _ (M i j)) * (v i : Fin n → P) l := fun j l ↦ by
      rw [← h j, Submodule.coe_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ Algebra.smul_def _ _
    simp only [hw, Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, map_sum, map_mul,
      hG, Finset.sum_mul, Finset.mul_sum]
    refine (Finset.sum_comm.trans <| Finset.sum_congr rfl fun q _ ↦ Finset.sum_comm.trans <|
      Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_).symm
    ring
  exact ⟨key hG.1 fun j ↦ (Prod.fst_sum ..).symm.trans (congrArg Prod.fst (h j)),
    key hG.2 fun j ↦ (Prod.snd_sum ..).symm.trans (congrArg Prod.snd (h j))⟩

end ClassicalLanglands.BunG.TwoChartTorsor

namespace BundleQuotient.BlockRepresentation

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} (V : BlockRepresentation k H) {T : TwoChartTorsor H C R}

/-- The components in different blocks of a component vanish. -/
theorem component_component_of_ne {b b' : ℕ} (hb : b ≠ b')
    (x : T.P₀.rows V.c × T.P₁.rows V.c) : V.component T b (V.component T b' x) = 0 := by
  have key : ∀ {B : Type u} [CommRing B] [Algebra k B] {P : AffineTorsor k H B} (v : P.rows V.c),
      V.rowComponent P b (V.rowComponent P b' v) = 0 := fun v ↦ Subtype.ext (funext fun i ↦ by
    simp only [rowComponent_apply]
    split_ifs with h h'
    exacts [absurd (h.symm.trans h') hb, rfl, rfl])
  exact Prod.ext (key x.1) (key x.2)

/-- Combinations of a frame in blocks that are in blocks have coefficients in blocks. -/
theorem eq_zero_of_sum_baseSMul {m : ℤ} {a : ℕ} {v : Fin a → T.P₀.rows V.c × T.P₁.rows V.c}
    (hv : T.IsFrame V.c m v) {β : Fin a → ℕ} (hβ : ∀ i, V.component T (β i) (v i) = v i) {b : ℕ}
    {r : Fin a → R} (hr : V.component T b (∑ i, T.baseSMul V.c (r i) (v i)) =
      ∑ i, T.baseSMul V.c (r i) (v i)) {i : Fin a} (hi : β i ≠ b) : r i = 0 := by
  have h0 : ∀ i, b ≠ β i → V.component T b (v i) = 0 := fun i hb ↦ by
    rw [← hβ i, V.component_component_of_ne hb]
  have h1 : ∑ i, T.baseSMul V.c (if β i = b then r i else 0) (v i) =
      ∑ i, T.baseSMul V.c (r i) (v i) := by
    rw [← hr, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [V.component_baseSMul]
    split_ifs with e
    · rw [← e, hβ]
    · rw [h0 i (Ne.symm e)]
      simp [TwoChartTorsor.baseSMul, Prod.mk_zero_zero]
  have hmem : ∑ i, T.baseSMul V.c (r i) (v i) ∈ T.sections V.c m :=
    sum_mem fun i _ ↦ by rw [LinearMap.mem_ker, T.cech_baseSMul, hv.mem i, smul_zero]
  have h2 := congrFun ((hv.existsUnique _ hmem).unique h1 rfl) i
  rw [if_neg hi] at h2
  exact h2.symm

end BundleQuotient.BlockRepresentation

namespace BundleQuotient.Setting

variable {k H R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing R] [Algebra k R]
  {C : TwoChartCurve k} {D : Setting C H} {T : TwoChartTorsor H C R} {m : ℤ} {a : ℕ} {β : Fin a → ℕ}
  {v w : Fin a → T.P₀.rows D.c × T.P₁.rows D.c}

/-- Two frames in blocks differ by an invertible matrix in blocks. -/
theorem exists_isUnit_matrix (hv : T.IsFrame D.c m v) (hw : T.IsFrame D.c m w)
    (hvβ : ∀ i, D.component T (β i) (v i) = v i) (hwβ : ∀ i, D.component T (β i) (w i) = w i) :
    ∃ M : Matrix (Fin a) (Fin a) R, IsUnit M ∧ (∀ i j, β i ≠ β j → M i j = 0) ∧
      ∀ j, ∑ i, T.baseSMul D.c (M i j) (v i) = w j := by
  obtain ⟨M, hM, h⟩ := hv.exists_isUnit_matrix hw
  exact ⟨M, hM, fun i j hij ↦ D.eq_zero_of_sum_baseSMul (r := fun i ↦ M i j) hv hvβ
    (by rw [h, hwβ]) hij, h⟩

/-- Frames in blocks with an invertible determinant. -/
theorem IsThetaFrame.of_isUnit_theta {l : Fin (D.r * D.e) → Fin D.r → k}
    {w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hT : Function.Surjective (T.cech D.c (D.m - 1)))
    (hw : T.IsFrame D.c D.m w) (hwβ : ∀ i, D.component T (D.frameBlock i) (w i) = w i) {G₀ G₁}
    (hG : T.IsGram D.σ w G₀ G₁) (hθ : IsUnit (D.theta l l G₀)) : D.IsThetaFrame l T w where
  surjective_cech := hT
  isFrame := hw
  fst_eq_zero j := (D.component_eq_self_iff.1 (hwβ j)).1
  snd_eq_zero j := (D.component_eq_self_iff.1 (hwβ j)).2
  isUnit_theta _ _ hG' := (hG.unique hG').1 ▸ hθ

/-- **Whether the determinant is invertible does not depend on the frame.** -/
theorem IsThetaFrame.of_isFrame {l : Fin (D.r * D.e) → Fin D.r → k}
    {v w : Fin D.a → T.P₀.rows D.c × T.P₁.rows D.c} (hv : D.IsThetaFrame l T v)
    (hw : T.IsFrame D.c D.m w) (hwβ : ∀ i, D.component T (D.frameBlock i) (w i) = w i) :
    D.IsThetaFrame l T w := by
  obtain ⟨M, hM, h⟩ := hv.isFrame.exists_isUnit_matrix hw
  obtain ⟨G₀, G₁, hG⟩ := T.exists_isGram D.isSelfPairing v
  refine .of_isUnit_theta hv.surjective_cech hw hwβ (hG.mul_mul h) ?_
  rw [theta_mul_mul]
  exact (((Matrix.isUnit_iff_isUnit_det M).1 hM).pow _).mul (hv.isUnit_theta G₀ G₁ hG)

end BundleQuotient.Setting
