/-
The sum of the fundamental representations of a complex semisimple Lie algebra.
-/
import Canon.Gauge.Connection
import Canon.Lemmas.Lie.CompactReal.DetExp
import Canon.Lemmas.Lie.HighestWeightCharacter.SimpleCoroots
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.RingTheory.RootsOfUnity.Basic

/-!
# The sum of the fundamental representations

The fundamental representations of a complex semisimple Lie algebra add up to a faithful
representation with values in the block diagonal matrices whose blocks have determinant `1`.  The
centraliser of its image among them is finite, and an element of the centraliser is the identity
as soon as it fixes the highest weight vectors.

## Main results

* `Gauge.det_exp_of_trace_eq_zero`
* `LieAlgebra.Basis.exists_fundamental_sum`
-/

open NormedSpace Module Topology Set
open scoped Matrix.Norms.L2Operator

namespace Gauge

variable {m : Type*} [Fintype m] [DecidableEq m]

/-- A matrix that commutes with a representation without invariant subspaces is a scalar. -/
theorem exists_eq_smul_one_of_commute {L : Type*} {k : ℕ} {ρ : L → Matrix (Fin k) (Fin k) ℂ}
    (hk : 0 < k)
    (hirr : ∀ W : Submodule ℂ (Fin k → ℂ), (∀ x, ∀ w ∈ W, (ρ x).mulVec w ∈ W) → W = ⊥ ∨ W = ⊤)
    {Y : Matrix (Fin k) (Fin k) ℂ} (hY : ∀ x, Y * ρ x = ρ x * Y) :
    ∃ c : ℂ, Y = c • 1 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' Y)
  refine ⟨c, Matrix.toLin'.injective (LinearMap.ext fun w => ?_)⟩
  have hw : w ∈ Module.End.eigenspace (Matrix.toLin' Y) c := by
    rcases hirr (Module.End.eigenspace (Matrix.toLin' Y) c) fun x u hu => by
      rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hu ⊢
      rw [Matrix.mulVec_mulVec, hY, ← Matrix.mulVec_mulVec, hu, Matrix.mulVec_smul] with h | h
    · exact absurd h hc
    · rw [h]
      exact Submodule.mem_top
  rw [Module.End.mem_eigenspace_iff] at hw
  rw [hw]
  simp

/-- The determinant of a block diagonal matrix. -/
theorem det_blockDiagonal'_eq_prod {R o : Type*} [CommRing R] [Fintype o] [DecidableEq o]
    {p : o → Type*} [∀ i, Fintype (p i)] [∀ i, DecidableEq (p i)]
    (M : ∀ i, Matrix (p i) (p i) R) : (Matrix.blockDiagonal' M).det = ∏ i, (M i).det := by
  let := LinearOrder.lift' (Fintype.equivFin o) (Equiv.injective _)
  rw [(Matrix.blockTriangular_blockDiagonal' M).det_fintype]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.det_submatrix_equiv_self (Equiv.sigmaSubtype i).symm]
  exact congrArg Matrix.det (Matrix.ext fun x y => Matrix.blockDiagonal'_apply_eq M i x y)

end Gauge

namespace LieAlgebra.Basis

open Gauge

variable {ι L : Type*} [Fintype ι] [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
  {H : LieSubalgebra ℂ L} (b : Basis ι H)

/-- **The sum of the fundamental representations**: a faithful representation `φ`, a group `A` of
matrices of determinant `1` that contains its exponentials and meets its centraliser in a finite
set, and vectors `w i` on which the Cartan subalgebra acts by the fundamental weights and which
determine the central elements of `A`. -/
theorem exists_fundamental_sum [IsKilling ℂ L] [DecidableEq ι] :
    ∃ (N : ℕ) (φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ) (A : Submonoid (Matrix (Fin N) (Fin N) ℂ))
      (w : ι → Fin N → ℂ),
      (∀ x y, φ ⁅x, y⁆ = φ x * φ y - φ y * φ x) ∧ Function.Injective φ ∧
      IsClosed (A : Set (Matrix (Fin N) (Fin N) ℂ)) ∧ (∀ g ∈ A, g.det = 1) ∧
      (∀ x, exp (φ x) ∈ A) ∧ {g | g ∈ A ∧ ∀ x, g * φ x = φ x * g}.Finite ∧
      (∀ X ∈ lieAlgebra A, (∀ x, X * φ x = φ x * X) → X = 0) ∧
      (∀ i, w i ≠ 0) ∧
      (∀ i j, (φ (b.h j)).mulVec (w i) = (if i = j then 1 else 0 : ℂ) • w i) ∧
      ∀ g ∈ A, (∀ x, g * φ x = φ x * g) → (∀ i, g.mulVec (w i) = w i) → g = 1 := by
  obtain ⟨k, ρ, v, hρv⟩ := b.exists_fundamental_representations
  choose hv hρ hirr hwt using hρv
  have hk : ∀ i, 0 < k i := fun i => by
    by_contra h
    have : IsEmpty (Fin (k i)) := by
      rw [Nat.le_zero.1 (not_lt.1 h)]
      infer_instance
    exact hv i (Subsingleton.elim _ _)
  let S := Σ i, Fin (k i)
  let N := Fintype.card S
  let e : S ≃ Fin N := Fintype.equivFin S
  let Ψ₀ : (∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) →ₐ[ℂ] Matrix S S ℂ :=
    { Matrix.blockDiagonal'RingHom (fun i => Fin (k i)) ℂ with
      commutes' := fun c => by
        show Matrix.blockDiagonal' (algebraMap ℂ (∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) c) = _
        rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
          Matrix.blockDiagonal'_smul, Matrix.blockDiagonal'_one] }
  let Ψ : (∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) →ₐ[ℂ] Matrix (Fin N) (Fin N) ℂ :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).toAlgHom.comp Ψ₀
  have hΨinj : Function.Injective Ψ :=
    (Matrix.reindexAlgEquiv ℂ ℂ e).injective.comp Matrix.blockDiagonal'_injective
  have hΨdet : ∀ a, (Ψ a).det = ∏ i, (a i).det := fun a => by
    show (Matrix.reindexAlgEquiv ℂ ℂ e (Matrix.blockDiagonal' a)).det = _
    rw [Matrix.det_reindexAlgEquiv, det_blockDiagonal'_eq_prod]
  let flat : (∀ i, Fin (k i) → ℂ) → S → ℂ := fun f p => f p.1 p.2
  let emb : (∀ i, Fin (k i) → ℂ) → Fin N → ℂ := fun f s => flat f (e.symm s)
  have hev : ∀ f p, emb f (e p) = f p.1 p.2 := fun f p => congrArg (flat f) (e.symm_apply_apply p)
  have hemb : ∀ a f, (Ψ a).mulVec (emb f) = emb fun i => (a i).mulVec (f i) := fun a f =>
    funext fun s => by
      show (((Matrix.blockDiagonal' a).submatrix e.symm e.symm).mulVec (emb f)) s = _
      rw [Matrix.submatrix_mulVec_equiv]
      show ∑ p : S, Matrix.blockDiagonal' a (e.symm s) p * emb f (e p) =
        flat (fun i => (a i).mulVec (f i)) (e.symm s)
      simp only [hev]
      generalize e.symm s = p
      obtain ⟨i, x⟩ := p
      show _ = ((a i).mulVec (f i)) x
      rw [Fintype.sum_sigma, Finset.sum_eq_single i
        (fun j _ hji => Finset.sum_eq_zero fun y _ => by
          rw [Matrix.blockDiagonal'_apply_ne a x y (Ne.symm hji), zero_mul]) (by simp)]
      exact Finset.sum_congr rfl fun y _ => by rw [Matrix.blockDiagonal'_apply_eq]
  let w : ι → Fin N → ℂ := fun i => emb (Pi.single i (v i))
  let φ : L →ₗ[ℂ] Matrix (Fin N) (Fin N) ℂ := Ψ.toLinearMap ∘ₗ LinearMap.pi ρ
  have hφeq : ∀ x, φ x = Ψ fun i => ρ i x := fun _ => rfl
  let +nondep : NormedAlgebra ℚ (Matrix (Fin N) (Fin N) ℂ) := .restrictScalars ℚ ℝ _
  have hexpi : ∀ (a : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) (i), (exp a) i = exp (a i) := by
    intro a i
    let +nondep : NormedAlgebra ℚ (∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) := .restrictScalars ℚ ℝ _
    let +nondep : NormedAlgebra ℚ (Matrix (Fin (k i)) (Fin (k i)) ℂ) := .restrictScalars ℚ ℝ _
    exact map_exp (Pi.evalRingHom (fun j => Matrix (Fin (k j)) (Fin (k j)) ℂ) i)
      (continuous_apply i) a
  have hΨexp : ∀ a, exp (Ψ a) = Ψ (exp a) := fun a => by
    let +nondep : NormedAlgebra ℚ (∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ) := .restrictScalars ℚ ℝ _
    exact (map_exp Ψ Ψ.toLinearMap.continuous_of_finiteDimensional a).symm
  let A : Submonoid (Matrix (Fin N) (Fin N) ℂ) :=
    { carrier := Ψ '' {a | ∀ i, (a i).det = 1}
      one_mem' := ⟨1, fun i => Matrix.det_one, map_one Ψ⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨c, hc, rfl⟩
        exact ⟨a * c, fun i => by rw [Pi.mul_apply, Matrix.det_mul, ha, hc, one_mul],
          map_mul Ψ a c⟩ }
  have hscal : ∀ a, (∀ x, Ψ a * φ x = φ x * Ψ a) → ∀ i, ∃ c : ℂ, a i = c • 1 := fun a ha i =>
    exists_eq_smul_one_of_commute (hk i) (hirr i) fun x => by
      have h := ha x
      rw [hφeq, ← map_mul, ← map_mul] at h
      exact congrFun (hΨinj h) i
  refine ⟨N, φ, A, w, fun x y => ?_, (injective_iff_map_eq_zero _).2 fun x hx => ?_, ?_, ?_,
    fun x => ?_, ?_, ?_, fun i h0 => ?_, fun i j => ?_, ?_⟩
  · rw [hφeq, hφeq, hφeq, ← map_mul, ← map_mul, ← map_sub]
    exact congrArg Ψ (funext fun i => hρ i x y)
  · refine b.eq_zero_of_forall_map_eq_zero ρ hρ v hv hwt fun i => ?_
    rw [hφeq, ← map_zero Ψ] at hx
    exact congrFun (hΨinj hx) i
  · refine (LinearMap.isClosedEmbedding_of_injective (f := Ψ.toLinearMap)
      (LinearMap.ker_eq_bot.2 hΨinj)).isClosedMap _ ?_
    rw [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq ((continuous_apply i).matrix_det) continuous_const
  · rintro _ ⟨a, ha, rfl⟩
    rw [hΨdet, Finset.prod_eq_one fun i _ => ha i]
  · exact ⟨exp fun i => ρ i x, fun i => by
      rw [hexpi, det_exp_of_trace_eq_zero (b.trace_eq_zero (ρ i) (hρ i) x)], (hΨexp _).symm⟩
  · have hfin : {c : ι → ℂ | ∀ i, c i ^ k i = 1}.Finite := by
      refine (Finite.pi fun i => (Polynomial.nthRootsFinset (k i) (1 : ℂ)).finite_toSet).subset ?_
      intro c hc i _
      exact (Polynomial.mem_nthRootsFinset (hk i) (1 : ℂ)).2 (hc i)
    refine (hfin.image fun c => Ψ fun i => c i • 1).subset ?_
    rintro _ ⟨⟨a, ha, rfl⟩, hcomm⟩
    choose c hc using hscal a hcomm
    refine ⟨c, fun i => ?_, congrArg Ψ (funext fun i => (hc i).symm)⟩
    have h := ha i
    rwa [hc, Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin] at h
  · intro X hX hcomm
    have hc : HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
      simpa using hasDerivAt_exp_smul_const X (0 : ℝ)
    obtain ⟨Y, rfl⟩ : X ∈ LinearMap.range Ψ.toLinearMap :=
      ((LinearMap.range Ψ.toLinearMap).restrictScalars ℝ).closed_of_finiteDimensional.mem_of_tendsto
        hc.tendsto_slope_zero (Filter.Eventually.of_forall fun t => by
          obtain ⟨a, -, ha⟩ := hX (0 + t)
          obtain ⟨a₀, -, ha₀⟩ := hX 0
          exact Submodule.smul_mem _ _ (Submodule.sub_mem _ ⟨a, ha⟩ ⟨a₀, ha₀⟩))
    choose c hc' using hscal Y hcomm
    have hc0 : ∀ i, c i = 0 := fun i => by
      have hdet : ∀ t : ℝ, Complex.exp ((t : ℂ) * c i) ^ k i = 1 := fun t => by
        obtain ⟨a, ha, hat⟩ := hX t
        have h1 : a = exp (t • Y) := hΨinj (by
          rw [← hΨexp]
          exact hat.trans (congrArg exp (map_smul Ψ.toLinearMap (t : ℂ) Y).symm))
        have h2 := ha i
        rw [h1, hexpi, Pi.smul_apply, hc', show t • c i • (1 : Matrix (Fin (k i)) (Fin (k i)) ℂ) =
          algebraMap ℂ _ ((t : ℂ) * c i) by
            rw [Algebra.algebraMap_eq_smul_one, mul_smul]; rfl,
          ← algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, Matrix.det_smul, Matrix.det_one,
          mul_one, Fintype.card_fin, ← Complex.exp_eq_exp_ℂ] at h2
        exact h2
      have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c i) ^ k i)
          ((k i : ℂ) * c i) 0 := by
        have h := (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (c i)).cexp.comp_ofReal).pow (k i)
        exact h.congr_deriv (by simp)
      have h0 : (k i : ℂ) * c i = 0 := hd.unique
        ((hasDerivAt_const (0 : ℝ) (1 : ℂ)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall hdet))
      exact (mul_eq_zero.1 h0).resolve_left (Nat.cast_ne_zero.2 (hk i).ne')
    rw [show Y = 0 from funext fun i => by rw [hc' i, hc0 i, zero_smul]; rfl, map_zero]
  · refine hv i (funext fun x => ?_)
    have h := congrFun h0 (e ⟨i, x⟩)
    simpa only [w, hev, Pi.single_eq_same, Pi.zero_apply] using h
  · show (Ψ fun l => ρ l (b.h j)).mulVec (emb _) = _
    rw [hemb]
    refine funext fun s => ?_
    show flat (fun l => (ρ l (b.h j)).mulVec ((Pi.single i (v i) : ∀ l, Fin (k l) → ℂ) l))
      (e.symm s) = (if i = j then 1 else 0 : ℂ) * flat (Pi.single i (v i)) (e.symm s)
    generalize e.symm s = p
    obtain ⟨l, x⟩ := p
    simp only [flat]
    rcases eq_or_ne l i with rfl | hl
    · rw [Pi.single_eq_same, hwt, Pi.smul_apply, smul_eq_mul]
    · simp [Pi.single_eq_of_ne hl]
  · rintro _ ⟨a, -, rfl⟩ hcomm hfix
    rw [← map_one Ψ]
    refine congrArg Ψ (funext fun l => ?_)
    obtain ⟨c, hc⟩ := hscal a hcomm l
    obtain ⟨x, hx⟩ := Function.ne_iff.1 (hv l)
    have h := congrFun (hfix l) (e ⟨l, x⟩)
    rw [hemb] at h
    simp only [w, hev, Pi.single_eq_same, hc, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply,
      smul_eq_mul] at h
    rw [hc, mul_right_cancel₀ hx (h.trans (one_mul _).symm), one_smul, Pi.one_apply]

end LieAlgebra.Basis
