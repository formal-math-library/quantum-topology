/-
The Cartan datum of the untwisted affine type of a finite type.
-/
import Canon.Lemmas.RootSystem.HighestExists
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.MarkTwoThree
import Canon.Lemmas.RootSystem.FiniteType
import Canon.RootSystem.Highest

/-!
# The untwisted affine Cartan datum

For a datum of finite type with highest root `θ` the affine datum on `Option I` has the node
`none` with root `-θ`: its pairings are those of the roots `-θ` and `α_i` for the invariant form.

## Main definitions

* `GarsideBaxter.Loop.affineRoot`, `GarsideBaxter.Loop.affineDatum`.
-/

open QuantumGroup

namespace GarsideBaxter.Loop

variable {I : Type} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- The root of an affine node in the root lattice of the finite datum. -/
noncomputable def affineRoot : Option I → I → ℤ
  | none => -C.highestRoot
  | some i => Pi.single i 1

/-- The symmetrisers of the affine nodes: half the square lengths of their roots. -/
noncomputable def affineSymmetriser : Option I → ℕ
  | none => (C.rootNorm C.highestRoot).toNat / 2
  | some i => C.d i

variable {C}

omit [DecidableEq I] in
/-- The symmetriser of the node `0` is half the square length of the highest root. -/
theorem rootNorm_highestRoot (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    C.rootNorm C.highestRoot = 2 * (affineSymmetriser C none : ℤ) := by
  obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form (hC.isGreatest_highestRoot hind).1
  simp only [affineSymmetriser, hi]
  omega

/-- The untwisted affine Cartan datum: node `none` carries the root `-θ`. -/
noncomputable def affineDatum (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    CartanDatum (Option I) where
  cartan a b := match a, b with
    | none, none => 2
    | none, some j => -C.corootPairing C.highestRoot (C.toWeight (Pi.single j 1))
    | some i, none => -C.toWeight C.highestRoot i
    | some i, some j => C.cartan i j
  d := affineSymmetriser C
  cartan_diag a := by
    cases a with
    | none => rfl
    | some i => exact C.cartan_diag i
  cartan_nonpos a b hab := by
    cases a with
    | none =>
      cases b with
      | none => exact absurd rfl hab
      | some j =>
        have hθ := (hC.isGreatest_highestRoot hind).1
        have h := C.corootPairing_mul_rootNorm hθ (C.toWeight (Pi.single j 1))
        rw [C.form_toWeight_comm, C.form_single_left] at h
        have hN := C.rootNorm_pos_of_mem_roots hθ
        have hnn : (0 : ℤ) ≤
            C.corootPairing C.highestRoot (C.toWeight (Pi.single j 1)) *
              C.rootNorm C.highestRoot := by
          rw [h]
          exact mul_nonneg two_pos.le
            (mul_nonneg (Int.natCast_nonneg _)
              (CartanDatum.IsFiniteType.toWeight_highestRoot_nonneg C hC hind j))
        exact neg_nonpos.2 (nonneg_of_mul_nonneg_left hnn hN)
    | some i =>
      cases b with
      | none =>
        exact neg_nonpos.2 (CartanDatum.IsFiniteType.toWeight_highestRoot_nonneg C hC hind i)
      | some j => exact C.cartan_nonpos i j fun h => hab (congrArg some h)
  d_pos a := by
    cases a with
    | none =>
      have h := rootNorm_highestRoot hC hind
      have hN := C.rootNorm_pos_of_mem_roots (hC.isGreatest_highestRoot hind).1
      omega
    | some i => exact C.d_pos i
  symm a b := by
    have hkey : ∀ j, (affineSymmetriser C none : ℤ) *
        -C.corootPairing C.highestRoot (C.toWeight (Pi.single j 1)) =
          (C.d j : ℤ) * -C.toWeight C.highestRoot j := fun j => by
      have h := C.corootPairing_mul_rootNorm (hC.isGreatest_highestRoot hind).1
        (C.toWeight (Pi.single j 1))
      rw [rootNorm_highestRoot hC hind, C.form_toWeight_comm, C.form_single_left] at h
      linarith
    cases a with
    | none => cases b with
      | none => rfl
      | some j => exact hkey j
    | some i => cases b with
      | none => exact (hkey i).symm
      | some j => exact C.symm i j

variable {hC : C.IsFiniteType} {hind : C.IsIndecomposable}

/-- The affine pairing is the invariant form of the roots of the nodes. -/
theorem affineDatum_pairing (a b : Option I) :
    (affineDatum hC hind).pairing a b = C.form (affineRoot C a) (C.toWeight (affineRoot C b)) := by
  cases a with
  | none =>
    cases b with
    | none =>
      simp only [CartanDatum.pairing, affineDatum, affineRoot, C.toWeight_neg]
      rw [show C.form (-C.highestRoot) (-C.toWeight C.highestRoot) = C.rootNorm C.highestRoot by
          simp [CartanDatum.form, CartanDatum.rootNorm],
        rootNorm_highestRoot hC hind]
      ring
    | some j =>
      rw [CartanDatum.pairing, (affineDatum hC hind).symm none (some j)]
      simp only [affineDatum, affineSymmetriser, affineRoot]
      rw [show C.form (-C.highestRoot) (C.toWeight (Pi.single j 1)) =
          -C.form C.highestRoot (C.toWeight (Pi.single j 1)) by simp [CartanDatum.form],
        C.form_toWeight_comm, C.form_single_left, mul_neg]
  | some i =>
    cases b with
    | none =>
      simp only [CartanDatum.pairing, affineDatum, affineSymmetriser, affineRoot,
        C.form_single_left, C.toWeight_neg, Pi.neg_apply]
    | some j =>
      simp only [CartanDatum.pairing, affineDatum, affineSymmetriser, affineRoot,
        C.form_single_left]
      congr 1
      rw [C.toWeight_apply]
      simp [Pi.single_apply, Finset.sum_ite_eq']

end GarsideBaxter.Loop
