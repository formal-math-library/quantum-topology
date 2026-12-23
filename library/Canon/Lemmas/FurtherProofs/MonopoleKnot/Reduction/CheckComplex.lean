/-
The complexes of classes that are not torsion, for all data.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.ExistsOrientations
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Continuation.ActionCommutes
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Homology

/-!
# Complexes of classes that are not torsion

If the first Chern class of a spin-c structure is not torsion, there are no reducible monopoles, and
finitely many classes of monopoles.  So the matrices of the monopole Floer groups have finitely many
entries, the square of the differential is zero, and it commutes with `U`.

## Main results

* `MonopoleFloer.isComplex_checkMatrix_of_hasChernValue`: the complex.
* `MonopoleFloer.commute_checkMapMatrix_of_hasChernValue`: the map `U`.
-/

open scoped Manifold ContDiff
open Set Manifold FurtherProofs.MonopoleKnot

namespace MonopoleFloer

/-- Without reducible classes the matrices are those of the irreducible classes, which may have
other names. -/
private theorem exists_linearEquiv {A B : Type*} (φ : B ≃ A) {O S U : Set A} (hO : O = univ)
    (hS : S = ∅) (hU : U = ∅) (n nb m mb : A → A → ℤ) : ∃ f : (↥(O ∪ S) →₀ ℤ) ≃ₗ[ℤ] (B →₀ ℤ),
      (∀ v, f (matrixEndomorphism (checkMatrix O S U n nb) v) =
        matrixEndomorphism (fun a b => n (φ a) (φ b)) (f v)) ∧
      ∀ v, f (matrixEndomorphism (checkMapMatrix O S U n nb m mb) v) =
        matrixEndomorphism (fun a b => m (φ a) (φ b)) (f v) := by
  subst hO hS hU
  have h0 (x : A) : x ∈ (univ ∪ ∅ : Set A) := Or.inl trivial
  exact ⟨Finsupp.domLCongr ((Equiv.subtypeUnivEquiv h0).trans φ.symm),
    domLCongr_matrixEndomorphism _ fun x y => (if_pos trivial).trans (by simp),
    domLCongr_matrixEndomorphism _ fun x y => (if_pos trivial).trans (by simp)⟩

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y] [MeasurableSpace Y]
  [BorelSpace Y] {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {θ : Y → ℂ} {k : ℤ} (hk : k ≠ 0)
  (hθ : HasChernValue o s θ k) (h : IsFloerDatum o s he u q) (d : OrientationData he u q)
include hk hθ h

/-- **The “to” complex** of a class that is not torsion is a complex. -/
theorem isComplex_checkMatrix_of_hasChernValue :
    let δ := checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (integralRigid d) (integralRigidReducible d)
    (∀ x, {y | δ x y ≠ 0}.Finite) ∧
      (∀ a b, {c | integralRigidReducible d a c * integralRigid d c b ≠ 0}.Finite) ∧
        ∀ x, matrixEndomorphism δ (matrixEndomorphism δ x) = 0 := by
  borelize Y
  let N := FramedSlice.FloerData.ofChernValue hk hθ h d
  have hi : FurtherProofs.MonopoleKnot.IsIrreducible he u q := N.isIrreducible
  have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
  have : Finite (CriticalClass he u q) := .of_equiv _ N.classEquiv
  let M : CountedDatum := ⟨N.toSliceDatum, N.isRegular, N.orientation⟩
  obtain ⟨f, hf, -⟩ := exists_linearEquiv (A := CriticalClass he u q) N.classEquiv
    (irreducibleClasses_eq_univ hi) (stableClasses_eq_empty hi) (unstableClasses_eq_empty hi)
    (integralRigid d) (integralRigidReducible d) 0 0
  refine ⟨fun x => toFinite _, fun a b => toFinite _, fun x => f.injective ?_⟩
  rw [hf, hf, map_zero]
  exact LinearMap.congr_fun M.differential_comp_self (f x)

/-- **The map `U`** of a class that is not torsion commutes with the differential. -/
theorem commute_checkMapMatrix_of_hasChernValue {p : Y}
    (σ : {σ : BlownUp Y → ℂ // IsGenericSection he u q p σ}) :
    let δ := checkMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (integralRigid d) (integralRigidReducible d)
    let v := checkMapMatrix (irreducibleClasses he u q) (stableClasses he u q)
      (unstableClasses he u q) (integralRigid d) (integralRigidReducible d) (integralCut d σ)
      (integralCutReducible d σ)
    (∀ x, {y | v x y ≠ 0}.Finite) ∧
      (∀ a b, {c | integralRigidReducible d a c * integralCut d σ c b +
        integralCutReducible d σ a c * integralRigid d c b ≠ 0}.Finite) ∧
          Commute (matrixEndomorphism v) (matrixEndomorphism δ) := by
  borelize Y
  let N := FramedSlice.FloerData.ofChernValue hk hθ h d
  have hi : FurtherProofs.MonopoleKnot.IsIrreducible he u q := N.isIrreducible
  have : Finite N.CriticalClass := N.isRegular.finite_criticalClass
  have : Finite (CriticalClass he u q) := .of_equiv _ N.classEquiv
  let M : CountedDatum := ⟨N.toSliceDatum, N.isRegular, N.orientation⟩
  obtain ⟨f, hf, hf'⟩ := exists_linearEquiv (A := CriticalClass he u q) N.classEquiv
    (irreducibleClasses_eq_univ hi) (stableClasses_eq_empty hi) (unstableClasses_eq_empty hi)
    (integralRigid d) (integralRigidReducible d) (integralCut d σ) (integralCutReducible d σ)
  refine ⟨fun x => toFinite _, fun a b => toFinite _, LinearMap.ext fun x => f.injective ?_⟩
  rw [Module.End.mul_apply, Module.End.mul_apply, hf, hf', hf', hf]
  exact LinearMap.congr_fun (M.commute_integralCut σ).eq (f x)

end MonopoleFloer
