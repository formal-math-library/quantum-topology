/-
Monopole Floer groups of classes that are not torsion are unique.
-/
import Canon.Lemmas.MonopoleFloer.Lines.AllPairs
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Floer.Transport
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Reduction.Homology

/-!
# Uniqueness of monopole Floer homology

The monopole Floer group of a spin-c structure with a first Chern class that is not torsion is
unique as a module over the polynomials in `U`.

## Main result

* `MonopoleFloer.nonempty_linearEquiv_of_hasChernValue`
-/

open scoped Manifold ContDiff Polynomial
open Manifold FurtherProofs.MonopoleKnot Set

namespace MonopoleFloer

/-- Without reducible classes the homology is that of the irreducible classes, which may have other
names. -/
private theorem nonempty_linearEquiv {R A B : Type*} [CommRing R] (φ : B ≃ A) {O S U : Set A}
    (hO : O = univ) (hS : S = ∅) (hU : U = ∅) (n nb m mb : A → A → R) :
    Nonempty (matrixModuleHomology (checkMatrix O S U n nb) (checkMapMatrix O S U n nb m mb)
      ≃ₗ[R[X]] matrixModuleHomology (fun a b => n (φ a) (φ b)) fun a b => m (φ a) (φ b)) := by
  subst hO hS hU
  have h0 (x : A) : x ∈ (univ ∪ ∅ : Set A) := Or.inl trivial
  exact FloerAnalysis.nonempty_polynomialHomology_equiv
    (Finsupp.domLCongr ((Equiv.subtypeUnivEquiv h0).trans φ.symm))
    (domLCongr_matrixEndomorphism _ fun x y => (if_pos trivial).trans (by simp))
    (domLCongr_matrixEndomorphism _ fun x y => (if_pos trivial).trans (by simp))

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **The monopole Floer group is unique** if the first Chern class is not torsion. -/
theorem nonempty_linearEquiv_of_hasChernValue {θ : Y → ℂ} {k : ℤ} (hk : k ≠ 0)
    (hθ : HasChernValue o s θ k) {R : Type*} [CommRing R] {V V' : ModuleCat R[X]}
    (hV : IsCheckHomology o s V) (hV' : IsCheckHomology o s V') : Nonempty (V ≃ₗ[R[X]] V') := by
  borelize Y
  obtain ⟨-, e, he, u, q, h, d, p, σ, ⟨g⟩⟩ := hV
  obtain ⟨-, e', he', u', q', h', d', p', σ', ⟨g'⟩⟩ := hV'
  let N := FramedSlice.FloerData.ofChernValue hk hθ h d
  let N' := FramedSlice.FloerData.ofChernValue hk hθ h' d'
  obtain ⟨f⟩ := nonempty_linearEquiv N.classEquiv (irreducibleClasses_eq_univ N.isIrreducible)
    (stableClasses_eq_empty N.isIrreducible) (unstableClasses_eq_empty N.isIrreducible)
    (fun a b => (integralRigid d a b : R)) (fun a b => (integralRigidReducible d a b : R))
    (fun a b => (integralCut d σ a b : R)) (fun a b => (integralCutReducible d σ a b : R))
  obtain ⟨f'⟩ := nonempty_linearEquiv N'.classEquiv (irreducibleClasses_eq_univ N'.isIrreducible)
    (stableClasses_eq_empty N'.isIrreducible) (unstableClasses_eq_empty N'.isIrreducible)
    (fun a b => (integralRigid d' a b : R)) (fun a b => (integralRigidReducible d' a b : R))
    (fun a b => (integralCut d' σ' a b : R)) (fun a b => (integralCutReducible d' σ' a b : R))
  obtain ⟨⟨hu, hs⟩, ⟨hu', hs'⟩⟩ := And.intro h.2.1 h'.2.1
  obtain ⟨F⟩ := CountedDatum.nonempty_linearEquiv_of_isOver
    (N := ⟨N.toSliceDatum, N.isRegular, N.orientation⟩)
    (N' := ⟨N'.toSliceDatum, N'.isRegular, N'.orientation⟩)
    (hs ▸ N.toSliceDatum.isOver_refl h.1 hu) (hs' ▸ N'.toSliceDatum.isOver_refl h'.1 hu') rfl rfl σ
    σ' R
  exact ⟨g.symm.trans (f.trans (F.trans (f'.symm.trans g')))⟩

end MonopoleFloer
