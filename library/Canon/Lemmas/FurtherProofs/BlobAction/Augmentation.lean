/-
Naturality of the map from the homotopy colimit to a value of the functor.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.PointwiseEquivalence

/-!
# Naturality of the augmentation

The map from the homotopy colimit of a functor to its value at a larger element is compatible with
natural maps of functors.

## Main definitions

* `FurtherProofs.BlobAction.CoefficientsHom.complexMap`: the map of the values.

## Main results

* `FurtherProofs.BlobAction.CoefficientsHom.augmentation_complexMap`.
-/

open CategoryTheory

noncomputable section

universe u v w

namespace FurtherProofs.BlobAction.CoefficientsHom

variable {k : Type u} [CommRing k] {P P' : Type v} [Preorder P] [Preorder P']
  {F : Coefficients.{u, v, w} k P} {F' : Coefficients.{u, v, w} k P'} {f : P →o P'}
  (φ : CoefficientsHom F F' f) {S : Set P} {S' : Set P'} (hS : ∀ p ∈ S, f p ∈ S') {V : P} {V' : P'}
  (hV : f V ≤ V')

/-- The map of the value at an element to the value at another one. -/
def complexMap : F.complex V ⟶ F'.complex V' :=
  homMk (fun n => F'.res n hV ∘ₗ φ.app n V) fun n x =>
    (F'.d_res n hV _).trans (congrArg (F'.res n hV) (φ.d_app n V x))

theorem coeffPart_chainsAt (n : ℕ) (z : F.chains S n V) :
    F'.coeffPart S' V' n (φ.chainsAt hS hV n z) =
      F'.res n hV (φ.app n V (F.coeffPart S V n z)) := by
  refine (F'.coeffPart_res n hV _).trans (congrArg (F'.res n hV) ?_)
  cases n with
  | zero => rfl
  | succ n =>
    refine LinearMap.congr_fun (f := F'.coeffPart S' (f V) (n + 1) ∘ₗ φ.chains hS (n + 1) V)
      (g := φ.app (n + 1) V ∘ₗ F.coeffPart S V (n + 1))
      (F.hom_ext (fun x => ?_) fun r hr hrp y => ?_) z
    · simp
    · rw [LinearMap.comp_apply, chains_cons]
      exact (map_zero (φ.app (n + 1) V)).symm

theorem d_chainsAt (n : ℕ) (z : F.chains S (n + 1) V) :
    F'.dChains S' n V' (φ.chainsAt hS hV (n + 1) z) =
      φ.chainsAt hS hV n (F.dChains S n V z) := by
  rw [chainsAt, LinearMap.comp_apply, F'.dChains_res, φ.d_chains]
  rfl

/-- **Naturality** of the augmentation. -/
theorem augmentation_complexMap : F.augmentation S V ≫ φ.complexMap hV =
    φ.hocolim hS hV ≫ F'.augmentation S' V' := by
  have h (n : ℕ) (y : F.hocolimX S V n) : F'.res n hV (φ.app n V (F.hocolimε S V n y)) =
      F'.hocolimε S' V' n (hocolimMap (φ.chainsAt hS hV) n y) := by
    have h := F'.coeffPart_d n (φ.chainsAt hS hV (n + 1) (F.hocolimι S V n y))
    rwa [coeffPart_chainsAt, F.coeffPart_ι, map_zero, map_zero, map_zero, zero_add, d_chainsAt,
      coeffPart_chainsAt] at h
  exact HomologicalComplex.hom_ext _ _ fun n => ModuleCat.hom_ext (LinearMap.ext (h n))

end FurtherProofs.BlobAction.CoefficientsHom

end
