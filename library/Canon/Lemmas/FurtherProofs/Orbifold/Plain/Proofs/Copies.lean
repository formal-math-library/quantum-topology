/-
Copies of closed three-manifolds and of bordisms between them over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Matrices.Signed
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Complex
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Proofs.Bordisms

/-!
# Copies over orbifolds

Closed three-manifolds with data of their instanton homology have copies among the orbifolds with
such data.  Bordisms between the manifolds have copies between the orbifolds, on which the numbers
of solutions are the same.

## Main definitions

* `FurtherProofs.InstantonKnot.officialNumbers`: the numbers of solutions on bordisms between
  closed three-manifolds, for the official orientations.
* `FurtherProofs.Orbifold.FloerSlice.IsCopy A N φ e`: copies.

## Main results

* `FurtherProofs.Orbifold.FloerSlice.exists_isCopy`: copies of closed three-manifolds exist.
* `FurtherProofs.Orbifold.Bordism.exists_copy`: **copies of bordisms.**
-/

open scoped Manifold ContDiff Quaternion
open Set Function Manifold

noncomputable section

namespace FurtherProofs

/-- **The numbers of solutions on bordisms** for the official orientations. -/
def InstantonKnot.officialNumbers : InstantonKnot.SignedNumbers :=
  signedNumbers isOfficial_officialSigns nonempty_signSystem_officialSigns
    exists_hasOfficialSigns_officialSigns

namespace Orbifold

open OrbifoldSpace
open InstantonKnot (officialNumbers)

namespace FloerSlice

/-- The slice `N` is the closed three-manifold `A` as an orbifold.  The points and the generators
are identified by `φ` and `e`. -/
inductive IsCopy (A : InstantonKnot.FloerSlice) :
    (N : FloerSlice) → (A.Space ≃ₜ N.Space) → (N.Generator ≃ A.Generator) → Prop
  | plain : IsCopy A (plainFloer A) (.refl A.Space) (plainGenerator A)

theorem exists_isCopy (A : InstantonKnot.FloerSlice) :
    ∃ (N : FloerSlice) (φ : A.Space ≃ₜ N.Space) (e : N.Generator ≃ A.Generator), N.IsCopy A φ e :=
  ⟨_, _, _, .plain⟩

namespace IsCopy

variable {A : InstantonKnot.FloerSlice} {N : FloerSlice} {φ : A.Space ≃ₜ N.Space}
  {e : N.Generator ≃ A.Generator}

attribute [local instance] plainSpace in
theorem isWindow (h : N.IsCopy A φ e) : N.bundle.IsWindow A.bundle.toMetricBundle φ := by
  cases h
  exact (isPlain_plainSlice (N := A.datum)).toIsWindow

theorem regular_eq (h : N.IsCopy A φ e) : (regular : Set (Cover (𝓡 3) N.Space)) = univ := by
  cases h
  rfl

theorem isPlain (h : N.IsCopy A φ e) : N.IsPlain A e := by
  cases h
  exact ⟨degree_plainFloer, differential_plainFloer⟩

private theorem plainFloer_eq (h : N.IsCopy A φ e) : plainFloer A = N := by
  cases h
  rfl

private theorem eq_refl {φ : A.Space ≃ₜ (plainFloer A).Space} {e}
    (h : (plainFloer A).IsCopy A φ e) : φ = .refl A.Space ∧ e = plainGenerator A := by
  cases h
  exact ⟨rfl, rfl⟩

end IsCopy

end FloerSlice

attribute [local instance] plainSpace in
/-- **Copies of bordisms** between closed three-manifolds, with the same numbers of solutions. -/
theorem Bordism.exists_copy {ι κ : Type} {A : ι → InstantonKnot.FloerSlice}
    {A' : κ → InstantonKnot.FloerSlice} {N : ι → FloerSlice} {N' : κ → FloerSlice}
    {φ : ∀ i, (A i).Space ≃ₜ (N i).Space} {φ' : ∀ k, (A' k).Space ≃ₜ (N' k).Space}
    {e : ∀ i, (N i).Generator ≃ (A i).Generator} {e' : ∀ k, (N' k).Generator ≃ (A' k).Generator}
    (h : ∀ i, (N i).IsCopy (A i) (φ i) (e i)) (h' : ∀ k, (N' k).IsCopy (A' k) (φ' k) (e' k))
    (X₀ : InstantonKnot.Bordism A A') :
    ∃ (X : Bordism N N') (Φ : X₀.Space ≃ₜ X.Space),
      X.bundle.IsWindow X₀.bundle.toMetricBundle Φ ∧
      (regular : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 3)) X.Space)) = univ ∧
      (∀ i p, p.1 < 0 → X.incoming i (p.1, φ i p.2) = Φ (X₀.incoming i p)) ∧
      (∀ k p, 0 < p.1 → X.outgoing k (p.1, φ' k p.2) = Φ (X₀.outgoing k p)) ∧
      ∀ {r r' c₀}, officialNumbers.IsCount X₀ r r' c₀ → ∃ c, X.IsCount r r' c ∧
        c₀ = fun x y => (c (fun i => (e i).symm (x i)) fun k => (e' k).symm (y k) : ℂ) := by
  obtain rfl : (fun i => plainFloer (A i)) = N := funext fun i => (h i).plainFloer_eq
  obtain rfl : (fun k => plainFloer (A' k)) = N' := funext fun k => (h' k).plainFloer_eq
  obtain rfl : φ = fun i => .refl (A i).Space := funext fun i => (h i).eq_refl.1
  obtain rfl : φ' = fun k => .refl (A' k).Space := funext fun k => (h' k).eq_refl.1
  obtain rfl : e = fun i => plainGenerator (A i) := funext fun i => (h i).eq_refl.2
  obtain rfl : e' = fun k => plainGenerator (A' k) := funext fun k => (h' k).eq_refl.2
  refine ⟨plainBordism X₀, .refl X₀.Space,
    (isPlain_plainBundle X₀.bundle.toMetricBundle).toIsWindow, rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun hc₀ => ?_⟩
  obtain ⟨c, hc, h1⟩ := exists_isCount_plainBordism hc₀
  exact ⟨c, hc, funext fun x => funext fun y => by simp [h1]⟩

end Orbifold

end FurtherProofs
