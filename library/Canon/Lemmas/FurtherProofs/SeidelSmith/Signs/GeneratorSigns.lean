/-
The signed complex of two subsets under signs of the common points.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Complex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.BlockMatrix
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.CarriedComplex
import Canon.Lemmas.Sutured.OrientationChange

/-!
# Signs of the generators

Two systems of orientations that differ by signs of the common points have conjugate differentials,
by the automorphism that multiplies every common point by its sign.

## Main results

* `SeidelSmith.countMap_mul_sign`: numbers that differ by signs of the elements of a basis.
* `SeidelSmith.nonempty_signedCohomology_equiv`: the cohomology is the same.
-/

open Set HeegaardFloer FloerAnalysis.Orientation
open scoped Manifold ContDiff

namespace SeidelSmith

/-- Signs of the elements of a basis give an automorphism. -/
theorem exists_equiv_mul_sign (R : Type*) [CommRing R] {A : Type*} (f : A → ℤˣ) :
    ∃ e : (A →₀ R) ≃ₗ[R] (A →₀ R), ∀ v x, e v x = (f x : ℤ) * v x :=
  ⟨.ofInvolutive
    { toFun v := .onFinset v.support (fun x => (f x : ℤ) * v x) fun x h => by
        simpa using right_ne_zero_of_mul h
      map_add' v w := Finsupp.ext fun x => by simp [mul_add]
      map_smul' a v := Finsupp.ext fun x => by simp [mul_left_comm] }
    fun v => Finsupp.ext fun x => by
      simp [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self], fun v x => rfl⟩

/-- **Numbers that differ by signs of the elements** have conjugate maps. -/
theorem countMap_mul_sign {R A : Type*} [CommRing R] {f : A → ℤˣ} {e : (A →₀ R) ≃ₗ[R] (A →₀ R)}
    (he : ∀ v x, e v x = (f x : ℤ) * v x) {n n' : A → A → ℤ}
    (h : ∀ x y, n' x y = (f x * f y : ℤˣ) * n x y) (v : A →₀ R) :
    countMap (fun x y => (n' x y : R)) (e v) = e (countMap (fun x y => (n x y : R)) v) := by
  have hs (x : A) (a : R) : e (.single x a) = .single x ((f x : ℤ) * a) := Finsupp.ext fun y => by
    rcases eq_or_ne x y with rfl | hy
    · simp [he]
    · simp [he, hy]
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [map_add, map_add, map_add, map_add, hv, hw]
  | single y a =>
    have h1 : ∑ᶠ x, Finsupp.single x (n' x y : R) =
        (f y : ℤ) • e (∑ᶠ x, Finsupp.single x (n x y : R)) := by
      rw [show e _ = _ from e.toAddEquiv.map_finsum _]
      rcases Int.units_eq_one_or (f y) with h1 | h1 <;>
        simp [h1, hs, h, finsum_neg_distrib]
    simp only [hs, Finsupp.linearCombination_single, map_smul, h1]
    rcases Int.units_eq_one_or (f y) with h2 | h2 <;> simp [h2]

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ : Set X} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {o o' : CoherentOrientation 𝒥 Tα Tβ}

/-- Signs of the generators do not change the cohomology. -/
theorem nonempty_signedCohomology_equiv {f : ↥(Tα ∩ Tβ) → ℤˣ} (h : DiffersAtGenerators o o' f)
    (R : Type*) [CommRing R] (deg : X → ℤ) (k : ℤ) :
    Nonempty (SignedCohomology R o J deg k ≃ₗ[R] SignedCohomology R o' J deg k) ∧
      (signedDifferential R o J ∘ₗ signedDifferential R o J = 0 →
        signedDifferential R o' J ∘ₗ signedDifferential R o' J = 0) := by
  obtain ⟨e, he⟩ := exists_equiv_mul_sign R f
  have hD (v : ↥(Tα ∩ Tβ) →₀ R) : signedDifferential R o' J (e v) =
      e (signedDifferential R o J v) :=
    countMap_mul_sign he (fun x y => h.signedCount_eq J x y _) v
  refine ⟨nonempty_gradedCohomology_equiv e hD (fun i v => ?_) k, fun h0 => ?_⟩
  · have h1 (x : ↥(Tα ∩ Tβ)) : e v x = 0 ↔ v x = 0 := by
      rcases Int.units_eq_one_or (f x) with h | h <;> simp [he, h]
    simp only [Finsupp.mem_supported', h1]
  · refine LinearMap.ext fun v => ?_
    obtain ⟨v, rfl⟩ := e.surjective v
    have h1 := LinearMap.congr_fun h0 v
    simp only [LinearMap.comp_apply] at h1
    simp [hD, h1]

end SeidelSmith
