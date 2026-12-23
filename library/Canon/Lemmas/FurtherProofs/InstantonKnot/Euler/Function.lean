/-
The Euler characteristic of instanton homology is a skein function.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.SkeinFunction
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GradingLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Triangle.Law

/-!
# The Euler characteristic for the canonical grading

The Euler characteristics of the summands of the instanton homology of a marked manifold, taken for
the canonical grading modulo two, are the coefficients of a Laurent polynomial.  By the laws of
instanton homology this polynomial is a skein function.

## Main definitions

* `InstantonKnot.CanonicalLaws`: the laws of the canonical grading.

## Main results

* `InstantonKnot.exists_isSkeinFunction`: the polynomial.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Module InstantonFloer.Admissible LaurentPolynomial
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

open AdmissibleFloer Marked GradedOperators

attribute [local instance] finiteDimensional_homology

/-- The laws of the canonical grading modulo two of the instanton homology of marked manifolds, with
the Euler characteristics of products. -/
structure CanonicalLaws (L : Laws) : Prop extends GradingLaws where
  /-- The values of products. -/
  euler_of_isProduct : ∀ {A : Marked}, A.IsProduct → ∀ {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {ε : a.CriticalClass → ZMod 2} (_ : GaugeAnalysis.IsCanonicalParity d ε)
    (h : d.IsParity ε), (operators L d h).euler 1 = -(T 1 - 2 + T (-1)) ^ ((A.betti - 3) / 2)

/-- A marked manifold is diffeomorphic to itself. -/
private theorem isDiffeo_refl (A : Marked) : A.IsDiffeo A := by
  refine ⟨rfl, .refl _ _ _, .id _, ⟨fun _ => 0, continuousOn_const, fun y _ => ?_⟩,
    ⟨fun _ => 0, continuousOn_const, fun y _ => ?_⟩, fun _ _ => 1,
    fun z _ => ⟨univ, Filter.univ_mem, by simp⟩, fun z hz => ?_⟩
  · simp
  · simp
  · simp at hz

/-- **The Euler characteristic for the canonical grading is a skein function.** -/
theorem exists_isSkeinFunction {L : Laws} (P : CanonicalLaws L) (hT : TriangleLaw) :
    ∃ χ : Marked → ℤ[T;T⁻¹], IsSkeinFunction χ ∧
      ∀ {A : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
        {ε : a.CriticalClass → ZMod 2} (_ : GaugeAnalysis.IsCanonicalParity d ε) (h : d.IsParity ε),
        χ A = (operators L d h).euler 1 := by
  choose a ha using L.exists_data
  let d (A : Marked) : OrientationData (a A) := (ha A).some
  choose ε hε using fun A => P.exists_isCanonicalParity (d A)
  let χ : Marked → ℤ[T;T⁻¹] := fun A => (operators L (d A) (P.isParity _ (hε A))).euler 1
  have key {A B : Marked} (h : A.IsDiffeo B) {b : FloerData B.orientation B.curve}
      (d' : OrientationData b) {ε' : b.CriticalClass → ZMod 2}
      (hε' : GaugeAnalysis.IsCanonicalParity d' ε') (hp : d'.IsParity ε') :
      χ A = (operators L d' hp).euler 1 := by
    obtain ⟨-, f, hf, hs, hg, hw⟩ := h
    obtain ⟨e, he, hpt, hpar⟩ := P.exists_equiv_of_diffeomorph f hf hw (d A) d'
    have hmu {θ : A.Y → ℂ} {θ' : B.Y → ℂ} (hθ : IsCircleMap θ) (hθ' : IsCircleMap θ')
        (h : SameClassOn univ θ (θ' ∘ f)) (x) : e ((d A).muOfMap θ x) = d'.muOfMap θ' (e x) := by
      rw [← he θ' hθ', (L.isAdditive_mu (d A)).eq_of_sameClassOn hθ
        ⟨hθ'.contMDiff.comp f.contMDiff, fun y => hθ'.norm_eq_one (f y)⟩ h]
    have h1 := euler_eq_of_equiv (G := operators L (d A) (P.isParity _ (hε A)))
      (G' := operators L d' hp) (g := 1) (α := 0) e
      ⟨fun q x hx => by rw [add_zero]; exact hpar _ _ (hε A) hε' q x hx,
        hmu A.isCircleMap_surface B.isCircleMap_surface hs, hpt,
        hmu A.isCircleMap_grading B.isCircleMap_grading hg⟩
    rw [h1, ZMod.val_zero, pow_zero, one_mul]
  have tri {A B C : Marked} (h : A.IsTriangle B C) :
      (A.betti = B.betti + 1 → χ B - χ C = χ A) ∧ (B.betti = A.betti + 1 → χ C - χ A = χ B) ∧
        (C.betti = A.betti + 1 → χ A - χ B = χ C) := by
    obtain ⟨κ, f, ν, f', ν', h, h', hB, hC⟩ := h
    obtain ⟨t⟩ := hT h h' hB hC (d A) (d B) (d C)
    obtain ⟨h1, h2, h3⟩ := t.isHom h h' (hε A) (hε B) (hε C) L (P.isParity _ (hε A))
      (P.isParity _ (hε B)) (P.isParity _ (hε C))
    refine ⟨fun hb => ?_, fun hb => ?_, fun hb => ?_⟩
    · rw [t.degree_of_betti_fst hb] at h1 h2 h3
      exact euler_sub_euler t.range_snd t.range_thd t.range_fst h2 h3 h1
    · rw [t.degree_of_betti_snd hb] at h1 h2 h3
      exact euler_sub_euler t.range_thd t.range_fst t.range_snd h3 h1 h2
    · rw [t.degree_of_betti_thd hb] at h1 h2 h3
      exact euler_sub_euler t.range_fst t.range_snd t.range_thd h1 h2 h3
  refine ⟨χ, ⟨fun {A B} h => key h (d B) (hε B) _, fun h => (tri h).1, fun h => (tri h).2.1,
    fun h => (tri h).2.2, fun h => P.euler_of_isProduct h _ (hε _) _⟩,
    fun d' _ hε' hp => key (isDiffeo_refl _) d' hε' hp⟩

end FurtherProofs.InstantonKnot
