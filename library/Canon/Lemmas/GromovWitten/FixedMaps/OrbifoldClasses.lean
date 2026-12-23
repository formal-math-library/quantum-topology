/-
Cohomology classes on spaces glued from orbifolds.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.GluedClasses
import Canon.Lemmas.GromovWitten.FixedMaps.QuotientIntegral

/-!
# Classes on a space glued from orbifolds

A space `F` is covered by the images of open maps `q i : M i → F` from finitely many orbifolds.  Two
points have the same image exactly when one of some homeomorphisms carries one to the other, and on
a single `M i` these are the elements of a finite group.  Then a cohomology class on `F` is the same
as a family of classes on the `M i` that the homeomorphisms respect.

## Main results

* `GromovWitten.FixedMaps.existsUnique_pullback_of_isOrbifoldAtlas`
-/

open Function Set StableMappingClass.Moduli

universe u

noncomputable section

namespace GromovWitten.FixedMaps

variable {I : Type} [Finite I] {F : Type u} [TopologicalSpace F] [T2Space F] {M : I → Type u}
  [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] {q : ∀ i, C(M i, F)} {D : I → ℕ}
  {weight : ∀ i, M i → ℕ} {chart : ∀ i, M i → OrbifoldChart (D i) (M i)} {G : I → Type}
  [∀ i, Group (G i)] [∀ i, Finite (G i)] [∀ i, MulAction (G i) (M i)]
  [∀ i, ContinuousConstSMul (G i) (M i)]

/-- **A class on a space glued from orbifolds** is the same as a family of classes on these that the
gluing homeomorphisms respect. -/
theorem existsUnique_pullback_of_isOrbifoldAtlas (h : ∀ i, IsOrbifoldAtlas (weight i) (chart i))
    (hlift : ∀ i (s : G i) x, ∃ φ, (chart i x).IsLift (chart i (s • x)) (s • ·) φ)
    (hqo : ∀ i, IsOpenMap (q i)) (hsurj : ∀ p, ∃ i x, q i x = p)
    (hw : ∀ i (s : G i) x, weight i (s • x) = weight i x)
    {S : ∀ i j, Set (M i ≃ₜ M j)} (hS : ∀ i j x y, q i x = q j y ↔ ∃ e ∈ S i j, e x = y)
    (hG : ∀ i (e : M i ≃ₜ M i), e ∈ S i i ↔ ∃ s : G i, ∀ x, e x = s • x)
    {c : ∀ i, ComplexCohomology (M i)}
    (hc : ∀ i j, ∀ e ∈ S i j, ComplexCohomology.pullback (e : C(M i, M j)) (c j) = c i) :
    ∃! x : ComplexCohomology F, ∀ i, ComplexCohomology.pullback (q i) x = c i := by
  have hq i x y : q i x = q i y ↔ ∃ s : G i, s • x = y := by
    rw [hS]
    constructor
    · rintro ⟨e, he, rfl⟩
      obtain ⟨s, hs⟩ := (hG i e).1 he
      exact ⟨s, (hs x).symm⟩
    · rintro ⟨s, rfl⟩
      exact ⟨.smul s, (hG i _).2 ⟨s, fun _ => rfl⟩, rfl⟩
  have key i := (h i).injective_pullback_and_range (hw i) (hlift i) (q := rangeMap (q i))
    ((hqo i).subtype_mk _) rangeFactorization_surjective
    fun x y => Subtype.ext_iff.trans (hq i x y)
  exact existsUnique_pullback_of_homeomorph hqo hsurj hS (fun i => (key i).1)
    (fun i a ha => ((key i).2 a).2 fun s => ha (.smul s) ((hG i _).2 ⟨s, fun _ => rfl⟩)) hc

end GromovWitten.FixedMaps
