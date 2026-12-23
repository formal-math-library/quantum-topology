/-
In the classical limit a link with vertical framing depends on its projection alone.
-/
import Canon.Lemmas.FurtherTheory.RogerYang.Commutative
import Canon.Lemmas.FurtherTheory.RogerYang.VerticalValue
import Canon.Lemmas.Skein.RogerYang.Classical.MapValues

/-!
# The classical limit forgets heights

On a punctured surface with a hyperbolic structure whose reduced links span the skein module at
`q ^ (1/2) = 1` over `ℤ[v^±]`, two links with vertical framing over the same curves, with any
crossings and any heights of the ends at the punctures, have the same class in the classical limit
over every ring with a unit for each puncture.

## Main results

* `FurtherTheory.RogerYang.mk_eq_of_projection_of_span`.
-/

open scoped Manifold ContDiff
open Teichmuller Set Skein Skein.RogerYang

noncomputable section

universe u

namespace FurtherTheory.RogerYang

variable {Sbar : Type u} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] [T2Space Sbar] (o : Manifold.Orientation (𝓡 2) Sbar)
  {U : TopologicalSpace.Opens Sbar} {g n : ℕ}
  {w : ↥(range (Subtype.val : U → Sbar))ᶜ →
    (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))ˣ}

/-- **The classical limit forgets heights.** -/
theorem mk_eq_of_projection_of_span
    (hU : Surface.IsPuncturedSurface (Subtype.val : U → Sbar) g n) (hn : 1 ≤ n)
    (hgn : 2 < 2 * g + n)
    (hw : ∀ v, (w v).val = AddMonoidAlgebra.single (Finsupp.single v 1) 1)
    (hspan : Submodule.span (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ))
      (Span.reducedSet (Subtype.val : U → Sbar) o _ 1 w) = ⊤)
    {R : Type*} [CommRing R] (u : ↥(range (Subtype.val : U → Sbar))ᶜ → Rˣ)
    {L L' : Link (range (Subtype.val : U → Sbar))ᶜ} {p q : ℕ}
    {c c' : Fin p → ℝ × ℝ → Sbar × ℝ} {a a' : Fin q → ℝ × ℝ → Sbar × ℝ}
    (h : IsLinkParam (range (Subtype.val : U → Sbar))ᶜ c a) (e : L.1 = bandSystemSet c a)
    (h' : IsLinkParam (range (Subtype.val : U → Sbar))ᶜ c' a') (e' : L'.1 = bandSystemSet c' a')
    (hc : ∀ i s t, |t| ≤ 1 → (c i (s, t)).1 = (c' i (s, 0)).1 ∧ (c' i (s, t)).1 = (c' i (s, 0)).1)
    (ha : ∀ i, ∀ p ∈ bandRect, (a i p).1 = (a' i (p.1, 0)).1 ∧ (a' i p).1 = (a' i (p.1, 0)).1) :
    ClassicalLimit.mk o R u L = ClassicalLimit.mk o R u L' := by
  have hess := Quantum.span_essential_of_span_reduced hspan
  obtain ⟨Φ, hz, hv, -, -, -, hval, -⟩ := exists_classicalMap (o := o) hU (Int.castRingHom ℂ)
    (c₀ := 1) (s := 1) (by simp [AddMonoidAlgebra.one_def]) (by simp) hw
    (fun x => by
      obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := Classical.exists_linkValue o hU hn x
      exact ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩) hess
  have hinj := injective_of_span_reduced (Int.castRingHom ℂ) Int.cast_injective hw hspan
    (linearIndependent_values_of_span o hU hn hgn hw
      (fun x => by
        obtain ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈, -⟩ := Classical.exists_linkValue o hU hn x
        exact ⟨W, h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩) hspan)
    Φ hz hv (fun L p q c d h _ => hval L p q c d h)
  obtain ⟨f, hf⟩ := ClassicalLimit.exists_linearEquiv_skeinModule o
    (AddMonoidAlgebra ℤ (↥(range (Subtype.val : U → Sbar))ᶜ →₀ ℤ)) w
  obtain ⟨G, hG⟩ := exists_classicalLimitHom_punctures o hw u
  rw [← hG, ← hG]
  refine congrArg G (f.injective (hinj (funext fun x => ?_)))
  obtain ⟨W, ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, hcore⟩ := exists_linkValue_of_core o hU hn x
  have hΦ := map_mk_eq_linkValue (o := o) (Int.castRingHom ℂ) (s := 1) (c₀ := 1)
    (by simp [AddMonoidAlgebra.one_def]) (by simp) hw hess Φ hz hv
    (fun L p q c a h _ => hval L p q c a h) W h₁ h₂ h₃ h₄ h₅ h₆
  rw [hf, hf, hΦ, hΦ, hcore L L' p q c c' a a' h e h' e' hc ha]

end FurtherTheory.RogerYang
