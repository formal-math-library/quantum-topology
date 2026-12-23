/-
Birational charts and birational isomorphisms of the moduli stack of framed local systems.
-/
import Canon.AlgebraicGeometry.FunctorOfPoints
import Canon.FockGoncharov.HigherTeichmuller.BirationalChart
import Canon.Lemmas.FockGoncharov.ModuliStack.ChartImmersion
import Canon.Lemmas.FockGoncharov.ModuliStack.ChartOfImmersion

/-!
# Birational charts and the moduli stack

The definition of birational charts speaks of the points of the moduli stack of framed local systems
over fields.  Here it is compared with birational isomorphisms of the stack itself.

## Main statement

* `FockGoncharov.isBirationalChartOverRat_iff_openImmersion`: birational charts are the graphs of
  isomorphisms over `ℚ` of open parts of a torus with dense open parts of the moduli stack.  It
  supposes generators of the fundamental group, which exist on every punctured closed oriented
  surface (`FockGoncharov.nonempty_punctureGenerators`).
-/

open CategoryTheory AlgebraicGeometry MvPolynomial

namespace FockGoncharov

universe u

variable {M : Type u} [TopologicalSpace M] {P : Finset M} {x₀ : ↥((P : Set M)ᶜ)} {g n m : ℕ}
  {I : Type} {ψ : ∀ (K : Type) [Field K], FramedLocalSystem K m P → (I → K) → Prop}

/-- **Birational charts are the graphs of birational isomorphisms over `ℚ` of the torus with the
moduli stack.**  The relation `ψ` is a birational chart exactly when it is natural in the field, an
injective map from classes of framed local systems without automorphisms to tori, and there are an
open part `V` of the torus `G_m^I` over `ℚ`, where `Δ ≠ 0`, and a map `a` from `V` to the moduli
stack `[X̃/PGL_m]`, that is a `PGL_m`-torsor `E → V` with an equivariant map `E → X̃` to the scheme
of framed representations, such that

* `a` is an isomorphism of `V` with a dense open part of the stack: `E → X̃` is injective on points
  over all `ℚ`-algebras, and its image is open and dense in `X̃`;
* above `V` the relation `ψ` is the graph of `a` on field-valued points: `L` has coordinates `x` in
  `V` exactly when the framed representation of `L` is the image of a point of `E` above `x`. -/
theorem isBirationalChartOverRat_iff_openImmersion [PathConnectedSpace ↥((P : Set M)ᶜ)]
    (S : PunctureGenerators P x₀ g n) (hn : 0 < n) (hm : 0 < m) :
    IsBirationalChartOverRat ψ ↔
      (∀ (K K' : Type) [Field K] [CharZero K] [Field K'] [CharZero K'] (φ : K →+* K') L L' A B x,
        L.IsGivenByMatrices A B →
        L'.IsGivenByMatrices (fun _ _ γ => (A γ).map φ) (fun p z => (B p z).map φ) →
        ψ K L x → ψ K' L' (φ ∘ x)) ∧
      (∀ (K : Type) [Field K] [CharZero K] L x, ψ K L x → (∀ i, x i ≠ 0) ∧
        (∀ L', ψ K L' x ↔ L.IsIsomorphic L') ∧ (∀ x', ψ K L x' → x' = x) ∧
        ∀ η, L.IsIsomorphism L η → η = 1) ∧
      ∃ (Δ : MvPolynomial I ℚ) (a : Prestack.QuotientStack (projectiveLinear m)
          (framedPoints m g n) (.of ℚ (Localization.Away Δ))),
        Δ ≠ 0 ∧ (∀ i, X i ∣ Δ) ∧
        (∀ R : CommAlgCat.{0} ℚ, Function.Injective (a.map.app R)) ∧
        (∀ (R : CommAlgCat.{0} ℚ) (r : (framedPoints m g n).obj R), ∃ J : Ideal R,
          ∀ (R' : CommAlgCat.{0} ℚ) (f : R ⟶ R'),
            (framedPoints m g n).map f r ∈ Set.range (a.map.app R') ↔ J.map f.hom = ⊤) ∧
        Dense (FunctorOfPoints.geometricSet (Subfunctor.range a.map)) ∧
        ∀ (K : Type) [Field K] [CharZero K] (L : FramedLocalSystem K m P) (x : I → K),
          ψ K L x ∧ aeval x Δ ≠ 0 ↔ ∃ r e, S.Represents L r ∧
            a.map.app (.of ℚ K) e = framedPoint r ∧
            ∀ i, (a.proj.app (.of ℚ K) e).hom (algebraMap (MvPolynomial I ℚ) _ (X i)) = x i :=
  ⟨fun h => ⟨h.map, fun K _ _ L x hx => ⟨(h.injective_classes K).1 L x hx,
    fun L' => ⟨fun hx' => ((h.injective_classes K).2.1 L L' x x hx hx').2 rfl,
      (h.injective_classes K).2.2 L L' x hx⟩,
    fun x' hx' => ((h.injective_classes K).2.1 L L x' x hx' hx).1
      (((h.injective_classes K).2.1 L L x x hx hx).2 rfl),
    h.eq_one K L x hx⟩, h.exists_openImmersion S hn hm⟩,
  fun ⟨hmap, hclass, _, _, hΔ, hX, hinj, hopen, hdense, hgraph⟩ =>
    have : NeZero n := ⟨hn.ne'⟩
    have : NeZero m := ⟨hm.ne'⟩
    isBirationalChartOverRat_of_openImmersion S hmap hclass hΔ hX hinj hopen hdense hgraph⟩

end FockGoncharov
