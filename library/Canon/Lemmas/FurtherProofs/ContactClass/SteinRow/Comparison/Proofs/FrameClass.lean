/-
The triple of a surgery on a binding from the class of the contact structure.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopClass
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopComparison
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.RibbonCore
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Proofs.BookTriple

/-!
# The triple of a surgery from the class of the contact structure

The class of the least generator of a surgery on a binding is the class of the distinguished
generators of the contact structure that the open book supports.  So if these are not
null-homologous, then some triple of the surgery has a product that is not zero.

## Main results

* `FurtherProofs.ContactClass.BookFrame.IsDiscFamily.exists_leadsToContact`: thin ribbons about
  loops on the surface of the surgery lead to a contact diagram.
* `FurtherProofs.ContactClass.BookFrame.IsFrame.hasLeastClass_of_hasNonzeroClass`: the least
  generator.
* `FurtherProofs.ContactClass.HasNonzeroClass.hasNonzeroTriple`: the triple.
-/

open Set HeegaardFloer Manifold3 FloerAnalysis
open FloerAnalysis.Surgery FloerAnalysis.Surgery.WindingFrame
open scoped Manifold ContDiff ComplexConjugate ENNReal Topology

namespace FurtherProofs.ContactClass

variable {X : BasedThreeManifold} {K : Knot.Link (𝓡 3) X.carrier 1}
  {ρ : X.carrier → ℂ} {S : BindingSurgery X K ρ}
  {α : (x : X.carrier) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Thin ribbons about loops** on the surface of a surgery, dual to a disc family, lead to a contact
diagram of the structure that the open book supports. -/
theorem BookFrame.IsDiscFamily.exists_leadsToContact {B : BookFrame S} [NeZero B.number]
    (hK : IsSupportingOpenBook X.orientation α K ρ)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F) {A : C(B.Surface, Circle)}
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    {V : Fin (B.number + 1) → Circle → B.Surface} {T : Fin B.number → ℝ × ℝ → B.Surface}
    {h x : Fin B.number → ℝ} (hV : IsDiscFamily F V T h x) :
    ∃ Z : Set B.Surface, IsClosed Z ∧ Disjoint Z (range (F.lower (Fin.last B.number))) ∧
      ∀ (g : Fin B.number → ℝ → B.Surface) (w : B.Surface) (χ : ℂ → B.Surface)
        (a : Fin B.number × Bool → ℂ), IsLoopSystem (E := ℂ) g w χ a T →
        (∀ k, ∀ u ∈ Icc (0 : ℝ) 1,
          (∀ i, g k u ∈ range (V i) ↔ i = k.castSucc ∧ u = 1 / 2) ∧ (A (g k u) : ℂ).im < 0 ∧
          (g k u ∉ Z ∨ ∃ s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2),
            B.inclusion (g k u) = B.tunnel k (sidePoint (h k) (Circle.exp s)))) →
        ∀ {U : Set B.Surface} {ε r : ℝ} {f : B.Surface → ℝ}, 0 < ε → 0 < r →
          IsSurfaceRibbon (E := ℂ) T (⋃ k, g k '' Icc 0 1) U ε r f → ∀ᶠ τ in 𝓝[>] (0 : ℝ),
          ∀ v : FloerVertex (reversedBased X.orientation (B.inclusion w)) Flavour.hat
              (Manifold.VectorFieldClass.mk b hbr),
            v.diagram.upperBody = tunnelBody (backTube B.tube) B.tunnel →
            HasFreePage v.diagram (B.inclusion '' {x ∈ U | f x < τ})
              (fun k => B.inclusion ∘ ribbonStrip (T k) 2 τ) →
            LeadsToContact α (B.inclusion '' {x ∈ U | f x < τ})
              (fun k => B.inclusion ∘ ribbonStrip (T k) 2 τ) v := by
  obtain ⟨Z, hZ, hZl, hC⟩ := hV.exists_comparison hK.2.1 hF hAρ
  refine ⟨Z, hZ, hZl, fun g w χ a hg hgu U ε r f hε hr hf => ?_⟩
  obtain ⟨ψ, hψ, ⟨W, hW, hgW, hWρ⟩, ⟨T', δ, F', s₀, u₀, hF', h0, huniq, htr⟩, O, hO, hgO, hOC⟩ :=
    hC g w χ a hg hgu
  have hι := (hF.isComplexHeegaardDiagram_core (w := F.bumpPoint 2 1) fun h =>
    F.bumpPoint_notMem one_lt_two (h.imp_left .inl)).complexStructure
  exact eventually_leadsToContact hK hb hbr hι hg hV.signedArea_pos hf hr hε hψ hW hgW hWρ hF' h0
    huniq htr hO hgO hOC

/-- **The least generator of a frame has a class that is not zero**, when the distinguished
generators of the contact structure are not null-homologous. -/
theorem BookFrame.IsFrame.hasLeastClass_of_hasNonzeroClass [Fact (1 ≤ (3 : ℝ≥0∞))]
    {B : BookFrame S} [NeZero B.number] (hα : HasNonzeroClass X.orientation α)
    (hK : IsSupportingOpenBook X.orientation α K ρ)
    {b : ∀ x : X.carrier, TangentSpace (𝓡 3) x} (hb : IsBookField K ρ b)
    (hbr : SmoothEulerStructure.IsRelativeVectorField (𝓡 3) b)
    {F : WindingFrame B.Surface (B.number + 1)} (hF : B.IsFrame F) {N : ℕ}
    (htip : HasTipsBeside F (Fin.last B.number) N) (hN : 0 < N) {A : C(B.Surface, Circle)}
    (hAρ : ∀ p, (A p : ℂ) = -conj (ρ (B.inclusion p)))
    (hA : IsFrameAngle F (Fin.last B.number) A) {c : Fin (B.number + 1) → Circle}
    (hc : IsLeastTuple F A c) {n : ℕ} (hn : 2 ≤ n) :
    HasLeastClass F c n (Manifold.VectorFieldClass.mk b hbr) := by
  have hρ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ (⋃ j, range (K j))ᶜ := fun x hx =>
    (hK.2.1.1 x hx).1.contMDiffWithinAt
  refine hF.hasLeastClass hρ htip hN hAρ hA hc hn _ fun V T h x hV => ?_
  obtain ⟨Z, hZ, hZl, hC⟩ := hV.exists_leadsToContact hK hb hbr hF hAρ
  refine ⟨Z, hZ, hZl, .of_forall fun s₁ g χ a hg hgu =>
    ⟨univ, Filter.univ_mem, fun U _ ε r f hε hr hf => ?_⟩⟩
  filter_upwards [hC g _ χ a hg (fun k u hu => ⟨(hgu k u hu).2.1, (hgu k u hu).2.2.2⟩) hε hr hf]
    with τ hτ v _ hv hp using (hτ v hv hp).exists_isVertexClassOn hα

/-- **The plus group and the triple of a surgery** on the binding of an open book that supports a
contact structure, when its distinguished generators are not null-homologous. -/
theorem HasNonzeroClass.hasNonzeroTriple [Fact (1 ≤ (3 : ℝ≥0∞))]
    (hα : HasNonzeroClass X.orientation α) (hK : IsSupportingOpenBook X.orientation α K ρ)
    (S : BindingSurgery X K ρ) (hg : IsCobordismClass.HasHighGenus ↥{q | S.fibration q = 1}) :
    HasCyclicPlusGroup S ∧ HasNonzeroTriple S := by
  obtain ⟨B⟩ := nonempty_bookFrame hK.2.1 S
  have : NeZero B.number := ⟨by
    obtain ⟨g, hg, hgS⟩ := hg
    obtain ⟨g', h, hgS'⟩ := B.exists_isOfType_fibration
    have := hgS.genus_eq_of_punctured hgS' rfl
    omega⟩
  obtain ⟨T, hT, hρT⟩ := hK.2.1.2.2
  obtain ⟨b, hbc, hb⟩ := exists_isBookField hK.2.1.1 hρT
  have hbr := hb.isRelativeVectorField hbc.continuous
  exact B.hasNonzeroTriple (fun x hx => (hK.2.1.1 x hx).1.contMDiffWithinAt) hg hb hbr
    fun F hF N hN htip A hAρ c hA hc => ⟨B.number + 3, by omega, by omega,
      hF.hasLeastClass_of_hasNonzeroClass hα hK hb hbr htip hN hAρ hA hc (by omega)⟩

end FurtherProofs.ContactClass
