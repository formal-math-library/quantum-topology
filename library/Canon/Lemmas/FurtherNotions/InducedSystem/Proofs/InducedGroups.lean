/-
The groups of systems of orientations induced on a decomposed diagram.
-/
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Splitting
import Canon.Lemmas.FloerTheory.SuturedRefined.Split.Proofs.SelectedCounts
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.InducedCounts
import Canon.Lemmas.StatementNotions.SuturedFloer.Proofs.Transfer

/-!
# The groups of induced systems

All systems of orientations of a decomposed diagram that are induced by one system of the diagram
have the same groups, for all data, and the group of all generators is the sum of the groups of the
outer structures of that system.

## Main results

* `FurtherNotions.InducedSystem.exists_groups_of_induced`: the groups.
-/

open scoped Manifold ContDiff DirectSum
open Set HeegaardFloer Sutured SymmetricProductSpace FarFloer.Sutured
open StatementNotions (IsSuturedFloerHomology)

noncomputable section

namespace FurtherNotions.InducedSystem

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
  [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'}
  {γ : SuturedManifold o} {γ' : SuturedManifold o'} {S : DecomposingSurface γ}
  {D : BalancedDiagram γ} [Nonempty D.Surface] {C : SurfaceCut D.Surface}
  {D' : BalancedDiagram γ'} [Nonempty D'.Surface]

/-- Systems with equal signed counts have the same groups. -/
theorem isSuturedFloerHomology_of_counts (hγ' : γ'.IsBalanced) (hD' : D'.IsAdmissible)
    {T₁ T₂ : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)} {or₁ : T₁.Orientations}
    {or₂ : T₂.Orientations} {c : D'.Generator → D'.Generator → ℤ}
    (h₁ : ∀ P : T₁.Path → Prop, T₁.HoldsForGenericPath P → ∃ J, P J ∧ ∀ a b,
      or₁.signedCount J.1 a b (D'.IsCounted a b) = c a b)
    (h₂ : ∀ P : T₂.Path → Prop, T₂.HoldsForGenericPath P → ∃ J, P J ∧ ∀ a b,
      or₂.signedCount J.1 a b (D'.IsCounted a b) = c a b)
    {A : ModuleCat.{0} ℤ} {B : γ'.Spinc → ModuleCat.{0} ℤ} (h : IsSuturedFloerHomology or₁ A B) :
    IsSuturedFloerHomology or₂ A B := by
  have : Finite D'.Generator := finite_generator
  obtain ⟨A₂, B₂, hAB⟩ :=
    StatementNotions.SuturedFloer.exists_isSuturedFloerHomology_of_orientations hγ' hD' or₂
  obtain ⟨J₁, ⟨⟨a₁⟩, b₁⟩, hJ₁⟩ := h₁ _ h.2
  obtain ⟨J₂, ⟨⟨a₂⟩, b₂⟩, hJ₂⟩ := h₂ _ hAB.2
  have key : ∀ G : Set D'.Generator, Nonempty (T₂.homology J₂ or₂ G ≃+ T₁.homology J₁ or₁ G) :=
    fun G => nonempty_signedHomology_addEquiv_of_counts or₂ or₁ (Equiv.refl G) fun x y =>
      (hJ₁ x.1 y.1).trans (hJ₂ x.1 y.1).symm
  refine ⟨hD', hAB.2.mono fun J ⟨⟨a⟩, b⟩ => ⟨?_, fun s => ?_⟩⟩
  · obtain ⟨f⟩ := key univ
    exact ⟨a.trans (a₂.symm.trans (f.trans a₁))⟩
  · obtain ⟨f⟩ := key {x | D'.IsGeneratorSpinc x s}
    obtain ⟨g⟩ := b s
    obtain ⟨g₁⟩ := b₁ s
    obtain ⟨g₂⟩ := b₂ s
    exact ⟨g.trans (g₂.symm.trans (f.trans g₁))⟩

/-- **The groups of induced systems.**  All systems of a decomposed diagram induced by one system of
the diagram have the same groups, and that of all generators is the sum of the groups of the outer
structures. -/
theorem exists_groups_of_induced (hγ' : γ'.IsBalanced) (ha : D.IsAdaptedTo C S)
    (hpic : Nonempty D.Generator → Nonempty (D.NicePicture C)) {hd : D'.size = D.size}
    (e : D'.Surface ≃ₜ C.Decomposed) (he : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (C.proj ∘ e))
    (hel : ∀ k, e '' range (D'.lower k) = C.lowerLift (range ∘ D.lower) (Fin.cast hd k))
    (heu : ∀ k, e '' range (D'.upper k) = C.upperLift (range ∘ D.upper) (Fin.cast hd k))
    (hD' : D'.IsAdmissible) {T : SurfaceFloerData (range ∘ D.lower) (range ∘ D.upper)}
    {or : T.Orientations} {A : ModuleCat.{0} ℤ} {B : γ.Spinc → ModuleCat.{0} ℤ}
    (hor : IsSuturedFloerHomology or A B) :
    ∃ (A' : ModuleCat.{0} ℤ) (B' : γ'.Spinc → ModuleCat.{0} ℤ),
      Nonempty (A' ≃+ ⨁ s : {s : γ.Spinc // S.IsOuter s}, B s) ∧
      ∀ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper)) (or' : T'.Orientations),
        IsInducedOrientation (fun p => C.proj (e p)) or or' → IsSuturedFloerHomology or' A' B' := by
  obtain ⟨Φ, hΦ⟩ := exists_outerEquiv e hel heu ha
  obtain ⟨c, hc, hc'⟩ := exists_common_counts e ha hel heu Φ hΦ he hpic hor.1 hD' or
  by_cases hex : ∃ (T' : SurfaceFloerData (range ∘ D'.lower) (range ∘ D'.upper))
      (or' : T'.Orientations), IsInducedOrientation (fun p => C.proj (e p)) or or'
  swap
  · exact ⟨ModuleCat.of ℤ (⨁ s : {s : γ.Spinc // S.IsOuter s}, B s), fun _ => ModuleCat.of ℤ ℤ,
      ⟨AddEquiv.refl _⟩, fun T' or' h => absurd ⟨T', or', h⟩ hex⟩
  obtain ⟨T₁, or₁, h₁⟩ := hex
  obtain ⟨A', B', hAB⟩ :=
    StatementNotions.SuturedFloer.exists_isSuturedFloerHomology_of_orientations hγ' hD' or₁
  refine ⟨A', B', ?_, fun T' or' h =>
    isSuturedFloerHomology_of_counts hγ' hD' (hc' T₁ or₁ h₁) (hc' T' or' h) hAB⟩
  have : Finite D'.Generator := finite_generator
  obtain ⟨J, -, -, ⟨-, b⟩, -, hJ⟩ :=
    hc _ (fun _ => True) hor.2 (Filter.Eventually.of_forall fun _ => trivial)
  obtain ⟨J₁, ⟨⟨a₁⟩, -⟩, hJ₁⟩ := hc' T₁ or₁ h₁ _ hAB.2
  obtain ⟨f⟩ : Nonempty (T₁.homology J₁ or₁ univ ≃+ T.homology J or (outerGenerators S D)) :=
    nonempty_signedHomology_addEquiv_of_counts or₁ or ((Equiv.Set.univ _).trans Φ) fun x y =>
      (hJ x.1 y.1).trans (hJ₁ x.1 y.1).symm
  obtain ⟨g⟩ := nonempty_homology_equiv_directSum_spincHomology J or (outerGenerators S D)
    S.IsOuter fun x s hs => mem_outerGenerators_iff hs
  exact ⟨a₁.symm.trans (f.trans (g.trans (DFinsupp.mapRange.addEquiv fun s =>
    (b s.1).some)))⟩

end FurtherNotions.InducedSystem

end
