/-
Marked splittings and framed Lagrangians.
-/
import Canon.ClassicalLanglands.Hypercohomology
import Canon.FurtherTheory.LagrangianFloer.FramedIntersection
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Family.FramedCover
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Splitting.FramedGenerators
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GeneratorDescent
import Canon.Lemmas.FurtherTheory.LagrangianFloer.Comparison
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedExistence
import Canon.Lemmas.FurtherTheory.LagrangianFloer.FramedSheaf
import Canon.Lemmas.FurtherTheory.SkeinFloer.FramedWords
import Canon.Lemmas.FurtherTheory.SkeinFloer.SpinIndependence

/-!
# Marked splittings and framed Lagrangians

The framed Lagrangians of a Heegaard splitting have a marking, with the same base point and standard
generators and with words that give free bases of the groups of the handlebodies.  Every marking
comes from framed Lagrangians.  A complex is the perverse sheaf of the framed Lagrangians if and
only if it is that of the pair of the marking, whatever the words and the spin structures are.

So framed Lagrangians can take the place of markings in the results on marked splittings: there are
coercions in both directions, and the main results on the intersection are repeated.

## Main definitions

* `FurtherTheory.LagrangianFloer.FramedLagrangians.marking`: a marking of framed Lagrangians.
* `FurtherTheory.LagrangianFloer.FramedLagrangians.ofMarking`: framed Lagrangians of a marking.

## Main results

* `FurtherTheory.LagrangianFloer.FramedLagrangians.isPerverseSheafOfPair_markingOfWords_iff`
* `FurtherTheory.LagrangianFloer.FramedLagrangians.isPerverseSheafOfPair_ofMarking_iff`
* `FurtherTheory.LagrangianFloer.FramedLagrangians.exists_isPerverseSheafOfPair_iff`
* `FurtherTheory.LagrangianFloer.FramedLagrangians.forall_rank_hypercohomology_eq_iff`
-/

open CategoryTheory CharacterVariety Function Manifold Matrix Opposite Set TopologicalSpace Topology
  TrivSqZeroExt
open FarTopology.SkeinFloer (ChartFamily IsOrientingForm IsPieceGenerator OrientedDatum
  SplittingMarking SurfaceTuple commutatorMap degreePiece factoringTuples inclusionMap matrixAt
  stalkHomologyMap surfaceClass)
open scoped Manifold MatrixGroups

noncomputable section

namespace FurtherTheory.LagrangianFloer.FramedLagrangians

open SkeinFloer (exists_isEmbeddedPair exists_sections_isEmbeddedPair exists_words
  simplyConnectedSpace_factoringTuples)

universe u

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {g : ℕ} {U₀ U₁ : Set Y}
  {h : Manifold3.IsHeegaardSplitting g U₀ U₁} (L : FramedLagrangians h)

section Words

variable {w₀ w₁ : Fin g → FreeGroup (Fin g ⊕ Fin g)}
  (h₀ : Bijective (FreeGroup.lift fun j => inclusionMap inter_subset_left _
    (L.generators (surfaceClass g (w₀ j)))))
  (h₁ : Bijective (FreeGroup.lift fun j => inclusionMap inter_subset_right _
    (L.generators (surfaceClass g (w₁ j)))))

/-- The marking with the same base point and standard generators, and with given words. -/
abbrev markingOfWords : SplittingMarking g U₀ U₁ :=
  ⟨⟨L.basePoint, L.basePoint.2.1⟩, L.generators, w₀, w₁, h₀, h₁⟩

/-- **The perverse sheaf of framed Lagrangians** is that of the pair of the marking, which is an
open part of the twisted character variety. -/
theorem isPerverseSheafOfPair_markingOfWords_iff (k : Type) [Field k]
    (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair k L.isIntersection K ↔
      FarTopology.SkeinFloer.IsPerverseSheafOfPair (L.markingOfWords h₀ h₁).framedPair k K := by
  obtain ⟨A, m, s₀, s₁, H⟩ := exists_isEmbeddedPair (L.markingOfWords h₀ h₁).framedPair
  obtain ⟨j, hj, hmj, hK⟩ := L.exists_isPerverseSheafOfPair_explicit_iff H.isSmoothEmbedding
    H.range_eq H.form_eq (Set.ext H.mem_fst_iff) (Set.ext H.mem_snd_iff)
  have : Nonempty A.ambient := L.nonempty_intersection.map j
  exact (hK k K).trans (isPerverseSheafOfPair_embedded_iff H hj hmj k K).symm

end Words

/-- A marking of framed Lagrangians: words exist for every base point and all standard
generators. -/
abbrev marking : SplittingMarking g U₀ U₁ :=
  L.markingOfWords (exists_words h _ L.generators).choose_spec.choose_spec.1
    (exists_words h _ L.generators).choose_spec.choose_spec.2

variable (h) in
/-- Framed Lagrangians with the base point and the standard generators of a marking. -/
abbrev ofMarking (μ : SplittingMarking g U₀ U₁) : FramedLagrangians h :=
  ofGenerators h μ.base μ.surfaceGroup

variable (h) in
/-- The perverse sheaf of the pair of a marking is that of its framed Lagrangians. -/
theorem isPerverseSheafOfPair_ofMarking_iff (μ : SplittingMarking g U₀ U₁) (k : Type) [Field k]
    (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))) :
    IsPerverseSheafOfPair k (ofMarking h μ).isIntersection K ↔
      FarTopology.SkeinFloer.IsPerverseSheafOfPair μ.framedPair k K :=
  (ofMarking h μ).isPerverseSheafOfPair_markingOfWords_iff μ.fst_basis μ.snd_basis k K

variable (h) in
/-- Perverse sheaves of framed Lagrangians exist if those of marked splittings do. -/
theorem exists_isPerverseSheafOfPair_iff (k : Type) [Field k] :
    (∃ (L : FramedLagrangians h) (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))),
      IsPerverseSheafOfPair k L.isIntersection K) ↔
    ∃ (μ : SplittingMarking g U₀ U₁)
      (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))),
      FarTopology.SkeinFloer.IsPerverseSheafOfPair μ.framedPair k K :=
  ⟨fun ⟨L, K, hK⟩ => ⟨L.marking, K, (L.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK⟩,
    fun ⟨μ, K, hK⟩ => ⟨ofMarking h μ, K, (isPerverseSheafOfPair_ofMarking_iff h μ k K).2 hK⟩⟩

variable (h) in
/-- The ranks for framed Lagrangians are those for marked splittings. -/
theorem forall_rank_hypercohomology_eq_iff (k : Type) [Field k] (i : ℤ) (N : ℕ) :
    (∀ (L : FramedLagrangians h)
      (K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k))),
      IsPerverseSheafOfPair k L.isIntersection K →
        Module.rank k ((ClassicalLanglands.hypercohomology k L.intersection i).obj K) =
          (N : Cardinal)) ↔
    ∀ (μ : SplittingMarking g U₀ U₁)
      (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))),
      FarTopology.SkeinFloer.IsPerverseSheafOfPair μ.framedPair k K →
        Module.rank k ((ClassicalLanglands.hypercohomology k μ.framedPair.intersection i).obj K) =
          (N : Cardinal) :=
  ⟨fun H μ K hK => H (ofMarking h μ) K ((isPerverseSheafOfPair_ofMarking_iff h μ k K).2 hK),
    fun H L K hK => H L.marking K ((L.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK)⟩

/-! ### Framed Lagrangians in place of markings -/

/-- Framed Lagrangians as a marked splitting. -/
instance : CoeHead (FramedLagrangians h) (SplittingMarking g U₀ U₁) :=
  ⟨marking⟩

/-- A marked splitting as framed Lagrangians. -/
instance : CoeTail (SplittingMarking g U₀ U₁) (FramedLagrangians h) :=
  ⟨ofMarking h⟩

/-- The perverse sheaf of a marked splitting is that of its framed Lagrangians. -/
instance (μ : SplittingMarking g U₀ U₁) (k : Type) [Field k]
    (K : CochainComplex.Plus (μ.framedPair.intersection.Sheaf (ModuleCat.{0} k))) :
    CoeTail (FarTopology.SkeinFloer.IsPerverseSheafOfPair μ.framedPair k K)
      (IsPerverseSheafOfPair k (ofMarking h μ).isIntersection K) :=
  ⟨(isPerverseSheafOfPair_ofMarking_iff h μ k K).2⟩

/-- The rank of the hypercohomology for the marking is the one for the framed Lagrangians. -/
instance (k : Type) [Field k] (i : ℤ) (N : ℕ) : CoeTail
    (∀ K : CochainComplex.Plus (L.marking.framedPair.intersection.Sheaf (ModuleCat.{0} k)),
      FarTopology.SkeinFloer.IsPerverseSheafOfPair L.marking.framedPair k K →
        Module.rank k ((ClassicalLanglands.hypercohomology k
          L.marking.framedPair.intersection i).obj K) = (N : Cardinal))
    (∀ K : CochainComplex.Plus (L.intersection.Sheaf (ModuleCat.{0} k)),
      IsPerverseSheafOfPair k L.isIntersection K →
        Module.rank k ((ClassicalLanglands.hypercohomology k L.intersection i).obj K) =
          (N : Cardinal)) :=
  ⟨fun H K hK => H K ((L.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK)⟩

/-- The base point, as that of the marking. -/
abbrev base : ↥(U₀ ∩ U₁) :=
  L.marking.base

/-- The pair of Lagrangians of the marking. -/
abbrev framedPair : FarTopology.SkeinFloer.PairData (SurfaceTuple g) :=
  L.marking.framedPair

/-- The standard generators of the surface in the group of the space. -/
abbrev spaceGenerator (s : Fin g ⊕ Fin g) : FundamentalGroup Y L.base.1 :=
  L.marking.spaceGenerator s

/-- Every point of the intersection is the tuple of values of a representation of the space. -/
theorem exists_rep_of_mem_intersection (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (L : FramedLagrangians h) (x : L.marking.framedPair.intersection) :
    ∃ η : FundamentalGroup Y L.marking.base.1 →* SL(2, ℂ),
      ∀ s, matrixAt x.1 s = (η (L.marking.spaceGenerator s)).1 :=
  L.marking.exists_rep_of_mem_intersection h x

/-- When the first-order deformations of every representation of the group of the space are
conjugations, a family of charts has an open set of critical points with connected fibres over the
intersection.  (The number of characters is stated for the two names of the base point.) -/
theorem exists_charts_of_rigid (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (L : FramedLagrangians h)
    (hrig : ∀ (ρ : FundamentalGroup Y L.marking.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y L.marking.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A) :
    (characterSet (FundamentalGroup Y L.base.1)).ncard =
      (characterSet (FundamentalGroup Y L.marking.base.1)).ncard ∧
    ∃ (c : ChartFamily L.marking.framedPair) (S : Opens c.crit),
      (∀ x : L.marking.framedPair.intersection, ∃ z ∈ S, c.toIntersection z = x) ∧
      IsOpenMap (fun z : S => c.toIntersection z.1) ∧
      ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}) :=
  ⟨rfl, (L.marking.exists_charts_of_rigid h hrig).2⟩

/-- Generators of the stalks of the vanishing cycles on pieces `Z i` of the intersection, in the
degrees `-m i`. -/
structure StalkGenerators (k : Type) [Field k] {ι : Type}
    (Z : ι → Opens L.marking.framedPair.intersection) (m : ι → ℕ) : Type 1 where
  /-- The generators for the marking. -/
  toMarking : FarTopology.SkeinFloer.StalkGenerators L.marking.framedPair k Z fun i => -(m i : ℤ)

variable {L} in
/-- Generators of the stalks of the vanishing cycles give generators of the cohomology sheaves of
the perverse sheaf on the pieces. -/
theorem StalkGenerators.exists_pieceGenerators {k : Type} [Field k] {ι : Type}
    {Z : ι → Opens L.marking.framedPair.intersection} {m : ι → ℕ} (G : L.StalkGenerators k Z m)
    (hcover : ⨆ i, Z i = ⊤) (c : ChartFamily L.marking.framedPair) (S : Opens c.crit)
    (hsurj : ∀ x : L.marking.framedPair.intersection, ∃ z ∈ S, c.toIntersection z = x)
    (hopen : IsOpenMap fun z : S => c.toIntersection z.1)
    (hconn : ∀ x, IsPreconnected ((fun z : S => c.toIntersection z.1) ⁻¹' {x}))
    {K : CochainComplex.Plus (L.marking.framedPair.intersection.Sheaf (ModuleCat.{0} k))}
    (hK : IsPerverseSheafOfPair k L.isIntersection K) :
    ∃ s : ∀ j, (K.obj.homology j).presheaf.obj (op ⊤),
      ∀ j, IsPieceGenerator (degreePiece Z (fun i => -(m i : ℤ)) j) (K.obj.homology j) (s j) :=
  G.toMarking.exists_pieceGenerators hcover c S hsurj hopen hconn
    ((L.isPerverseSheafOfPair_markingOfWords_iff _ _ k K).1 hK)

/-- Oriented pieces of constant orbit dimension have generators of the stalks. -/
theorem nonempty_stalkGenerators (h : Manifold3.IsHeegaardSplitting g U₀ U₁)
    (L : FramedLagrangians h) (k : Type) [Field k]
    (hrig : ∀ (ρ : FundamentalGroup Y L.marking.base.1 →* SL(2, ℂ))
      (σ : FundamentalGroup Y L.marking.base.1 →* SL(2, DualNumber ℂ)),
      (∀ γ, (σ γ).1.map fst = (ρ γ).1) → ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
        A.trace = 0 ∧ ∀ γ, (σ γ).1.map snd = A * (ρ γ).1 - (ρ γ).1 * A)
    {ι : Type} (Z : ι → Opens L.marking.framedPair.intersection) (m : ι → ℕ)
    (hd : Pairwise fun a b => Disjoint (Z a) (Z b))
    (hdim : ∀ i, ∀ x ∈ Z i, ∀ η : FundamentalGroup Y L.marking.base.1 →* SL(2, ℂ),
      (∀ s, matrixAt x.1 s = (η (L.marking.spaceGenerator s)).1) →
        Module.finrank ℂ (LinearMap.range (commutatorMap η)) = m i)
    (hν : ∀ i, (Z i : Set L.marking.framedPair.intersection).Nonempty → ∃ (n : ℕ)
      (e : Fin L.marking.framedPair.halfDim ≃ Fin n ⊕ Fin (m i))
      (ν : SurfaceTuple g → SurfaceTuple g [⋀^Fin (m i)]→ₗ[ℂ] ℂ),
      IsOrientingForm L.marking.framedPair e
        (Subtype.val '' (Z i : Set L.marking.framedPair.intersection)) ν)
    (hpull : ∀ (n l : ℕ) (e : Fin L.marking.framedPair.halfDim ≃ Fin n ⊕ Fin l)
      (ν : SurfaceTuple g → SurfaceTuple g [⋀^Fin l]→ₗ[ℂ] ℂ)
      (c' c : ChartFamily L.marking.framedPair) (f : ChartFamily.Hom c' c) (z : c'.crit)
      (D : OrientedDatum c e ν (f.critMap z)),
      stalkHomologyMap (f.vanishingCyclesPullback k) z (-(l : ℤ)) (D.element k) =
        (D.pullback f).element k) :
    Nonempty (L.StalkGenerators k Z m) :=
  (L.marking.nonempty_stalkGenerators h k hrig Z m hd hdim hν hpull).map StalkGenerators.mk

end FurtherTheory.LagrangianFloer.FramedLagrangians

end
