import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.DerivedGeometry.MappingPrestack.Proofs.AnimatedDescent
import Canon.LanglandsStatement.RanPrestack
import Canon.Lemmas.DerivedGeometry.PerfectStacks.AnimatedLocalisation
import Canon.Lemmas.DerivedGeometry.PerfectStacks.GluedAlgebras.Animated
import Canon.Lemmas.DerivedGeometry.ZariskiDescent.BasicCovers
import Canon.Lemmas.LanglandsSpectral.SL.IncidenceCuts
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.MappingPathsLocal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.SectionsInduction

/-!
# The spread prestack has affine paths over the tuples

Let `W` be a derived stack with affine diagonal.  Near every tuple of points the incidence over a
slice is exhausted by images of sections, cut out by functions with nilpotent products.  So
sections over it of affine left fibrations are affine, and the mapping object of the incidence and
`W` has affine paths over the tuples.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `LanglandsSpectral.isAffineMorphism_ends_mappingFibration_of_cuts`: from cuts.
* `LanglandsSpectral.isAffineMorphism_ends_spread`: the assembly.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits DerivedGeometry
open InfinityCat InfinityCat.mappingFibration InfinityCat.LeftLocalization LanglandsStatement
open SSet (leftFibrations leftHornInclusions VerticalPath)

noncomputable section

attribute [local instance] DivisionRing.toRatAlgebra

namespace LanglandsSpectral

section

variable {k : Type u} [CommRing k] {B T : SSet.{u + 1}} [SSet.Quasicategory B]
  {π : B ⟶ nerve (CommAlgCat.{u} k)} {τ : T ⟶ B} {N : Over T} {V : Over B}

/-- The paths of a mapping object over a discrete base are affine when the family is locally
exhausted by cuts, along which sections are affine. -/
theorem isAffineMorphism_ends_mappingFibration_of_cuts (hπ : HasLocalisations π)
    (hrep : ∀ s : B _⦋0⦌, HasBasicDescent π (sliceEnd s)) (hglue : HasGluedAlgebras π)
    (hτ : IsDiscreteLeftFibration τ) (hτl : leftFibrations τ) (hN : leftFibrations N.hom)
    (hV : leftFibrations V.hom) (hd : HasBasicDescent π V.hom) (hVd : HasAffineDiagonal V.hom)
    (hB : ∀ (b : B _⦋0⦌) (a : pointRing π (𝟙 B) b) (W' : Over (slice b)),
      leftFibrations W'.hom → IsAffineMorphism W'.hom →
        IsAffineMorphism (precomp (partInclusion (fullSubcomplex _ (nilArrows π a))) W').left)
    (hexc : ∀ (S : SSet.{u + 1}) (q : S ⟶ B), leftFibrations q → ∀ x : S _⦋0⦌,
      IsStronglyInitial x → ∀ (a b : pointRing π q x), IsNilpotent (a * b) →
      ∀ P Q : Set (S _⦋0⦌), (∀ y y', SSet.Edge y y' → y ∈ P → y' ∈ P) →
      (∀ y y', SSet.Edge y y' → y ∈ Q → y' ∈ Q) →
      (∀ y (e : SSet.Edge x y), y ∈ P ↔ IsNilpotent ((pointMap π q e).hom a)) →
      (∀ y (e : SSet.Edge x y), y ∈ Q ↔ IsNilpotent ((pointMap π q e).hom b)) →
      ∀ W : Over S, leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
        Restricts (partInclusion (fullSubcomplex S (P ∪ Q))) W)
    (hcuts : ∀ t : T _⦋0⦌, ∃ (n : ℕ) (r c : Fin (n + 1) → pointRing π τ t),
      ∑ j, c j * r j = 1 ∧ ∀ j (t' : T _⦋0⦌) (e : SSet.Edge t t'),
        IsLocalisationAt π (e.map τ) (r j) →
        ∀ {K : SSet.{u + 1}} (l : K ⟶ T), leftFibrations l →
        ∀ x : K _⦋0⦌, IsStronglyInitial x → l.app _ x = t' →
        ∃ (m : ℕ) (Q : ℕ → Set ((pullback N.hom l) _⦋0⦌)),
          (∃ s : K ⟶ pullback N.hom l,
            s ≫ pullback.snd _ _ = 𝟙 K ∧ leftFibrations s ∧ Q 0 = Set.range (s.app _)) ∧
          Q m = Set.univ ∧ (∀ i γ γ', SSet.Edge γ γ' → γ ∈ Q i → γ' ∈ Q i) ∧
          ∀ i, i < m → Q i ⊆ Q (i + 1) ∧ ∃ s : K ⟶ pullback N.hom l,
            s ≫ pullback.snd _ _ = 𝟙 K ∧ leftFibrations s ∧ (∀ y, s.app _ y ∈ Q (i + 1)) ∧
            ∀ γ ∈ Q (i + 1), ∃ a b : pointRing π (pullback.snd N.hom l ≫ l ≫ τ) γ,
              IsNilpotent (a * b) ∧ ∀ γ' (e' : SSet.Edge γ γ'),
                (γ' ∈ Q i ↔
                  IsNilpotent ((pointMap π (pullback.snd N.hom l ≫ l ≫ τ) e').hom a)) ∧
                (γ' ∈ Set.range (s.app _) ↔
                  IsNilpotent ((pointMap π (pullback.snd N.hom l ≫ l ≫ τ) e').hom b))) :
    IsAffineMorphism (VerticalPath.ends (mappingFibration N ((Over.pullback τ).obj V)).hom) := by
  have : SSet.Quasicategory T := DerivedGeometry.quasicategory_of_leftFibrations hτl
  refine isAffineMorphism_ends_mappingFibration_of_cover hπ hrep hglue hτ hN hV hd hVd
    fun t => ?_
  obtain ⟨n, r, c, hsum, hloc⟩ := hcuts t
  refine ⟨n, r, c, hsum, fun j t' e he K l hl x hx hxt P p hp hpa => ?_⟩
  have := DerivedGeometry.quasicategory_of_leftFibrations hl
  obtain ⟨m, Q, h0, hn, hQ, hstep⟩ := hloc j t' e he l hl x hx hxt
  exact isAffineMorphism_endsPushforward_of_cuts π
    (MorphismProperty.comp_mem leftHornInclusions.rlp _ _ hl hτl) hB hexc m (pullback.snd _ _)
    (MorphismProperty.pullback_snd (P := leftHornInclusions.rlp) _ _ hN) p hp hpa Q h0 hn hQ hstep

end

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] (W : Prestack k)

/-- **Paths of the spread prestack over the tuples are affine** for a derived stack with affine
diagonal over a curve, when restriction to parts cut out by one element is affine, with excision
for two. -/
theorem isAffineMorphism_ends_spread (ι : Type u) [Finite ι] [Nonempty ι]
    (hW : IsDerivedStack W.obj) (hWd : HasAffineDiagonal W.proj)
    (hB : ∀ (b : (animatedAlgebras k) _⦋0⦌)
      (a : pointRing (animatedAlgebras.piZero k) (𝟙 _) b) (W' : Over (slice b)),
      leftFibrations W'.hom → IsAffineMorphism W'.hom →
        IsAffineMorphism (precomp (partInclusion (fullSubcomplex _
          (nilArrows (animatedAlgebras.piZero k) a))) W').left)
    (hexc : ∀ (S : SSet.{u + 1}) (q : S ⟶ animatedAlgebras k), leftFibrations q → ∀ x : S _⦋0⦌,
      IsStronglyInitial x → ∀ (a b : pointRing (animatedAlgebras.piZero k) q x),
      IsNilpotent (a * b) → ∀ P Q : Set (S _⦋0⦌),
      (∀ y y', SSet.Edge y y' → y ∈ P → y' ∈ P) → (∀ y y', SSet.Edge y y' → y ∈ Q → y' ∈ Q) →
      (∀ y (e : SSet.Edge x y),
        y ∈ P ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k) q e).hom a)) →
      (∀ y (e : SSet.Edge x y),
        y ∈ Q ↔ IsNilpotent ((pointMap (animatedAlgebras.piZero k) q e).hom b)) →
      ∀ W : Over S, leftFibrations W.hom → (∃ w : W.left _⦋0⦌, IsStronglyInitial w) →
        Restricts (partInclusion (fullSubcomplex S (P ∪ Q))) W) :
    IsAffineMorphism (VerticalPath.ends
      (mappingFibration (incidenceDeRham X ι) (targetOverTuples X W ι)).hom) := by
  have := animatedAlgebras.quasicategory k
  have hT := isEquivalence_toAnimated k
  refine isAffineMorphism_ends_mappingFibration_of_cuts (π := animatedAlgebras.piZero k)
    (τ := (tuplesDeRham X ι).proj) (N := incidenceDeRham X ι) (V := W.obj)
    (hasLocalisations_piZero hT) (restricts_unitArrows_slice hT) (hasGluedAlgebras_piZero hT)
    (isDiscreteLeftFibration_nerveElements _ _) (tuplesDeRham X ι).property
    (isDiscreteLeftFibration_incidenceDeRham X ι).leftFibrations W.property
    (restricts_unitArrows_of_isDerivedStack hT hW) hWd hB hexc fun t => ?_
  obtain ⟨n, r, c, hsum, hloc⟩ := exists_incidenceCuts t
  refine ⟨n, r, c, hsum, ?_⟩
  intro j t' e he K l _ x hx hxt
  have sq := IsPullback.of_hasPullback (incidenceDeRham X ι).hom l
  obtain ⟨m, Q, h0, hn, hQ, hstep⟩ :=
    hloc j t' e he K l x hx hxt _ (pullback.fst _ _) (pullback.snd _ _) sq
  exact ⟨m, Q, h0, hn, hQ, hstep⟩

end LanglandsSpectral

end
