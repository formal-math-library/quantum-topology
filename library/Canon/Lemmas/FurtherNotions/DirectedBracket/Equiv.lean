/-
The relative skein module of directed framed points does not depend on transversality.
-/
import Canon.Lemmas.FurtherNotions.DirectedBracket.Lift
import Canon.Lemmas.FurtherNotions.LinkDirections.Span
import Canon.Lemmas.Skein.Relative.FamilyClasses

/-!
# The relative skein module of directed framed points, with and without transversality

The relative framed links which respect the directions of the framed points
(`Skein.IsDirectedRelLink`) are transverse to the boundary.  In a region which can be pushed inwards
near the framed points the skein module of this family (`Skein.FamilySkeinModule`) is the skein
module `Skein.Directed.RelSkeinModule` of all links of directed bands, whatever their contact with
the boundary: isotopies and relations between links of the family are isotopies and relations of
directed bands, and those of directed bands can be made transverse
(`FurtherNotions.TransverseEnds.IsPushable.exists_linearMap_directed`).

## Main results

* `FurtherNotions.TransverseEnds.isDirectedRelLink_coe`: the family holds all links isotopic to one of
  its links.
* `FurtherNotions.TransverseEnds.IsPushable.exists_linearEquiv`: the linear equivalence.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.TransverseEnds

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {N K : Set W} {k : ℕ} {ξ : Fin k → ℝ → W}

/-- A relative framed link which is isotopic to a link that respects the directions of the framed
points respects them. -/
theorem isDirectedRelLink_coe (hξ : IsFramedPoints I N ξ)
    (L : FamilySkeinModule.Link I N ξ {C | IsDirectedRelLink I N ξ C}) :
    IsDirectedRelLink I N ξ L.1.1 := by
  obtain ⟨L, K, hK, h⟩ := L
  have hiso : ∀ L L', RelBandIsotopic I N ξ L L' →
      Directed.IsRelLink I N ξ L = Directed.IsRelLink I N ξ L' := fun L L' h =>
    propext ⟨fun hL => (h.toDirected hξ hL).isRelLink.2,
      fun hL => (h.reverse.toDirected hξ hL).isRelLink.2⟩
  exact ⟨L.2, (h.apply_eq (Φ := Directed.IsRelLink I N ξ) hiso).mp hK.2⟩

/-- **Transversality does not change the relative skein module of directed framed points.**  In a
region which can be pushed inwards near the framed points the skein module of the links which
respect the directions is the skein module of all links of directed bands. -/
theorem IsPushable.exists_linearEquiv [FiniteDimensional ℝ E] (hN : IsPushable I N K)
    (hξ : IsFramedPoints I N ξ) (hK : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, ξ i t ∈ K)
    (o : Manifold.Orientation I W) (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ e : FamilySkeinModule o N ξ R A {C | IsDirectedRelLink I N ξ C} ≃ₗ[R]
        Directed.RelSkeinModule o N ξ R A,
      ∀ L, IsDirectedRelLink I N ξ L →
        e (FamilySkeinModule.mk o N ξ R A {C | IsDirectedRelLink I N ξ C} L) =
          Directed.RelSkeinModule.mk o N ξ R A L := by
  have hdir := isDirectedRelLink_coe hξ
  -- the classes of directed bands satisfy the relations of the family
  let F : FamilySkeinModule o N ξ R A {C | IsDirectedRelLink I N ξ C} →ₗ[R]
      Directed.RelSkeinModule o N ξ R A :=
    FamilySkeinModule.lift (Directed.RelSkeinModule.mk o N ξ R A)
      (fun L _ h =>
        Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ (h.toDirected hξ (hdir L).2))
      (fun Lp L0 Li h => Directed.RelSkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _
        (isRelSkeinTriple_directed hξ (hdir Lp) (hdir L0) (hdir Li) h))
      (fun L L' h => Directed.RelSkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _
        ⟨(hdir L).2, (hdir L').2, h.2.2⟩)
  have hF : ∀ L, IsDirectedRelLink I N ξ L →
      F (FamilySkeinModule.mk o N ξ R A {C | IsDirectedRelLink I N ξ C} L) =
        Directed.RelSkeinModule.mk o N ξ R A L := fun L hL =>
    FamilySkeinModule.lift_mk _ _ _ _ (.ofMem hL.1 hL)
  -- and the classes of the family those of directed bands
  obtain ⟨G, hG⟩ := hN.exists_linearMap_directed hξ hK o R A
    (FamilySkeinModule.mk o N ξ R A {C | IsDirectedRelLink I N ξ C})
    (fun L L' _ _ h => FamilySkeinModule.mk_eq_mk_of_relBandIsotopic _ _ _ _ _ _ h)
    (fun Lp L0 Li hp h0 hi h => FamilySkeinModule.mk_eq_of_isRelSkeinTriple _ _ _ _ _ _
      (Lp := .ofMem hp.1 hp) (L0 := .ofMem h0.1 h0) (Li := .ofMem hi.1 hi) h)
    (fun L L' hL hL' h => FamilySkeinModule.mk_eq_of_isRelTrivialUnion _ _ _ _ _ _
      (L := .ofMem hL.1 hL) (L' := .ofMem hL'.1 hL') h)
  refine ⟨.ofLinearMap F G (LinearMap.ext_on
    (LinkDirections.span_isDirectedRelLink_eq_top hN hξ hK o R A) ?_)
    (FamilySkeinModule.hom_ext fun L hL _ => ?_), hF⟩
  · rintro _ ⟨L, hL, rfl⟩
    exact (congrArg F (hG L hL)).trans (hF L hL)
  · exact (congrArg G (hF L hL)).trans (hG L hL)

end FurtherNotions.TransverseEnds
