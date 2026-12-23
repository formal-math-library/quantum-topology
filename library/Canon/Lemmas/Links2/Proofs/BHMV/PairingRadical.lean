/-
The radical of the skein pairing of a piece of a three-manifold, in the two parts of the library.
-/
import Canon.Bridge.Proofs.Export.TQFT.OuterLinks
import Canon.Bridge.Proofs.Manifold.OrientationConstructions
import Canon.Lemmas.Links2.Proofs.Skein.UnionMap

/-!
# The radical of the skein pairing of a piece of a three-manifold

An embedding `j : M → N` of oriented three-manifolds pairs the skeins of `M` with the framed links
of `N` outside the image.  The framed links of the proofs are curves with vector fields, so that the
curves of an outside link may touch the frontier of the image; the official ones are annuli, all of
which lie outside.  A skein in the radical of the proofs therefore has the zero union with every
official link outside.  For the standard handlebodies in space, from which the state spaces are
made, the radical consists of all skeins with this property.

## Main results

* `Published2.Links.SkeinUnion.unionMap_eq_zero`: the skeins in the radical have zero unions, for
  all embeddings.
* `Published2.Links.SkeinUnion.mem_pairingRadical_iff`: for the standard handlebodies these are all
  such skeins.
-/

open Set Function
open scoped Manifold ContDiff

namespace Published2.Links.SkeinUnion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SecondCountableTopology M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [SecondCountableTopology N]
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation J N} {R : Type*} [CommRing R] {A : Rˣ}

/-- For every orientation-preserving embedding `j`, a skein in the radical of the proofs has the
zero union with every official framed link outside the image of `j`. -/
theorem unionMap_eq_zero (hE : Module.finrank ℝ E = 3) (hE' : Module.finrank ℝ E' = 3)
    {j : M → N} (hj : ContMDiff I J ∞ j) (hinj : Injective j)
    (ho : Canon.IsOrientationPreserving o.toOther o'.toOther j)
    {x : Canon.SkeinModule o.toOther R A} (hx : x ∈ Canon.pairingRadical R A hj hinj ho)
    {K : Skein.FramedLink J N} (hK : Disjoint (range j) (K : Set N)) :
    Published2.SkeinUnion.unionMap R A hj hinj ((o.preserves_toOther_iff o' j).1 ho) K hK
      (SkeinModule.moduleEquiv o hE R A x) = 0 := by
  obtain ⟨L, hL⟩ := exists_isThickening_left K
  rw [← moduleEquiv_unionMap hE hE' hj hinj ho hL hK,
    Canon.mem_pairingRadical.1 hx L (hK.symm.mono_left hL.image_subset), map_zero]

/-- The official orientations of the standard handlebodies and of space give those of the proofs. -/
private theorem mem_pairingRadical_of_disjoint_closure {genera : List ℕ}
    {o : Canon.ManifoldOrientation (𝓡 3) (Canon.standardHandlebodyUnion genera)}
    {o' : Canon.ManifoldOrientation (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (h : o = Canon.standardHandlebodyOrientation genera) (h' : o' = Canon.standardOrientation 3)
    (ho : Canon.IsOrientationPreserving o o' Subtype.val) {y : Canon.SkeinModule o R A}
    (hy : ∀ (K : Canon.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image (range (Subtype.val : Canon.standardHandlebodyUnion genera → _))),
      Disjoint K.image (closure (Canon.standardHandlebodyUnion genera : Set _)) →
        Canon.SkeinModule.unionMap R A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective ho K
          hK y = 0) :
    y ∈ Canon.pairingRadical R A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective ho := by
  subst h h'
  exact Export.mem_pairingRadical_of_disjoint_closure hy

/-- **The radical of the standard handlebodies in space** consists of the skeins that have the zero
union with every official framed link outside the handlebodies. -/
theorem mem_pairingRadical_iff {genera : List ℕ}
    {x : Canon.SkeinModule ((Manifold.Orientation.euclidean 3).restrictOpens
      (Canon.standardHandlebodyUnion genera)).toOther R A} :
    x ∈ Canon.pairingRadical R A (contMDiff_subtype_val (n := ∞)) Subtype.val_injective
        ((Manifold.Orientation.preserves_toOther_iff _ _ _).2
          ((Manifold.Orientation.euclidean 3).restrictOpens_preserves
            (Canon.standardHandlebodyUnion genera))) ↔
      ∀ (K : Skein.FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
        (hK : Disjoint (range (Subtype.val : Canon.standardHandlebodyUnion genera → _))
          (K : Set (EuclideanSpace ℝ (Fin 3)))),
        Published2.SkeinUnion.unionMap R A contMDiff_subtype_val Subtype.val_injective
          ((Manifold.Orientation.euclidean 3).restrictOpens_preserves _) K hK
          (SkeinModule.moduleEquiv _ finrank_euclideanSpace_fin R A x) = 0 := by
  refine ⟨fun hx K hK => unionMap_eq_zero finrank_euclideanSpace_fin finrank_euclideanSpace_fin _ _
    _ hx hK, fun h => mem_pairingRadical_of_disjoint_closure ?_
      (Manifold.Orientation.toOther_euclidean 3) _ fun K hK hKc => ?_⟩
  · rw [Manifold.Orientation.toOther_restrictOpens, Manifold.Orientation.toOther_euclidean]
    rfl
  · obtain ⟨K', hKK', hK'⟩ := exists_isThickening
      (fun _ _ => BoundarylessManifold.isInteriorPoint) isClosed_closure.isOpen_compl
      (disjoint_right.1 hKc.symm : K.image ⊆ (closure _)ᶜ)
    have hd : Disjoint (range (Subtype.val : Canon.standardHandlebodyUnion genera → _))
        (K' : Set (EuclideanSpace ℝ (Fin 3))) := by
      rw [Subtype.range_coe]
      exact disjoint_left.2 fun p hp hpK => hK' hpK (subset_closure hp)
    refine (SkeinModule.moduleEquiv _ finrank_euclideanSpace_fin R A).injective ?_
    rw [map_zero]
    exact (moduleEquiv_unionMap finrank_euclideanSpace_fin finrank_euclideanSpace_fin _ _ _ hKK' hd
      x).trans (h K' hd)

end Published2.Links.SkeinUnion
