import Canon.Lemmas.SharedLemmasB.Proofs.IntegerLamination
import Canon.Lemmas.Links.Proofs.MarkedSurface.IntegerLamination.Isotopy

/-!
# The two kinds of integer laminations

An integer lamination of a marked surface `M` is written in the library in two ways. As
`Canon.MarkedSurface.IntegerLamination M` it is one smooth diagram, a numbered family of curves,
with a positive integer on each curve. As `IntegerLamination` it is a finite set of pairs of a
positive integer and a diagram with one curve. The relation `SameCurves` says that the two have the
same curves, as sets of points, with the same integers.

The numbered family asks more of the ends of the arcs: they leave the boundary transversely, and two
of them have different directions at a common marked point. Up to an isotopy of the surface which
fixes the marked points this makes no difference.

## Main definitions

* `Published.Links.IntegerLamination.SameCurves`: a numbered family and a set of pairs have the same
  curves with the same integers.

## Main statements

* `Published.Links.IntegerLamination.exists_sameCurves`: every numbered family has the curves and
  the integers of a set of pairs.
* `Published.Links.IntegerLamination.exists_isotopy`: every set of pairs has the curves and the
  integers of a numbered family, after an isotopy.
-/

open Set
open scoped Manifold

namespace Published.Links.IntegerLamination

open SharedLemmasB Canon.MarkedSurface

variable {M : Canon.MarkedSurface} [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

/-- The numbered family `X` and the set of pairs `ν` are made of the same curves with the same
integers. -/
def SameCurves (X : Canon.MarkedSurface.IntegerLamination M)
    (ν : _root_.IntegerLamination (𝓡∂ 2) M.carrier M.marked) : Prop :=
  ∃ e : Fin X.numCurves ≃ ν.pairs, ∀ i, ((e i).1.1 : ℕ) = X.weight i ∧
    (e i).1.2.support = X.component i

/-- Every lamination `Canon.MarkedSurface.IntegerLamination` has the curves and the integers of a
lamination `IntegerLamination`. -/
theorem exists_sameCurves (X : Canon.MarkedSurface.IntegerLamination M) : ∃ ν, SameCurves X ν := by
  have := M.secondCountableTopology_carrier
  choose D e ha hp using fun i ↦ exists_curveDiagram (X.single i)
  have hs : ∀ i, (D i).support = X.component i := fun i ↦
    (support_eq_image (ha i) (hp i)).trans (X.single_image i)
  have hD : ∀ i, (D i).Connected := fun i ↦ by
    have h := Fintype.card_congr (e i)
    rwa [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  have hirr : ∀ i, (D i).IsIrreducible := fun i ↦
    isIrreducible_iff_support.2 ((hs i).symm ▸ X.isIrreducible.isIrreducible_component i)
  let f : Fin X.numCurves ↪ ℕ+ × _root_.CurveDiagram (𝓡∂ 2) M.carrier M.marked :=
    ⟨fun i ↦ (⟨X.weight i, X.weight_pos i⟩, D i), fun i j h ↦ X.component_injective
      ((hs i).symm.trans ((congrArg (·.2.support) h).trans (hs j)))⟩
  have hmem : ∀ {p}, p ∈ Finset.univ.map f → ∃ i, f i = p := fun hp ↦ by simpa using hp
  refine ⟨⟨Finset.univ.map f, ?_, ?_, ?_, ?_⟩,
    Equiv.ofBijective (fun i ↦ ⟨f i, Finset.mem_map_of_mem f (Finset.mem_univ i)⟩)
      ⟨fun i j h ↦ f.injective (congrArg Subtype.val h), fun p ↦
        (hmem p.2).imp fun i h ↦ Subtype.ext h⟩, fun i ↦ ⟨rfl, hs i⟩⟩
  · intro p hp
    obtain ⟨i, rfl⟩ := hmem hp
    exact hD i
  · intro p hp
    obtain ⟨i, rfl⟩ := hmem hp
    exact hirr i
  · intro p hp q hq hne
    obtain ⟨i, rfl⟩ := hmem hp
    obtain ⟨j, rfl⟩ := hmem hq
    change (D i).support ∩ (D j).support ⊆ _
    rw [hs i, hs j]
    exact X.isIrreducible.1.component_inter_subset fun h ↦ hne (congrArg f h)
  · intro p hp q hq hne h
    obtain ⟨i, rfl⟩ := hmem hp
    obtain ⟨j, rfl⟩ := hmem hq
    have h' : MarkedSurface.AmbientIsotopic (M.marked : Set M.carrier) (D i).support
      (D j).support :=
      (ambientIsotopic_iff_support (isIrreducible_iff_cross_eq_empty.1 (hirr i)).1).1 h
    rw [hs i, hs j, ← X.single_image i, ← X.single_image j] at h'
    have hirr' : ∀ l, (X.toCurveDiagram.single l).IsIrreducible := fun l ↦
      ⟨fun a b s hs t ht e ↦ ⟨Subsingleton.elim (α := Fin 1) a b,
        (X.isIrreducible.1 l l s hs t ht e).2⟩, fun _ ↦ X.isIrreducible.2 l⟩
    exact X.not_isotopic i j (fun h ↦ hne (congrArg f h))
      (isIsotopic_of_ambientIsotopic rfl rfl (hirr' i) (hirr' j) h')

/-- Every lamination `IntegerLamination` has the curves and the integers of a lamination
`Canon.MarkedSurface.IntegerLamination`, after an isotopy of the surface which fixes the marked
points. -/
theorem exists_isotopy (ν : _root_.IntegerLamination (𝓡∂ 2) M.carrier M.marked) :
    ∃ (X : Canon.MarkedSurface.IntegerLamination M) (e : Fin X.numCurves ≃ ν.pairs)
      (H : unitInterval → M.carrier ≃ₜ M.carrier),
      Continuous (fun x : unitInterval × M.carrier ↦ H x.1 x.2) ∧
      H 0 = Homeomorph.refl M.carrier ∧ (∀ u, ∀ x ∈ M.marked, H u x = x) ∧
      ∀ i, X.weight i = (e i).1.1 ∧ X.component i = H 1 '' (e i).1.2.support :=
  exists_smooth_integerLamination ν

end Published.Links.IntegerLamination
