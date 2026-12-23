import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Chern
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Exchange
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Homology.Punctures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Restriction
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.LoopSurgery.Structures
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Proofs.LoopTube

/-!
# Surgery on loops kills the first Betti number

Let a connected four-manifold be a negative definite filling of a rational homology sphere with a
`Spin^c` structure.  A loop seen by a rational class of degree one has a tube off the punctures of
the structure; the surgery on it is again such a filling, with the same boundary, restriction,
second Betti number and square of the first Chern class, and with first Betti number one less.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.exists_filling_subsingleton_cohomology_one`: the filling
  without such classes. -/

open Set Function Module AlgebraicTopology

open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

open FurtherProofs.DInvariant

namespace LoopSurgery

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
  [IsManifold (𝓡∂ 4) ∞ X] {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X}

/-- The boundary of a filling of a rational homology sphere has no rational classes of degree
one. -/
theorem subsingleton_cohomology_boundary_one (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    (hj : o.IsBoundary j oX) :
    Subsingleton (singularCohomologyB ℚ ↥((𝓡∂ 4).boundary X) ℚ 1) := by
  obtain ⟨-, hemb, hrange, -, -⟩ := hj
  have := hY.subsingleton_singularCohomologyB_one
  exact (singularCohomologyB.equivOfHomotopyEquiv ℚ ℚ 1
    (hemb.toHomeomorph.trans (Homeomorph.setCongr hrange)).toHomotopyEquiv).toEquiv.subsingleton

/-- **One surgery**: a filling with a class of degree one which is not zero has, by a surgery on a
loop seen by it, one with first Betti number one less. -/
theorem exists_filling_finrank_add_one [T2Space X] [CompactSpace X] [ConnectedSpace X]
    (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y) (hj : o.IsBoundary j oX)
    (hX : IsNegativeDefinite oX) {s : SpinCStructure oX} {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : RestrictsTo o j s t) {q : ℚ} (hq : IsChernSquare oX s q)
    {a : singularCohomologyB ℚ X ℚ 1} (ha0 : a ≠ 0) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : T2Space X') (_ : CompactSpace X')
      (_ : ConnectedSpace X') (_ : ChartedSpace (EuclideanHalfSpace 4) X')
      (_ : IsManifold (𝓡∂ 4) ∞ X') (oX' : Manifold.Orientation (𝓡∂ 4) X') (j' : Y → X')
      (s' : SpinCStructure oX'), o.IsBoundary j' oX' ∧ IsNegativeDefinite oX' ∧
        RestrictsTo o j' s' t ∧ IsChernSquare oX' s' q ∧
        finrank ℤ (singularCohomologyB ℤ X' ℤ 2) = finrank ℤ (singularCohomologyB ℤ X ℤ 2) ∧
        finrank ℚ (singularCohomologyB ℚ X' ℚ 1) + 1 = finrank ℚ (singularCohomologyB ℚ X ℚ 1) := by
  obtain ⟨hjp, S, rfl, v, hv, hn, rfl⟩ := hs
  obtain ⟨T, hT, hPT, ha⟩ := exists_loopTube_map_ne_zero oX ha0 S.punctures.finite_toSet
  obtain ⟨X', _, _, _, _, _, oX', F, h, e⟩ := hT.exists_exchange
  obtain ⟨S', H, hH, hHh, hHT⟩ := e.exists_pair S fun p hp => hPT p hp
  have := subsingleton_cohomology_boundary_one hY hj
  have hj' := e.isBoundary hj
  have hconn : ConnectedSpace X' := e.connectedSpace
  refine ⟨X', inferInstance, inferInstance, inferInstance, hconn, inferInstance, inferInstance, oX',
    h ∘ j, S'.spinC, hj', e.isNegativeDefinite (isRelativeRestrictionBijective_boundary hY hj)
      (isRelativeRestrictionBijective_boundary hY hj') ha hX, ?_, ?_,
    e.finrank_int_two_eq ha, e.finrank_one_add_one ha⟩
  · refine e.restrictsTo hjp (fun x hx w => ?_) hv hn
    have hxT : x ∉ range T := fun ⟨p, hp⟩ =>
      disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (hp ▸ hT.isInteriorPoint p) hx
    have hxU : x ∈ (loopCore T ∪ ↑S.punctures)ᶜ := fun hxC => hxC.elim
      (fun hc => hxT (image_subset_range _ _ hc)) fun hp =>
        disjoint_left.1 (𝓡∂ 4).disjoint_interior_boundary (S.isInterior x hp) hx
    rw [← hHT x hxT 1]
    exact (hHh x hxU).2.2 w
  obtain ⟨S₂, c, d, hS₂, hc, hd, hq⟩ := hq
  obtain ⟨c', hc'⟩ := S'.existsUnique_isChernClass.exists
  obtain ⟨d', hd'⟩ := (existsUnique_isRationalImage c').exists
  refine ⟨S', c', d', rfl, hc', hd', e.isCupSquare_of_map_eq_off_finite ha
    S.punctures.finite_toSet hPT ?_ hq⟩
  exact AlmostComplexPair.map_isRationalImage_eq
    (hT.isClosed_core.union S.punctures.finite_toSet.isClosed).isOpen_compl
    (fun x hx => e.isLocalDiffeomorphAt x fun hc => hx (Or.inl hc))
    (fun x hx hp => hx (Or.inr hp)) (fun x hx => (hHh x hx).1) hH (fun x hx => (hHh x hx).2.1)
    (fun x hx => (hHh x hx).2.2) (f := e.map _ (compl_subset_compl.2 subset_union_left))
    (fun _ => rfl) ((AlmostComplexPair.isChernClass_iff_of_spinC_eq hS₂ c).1 hc) hc' hd hd'

end LoopSurgery

/-- **A connected negative definite filling may be taken with no rational classes of degree
one**, with the same restriction, second Betti number and square of the first Chern class. -/
theorem exists_filling_subsingleton_cohomology_one {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {o : Manifold.Orientation (𝓡 3) Y} (hY : Manifold3.IsRationalHomologySphere (𝓡 3) Y)
    {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ConnectedSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
    {oX : Manifold.Orientation (𝓡∂ 4) X} {j : Y → X} (hj : o.IsBoundary j oX)
    (hX : IsNegativeDefinite oX) {s : SpinCStructure oX} {t : Manifold.VectorFieldClass (𝓡 3) Y}
    (hs : RestrictsTo o j s t) {q : ℚ} (hq : IsChernSquare oX s q) :
    ∃ (X' : Type) (_ : TopologicalSpace X') (_ : T2Space X') (_ : CompactSpace X')
      (_ : ConnectedSpace X') (_ : ChartedSpace (EuclideanHalfSpace 4) X')
      (_ : IsManifold (𝓡∂ 4) ∞ X') (oX' : Manifold.Orientation (𝓡∂ 4) X') (j' : Y → X')
      (s' : SpinCStructure oX'), o.IsBoundary j' oX' ∧ IsNegativeDefinite oX' ∧
        Subsingleton (singularCohomologyB ℚ X' ℚ 1) ∧ RestrictsTo o j' s' t ∧
        IsChernSquare oX' s' q ∧
        finrank ℤ (singularCohomologyB ℤ X' ℤ 2) = finrank ℤ (singularCohomologyB ℤ X ℤ 2) := by
  induction hn : finrank ℚ (singularCohomologyB ℚ X ℚ 1) generalizing X with
  | zero =>
    obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 4) X
    have := hN.finite_singularCohomologyB_rat 1
    exact ⟨X, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, oX, j, s, hj, hX, Module.finrank_zero_iff.1 hn, hs, hq, rfl⟩
  | succ n ih =>
    have : Nontrivial (singularCohomologyB ℚ X ℚ 1) :=
      Module.nontrivial_of_finrank_eq_succ hn
    obtain ⟨a, ha⟩ := exists_ne (0 : singularCohomologyB ℚ X ℚ 1)
    obtain ⟨X₁, _, _, _, _, _, _, oX₁, j₁, s₁, hj₁, hX₁, hs₁, hq₁, hb, hb₁⟩ :=
      LoopSurgery.exists_filling_finrank_add_one hY hj hX hs hq ha
    obtain ⟨X', i₁, i₂, i₃, i₄, i₅, i₆, oX', j', s', h₁, h₂, h₃, h₄, h₅, h₆⟩ :=
      ih hj₁ hX₁ hs₁ hq₁ (by omega)
    exact ⟨X', i₁, i₂, i₃, i₄, i₅, i₆, oX', j', s', h₁, h₂, h₃, h₄, h₅, h₆.trans hb⟩

end FurtherProofs.DInvariant.FloerAnalysis
