/-
The sphere with three punctures as two glued faces.
-/
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Chart.BoundaryCorners
import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.LoopFree
import Canon.Lemmas.Surface.IdealTriangulationCount

/-!
# Two faces glued along all their sides

Two faces glued to each other along their three sides are all the faces, so the surface is the
sphere with three punctures.

## Main statement

* `GarsideBaxter.DonaldsonThomas.eq_sphere_of_glued_pair`: genus zero, no boundary, three
  punctures.
-/

open Surface
open scoped Manifold

namespace GarsideBaxter.DonaldsonThomas

variable {M : Type*} [TopologicalSpace M] {P : Finset M} {F E : Type*}
  {T : Surface.IdealTriangulation ↥((P : Set M)ᶜ) F E}

/-- **Two faces glued along all their sides make the sphere with three punctures.** -/
theorem eq_sphere_of_glued_pair {g b : ℕ} (hM : Surface.IsOfType M g b 0)
    (hboundary : ∀ x ∈ TopManifold.boundary 2 M,
      ∃ p ∈ P, p ∈ connectedComponentIn (TopManifold.boundary 2 M) x)
    (hpunctures : b = 0 → 2 ≤ P.card) {f f' : F} (hf : f ≠ f')
    (h : ∀ k, ∃ l, T.IsMate (f, k) (f', l)) : g = 0 ∧ b = 0 ∧ P.card = 3 := by
  classical
  have := hM.compactSpace
  have := hM.t2Space
  have := hM.connectedSpace
  have : ChartedSpace (EuclideanHalfSpace 2) M := (nonempty_chartedSpace_of_isOfType hM).some
  choose l hl using h
  have hsurj : ∀ j, ∃ k, l k = j := (Finite.injective_iff_surjective.1 fun k k' e =>
    congrArg Prod.snd ((hl k).symm.unique (e ▸ (hl k').symm)) : Function.Surjective l)
  have hmate : ∀ q : F × Fin 3, q.1 = f ∨ q.1 = f' →
      ∃ q', T.IsMate q q' ∧ (q'.1 = f ∨ q'.1 = f') := by
    rintro ⟨a, k⟩ (rfl | rfl)
    · exact ⟨_, hl k, .inr rfl⟩
    · obtain ⟨j, rfl⟩ := hsurj k
      exact ⟨_, (hl j).symm, .inl rfl⟩
  have hall : ∀ a, a = f ∨ a = f' :=
    mem_of_forall_side_eq T (A := {a | a = f ∨ a = f'}) (fun a c k l e ha => by
      by_cases hac : (a, k) = (c, l)
      · obtain rfl : a = c := congrArg Prod.fst hac
        exact ha
      · obtain ⟨q', hq', hmem⟩ := hmate (a, k) ha
        rw [hq'.unique (q'' := (c, l)) ⟨hac, e⟩] at hmem
        exact hmem) ⟨f, .inl rfl⟩
  have hb : b = 0 := hM.topManifold_boundary_eq_empty_iff.1 <|
    Set.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨p, hp, hpc⟩ := hboundary x hx
      obtain ⟨a, k, hk, -⟩ := exists_boundaryEdge_end (T := T) (p := ⟨p, hp⟩)
        (connectedComponentIn_subset _ _ hpc)
      obtain ⟨q', hq', -⟩ := hmate (a, k) (hall a)
      exact isBoundaryEdge_side_iff.1 hk ⟨q', hq'⟩
  subst hb
  obtain ⟨-, h1, h2⟩ := T.card_data_of_isOfType (hM.compl_finset_of_closed P)
  have hF : Nat.card F = 2 := by
    refine Nat.card_eq_two_iff.2 ⟨f, f', hf, Set.eq_univ_of_forall fun a => ?_⟩
    simpa using hall a
  have := hpunctures rfl
  omega

end GarsideBaxter.DonaldsonThomas
