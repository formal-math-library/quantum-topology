import Canon.Lemmas.SharedLemmasB.JacobiReading.TangleSpaces
import Canon.Topology.Knot.FiniteType.LieWeightSystem.Necklace

/-!
# Open diagrams with coloured legs and numbered half-edges

`Jacobi.TangleSpace`, for sites that are all asterisks, is spanned by open diagrams with a list of
legs for each colour, and `ColouredOpenJacobiSpace` by open diagrams with numbered half-edges. The
two spaces are the same: the class of a diagram corresponds to the class of its readings.

The diagrams of both spaces have a leg in each component. For the proof both are compared with the
diagrams that need not have one.

## Main definitions

* `Published2.OpenJacobi.numberedEquiv`: the equivalence of the two spaces.
-/

noncomputable section

namespace Published2.OpenJacobi

open Jacobi SharedLemmasB.JacobiReading SharedLemmasB.JacobiReading.IsAlternating
  Checks.BoundaryConnectedPart

section Relators

variable {X : Type} (E : ListedDiagram X) {v w : E.V}

open Classical in
/-- The cyclic permutation next to an edge keeps the edge. -/
theorem pair_conj_ihxPerm (hE : E.graph.pair (.inl (v, 0)) = .inl (w, 0)) :
    (E.conj (ihxPerm v w)).graph.pair (.inl (v, 0)) = .inl (w, 0) := by
  have h0 (u : E.V) : ihxPerm v w (.inl (u, 0) : Jacobi.HalfEdge E.V E.L) = .inl (u, 0) := by
    simp [ihxPerm, Equiv.swap_apply_def]
  have h := Diagram.map_pair_apply (ihxPerm v w) E.graph (.inl (v, 0))
  rwa [h0, hE, h0] at h

open Classical in
/-- The cyclic permutation next to an edge does not change whether each component has a leg. -/
theorem isBoundaryConnected_conj_ihxPerm_iff (hE : E.graph.pair (.inl (v, 0)) = .inl (w, 0)) :
    (E.conj (ihxPerm v w)).IsBoundaryConnected ↔ E.IsBoundaryConnected := by
  unfold ListedDiagram.IsBoundaryConnected ihxPerm
  change (∀ u : E.V, ∃ l : E.L, (Diagram.conj _ E.graph).Linked _ _) ↔ _
  rw [Diagram.conj_mul]
  exact (ListedDiagram.forall_exists_linked_swapSlots_iff (E.conj _) v 1 2).trans
    (ListedDiagram.forall_exists_linked_conj_swap_iff_of_pair E hE (by decide) (by decide))

variable {R : Type*} [CommRing R] {Y : Type}

/-- The diagrams of a relator all have a leg in each component, or none of them has. -/
theorem exists_mem_supported_of_relator {r : JacobiDiagram (.twist 0) Y →₀ R}
    (hr : JacobiDiagram.Relator R true r) :
    ∃ p : Prop, r ∈ Finsupp.supported R R {D | D.IsBoundaryConnected ↔ p} := by
  classical
  rcases hr with @⟨D, D', h⟩ | @⟨D, D', -, h⟩ | @⟨D₁, D₂, D₃, -, h⟩ | h
  · obtain ⟨E, f, hf, hD⟩ := exists_reads' D
    exact ⟨E.IsBoundaryConnected, sub_mem
      (Finsupp.single_mem_supported R 1 (isBoundaryConnected_iff ⟨f, hf, hD⟩))
      (Finsupp.single_mem_supported R 1
        (isBoundaryConnected_iff (exists_isReading_of_isIso hf hD h)))⟩
  · obtain ⟨E, v, hD, hD'⟩ := exists_of_isAS h
    exact ⟨E.IsBoundaryConnected, add_mem
      (Finsupp.single_mem_supported R 1 (isBoundaryConnected_iff hD))
      (Finsupp.single_mem_supported R 1 ((isBoundaryConnected_iff hD').trans
        (ListedDiagram.forall_exists_linked_swapSlots_iff E v 1 2)))⟩
  · obtain ⟨E, v, w, -, hE, h₁, h₂, h₃⟩ := exists_of_isIHX h
    have h := isBoundaryConnected_conj_ihxPerm_iff E hE
    have h' := isBoundaryConnected_conj_ihxPerm_iff (E.conj (ihxPerm v w)) (pair_conj_ihxPerm E hE)
    exact ⟨E.IsBoundaryConnected, add_mem (add_mem
      (Finsupp.single_mem_supported R 1 (isBoundaryConnected_iff h₁))
      (Finsupp.single_mem_supported R 1 ((isBoundaryConnected_iff h₂).trans h)))
      (Finsupp.single_mem_supported R 1 ((isBoundaryConnected_iff h₃).trans (h'.trans h)))⟩
  · obtain ⟨-, j | j, -⟩ := exists_of_isSTU h
    exacts [j.elim0, j.elim0]

end Relators

variable (R : Type*) [CommRing R] (n : ℕ)

/-- The diagrams with a leg in each component among all diagrams. -/
def inclusion : ColouredOpenJacobiSpace R n →ₗ[R] JacobiSpace R (.twist 0) (Fin n) :=
  Submodule.mapQ _ _ (Finsupp.lmapDomain R R Subtype.val) <| Submodule.span_le.2 fun _ hr =>
    Submodule.subset_span hr

/-- The diagrams that have a component without legs go to zero, and the others to themselves. -/
def drop : JacobiSpace R (.twist 0) (Fin n) →ₗ[R] ColouredOpenJacobiSpace R n :=
  Submodule.mapQ _ _
    (Finsupp.lsubtypeDomain {D : JacobiDiagram (.twist 0) (Fin n) | D.IsBoundaryConnected}) <|
    Submodule.span_le.2 fun r hr => by
      classical
      obtain ⟨p, hp⟩ := exists_mem_supported_of_relator hr
      by_cases h : p
      · refine Submodule.subset_span ?_
        have e := Finsupp.extendDomain_subtypeDomain (P := JacobiDiagram.IsBoundaryConnected) r
          fun D hD => (hp hD).2 h
        rw [Finsupp.extendDomain_eq_embDomain_subtype, Finsupp.embDomain_eq_mapDomain] at e
        exact (congrArg (JacobiDiagram.Relator R true) e).mpr hr
      · have e : Finsupp.subtypeDomain JacobiDiagram.IsBoundaryConnected r = 0 :=
          Finsupp.subtypeDomain_eq_zero_iff'.2 fun D hD => by
            by_contra h0
            exact h ((hp (Finsupp.mem_support_iff.2 h0)).1 hD)
        exact (congrArg (· ∈ Submodule.span R _) e).mpr (zero_mem _)

/-- The class of a diagram with lists of legs goes to the class of its readings. -/
def ofListed : TangleSpace R (kind (.twist 0) (Fin n)) →ₗ[R] ColouredOpenJacobiSpace R n :=
  drop R n ∘ₗ (basedEquiv (.twist 0) (Fin n) R).toLinearMap ∘ₗ BasedSpace.ofTangle R _ (Fin n)

/-- The class of a reading goes to the class of the diagram with lists of legs. -/
def toListed : ColouredOpenJacobiSpace R n →ₗ[R] TangleSpace R (kind (.twist 0) (Fin n)) :=
  dropLegless R _ ∘ₗ (basedEquiv (.twist 0) (Fin n) R).symm.toLinearMap ∘ₗ inclusion R n

variable {R n}

section Values

variable {T : TangleDiagram (Site (.twist 0) (Fin n))} {D : ColouredOpenJacobiDiagram n}

theorem ofListed_of (h : Reads D.1 T.toSupport) :
    ofListed R n (TangleSpace.of R _ T) = Submodule.Quotient.mk (.single D 1) := by
  classical
  refine (congrArg (drop R n ∘ₗ (basedEquiv (.twist 0) (Fin n) R).toLinearMap)
    (BasedSpace.ofTangle_of T)).trans ((congrArg (drop R n) (basedEquiv_of h)).trans ?_)
  refine congrArg Submodule.Quotient.mk (Finsupp.ext fun D' => ?_)
  change Finsupp.single D.1 (1 : R) D'.1 = _
  rw [Finsupp.single_apply, Finsupp.single_apply]
  exact if_congr Subtype.ext_iff.symm rfl rfl

theorem toListed_mk (h : Reads D.1 T.toSupport) :
    toListed R n (Submodule.Quotient.mk (.single D 1)) = TangleSpace.of R _ T := by
  have e : inclusion R n (Submodule.Quotient.mk (.single D 1)) =
      Submodule.Quotient.mk (.single D.1 1) :=
    congrArg Submodule.Quotient.mk (Finsupp.mapDomain_single ..)
  refine (congrArg (dropLegless R _ ∘ₗ (basedEquiv (.twist 0) (Fin n) R).symm.toLinearMap) e).trans
    ((congrArg (dropLegless R _) ((LinearEquiv.symm_apply_eq _).2 (basedEquiv_of h).symm)).trans ?_)
  exact (congrArg (dropLegless R _) (BasedSpace.ofTangle_of T).symm).trans
    (dropLegless_ofTangle R _ _)

end Values

variable (R n)

/-- The two spaces, with the colours as the sites of the legs. -/
def listedEquiv : TangleSpace R (kind (.twist 0) (Fin n)) ≃ₗ[R] ColouredOpenJacobiSpace R n :=
  .ofLinearMap (ofListed R n) (toListed R n)
    (Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (by
      obtain ⟨E, h⟩ := exists_reads' D.1
      let T := toTangle E ((isBoundaryConnected_iff h).1 D.2)
      exact (congrArg (ofListed R n) (toListed_mk (T := T) h)).trans (ofListed_of (T := T) h))))
    (TangleSpace.hom_ext fun T => by
      obtain ⟨D, h⟩ := exists_reads T.toSupport
      let D' : ColouredOpenJacobiDiagram n := ⟨D, (isBoundaryConnected_iff h).2 T.linked_leg⟩
      exact (congrArg (toListed R n) (ofListed_of (D := D') h)).trans (toListed_mk (D := D') h))

/-- A colour as the site of the legs with this colour. -/
def colourSite : Fin n ≃ Site (.twist 0) (Fin n) :=
  (Equiv.emptySum (Fin 0 ⊕ Fin 0) (Fin n)).symm

theorem kind_colourSite (c : Fin n) : kind (.twist 0) (Fin n) (colourSite n c) = .asterisk :=
  rfl

/-- **The two spaces of open diagrams with coloured legs.** Open diagrams with a list of legs for
each colour and those with numbered half-edges span the same space. -/
def numberedEquiv : TangleSpace R (fun _ : Fin n => SiteKind.asterisk) ≃ₗ[R]
    ColouredOpenJacobiSpace R n :=
  .trans (M₂ := TangleSpace R (kind (.twist 0) (Fin n)))
    (sitesEquiv R (colourSite n) (kind_colourSite n)) (listedEquiv R n)

variable {R n}

/-- The class of a diagram corresponds to the class of its readings. -/
theorem numberedEquiv_of {T : TangleDiagram (Fin n)} {D : ColouredOpenJacobiDiagram n}
    (h : Reads D.1 (T.embedSites (isPartialInv (colourSite n))).toSupport) :
    numberedEquiv R n (TangleSpace.of R _ T) = Submodule.Quotient.mk (.single D 1) := by
  refine (LinearEquiv.trans_apply _).trans (Eq.trans ?_ (ofListed_of h))
  exact congrArg (ofListed R n) (TangleSpace.embedSites_of _ _ _ _ (kind_colourSite n) T)

end Published2.OpenJacobi

end
