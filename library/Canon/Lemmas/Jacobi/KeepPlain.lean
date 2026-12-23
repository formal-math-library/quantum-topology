import Canon.Jacobi.Glue
import Canon.Lemmas.Jacobi.GlueInto
import Canon.Lemmas.Jacobi.TangleIso

/-!
# Conditions on the components of a diagram with plain colours

When all the sites are plain free colours, the space of diagrams has the identifications of
diagrams, AS and IHX as its only relations, and none of the three changes which vertices of a
diagram are joined by chains of edges. So a condition on diagrams that is kept by the three, such
as a condition on the legs met in each connected component, selects a linear projection of the
space: the diagrams that satisfy it are kept and the others are sent to zero. With a site on the
skeleton or a colour with link relations there is no such projection, as the STU and the link
relations merge components; the map is then the identity.

The projection for the condition "each trivalent vertex is joined to a leg of the colour `s`"
shows how the diagrammatic differential operator at `s` differs from the same sum restricted to
the gluings that leave a leg of the colour `s` in every component: the operator needs a leg of
some colour there, not of the colour `s`.

## Main definitions

* `Jacobi.TangleSpace.keepPlain k κ P`: the projection for a condition `P` kept by the
  identifications, AS and IHX, when all sites are plain colours; the identity otherwise.
* `Jacobi.TangleDiagram.LegAt D s`: every trivalent vertex of `D` is joined to a leg at `s`.
* `Jacobi.TangleSpace.keepLegAt k κ s`: the projection for the condition `LegAt · s`.
-/

noncomputable section

namespace Jacobi

namespace Diagram

variable {V L W M : Type*}

/-- Renaming the vertices and the legs does not change which vertices lie in one component. -/
theorem linked_map_sumCongr_iff (D : Diagram V L) (f : V ≃ W) (g : L ≃ M) (a b : V ⊕ L) :
    (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).Linked
      (Sum.map f g a) (Sum.map f g b) ↔ D.Linked a b := by
  refine ⟨fun h => ?_, Linked.map_sumCongr f g⟩
  have h' := Linked.map_sumCongr f.symm g.symm h
  have e : (D.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g)).map
      (Equiv.sumCongr (Equiv.prodCongr f.symm (Equiv.refl (Fin 3))) g.symm) = D :=
    map_map_symm D _
  rw [e] at h'
  simpa using h'

/-- If the vertices of two half-edges lie in one component before and after the half-edges
exchange their partners, then the exchange does not change which vertices lie in one
component. -/
theorem linked_conj_swap_iff [DecidableEq V] [DecidableEq L] (G : Diagram V L)
    (a b : HalfEdge V L) (h1 : G.Linked (vertexOf a) (vertexOf b))
    (h2 : (G.conj (Equiv.swap a b)).Linked (vertexOf a) (vertexOf b)) (p q : V ⊕ L) :
    (G.conj (Equiv.swap a b)).Linked p q ↔ G.Linked p q := by
  refine ⟨fun h => ?_, Linked.conj_swap h2⟩
  have h' := Linked.conj_swap (D := G.conj (Equiv.swap a b)) (a := a) (b := b)
    (by rwa [conj_swap_swap]) h
  rwa [conj_swap_swap] at h'

end Diagram

namespace TangleDiagram

variable {S : Type}

/-- Reversing the cyclic order at a trivalent vertex does not change the components. -/
theorem linked_swapSlots_iff (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (p q : D.V ⊕ D.L) :
    (D.swapSlots v i j).graph.Linked p q ↔ D.graph.Linked p q :=
  Diagram.linked_conj_swap_iff D.graph (Sum.inl (v, i)) (Sum.inl (v, j))
    (Diagram.Linked.refl D.graph (Sum.inl v))
    (Diagram.Linked.refl (D.graph.conj (Equiv.swap (Sum.inl (v, i)) (Sum.inl (v, j))))
      (Sum.inl v)) p q

/-- The two other diagrams of an IHX relation have the components of the first. -/
theorem linked_ihxSwap_iff (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) (p q : D.V ⊕ D.L) :
    (D.ihxSwap v w j hD hj).graph.Linked p q ↔ D.graph.Linked p q := by
  have h1 : D.graph.Linked (Sum.inl v) (Sum.inl w) := by
    have h := D.graph.linked_pair (Sum.inl (v, 0))
    rwa [hD] at h
  exact Diagram.linked_conj_swap_iff D.graph (Sum.inl (v, 2)) (Sum.inl (w, j)) h1
    (Diagram.Linked.conj_swap_ihx hD (by decide) hj h1) p q

/-- Every trivalent vertex of the diagram is joined by a chain of edges to a leg placed at the
site `s`: each connected component that has a trivalent vertex has a leg at `s`. -/
def LegAt (D : TangleDiagram S) (s : S) : Prop :=
  ∀ v : D.V, ∃ l ∈ D.legs s, D.graph.Linked (Sum.inl v) (Sum.inr l)

/-- Identified diagrams have a leg at `s` in each component with a trivalent vertex
together. -/
theorem legAt_iso {κ : S → SiteKind} {D E : TangleDiagram S} (h : Iso κ D E) (s : S) :
    E.LegAt s ↔ D.LegAt s := by
  obtain ⟨f, g, hg, hl⟩ := h
  have hmem : ∀ l : D.L, g l ∈ E.legs s ↔ l ∈ D.legs s := fun l => by
    rw [(SiteKind.SameLegs.perm (hl s)).mem_iff, List.mem_map_of_injective g.injective]
  have hlink : ∀ (v : D.V) (l : D.L),
      E.graph.Linked (Sum.inl (f v)) (Sum.inr (g l)) ↔ D.graph.Linked (Sum.inl v) (Sum.inr l) :=
    fun v l => by
      rw [hg]
      exact Diagram.linked_map_sumCongr_iff D.graph f g (Sum.inl v) (Sum.inr l)
  constructor
  · intro hE v
    obtain ⟨l', hl', hv⟩ := hE (f v)
    obtain ⟨l, rfl⟩ := g.surjective l'
    exact ⟨l, (hmem l).mp hl', (hlink v l).mp hv⟩
  · intro hD w
    obtain ⟨l, hl', hv⟩ := hD (f.symm w)
    refine ⟨g l, (hmem l).mpr hl', ?_⟩
    have := (hlink (f.symm w) l).mpr hv
    rwa [Equiv.apply_symm_apply] at this

/-- Reversing the cyclic order at a trivalent vertex keeps the legs of the components. -/
theorem legAt_swapSlots (D : TangleDiagram S) (v : D.V) (i j : Fin 3) (s : S) :
    (D.swapSlots v i j).LegAt s ↔ D.LegAt s :=
  forall_congr' fun u => exists_congr fun l =>
    and_congr_right fun _ => D.linked_swapSlots_iff v i j (Sum.inl u) (Sum.inr l)

/-- The two other diagrams of an IHX relation have the legs of the first in their components. -/
theorem legAt_ihxSwap (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
    (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0) (s : S) :
    (D.ihxSwap v w j hD hj).LegAt s ↔ D.LegAt s :=
  forall_congr' fun u => exists_congr fun l =>
    and_congr_right fun _ => D.linked_ihxSwap_iff v w j hD hj (Sum.inl u) (Sum.inr l)

end TangleDiagram

namespace TangleSpace

variable (k : Type*) [CommRing k] {S : Type} (κ : S → SiteKind)

open Classical in
/-- The projection of the space of diagrams on the span of the diagrams that satisfy a condition
`P`, when all the sites are plain colours: a diagram that satisfies `P` is kept and any other
diagram goes to zero. The condition has to be kept by the identifications of diagrams and by the
AS and IHX relations. When some site is not a plain colour every diagram is kept. -/
def keepPlain (P : TangleDiagram S → Prop)
    (hiso : ∀ D E, TangleDiagram.Iso κ D E → (P E ↔ P D))
    (has : ∀ (D : TangleDiagram S) (v : D.V) (i j : Fin 3), P (D.swapSlots v i j) ↔ P D)
    (hihx : ∀ (D : TangleDiagram S) (v w : D.V) (j : Fin 3)
      (hD : D.graph.pair (Sum.inl (v, 0)) = Sum.inl (w, 0)) (hj : j ≠ 0),
      P (D.ihxSwap v w j hD hj) ↔ P D) :
    TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  lift (fun E => if (∀ t, κ t = SiteKind.asterisk) → P E then of k κ E else 0)
    (fun D E h => by
      simp only [hiso D E h]
      split_ifs
      · exact of_iso h
      · rfl)
    (fun D v i j hij => by
      simp only [has D v i j]
      split_ifs
      · exact of_swapSlots D v hij
      · exact neg_zero.symm)
    (fun D v w hD hvw => by
      simp only [hihx D v w _ hD _]
      split_ifs
      · exact of_ihx D hD hvw
      · exact (add_zero 0).symm)
    (fun D s l₁ l₂ p q hpq hs hl => by
      have hP : ∀ E : TangleDiagram S, (∀ t, κ t = SiteKind.asterisk) → P E := fun E h => by
        rcases hs with hs | hs <;> rw [h s] at hs <;> cases hs
      rw [if_pos (hP _), if_pos (hP _), if_pos (hP _)]
      exact of_stu D hpq hs hl)
    (fun D s ℓ hs hℓ => by
      have hP : ∀ E : TangleDiagram S, (∀ t, κ t = SiteKind.asterisk) → P E := fun E h => by
        rw [h s] at hs
        cases hs
      simp only [if_pos (hP _)]
      exact of_link D hs hℓ)

open Classical in
/-- The projection keeps the class of a diagram that satisfies the condition, or of any diagram
when some site is not a plain colour, and sends the class of any other diagram to zero. -/
theorem keepPlain_of (P : TangleDiagram S → Prop) (hiso) (has) (hihx) (E : TangleDiagram S) :
    keepPlain k κ P hiso has hihx (of k κ E)
      = if (∀ t, κ t = SiteKind.asterisk) → P E then of k κ E else 0 :=
  lift_of _ _ _ _ _ _ E

/-- The projection of the space of diagrams with plain colours on the span of the diagrams in
which each trivalent vertex is joined to a leg of the colour `s`; the identity when some site is
not a plain colour. -/
def keepLegAt (s : S) : TangleSpace k κ →ₗ[k] TangleSpace k κ :=
  keepPlain k κ (fun E => E.LegAt s) (fun _ _ h => TangleDiagram.legAt_iso h s)
    (fun D v i j => D.legAt_swapSlots v i j s)
    (fun D v w j hD hj => D.legAt_ihxSwap v w j hD hj s)

open Classical in
/-- The class of a diagram under the projection `keepLegAt`. -/
theorem keepLegAt_of (s : S) (E : TangleDiagram S) :
    keepLegAt k κ s (of k κ E)
      = if (∀ t, κ t = SiteKind.asterisk) → E.LegAt s then of k κ E else 0 :=
  keepPlain_of k κ _ _ _ _ E

end TangleSpace

namespace TangleDiagram

variable {S : Type} (k : Type*) [CommRing k] (κ : S → SiteKind) (s : S)
  (C : TangleDiagram Unit) (D : TangleDiagram S)

open Classical in
/-- The sum over the gluings of `C` into `D` at the site `s` that, when all sites are plain
colours, leave a leg of the colour `s` in every component with a trivalent vertex: it is the
projection `keepLegAt` of the sum over all the gluings. -/
theorem sum_glueInto_legAt :
    (∑ φ : C.L ↪ D.L,
      if h : (∀ l, φ l ∈ D.legs s) ∧ ∃ h : C.GlueAdmissible D φ,
          (∀ t, κ t = SiteKind.asterisk) → ∀ v, ∃ l ∈ (C.glueInto D φ h).legs s,
            (C.glueInto D φ h).graph.Linked (Sum.inl v) (Sum.inr l) then
        TangleSpace.of k κ (C.glueInto D φ h.2.fst)
      else 0) = TangleSpace.keepLegAt k κ s (C.diffOp k κ s D) := by
  unfold diffOp
  rw [map_sum]
  refine Finset.sum_congr rfl fun φ _ => ?_
  by_cases h1 : (∀ l, φ l ∈ D.legs s) ∧ C.GlueAdmissible D φ
  · rw [dif_pos h1, TangleSpace.keepLegAt_of]
    by_cases h2 : (∀ t, κ t = SiteKind.asterisk) → (C.glueInto D φ h1.2).LegAt s
    · rw [if_pos h2, dif_pos ⟨h1.1, h1.2, h2⟩]
    · rw [if_neg h2, dif_neg]
      rintro ⟨-, _, h3⟩
      exact h2 h3
  · rw [dif_neg h1, map_zero, dif_neg]
    rintro ⟨h3, hadm, -⟩
    exact h1 ⟨h3, hadm⟩

/-- With plain colours only, gluing a diagram `C` with a trivalent vertex to all the legs of `D`
of the colour `s` leaves no leg of that colour: the projection `keepLegAt` of the sum over the
gluings is zero, whatever the sum is. -/
theorem keepLegAt_diffOp_eq_zero (hκ : ∀ t, κ t = SiteKind.asterisk) [Nonempty C.V]
    (h : D.numLegs s ≤ Fintype.card C.L) :
    TangleSpace.keepLegAt k κ s (C.diffOp k κ s D) = 0 := by
  classical
  unfold diffOp
  rw [map_sum]
  refine Finset.sum_eq_zero fun φ _ => ?_
  split_ifs with h1
  · rw [TangleSpace.keepLegAt_of, if_neg]
    intro hP
    obtain ⟨v⟩ := ‹Nonempty C.V›
    obtain ⟨l, hl, -⟩ := hP hκ (Sum.inl v)
    have hn := C.numLegs_glueInto D φ s h1.1 h1.2
    have h0 : (C.glueInto D φ h1.2).legs s = [] :=
      List.eq_nil_of_length_eq_zero (by rw [numLegs] at hn; omega)
    rw [h0] at hl
    exact absurd hl List.not_mem_nil
  · exact map_zero _

end TangleDiagram

end Jacobi
