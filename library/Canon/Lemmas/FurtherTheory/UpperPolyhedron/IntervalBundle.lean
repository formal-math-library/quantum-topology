/-
The number of complex discs that span the interval bundle of the upper polyhedron.
-/
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Crossings
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Drawing
import Canon.Lemmas.FurtherTheory.UpperPolyhedron.Sphere
import Canon.Lemmas.FurtherNotions.SpanningDiscs.Spans

/-!
# Product discs and the interval bundle

The number of complex discs that are needed to span the interval bundle of an ideal polyhedron is
found from the graph of its discs, however the polyhedron is drawn.

## Main results

* `FurtherTheory.IdealPolyhedron.numComplexDiscs_eq`: the number for a polyhedron.
* `FurtherTheory.nonempty_drawing`: the upper polyhedron can be drawn on the ball.
* `FurtherTheory.complexDiscNumber_eq`: the number for a diagram.
* `FurtherTheory.complexDiscNumber_eq_zero_of_bigons`: diagrams without complex discs.
-/

open Set Equiv Equiv.Perm CombinatorialMapB FurtherTheory.MapSurface FurtherNotions.SpanningDiscs

namespace FurtherTheory

namespace IdealPolyhedron

variable {IdealEdge ShadedFace IdealVertex WhiteFace : Type*} [Finite IdealEdge]
  {Q : CombinatorialMapB IdealEdge ShadedFace IdealVertex WhiteFace}
  (hne : ∀ d, Q.vert d ≠ Q.vert (Q.flip d))
include hne

/-- The edges of a graph without crossings are joined by disjoint discs. -/
theorem exists_pairwise_areDisjoint (e : Drawing (medialMap Q)) {S : SimpleGraph IdealVertex}
    (hS : S ≤ discGraph Q)
    (hcross : ∀ e i j k, 0 < i → i < j → j < k → k < Function.minimalPeriod Q.rot e →
      S.Adj (Q.edge e) (Q.edge ((Q.rot ^ j) e)) →
        ¬S.Adj (Q.edge ((Q.rot ^ i) e)) (Q.edge ((Q.rot ^ k) e))) :
    ∃ D : S.edgeSet → ProductDisc e, (∀ s, Joins (D s).curve s.1) ∧
      Pairwise fun s t => AreDisjoint (D s) (D t) := by
  obtain ⟨D', hD', hDD⟩ := exists_disjoint_discs hne e hS hcross
  choose D hD using fun s => exists_productDisc (hD' s).1 (hD' s).2.1
  refine ⟨D, fun s => ?_, fun s t hst => ?_⟩
  · rw [ProductDisc.curve, hD]
    exact (hD' s).2.2
  · have := hDD s t hst
    rwa [← hD, ← hD] at this

/-- **The number of complex discs** of an ideal polyhedron is found from the graph of its discs. -/
theorem numComplexDiscs_eq (hQ : IsGenusZero Q.rot Q.flip) (e : Drawing (medialMap Q)) :
    numComplexDiscs e = numComplexEdges Q := by
  have : Finite IdealVertex := .of_surjective _ Q.edge_surjective
  -- the edges of the discs
  obtain ⟨g, hg⟩ := exists_forall_joins e
  have hcomplex : ∀ D, IsComplex D ↔ g D ∈ (complexDiscGraph Q).edgeSet := fun D => by
    have h := hg D
    generalize g D = s at h ⊢
    induction s with | _ u v
    exact isComplex_iff hne h
  -- a least family
  obtain ⟨S, hS, hspan, hcard, hcross⟩ := exists_spanning_of_isGenusZero hQ
  obtain ⟨D, hj, hDD⟩ := exists_pairwise_areDisjoint hne e hS hcross
  have hgD : ∀ s, g (D s) = s := fun s => (hg _).unique (hj s)
  have hmem : {D' ∈ range D | IsComplex D'}.ncard ∈ {n | ∃ E : Set (ProductDisc e), E.Finite ∧
      E.Pairwise AreDisjoint ∧ Spans E ∧ {D ∈ E | IsComplex D}.ncard = n} := by
    refine ⟨range D, finite_range D, ?_, spans_of_reachable hne fun u v h => (hspan u v h).mono
      fun u v h => edgeGraph_adj.2 ⟨⟨_, mem_range_self ⟨s(u, v), h⟩, hj _⟩, h.ne⟩, rfl⟩
    rintro _ ⟨s, rfl⟩ _ ⟨t, rfl⟩ hst
    exact hDD fun h => hst (congrArg D h)
  refine le_antisymm ((Nat.sInf_le hmem).trans ?_) (le_csInf ⟨_, hmem⟩ ?_)
  · rw [← hcard]
    refine ncard_le_ncard_of_injOn g ?_ ?_
    · rintro _ ⟨⟨s, rfl⟩, h⟩
      rw [SimpleGraph.edgeSet_inf]
      exact ⟨(hgD s).symm ▸ s.2, (hcomplex _).1 h⟩
    · rintro _ ⟨⟨s, rfl⟩, -⟩ _ ⟨⟨t, rfl⟩, -⟩ h
      rw [hgD, hgD] at h
      exact congrArg D (Subtype.ext h)
  · rintro _ ⟨E, hE, hEE, hspan, rfl⟩
    have h : numComplexEdges Q ≤ (edgeGraph E ⊓ complexDiscGraph Q).edgeSet.ncard :=
      Nat.sInf_le ⟨_, fun u v h => let ⟨⟨_, _, h⟩, _⟩ := edgeGraph_adj.1 h
        adj_of_joins hne h, (spans_iff hne hE hEE).1 hspan, rfl⟩
    refine h.trans ((ncard_le_ncard (t := g '' {D ∈ E | IsComplex D}) ?_
      ((hE.sep _).image g)).trans (ncard_image_le (hE.sep _)))
    rw [SimpleGraph.edgeSet_inf]
    rintro s ⟨hs, hs'⟩
    obtain ⟨D, hDE, h⟩ := (SimpleGraph.edgeSet_fromEdgeSet _ ▸ hs).1
    obtain rfl := (hg D).unique h
    exact ⟨D, ⟨hDE, (hcomplex D).2 hs'⟩, rfl⟩

end IdealPolyhedron

open Diagram

variable {P : PD} {w : Perm (UnderEnd P)} (hw : IsWhiteFaceWalk P w)
include hw

/-- The upper polyhedron can be drawn on the ball when it is connected. -/
theorem nonempty_drawing [Nonempty (UnderEnd P)]
    (htop : SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P) = ⊤) :
    Nonempty (IdealPolyhedron.Drawing (upperPolyhedron P)) := by
  obtain rfl := hw.eq
  refine nonempty_homeomorph_sphere
    (isGenusZero_mapOfWalk _ _ (isGenusZero_of_reflTransGen P hw.1)) (top_unique (htop ▸ ?_))
  have h := sameCycle_setoid_mul_le (alongStrand P)⁻¹ (alongStrand P * whiteFaceWalk P)
  rw [inv_mul_cancel_left] at h
  exact sup_le (h.trans (sup_le (fun _ _ h => le_sup_right (α := Setoid _)
    (sameCycle_inv.1 h)) le_sup_left)) le_sup_right

variable (hne : ∀ d, ¬(alongStrand P * w).SameCycle d (alongStrand P d))
include hne

/-- However the upper polyhedron is drawn, the number of its complex discs is found from the white
faces of the prime decomposition. -/
theorem numComplexDiscs_eq (e : IdealPolyhedron.Drawing (upperPolyhedron P)) :
    IdealPolyhedron.numComplexDiscs e = numComplexEdges
      (mapOfWalk w (alongStrand P) (alongStrand_alongStrand P) (alongStrand_ne P)) := by
  obtain rfl := hw.eq
  exact IdealPolyhedron.numComplexDiscs_eq (fun d h => hne d (Quotient.exact h))
    (isGenusZero_mapOfWalk _ _ (isGenusZero_of_reflTransGen P hw.1)) e

/-- **The number of complex discs of a diagram** is found from the white faces of its prime
decomposition, when the upper polyhedron is connected and has two different shaded faces at every
ideal vertex. -/
theorem complexDiscNumber_eq (htop : SameCycle.setoid w ⊔ SameCycle.setoid (alongStrand P) = ⊤) :
    complexDiscNumber P = numComplexEdges
      (mapOfWalk w (alongStrand P) (alongStrand_alongStrand P) (alongStrand_ne P)) := by
  rw [complexDiscNumber, iInf_congr (numComplexDiscs_eq hw hne)]
  cases isEmpty_or_nonempty (UnderEnd P)
  · rw [numComplexEdges_eq_zero _ fun v => isEmptyElim v.out, Nat.iInf_const_zero]
  · have := nonempty_drawing hw htop
    exact ciInf_const

/-- **A diagram has no complex disc** when white bigons join any two ideal vertices at which the
same two shaded faces meet. -/
theorem complexDiscNumber_eq_zero_of_bigons
    (h : ∀ d e, (alongStrand P * w).SameCycle d e →
      (alongStrand P * w).SameCycle (alongStrand P d) (alongStrand P e) →
        Relation.EqvGen (fun x y => y = alongStrand P x ∨ (w x = y ∧ w y = x)) d e) :
    complexDiscNumber P = 0 := by
  rw [complexDiscNumber, iInf_congr (numComplexDiscs_eq hw hne), numComplexEdges_eq_zero,
    Nat.iInf_const_zero]
  rintro _ _ ⟨-, d, e, rfl, rfl, h₁, h₂, h₃⟩
  exact reachable_of_eqvGen _ _ (h d e (Quotient.exact h₁) (Quotient.exact h₂))
    fun h => h₃ (Quotient.sound h)

end FurtherTheory
