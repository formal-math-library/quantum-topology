/-
The class is the same for all generic fields.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Class.Chain

/-!
# Stable uniqueness from the class map

If every step between generic fields keeps the class, then all generic fields joined by steps have
one class, and two triples which are stably equivalent to triples of joined fields are stably
equivalent to each other.

## Main definitions and results

* `HandleCalculus.Trisect.KeepsClass o X Y`: some triples of the two fields are stably equivalent.
* `HandleCalculus.Trisect.keepsClass_of_eqvGen`: along chains of steps.
* `HandleCalculus.Trisect.isStablyEquivalent_of_fieldTriples`: triples with joined fields.
-/

noncomputable section

open Set Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  {o : Manifold.Orientation (𝓡 4) M} {X Y : M → EuclideanSpace ℝ (Fin 4)}
  {T T' S S' : Fin 3 → Set M}

/-- Some triple of `X` is stably equivalent to some triple of `Y`. -/
def KeepsClass (o : Manifold.Orientation (𝓡 4) M) (X Y : M → EuclideanSpace ℝ (Fin 4)) : Prop :=
  ∃ T T', IsFieldTriple X T ∧ IsFieldTriple Y T' ∧ IsStablyEquivalent o T T'

omit [ConnectedSpace M] in
/-- If the class is kept, any triples of the two fields are stably equivalent. -/
theorem KeepsClass.isStablyEquivalent (hbend : BendsAreStable o) (hX : IsGenericField X)
    (hY : IsGenericField Y) (h : KeepsClass o X Y) (hT : IsFieldTriple X T)
    (hT' : IsFieldTriple Y T') : IsStablyEquivalent o T T' := by
  obtain ⟨A, B, hA, hB, he⟩ := h
  exact ((hT.isStablyEquivalent hbend hX hA).trans he hA.isLocallyTrisected).trans
    (hB.isStablyEquivalent hbend hY hT') hB.isLocallyTrisected

/-- **Fields joined by steps have one class.** -/
theorem keepsClass_of_eqvGen (hbend : BendsAreStable o)
    (hstep : ∀ X Y : M → EuclideanSpace ℝ (Fin 4), IsFieldStep X Y → KeepsClass o X Y)
    (h : Relation.EqvGen IsFieldStep X Y) (hX : IsGenericField X) :
    IsGenericField Y ∧ KeepsClass o X Y := by
  suffices key : (IsGenericField X ↔ IsGenericField Y) ∧ (IsGenericField X → KeepsClass o X Y) from
    ⟨key.1.1 hX, key.2 hX⟩
  clear hX
  induction h with
  | rel X Y hXY => exact ⟨iff_of_true hXY.1 hXY.2.1, fun _ => hstep X Y hXY⟩
  | refl X =>
    refine ⟨Iff.rfl, fun hX => ?_⟩
    obtain ⟨T, hT⟩ := exists_isFieldTriple o.toOther hX
    exact ⟨T, T, hT, hT, .refl o T⟩
  | symm X Y _ ih =>
    exact ⟨ih.1.symm, fun hY =>
      let ⟨T, T', hT, hT', he⟩ := ih.2 (ih.1.2 hY)
      ⟨T', T, hT', hT, he.symm⟩⟩
  | trans X Y Z _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hX => ?_⟩
    obtain ⟨T, T', hT, hT', he⟩ := ih.2 hX
    obtain ⟨S, hS⟩ := exists_isFieldTriple o.toOther (ih'.1.1 (ih.1.1 hX))
    exact ⟨T, S, hT, hS, he.trans ((ih'.2 (ih.1.1 hX)).isStablyEquivalent hbend (ih.1.1 hX)
      (ih'.1.1 (ih.1.1 hX)) hT' hS) hT'.isLocallyTrisected⟩

/-- **Stable uniqueness.**  Triples stably equivalent to triples of joined generic fields are
stably equivalent. -/
theorem isStablyEquivalent_of_fieldTriples (hbend : BendsAreStable o)
    (hstep : ∀ X Y : M → EuclideanSpace ℝ (Fin 4), IsFieldStep X Y → KeepsClass o X Y)
    (h : Relation.EqvGen IsFieldStep X Y) (hX : IsGenericField X)
    (hS : IsFieldTriple X S) (hS' : IsFieldTriple Y S')
    (hTS : IsStablyEquivalent o T S) (hTS' : IsStablyEquivalent o T' S') :
    IsStablyEquivalent o T T' := by
  obtain ⟨hY, hk⟩ := keepsClass_of_eqvGen hbend hstep h hX
  exact (hTS.trans (hk.isStablyEquivalent hbend hX hY hS hS') hS.isLocallyTrisected).trans
    hTS'.symm hS'.isLocallyTrisected

/-- A family of fields keeps the class. -/
theorem keepsClass_of_isFieldFamily (o : Manifold.Orientation (𝓡 4) M)
    {W : ℝ → M → EuclideanSpace ℝ (Fin 4)} (hW : IsFieldFamily W) : KeepsClass o (W 0) (W 1) :=
  let ⟨T, T', hT, hT', hc⟩ := exists_isFieldTriple_family o hW
  ⟨T, T', hT, hT', .of_isCarried hc⟩

end HandleCalculus.Trisect

end
