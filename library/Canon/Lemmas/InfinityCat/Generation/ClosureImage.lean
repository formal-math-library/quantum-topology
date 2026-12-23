import Canon.Lemmas.InfinityCat.Generation.LegImages
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# Images of small colimit closures

A map which preserves small colimits carries the small colimit closure of a set of objects into
the closure of any set which receives it.  So the closure of a set that is stable under an
endomorphism preserving small colimits, such as suspension, is stable under it.

## Main results

* `InfinityCat.Generation.app_mem_smallColimitClosure`: images of closures.
* `InfinityCat.Generation.forall_smallColimitClosure`: induction on the closure.
-/

universe w u

open CategoryTheory Simplicial Opposite SSet

namespace InfinityCat

namespace Generation

variable {C C' : SSet.{u}} {G : Set (C _⦋0⦌)}

/-- A property closed under equivalence and small colimits that holds on a set of objects holds on
its small colimit closure. -/
theorem forall_smallColimitClosure {P : Set (C _⦋0⦌)} (hG : G ⊆ P) (hr : IsReplete C P)
    (hc : IsClosedUnderSmallColimits.{w} C P) : smallColimitClosure.{w} C G ⊆ P :=
  fun _ hx => hx P hG hr hc

/-- A map preserving small colimits carries the closure of a set into the closure of its
image. -/
theorem app_mem_smallColimitClosure {f : C ⟶ C'} (hf : PreservesSmallColimits.{w} f)
    {G' : Set (C' _⦋0⦌)} (h : ∀ g ∈ G, f.app _ g ∈ smallColimitClosure.{w} C' G') {x : C _⦋0⦌}
    (hx : x ∈ smallColimitClosure.{w} C G) : f.app _ x ∈ smallColimitClosure.{w} C' G' := by
  refine forall_smallColimitClosure (P := {x | f.app _ x ∈ smallColimitClosure.{w} C' G'}) h
    (fun e he ha => isReplete_smallColimitClosure (e.map f) (he.map f) ha) ?_ hx
  intro K hK p c hp hc
  obtain ⟨c', ha, -, hc'⟩ := hf K hK p c hc
  change f.app _ (coconeApex c) ∈ smallColimitClosure.{w} C' G'
  rw [← ha]
  exact isClosedUnderSmallColimits_smallColimitClosure K hK _ c' hp hc'

end Generation

end InfinityCat
