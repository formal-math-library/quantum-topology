/-
Goldman's bracket as a sum over the crossing points.
-/
import Canon.Lemmas.Goldman.Loops.FreeClass

/-!
# Goldman's bracket as a sum over points

The bracket of two closed curves is defined as a sum over the pairs of parameters at which the
curves meet.  For a generic pair each crossing belongs to one such pair, and the bracket is the sum
over the points `p` at which the curves cross of the sign at `p` times the free homotopy class of
the product in `π₁(S, p)` of the two loops at `p`.

## Main results

* `Goldman.loopBracket_eq_finsum_inter`: the bracket is the sum over the crossing points.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Goldman

variable {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]

/-- Two curves of a generic pair run through a crossing once each. -/
lemma IsGenericPair.eq_and_eq {α β : C^∞⟮𝓡 1, Circle; J, S⟯} (h : IsGenericPair α β)
    {s s' t t' : Circle} (hst : α s = β t) (hs : α s' = α s) (ht : β t' = β t) :
    s' = s ∧ t' = t := by
  have h2 := h.2.2.1 (α s)
  constructor
  · by_contra hne
    refine absurd (encard_le_encard (s := {Sum.inl s', .inl s, .inr t}) ?_) (not_le.2
      (h2.trans_lt ?_))
    · rintro x (rfl | rfl | rfl)
      exacts [hs, rfl, hst.symm]
    · rw [encard_insert_of_notMem (by simpa using hne), encard_pair (by simp)]
      norm_num
  · by_contra hne
    refine absurd (encard_le_encard (s := {Sum.inr t', .inr t, .inl s}) ?_) (not_le.2
      (h2.trans_lt ?_))
    · rintro x (rfl | rfl | rfl)
      exacts [ht.trans hst.symm, hst.symm, rfl]
    · rw [encard_insert_of_notMem (by simpa using hne), encard_pair (by simp)]
      norm_num

variable [IsManifold J ∞ S]

/-- **Goldman's formula.**  The bracket of a generic pair is the sum over the points `p` at which
the curves cross of the sign at `p` times the free class of the product of the two loops at `p`. -/
theorem loopBracket_eq_finsum_inter (o : Manifold.Orientation J S) {α β : C^∞⟮𝓡 1, Circle; J, S⟯}
    (h : IsGenericPair α β) {s t : ↥(range α ∩ range β) → Circle} (hs : ∀ p, α (s p) = p)
    (ht : ∀ p, β (t p) = p) :
    loopBracket o α β = ∑ᶠ p : ↥(range α ∩ range β), Finsupp.single
      (freeClassOf (Path.Homotopic.Quotient.trans
        (.mk ((loopFrom α (s p)).cast (hs p).symm (hs p).symm))
        (.mk ((loopFrom β (t p)).cast (ht p).symm (ht p).symm))))
      (intersectionSign o α β (s p) (t p)) := by
  symm
  refine finsum_eq_of_bijective
    (fun p => ⟨(s p, t p), (hs p).trans (ht p).symm⟩) ⟨fun p q hpq => ?_, fun x => ?_⟩ fun p => ?_
  · have h1 : s p = s q := congrArg (fun x => x.1.1) hpq
    exact Subtype.ext ((hs p).symm.trans ((congrArg α h1).trans (hs q)))
  · obtain ⟨⟨a, b⟩, hab⟩ := x
    have hab' : α a = β b := hab
    have h1 := h.eq_and_eq hab' (hs ⟨α a, ⟨a, rfl⟩, b, hab'.symm⟩)
      ((ht ⟨α a, ⟨a, rfl⟩, b, hab'.symm⟩).trans hab')
    exact ⟨⟨α a, ⟨a, rfl⟩, b, hab'.symm⟩, Subtype.ext (Prod.ext h1.1 h1.2)⟩
  · rfl

end Goldman
