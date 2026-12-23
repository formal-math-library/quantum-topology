import Canon.Lemmas.GarsideBaxter.Garside.GermMonoid
import Canon.Published3.Garside.Head

/-!
# Heads and tails in the monoid of a Garside germ

The proofs on Garside germs cut a simple element off each element of the monoid of the germ. It is
the head of the element in the official sense, for the elements of the germ as simple elements, and
what remains is the only tail.

## Main results

* `Published3.Links.GermHead.isHead_iff`
* `Published3.Links.GermHead.isTail_iff`
-/

open GarsideBaxter GarsideBaxter.GarsideGerm

namespace Published3.Links.GermHead

variable {P : Type*} {G : GarsideGerm P} {s y m : G.PosMonoid}

/-- **The head** of an element of the monoid of a germ is the one of the proofs. -/
theorem isHead_iff : IsHead (Set.range G.of) s m ↔ s = G.of (G.head m) := by
  have h : IsHead (Set.range G.of) (G.of (G.head m)) m := by
    refine ⟨⟨_, rfl⟩, Dvd.intro _ (head_mul_tail m), ?_⟩
    rintro _ ⟨u, rfl⟩ hu
    obtain ⟨x, hx⟩ := of_dvd_iff.1 hu
    exact Dvd.intro _ (of_mul_of hx)
  refine ⟨fun hs => ?_, fun hs => hs ▸ h⟩
  exact eq_of_dvd_of_mlen_le (h.dvd_of_dvd _ hs.mem hs.dvd)
    (mlen_le_of_dvd (hs.dvd_of_dvd _ h.mem h.dvd))

/-- **The tail** of an element of the monoid of a germ is the one of the proofs. -/
theorem isTail_iff : IsTail (Set.range G.of) y m ↔ y = G.tail m := by
  constructor
  · rintro ⟨s, hs, h⟩
    rw [isHead_iff.1 hs] at h
    exact mul_left_cancel (h.symm.trans (head_mul_tail m).symm)
  · rintro rfl
    exact ⟨_, isHead_iff.2 rfl, (head_mul_tail m).symm⟩

end Published3.Links.GermHead
