/-
The walls and the symmetries of the chamber of a family of mirrors.
-/
import Canon.Lemmas.Links3.Proofs.Hyperbolic.OrientedPlane
import Canon.Lemmas.FurtherProofs.UniversalPairing.ReflectionChamber.Group
import Canon.Published3.Hyperbolic.MirrorFamily

/-!
# The walls and the symmetries of a chamber

The simple planes of a family of mirrors are the walls of its chamber: the foot of the perpendicular
from the base point to a simple plane lies on the positive side of all the other planes. The
elements of an extended Coxeter group that keep the chamber are those that act by elements of the
official chamber group.

## Main results

* `Published3.Links.ChamberWalls.isSimple_iff`: the simple planes are the walls.
* `Published3.Links.ChamberWalls.chamberGroup_eq`: the chamber groups agree.
-/

open Published3.Hyperbolic UniversalPairing CoxeterExtension

namespace Published3.Links.ChamberWalls

section Walls

variable {ι : Type*} (P : ReflectionFamily ι)

/-- A simple plane has a point on the positive side of all the other planes. -/
theorem exists_forall_value_pos {i : ι} (hi : P.IsSimple i) :
    ∃ p, (P.wall i).value p = 0 ∧ ∀ j, j ≠ i → 0 < (P.wall j).value p := by
  obtain ⟨p, hp, k, hk, h⟩ := (P.wall i).exists_value_eq_zero P.base
  have hs : ∀ j, P.IsSimple j → j ≠ i → 0 < (P.wall j).value p := fun j hj hji => by
    have hij : (P.wall i).inner (P.wall j) ≤ 0 := by
      rcases P.inner_eq_zero_or_le hi hj hji.symm with h | h <;> linarith
    rw [h]
    exact mul_pos hk (by nlinarith [P.value_base_pos i, P.value_base_pos j])
  refine ⟨p, hp, fun j hji => ?_⟩
  by_cases hj : P.IsSimple j
  · exact hs j hj hji
  · obtain ⟨l, hl, hlt⟩ := P.exists_simple_lt hj
    refine lt_of_le_of_lt ?_ (hlt p)
    rcases eq_or_ne l i with rfl | hli
    · exact hp.ge
    · exact (hs l hl hli).le

/-- **The walls of the chamber.** A plane of the family is simple if and only if it is a wall of the
chamber of the family. -/
theorem isSimple_iff (i : ι) :
    P.IsSimple i ↔ OrientedPlane.IsWall (Set.range fun j => OrientedPlane.planeEquiv (P.wall j))
      (OrientedPlane.planeEquiv (P.wall i)) := by
  constructor
  · intro hi
    obtain ⟨p, hp, h⟩ := exists_forall_value_pos P hi
    rw [OrientedPlane.value_eq, mul_eq_zero_iff_left two_ne_zero] at hp
    refine ⟨⟨i, rfl⟩, p, hp, ?_⟩
    rintro _ ⟨j, rfl⟩ hji
    have := h j fun e => hji (by rw [e])
    rwa [OrientedPlane.value_eq, mul_pos_iff_of_pos_left two_pos] at this
  · rintro ⟨-, p, hp, h⟩ j
    refine ⟨p, ?_⟩
    rw [OrientedPlane.value_eq, OrientedPlane.value_eq, hp, mul_zero]
    by_cases hji : OrientedPlane.planeEquiv (P.wall j) = OrientedPlane.planeEquiv (P.wall i)
    · rw [hji, hp, mul_zero]
    · exact (mul_pos two_pos (h _ ⟨j, rfl⟩ hji)).le

end Walls

section Group

variable {G F : Type*} [Group G] [MulAction G F] {D : SimpleGraph F} {hD : IsInvariant G D}
  {ρ : Ext hD →* (_root_.Hyperbolic.UpperHalfSpace ≃ᵢ _root_.Hyperbolic.UpperHalfSpace)}
  {P : ReflectionFamily (Reflection hD)} (hP : IsFamilyOf P ρ)

/-- **The symmetries of the chamber.** The elements that keep the chamber are the ones that act by
an element of the official chamber group. -/
theorem chamberGroup_eq :
    hP.chamberGroup = (OrientedPlane.chamberGroup ρ.range fun z =>
      OrientedPlane.planeEquiv (P.wall z)).comap ρ := by
  have hmem : ∀ p, p ∈ OrientedPlane.openChamber (fun z => OrientedPlane.planeEquiv (P.wall z)) ↔
      ∀ z, 0 < (P.wall z).value p := fun p =>
    forall_congr' fun z => by rw [OrientedPlane.value_eq, mul_pos_iff_of_pos_left two_pos]
  have hmap : ∀ e ∈ hP.chamberGroup, ∀ p, (∀ z, 0 < (P.wall z).value p) →
      ∀ z, 0 < (P.wall z).value (ρ e p) := fun e he p hp z => by
    rw [← z.conj_conj_inv e, hP.value_conj he]
    exact hp _
  ext e
  constructor
  · refine fun he => ⟨⟨e, rfl⟩, Set.ext fun p => ⟨?_, fun hp => ⟨ρ e⁻¹ p, ?_, ?_⟩⟩⟩
    · rintro ⟨p, hp, rfl⟩
      exact (hmem _).2 (hmap e he p ((hmem p).1 hp))
    · exact (hmem _).2 (hmap _ (inv_mem he) p ((hmem p).1 hp))
    · rw [← IsometryEquiv.mul_apply, ← map_mul, mul_inv_cancel, map_one]
      rfl
  · rintro ⟨-, he⟩
    exact (hmem _).1 (he ▸ Set.mem_image_of_mem _ ((hmem _).2 P.value_base_pos))

end Group

end Published3.Links.ChamberWalls
